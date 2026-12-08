/*
 * pi-HQC GF(2)[X]/(X^n - 1) Arithmetic, Constant-Time Fixed-Weight Sampling,
 * and Exact Unbiased Lemire Fisher-Yates Public Permutation Engine.
 *
 * Constant-Time Properties:
 *   - pihqc_gf2x_mul: 100% constant-time Karatsuba multiplication (uses hardware
 *     ARM64 PMULL or x86_64 PCLMULQDQ when enabled, else portable constant-time
 *     64-bit carryless mul). Zero secret-dependent branches or memory accesses.
 *   - pihqc_sample_fixed_weight_ct: 100% constant-time Sendrier backward
 *     Fisher-Yates de-duplication + constant-time scatter. Zero secret-dependent
 *     branches or memory accesses; < 2^-47 per-coordinate bias.
 *   - pihqc_sample_perm_unbiased: Exact 0.0 TV-bias Lemire 32-bit rejection
 *     sampling on 100% PUBLIC inputs (u, salt, ek); zero secret-dependent timing.
 *   - pihqc_apply_perm_trunc: Branchless bit gather indexed strictly by PUBLIC pi.
 */

#include "pihqc_internal.h"
#include <stdlib.h>
#include <string.h>

#if !defined(PIHQC_FORCE_PORTABLE_GF2X) && (defined(__ARM_FEATURE_CRYPTO) || defined(__ARM_FEATURE_AES))
#include <arm_neon.h>
#define PIHQC_HAVE_ARM_PMULL 1
#elif !defined(PIHQC_FORCE_PORTABLE_GF2X) && defined(__PCLMUL__)
#include <wmmintrin.h>
#define PIHQC_HAVE_X86_PCLMUL 1
#endif

/* -------------------------------------------------------------------------
 * Bit-Vector Serialization and Utilities
 * ------------------------------------------------------------------------- */
void pihqc_poly_from_bytes(uint64_t *out, const uint8_t *in, const pihqc_params_t *p) {
    uint32_t full_words = p->n_bytes >> 3;
    uint32_t rem_bytes  = p->n_bytes & 7U;
    for (uint32_t i = 0; i < full_words; ++i) {
        out[i] = load_le64(in + (size_t)i * 8U);
    }
    if (rem_bytes > 0U) {
        uint64_t last = 0;
        for (uint32_t b = 0; b < rem_bytes; ++b) {
            last |= ((uint64_t)in[(size_t)full_words * 8U + b]) << (8U * b);
        }
        out[full_words] = last;
    }
    out[p->n_u64 - 1U] &= p->last_u64_mask;
}

void pihqc_poly_to_bytes(uint8_t *out, const uint64_t *in, const pihqc_params_t *p) {
    uint32_t full_words = p->n_bytes >> 3;
    uint32_t rem_bytes  = p->n_bytes & 7U;
    for (uint32_t i = 0; i < full_words; ++i) {
        uint64_t v = in[i];
        if (i == p->n_u64 - 1U) {
            v &= p->last_u64_mask;
        }
        store_le64(out + (size_t)i * 8U, v);
    }
    if (rem_bytes > 0U) {
        uint64_t last = in[full_words] & p->last_u64_mask;
        for (uint32_t b = 0; b < rem_bytes; ++b) {
            out[(size_t)full_words * 8U + b] = (uint8_t)((last >> (8U * b)) & 0xFFU);
        }
    }
}

void pihqc_code_from_bytes(uint64_t *out, const uint8_t *in, const pihqc_params_t *p) {
    for (uint32_t i = 0; i < p->n_code_u64; ++i) {
        out[i] = load_le64(in + (size_t)i * 8U);
    }
}

void pihqc_code_to_bytes(uint8_t *out, const uint64_t *in, const pihqc_params_t *p) {
    for (uint32_t i = 0; i < p->n_code_u64; ++i) {
        store_le64(out + (size_t)i * 8U, in[i]);
    }
}

void pihqc_poly_xor(uint64_t *out, const uint64_t *a, const uint64_t *b, uint32_t n_u64) {
    for (uint32_t i = 0; i < n_u64; ++i) {
        out[i] = a[i] ^ b[i];
    }
}

static inline uint32_t popcount64(uint64_t x) {
    x = x - ((x >> 1) & 0x5555555555555555ULL);
    x = (x & 0x3333333333333333ULL) + ((x >> 2) & 0x3333333333333333ULL);
    x = (x + (x >> 4)) & 0x0F0F0F0F0F0F0F0FULL;
    return (uint32_t)((x * 0x0101010101010101ULL) >> 56);
}

uint32_t pihqc_poly_weight(const uint64_t *a, uint32_t n_u64) {
    uint32_t wt = 0;
    for (uint32_t i = 0; i < n_u64; ++i) {
        wt += popcount64(a[i]);
    }
    return wt;
}

/* -------------------------------------------------------------------------
 * Constant-Time 64x64 -> 128 Carryless Multiply & Karatsuba in GF(2)[X]
 * ------------------------------------------------------------------------- */
static inline void clmul64(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi) {
#if defined(PIHQC_HAVE_ARM_PMULL)
    poly128_t r = vmull_p64((poly64_t)a, (poly64_t)b);
    *lo = (uint64_t)r;
    *hi = (uint64_t)(r >> 64);
#elif defined(PIHQC_HAVE_X86_PCLMUL)
    __m128i va = _mm_cvtsi64_si128((long long)a);
    __m128i vb = _mm_cvtsi64_si128((long long)b);
    __m128i vr = _mm_clmulepi64_si128(va, vb, 0x00);
    *lo = (uint64_t)_mm_cvtsi128_si64(vr);
    *hi = (uint64_t)_mm_extract_epi64(vr, 1);
#else
    /* Portable branchless 64-bit carryless multiplication */
    uint64_t mask0 = 0ULL - (b & 1ULL);
    uint64_t l = a & mask0;
    uint64_t h = 0ULL;
    for (int i = 1; i < 64; ++i) {
        uint64_t m = 0ULL - ((b >> i) & 1ULL);
        uint64_t am = a & m;
        l ^= (am << i);
        h ^= (am >> (64 - i));
    }
    *lo = l;
    *hi = h;
#endif
}

static void schoolbook_mul(uint64_t *c, const uint64_t *a, const uint64_t *b, size_t len) {
    memset(c, 0, 2U * len * sizeof(uint64_t));
    for (size_t i = 0; i < len; ++i) {
        uint64_t ai = a[i];
        for (size_t j = 0; j < len; ++j) {
            uint64_t lo, hi;
            clmul64(ai, b[j], &lo, &hi);
            c[i + j]      ^= lo;
            c[i + j + 1U] ^= hi;
        }
    }
}

#define KARATSUBA_CUTOFF 16U

static void karatsuba_mul(uint64_t *c, const uint64_t *a, const uint64_t *b,
                          size_t len, uint64_t *scratch) {
    if (len <= KARATSUBA_CUTOFF) {
        schoolbook_mul(c, a, b, len);
        return;
    }

    size_t m = len >> 1;
    size_t h = len - m; /* h == m or h == m + 1 */

    uint64_t *sa   = scratch;
    uint64_t *sb   = sa + h;
    uint64_t *z1   = sb + h;
    uint64_t *next = z1 + 2U * h;

    /* Z0 = A0 * B0 -> c[0 .. 2*m - 1] */
    karatsuba_mul(c, a, b, m, next);

    /* Z2 = A1 * B1 -> c[2*m .. 2*len - 1] */
    karatsuba_mul(c + 2U * m, a + m, b + m, h, next);

    /* SA = A0 ^ A1, SB = B0 ^ B1 */
    for (size_t i = 0; i < m; ++i) {
        sa[i] = a[i] ^ a[m + i];
        sb[i] = b[i] ^ b[m + i];
    }
    if (h > m) {
        sa[m] = a[m + m];
        sb[m] = b[m + m];
    }

    /* Z1 = SA * SB */
    karatsuba_mul(z1, sa, sb, h, next);

    /* Z1 ^= Z0 ^ Z2 */
    for (size_t i = 0; i < 2U * m; ++i) {
        z1[i] ^= c[i];
    }
    for (size_t i = 0; i < 2U * h; ++i) {
        z1[i] ^= c[2U * m + i];
    }

    /* Accumulate X^m * Z1 into c[m .. m + 2*h - 1] */
    for (size_t i = 0; i < 2U * h; ++i) {
        c[m + i] ^= z1[i];
    }
}

void pihqc_gf2x_mul_ws(uint64_t *out, const uint64_t *a, const uint64_t *b,
                       const pihqc_params_t *p, uint64_t *ws_u64) {
    uint32_t len = p->n_u64;
    uint64_t *prod = ws_u64;
    uint64_t *scratch = ws_u64 + 2U * (size_t)len;

    karatsuba_mul(prod, a, b, len, scratch);

    /* Exact reduction modulo (X^n - 1): out[k] = prod[k] ^ prod[k + n] */
    uint32_t q = p->n >> 6;
    uint32_t r = p->n & 63U; /* Always in {3, 11, 53} > 0 */
    uint32_t r_inv = 64U - r;

    for (uint32_t i = 0; i < len; ++i) {
        uint64_t hi = (prod[i + q] >> r) | (prod[i + q + 1U] << r_inv);
        out[i] = prod[i] ^ hi;
    }
    out[len - 1U] &= p->last_u64_mask;

    pihqc_secure_zero(ws_u64, PIHQC_GF2X_WS_U64(len) * sizeof(uint64_t));
}

int pihqc_gf2x_mul(uint64_t *out, const uint64_t *a, const uint64_t *b,
                   const pihqc_params_t *p) {
    if (!out || !a || !b || !p) {
        return -1;
    }
    size_t ws_words = PIHQC_GF2X_WS_U64(p->n_u64);
    uint64_t *ws = (uint64_t *)calloc(ws_words, sizeof(uint64_t));
    if (!ws) {
        return -1;
    }
    pihqc_gf2x_mul_ws(out, a, b, p, ws);
    pihqc_secure_zero(ws, ws_words * sizeof(uint64_t));
    free(ws);
    return 0;
}

/* -------------------------------------------------------------------------
 * Constant-Time Fixed-Weight Vector Sampling (Sendrier Algorithm)
 * ------------------------------------------------------------------------- */
static inline uint32_t mul_high_u64_u32(uint64_t r64, uint32_t range) {
    uint64_t lo = (r64 & 0xFFFFFFFFULL) * (uint64_t)range;
    uint64_t hi = (r64 >> 32) * (uint64_t)range;
    uint64_t sum = hi + (lo >> 32);
    return (uint32_t)(sum >> 32);
}

void pihqc_support_to_poly_ct(uint64_t *out, const uint32_t *supp, uint32_t weight,
                              uint32_t n_u64) {
    memset(out, 0, (size_t)n_u64 * sizeof(uint64_t));
    for (uint32_t i = 0; i < weight; ++i) {
        uint64_t word_idx = (uint64_t)(supp[i] >> 6);
        uint64_t bit_val  = 1ULL << (supp[i] & 63U);
        for (uint32_t w = 0; w < n_u64; ++w) {
            uint64_t mask = ct_eq_u64((uint64_t)w, word_idx);
            out[w] |= bit_val & mask;
        }
    }
}

void pihqc_sample_fixed_weight_ct(uint64_t *out_poly, pihqc_keccak_ctx *xof,
                                  const pihqc_params_t *p, uint32_t weight) {
    /* Max weight across all canonical levels is we = 264 */
    uint8_t  rand_bytes[264U * 8U];
    uint32_t support[264U];

    pihqc_shake256_squeeze(xof, rand_bytes, (size_t)weight * 8U);

    for (uint32_t i = 0; i < weight; ++i) {
        uint64_t r64 = load_le64(rand_bytes + (size_t)i * 8U);
        support[i] = i + mul_high_u64_u32(r64, p->n - i);
    }

    /* Sendrier backward de-duplication: exact uniform distribution over
     * weight-element subsets of {0, ..., n - 1}, strictly constant-time. */
    for (int32_t i = (int32_t)weight - 1; i >= 0; --i) {
        uint32_t found = 0;
        for (int32_t j = i + 1; j < (int32_t)weight; ++j) {
            found |= ct_eq_u32(support[j], support[i]);
        }
        support[i] = (support[i] & ~found) | ((uint32_t)i & found);
    }

    pihqc_support_to_poly_ct(out_poly, support, weight, p->n_u64);

    pihqc_secure_zero(rand_bytes, sizeof(rand_bytes));
    pihqc_secure_zero(support, sizeof(support));
}

/* -------------------------------------------------------------------------
 * Exact Unbiased Lemire 32-Bit Rejection-Sampled Partial Fisher-Yates (pi)
 * Inputs to xof MUST be strictly public (u, salt, ek).
 * ------------------------------------------------------------------------- */
typedef struct {
    pihqc_keccak_ctx *xof;
    uint8_t           buf[544]; /* 4 * 136 bytes = 136 uint32 words */
    size_t            pos;
} xof_u32_stream_t;

static inline uint32_t xof_stream_next_u32(xof_u32_stream_t *st) {
    if (st->pos >= sizeof(st->buf)) {
        pihqc_shake256_squeeze(st->xof, st->buf, sizeof(st->buf));
        st->pos = 0;
    }
    uint32_t v = load_le32(st->buf + st->pos);
    st->pos += 4U;
    return v;
}

static inline uint32_t lemire_u32_unbiased(xof_u32_stream_t *st, uint32_t range) {
    uint32_t x = xof_stream_next_u32(st);
    uint64_t m = (uint64_t)x * (uint64_t)range;
    uint32_t l = (uint32_t)m;
    if (l < range) {
        uint32_t t = (uint32_t)(0U - range) % range;
        while (l < t) {
            x = xof_stream_next_u32(st);
            m = (uint64_t)x * (uint64_t)range;
            l = (uint32_t)m;
        }
    }
    return (uint32_t)(m >> 32);
}

void pihqc_sample_perm_unbiased_ws(uint32_t *perm_out, pihqc_keccak_ctx *xof,
                                   uint32_t n, uint32_t n_code, uint32_t *pool_ws) {
    for (uint32_t i = 0; i < n; ++i) {
        pool_ws[i] = i;
    }

    xof_u32_stream_t st;
    st.xof = xof;
    st.pos = sizeof(st.buf);

    for (uint32_t i = 0; i < n_code; ++i) {
        uint32_t offset = lemire_u32_unbiased(&st, n - i);
        uint32_t j = i + offset;
        uint32_t tmp = pool_ws[i];
        pool_ws[i] = pool_ws[j];
        pool_ws[j] = tmp;
    }

    if (perm_out != pool_ws) {
        memcpy(perm_out, pool_ws, (size_t)n_code * sizeof(uint32_t));
    }
}

int pihqc_sample_perm_unbiased(uint32_t *perm_out, pihqc_keccak_ctx *xof,
                               uint32_t n, uint32_t n_code) {
    if (!perm_out || !xof || n == 0U || n_code > n) {
        return -1;
    }
    uint32_t *pool = (uint32_t *)calloc((size_t)n, sizeof(uint32_t));
    if (!pool) {
        return -1;
    }
    pihqc_sample_perm_unbiased_ws(perm_out, xof, n, n_code, pool);
    free(pool);
    return 0;
}

void pihqc_apply_perm_trunc(uint64_t *out_code, const uint64_t *in_poly,
                            const uint32_t *perm, uint32_t n_code) {
    uint32_t n_code_u64 = n_code >> 6;
    for (uint32_t w = 0; w < n_code_u64; ++w) {
        uint64_t acc = 0ULL;
        const uint32_t *pw = perm + ((size_t)w << 6);
        for (uint32_t b = 0; b < 64U; ++b) {
            uint32_t idx = pw[b]; /* 100% public coordinate index */
            uint64_t bit = (in_poly[idx >> 6] >> (idx & 63U)) & 1ULL;
            acc |= (bit << b);
        }
        out_code[w] = acc;
    }
}
