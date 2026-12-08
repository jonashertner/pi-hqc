/*
 * pi-HQC Concatenated Error-Correcting Code:
 *   - Outer Code: Shortened narrow-sense Reed-Solomon RS[n1, k_rs] over GF(256)
 *                 Field polynomial: x^8 + x^4 + x^3 + x^2 + 1 (0x11D), alpha = 2.
 *                 Constant-time Berlekamp-Massey + Chien + Forney decoder.
 *   - Inner Code: 5x-duplicated first-order Reed-Muller RM(1, 7)^5 (length 640).
 *                 Constant-time bitwise encoder + exact FWHT majority ML branchless decoder.
 */

#include "pihqc_internal.h"
#include <string.h>

/* -------------------------------------------------------------------------
 * Constant-Time GF(256) Arithmetic (p(x) = x^8 + x^4 + x^3 + x^2 + 1)
 * ------------------------------------------------------------------------- */
static const uint8_t GF_EXP[255] = {
    0x01U, 0x02U, 0x04U, 0x08U, 0x10U, 0x20U, 0x40U, 0x80U,
    0x1DU, 0x3AU, 0x74U, 0xE8U, 0xCDU, 0x87U, 0x13U, 0x26U,
    0x4CU, 0x98U, 0x2DU, 0x5AU, 0xB4U, 0x75U, 0xEAU, 0xC9U,
    0x8FU, 0x03U, 0x06U, 0x0CU, 0x18U, 0x30U, 0x60U, 0xC0U,
    0x9DU, 0x27U, 0x4EU, 0x9CU, 0x25U, 0x4AU, 0x94U, 0x35U,
    0x6AU, 0xD4U, 0xB5U, 0x77U, 0xEEU, 0xC1U, 0x9FU, 0x23U,
    0x46U, 0x8CU, 0x05U, 0x0AU, 0x14U, 0x28U, 0x50U, 0xA0U,
    0x5DU, 0xBAU, 0x69U, 0xD2U, 0xB9U, 0x6FU, 0xDEU, 0xA1U,
    0x5FU, 0xBEU, 0x61U, 0xC2U, 0x99U, 0x2FU, 0x5EU, 0xBCU,
    0x65U, 0xCAU, 0x89U, 0x0FU, 0x1EU, 0x3CU, 0x78U, 0xF0U,
    0xFDU, 0xE7U, 0xD3U, 0xBBU, 0x6BU, 0xD6U, 0xB1U, 0x7FU,
    0xFEU, 0xE1U, 0xDFU, 0xA3U, 0x5BU, 0xB6U, 0x71U, 0xE2U,
    0xD9U, 0xAFU, 0x43U, 0x86U, 0x11U, 0x22U, 0x44U, 0x88U,
    0x0DU, 0x1AU, 0x34U, 0x68U, 0xD0U, 0xBDU, 0x67U, 0xCEU,
    0x81U, 0x1FU, 0x3EU, 0x7CU, 0xF8U, 0xEDU, 0xC7U, 0x93U,
    0x3BU, 0x76U, 0xECU, 0xC5U, 0x97U, 0x33U, 0x66U, 0xCCU,
    0x85U, 0x17U, 0x2EU, 0x5CU, 0xB8U, 0x6DU, 0xDAU, 0xA9U,
    0x4FU, 0x9EU, 0x21U, 0x42U, 0x84U, 0x15U, 0x2AU, 0x54U,
    0xA8U, 0x4DU, 0x9AU, 0x29U, 0x52U, 0xA4U, 0x55U, 0xAAU,
    0x49U, 0x92U, 0x39U, 0x72U, 0xE4U, 0xD5U, 0xB7U, 0x73U,
    0xE6U, 0xD1U, 0xBFU, 0x63U, 0xC6U, 0x91U, 0x3FU, 0x7EU,
    0xFCU, 0xE5U, 0xD7U, 0xB3U, 0x7BU, 0xF6U, 0xF1U, 0xFFU,
    0xE3U, 0xDBU, 0xABU, 0x4BU, 0x96U, 0x31U, 0x62U, 0xC4U,
    0x95U, 0x37U, 0x6EU, 0xDCU, 0xA5U, 0x57U, 0xAEU, 0x41U,
    0x82U, 0x19U, 0x32U, 0x64U, 0xC8U, 0x8DU, 0x07U, 0x0EU,
    0x1CU, 0x38U, 0x70U, 0xE0U, 0xDDU, 0xA7U, 0x53U, 0xA6U,
    0x51U, 0xA2U, 0x59U, 0xB2U, 0x79U, 0xF2U, 0xF9U, 0xEFU,
    0xC3U, 0x9BU, 0x2BU, 0x56U, 0xACU, 0x45U, 0x8AU, 0x09U,
    0x12U, 0x24U, 0x48U, 0x90U, 0x3DU, 0x7AU, 0xF4U, 0xF5U,
    0xF7U, 0xF3U, 0xFBU, 0xEBU, 0xCBU, 0x8BU, 0x0BU, 0x16U,
    0x2CU, 0x58U, 0xB0U, 0x7DU, 0xFAU, 0xE9U, 0xCFU, 0x83U,
    0x1BU, 0x36U, 0x6CU, 0xD8U, 0xADU, 0x47U, 0x8EU
};

/* Generator polynomials g(X) = prod_{i=1}^{2*delta} (X - alpha^i) */
static const uint8_t RS_GEN_128[13] = {
    120, 252, 175, 132, 170, 167, 147, 130, 51, 34, 193, 136, 1
};

static const uint8_t RS_GEN_192[25] = {
    193, 108, 199, 208, 173, 79, 45, 133, 251, 125, 44, 167, 198,
    150, 174, 252, 218, 8, 197, 195, 20, 33, 197, 244, 1
};

static const uint8_t RS_GEN_256[39] = {
    245, 175, 87, 114, 20, 76, 222, 81, 234, 25, 47, 250, 50,
    205, 90, 195, 250, 218, 33, 153, 134, 93, 204, 185, 240, 39,
    227, 220, 61, 105, 136, 108, 190, 235, 247, 212, 37, 230, 1
};

uint8_t pihqc_gf256_mul(uint8_t a, uint8_t b) {
    uint8_t r = 0;
    for (int i = 0; i < 8; ++i) {
        uint8_t mask = (uint8_t)(0U - (b & 1U));
        r ^= (uint8_t)(a & mask);
        uint8_t hi = (uint8_t)(0U - (a >> 7));
        a = (uint8_t)((uint8_t)(a << 1) ^ (uint8_t)(0x1DU & hi));
        b >>= 1;
    }
    return r;
}

static inline uint8_t gf256_sq(uint8_t a) {
    return pihqc_gf256_mul(a, a);
}

uint8_t pihqc_gf256_inv(uint8_t a) {
    /* a^254 via addition chain: returns 0 for a == 0, a^-1 for a != 0 */
    uint8_t a2   = gf256_sq(a);
    uint8_t a4   = gf256_sq(a2);
    uint8_t a8   = gf256_sq(a4);
    uint8_t a16  = gf256_sq(a8);
    uint8_t a32  = gf256_sq(a16);
    uint8_t a64  = gf256_sq(a32);
    uint8_t a128 = gf256_sq(a64);
    uint8_t p1   = pihqc_gf256_mul(pihqc_gf256_mul(a2, a4), pihqc_gf256_mul(a8, a16));
    uint8_t p2   = pihqc_gf256_mul(pihqc_gf256_mul(a32, a64), a128);
    return pihqc_gf256_mul(p1, p2);
}

static const uint8_t *rs_get_gen(const pihqc_params_t *p) {
    switch (p->level) {
        case PIHQC_LEVEL_128: return RS_GEN_128;
        case PIHQC_LEVEL_192: return RS_GEN_192;
        case PIHQC_LEVEL_256: return RS_GEN_256;
        default:              return NULL;
    }
}

/* -------------------------------------------------------------------------
 * Shortened Reed-Solomon Systematic Encoder and Constant-Time Decoder
 * ------------------------------------------------------------------------- */
void pihqc_rs_encode(uint8_t *cdw, const uint8_t *msg, const pihqc_params_t *p) {
    const uint8_t *g = rs_get_gen(p);
    uint32_t gdeg = 2U * p->delta; /* = n1 - k_rs */
    uint32_t k    = p->k_rs;

    memset(cdw, 0, gdeg);
    memcpy(cdw + gdeg, msg, k);

    for (int32_t i = (int32_t)k - 1; i >= 0; --i) {
        uint8_t gate = (uint8_t)(msg[i] ^ cdw[gdeg - 1U]);
        for (int32_t j = (int32_t)gdeg - 1; j > 0; --j) {
            cdw[j] = (uint8_t)(cdw[j - 1] ^ pihqc_gf256_mul(gate, g[j]));
        }
        cdw[0] = pihqc_gf256_mul(gate, g[0]);
    }
}

void pihqc_rs_decode(uint8_t *msg, const uint8_t *rcv, const pihqc_params_t *p) {
    uint32_t n1        = p->n1;
    uint32_t delta     = p->delta;
    uint32_t two_delta = 2U * delta;
    uint32_t k         = p->k_rs;

    uint8_t y[PIHQC_MAX_N1];
    uint8_t syn[2U * PIHQC_MAX_DELTA];
    uint8_t sigma[2U * PIHQC_MAX_DELTA + 1U];
    uint8_t B[2U * PIHQC_MAX_DELTA + 1U];
    uint8_t T[2U * PIHQC_MAX_DELTA + 1U];
    uint8_t omega[PIHQC_MAX_DELTA];

    memcpy(y, rcv, n1);

    /* 1. Compute syndromes S_j = Y(alpha^(j + 1)) for j = 0 .. 2*delta - 1 */
    for (uint32_t j = 0; j < two_delta; ++j) {
        uint8_t x = GF_EXP[j + 1U];
        uint8_t acc = 0;
        for (int32_t t = (int32_t)n1 - 1; t >= 0; --t) {
            acc = (uint8_t)(pihqc_gf256_mul(acc, x) ^ y[t]);
        }
        syn[j] = acc;
    }

    /* 2. Constant-time Berlekamp-Massey algorithm */
    memset(sigma, 0, sizeof(sigma));
    memset(B, 0, sizeof(B));
    sigma[0] = 1U;
    B[1]     = 1U; /* z * 1 */
    uint32_t L = 0U;
    uint8_t  b = 1U;

    for (uint32_t r = 0; r < two_delta; ++r) {
        /* Discrepancy d = S_r + sum_{i=1}^{r} sigma[i] * S_{r - i} */
        uint8_t d = syn[r];
        for (uint32_t i = 1U; i <= r; ++i) {
            d ^= pihqc_gf256_mul(sigma[i], syn[r - i]);
        }

        memcpy(T, sigma, two_delta + 1U);
        uint8_t coef = pihqc_gf256_mul(d, pihqc_gf256_inv(b));

        for (uint32_t i = 0; i <= two_delta; ++i) {
            sigma[i] ^= pihqc_gf256_mul(coef, B[i]);
        }

        /* Condition: (d != 0) && (2 * L <= r) */
        uint32_t upd32 = ct_neq_u32((uint32_t)d, 0U) & ct_le_u32(2U * L, r);
        uint8_t  upd8  = (uint8_t)(upd32 & 0xFFU);
        uint8_t  inv8  = (uint8_t)(~upd8);

        uint32_t new_L = r + 1U - L;
        L = (L & ~upd32) | (new_L & upd32);
        b = (uint8_t)((b & inv8) | (d & upd8));

        /* Select B_pre = upd ? T : B, then shift B <- z * B_pre */
        for (int32_t i = (int32_t)two_delta; i >= 1; --i) {
            uint8_t pre = (uint8_t)((B[i - 1] & inv8) | (T[i - 1] & upd8));
            B[i] = pre;
        }
        B[0] = 0U;
    }

    /* 3. Compute error evaluator polynomial omega(z) = sigma(z)*S(z) mod z^delta */
    for (uint32_t idx = 0; idx < delta; ++idx) {
        uint8_t acc = 0;
        for (uint32_t i = 0; i <= idx; ++i) {
            acc ^= pihqc_gf256_mul(sigma[i], syn[idx - i]);
        }
        omega[idx] = acc;
    }

    /* 4. Constant-time Chien search + Forney error correction */
    uint32_t max_odd = (delta & 1U) ? delta : (delta - 1U);
    for (uint32_t t = 0; t < n1; ++t) {
        uint32_t inv_idx = (t == 0U) ? 0U : (255U - t);
        uint8_t z  = GF_EXP[inv_idx];
        uint8_t z2 = pihqc_gf256_mul(z, z);

        /* Evaluate sigma(z) */
        uint8_t val = sigma[delta];
        for (int32_t i = (int32_t)delta - 1; i >= 0; --i) {
            val = (uint8_t)(pihqc_gf256_mul(val, z) ^ sigma[i]);
        }

        /* Evaluate omega(z) */
        uint8_t num = omega[delta - 1U];
        for (int32_t i = (int32_t)delta - 2; i >= 0; --i) {
            num = (uint8_t)(pihqc_gf256_mul(num, z) ^ omega[i]);
        }

        /* Evaluate formal derivative sigma'(z) = sum_{i odd <= delta} sigma[i] * z^(i-1) */
        uint8_t den = sigma[max_odd];
        for (int32_t i = (int32_t)max_odd - 2; i >= 1; i -= 2) {
            den = (uint8_t)(pihqc_gf256_mul(den, z2) ^ sigma[i]);
        }

        uint8_t err_val = pihqc_gf256_mul(num, pihqc_gf256_inv(den));
        uint8_t is_root = ct_eq_u8(val, 0U);
        y[t] ^= (uint8_t)(err_val & is_root);
    }

    /* Systematic message lives in y[2*delta .. n1 - 1] */
    memcpy(msg, y + two_delta, k);

    pihqc_secure_zero(y, sizeof(y));
    pihqc_secure_zero(syn, sizeof(syn));
    pihqc_secure_zero(sigma, sizeof(sigma));
    pihqc_secure_zero(B, sizeof(B));
    pihqc_secure_zero(T, sizeof(T));
    pihqc_secure_zero(omega, sizeof(omega));
}

/* -------------------------------------------------------------------------
 * Inner Code RM(1, 7)^5: Constant-Time Encoder and Exact FWHT ML Decoder
 * ------------------------------------------------------------------------- */
void pihqc_rm5_encode_byte(uint64_t out_10u64[10], uint8_t msg_byte) {
    uint64_t m0 = 0ULL - (uint64_t)((msg_byte >> 0) & 1U);
    uint64_t m1 = 0ULL - (uint64_t)((msg_byte >> 1) & 1U);
    uint64_t m2 = 0ULL - (uint64_t)((msg_byte >> 2) & 1U);
    uint64_t m3 = 0ULL - (uint64_t)((msg_byte >> 3) & 1U);
    uint64_t m4 = 0ULL - (uint64_t)((msg_byte >> 4) & 1U);
    uint64_t m5 = 0ULL - (uint64_t)((msg_byte >> 5) & 1U);
    uint64_t m6 = 0ULL - (uint64_t)((msg_byte >> 6) & 1U);
    uint64_t m7 = 0ULL - (uint64_t)((msg_byte >> 7) & 1U);

    uint64_t common = (0xAAAAAAAAAAAAAAAAULL & m0)
                    ^ (0xCCCCCCCCCCCCCCCCULL & m1)
                    ^ (0xF0F0F0F0F0F0F0F0ULL & m2)
                    ^ (0xFF00FF00FF00FF00ULL & m3)
                    ^ (0xFFFF0000FFFF0000ULL & m4)
                    ^ (0xFFFFFFFF00000000ULL & m5)
                    ^ m7;

    uint64_t w0 = common;
    uint64_t w1 = common ^ m6;

    /* 5x duplication: 5 * 128 = 640 bits = 10 uint64 words */
    out_10u64[0] = w0; out_10u64[1] = w1;
    out_10u64[2] = w0; out_10u64[3] = w1;
    out_10u64[4] = w0; out_10u64[5] = w1;
    out_10u64[6] = w0; out_10u64[7] = w1;
    out_10u64[8] = w0; out_10u64[9] = w1;
}

uint8_t pihqc_rm5_decode_byte(const uint64_t in_10u64[10]) {
    int32_t w[128];

    /* Compute majority-sum correlation vector a[j] = sum_{r=0}^4 (1 - 2*bit_{r,j}) = 5 - 2*ones */
    uint64_t a0 = in_10u64[0], a1 = in_10u64[2], a2 = in_10u64[4], a3 = in_10u64[6], a4 = in_10u64[8];
    uint64_t b0 = in_10u64[1], b1 = in_10u64[3], b2 = in_10u64[5], b3 = in_10u64[7], b4 = in_10u64[9];

    for (uint32_t j = 0; j < 64U; ++j) {
        int32_t ones_lo = (int32_t)(((a0 >> j) & 1ULL) + ((a1 >> j) & 1ULL) +
                                    ((a2 >> j) & 1ULL) + ((a3 >> j) & 1ULL) +
                                    ((a4 >> j) & 1ULL));
        int32_t ones_hi = (int32_t)(((b0 >> j) & 1ULL) + ((b1 >> j) & 1ULL) +
                                    ((b2 >> j) & 1ULL) + ((b3 >> j) & 1ULL) +
                                    ((b4 >> j) & 1ULL));
        w[j]       = 5 - 2 * ones_lo;
        w[j + 64U] = 5 - 2 * ones_hi;
    }

    /* Exact 128-point Fast Walsh-Hadamard Transform (7 stages, strictly branchless) */
    for (uint32_t h = 1U; h < 128U; h <<= 1) {
        for (uint32_t i = 0; i < 128U; i += (h << 1)) {
            for (uint32_t j = i; j < i + h; ++j) {
                int32_t x = w[j];
                int32_t y = w[j + h];
                w[j]     = x + y;
                w[j + h] = x - y;
            }
        }
    }

    /* Constant-time branchless ML argmax over |w[u]| */
    uint32_t best_u   = 0U;
    uint32_t best_c   = ((uint32_t)w[0]) >> 31;
    uint32_t best_abs = ct_abs_i32(w[0]);

    for (uint32_t u = 1U; u < 128U; ++u) {
        uint32_t cur_abs = ct_abs_i32(w[u]);
        uint32_t cur_c   = ((uint32_t)w[u]) >> 31;
        uint32_t gt_mask = ct_gt_u32(cur_abs, best_abs);
        best_abs = (best_abs & ~gt_mask) | (cur_abs & gt_mask);
        best_u   = (best_u   & ~gt_mask) | (u       & gt_mask);
        best_c   = (best_c   & ~gt_mask) | (cur_c   & gt_mask);
    }

    pihqc_secure_zero(w, sizeof(w));
    return (uint8_t)(best_u | (best_c << 7));
}

/* -------------------------------------------------------------------------
 * Full Concatenated Code: RS[n1, k_rs] o RM(1, 7)^5
 * ------------------------------------------------------------------------- */
void pihqc_code_encode(uint64_t *out_code, const uint8_t *msg, const pihqc_params_t *p) {
    uint8_t rs_cdw[PIHQC_MAX_N1];
    pihqc_rs_encode(rs_cdw, msg, p);
    for (uint32_t i = 0; i < p->n1; ++i) {
        pihqc_rm5_encode_byte(out_code + (size_t)i * 10U, rs_cdw[i]);
    }
    pihqc_secure_zero(rs_cdw, sizeof(rs_cdw));
}

void pihqc_code_decode(uint8_t *out_msg, const uint64_t *in_code, const pihqc_params_t *p) {
    uint8_t rs_rcv[PIHQC_MAX_N1];
    for (uint32_t i = 0; i < p->n1; ++i) {
        rs_rcv[i] = pihqc_rm5_decode_byte(in_code + (size_t)i * 10U);
    }
    pihqc_rs_decode(out_msg, rs_rcv, p);
    pihqc_secure_zero(rs_rcv, sizeof(rs_rcv));
}
