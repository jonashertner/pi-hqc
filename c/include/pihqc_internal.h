/*
 * pi-HQC Internal Header
 * Constant-time primitives, GF(2)[X]/(X^n - 1) arithmetic, and RM(1,7)^5 / RS[n1,k] codes.
 */

#ifndef PIHQC_INTERNAL_H
#define PIHQC_INTERNAL_H

#include "pihqc.h"
#include <stddef.h>
#include <stdint.h>

/* -------------------------------------------------------------------------
 * Branchless Constant-Time Primitives (Portable Standard C11)
 * ------------------------------------------------------------------------- */

/* Returns 0xFFFFFFFF if a == b, else 0x00000000 */
static inline uint32_t ct_eq_u32(uint32_t a, uint32_t b) {
    uint32_t d = a ^ b;
    uint32_t nz = (d | (0U - d)) >> 31;
    return nz - 1U;
}

/* Returns 0xFFFFFFFF if a != b, else 0x00000000 */
static inline uint32_t ct_neq_u32(uint32_t a, uint32_t b) {
    return ~ct_eq_u32(a, b);
}

/* Returns 0xFFFFFFFF if a < b, else 0x00000000 */
static inline uint32_t ct_lt_u32(uint32_t a, uint32_t b) {
    uint64_t diff = (uint64_t)a - (uint64_t)b;
    return (uint32_t)(0U - (uint32_t)(diff >> 63));
}

/* Returns 0xFFFFFFFF if a > b, else 0x00000000 */
static inline uint32_t ct_gt_u32(uint32_t a, uint32_t b) {
    return ct_lt_u32(b, a);
}

/* Returns 0xFFFFFFFF if a <= b, else 0x00000000 */
static inline uint32_t ct_le_u32(uint32_t a, uint32_t b) {
    return ~ct_gt_u32(a, b);
}

/* Returns 0xFFFFFFFFFFFFFFFF if a == b, else 0 */
static inline uint64_t ct_eq_u64(uint64_t a, uint64_t b) {
    uint64_t d = a ^ b;
    uint64_t nz = (d | (0ULL - d)) >> 63;
    return nz - 1ULL;
}

/* Returns 0xFF if a == b, else 0x00 */
static inline uint8_t ct_eq_u8(uint8_t a, uint8_t b) {
    return (uint8_t)(ct_eq_u32((uint32_t)a, (uint32_t)b) & 0xFFU);
}

/* Returns 0xFF if a != b, else 0x00 */
static inline uint8_t ct_neq_u8(uint8_t a, uint8_t b) {
    return (uint8_t)(ct_neq_u32((uint32_t)a, (uint32_t)b) & 0xFFU);
}

/* Constant-time |v| for signed 32-bit integers (portable C11, zero UB) */
static inline uint32_t ct_abs_i32(int32_t v) {
    uint32_t uv = (uint32_t)v;
    uint32_t mask = 0U - (uv >> 31);
    return (uv ^ mask) - mask;
}

/* Constant-time byte array equality: returns 0xFF if equal, 0x00 if different */
static inline uint8_t ct_memeq(const uint8_t *a, const uint8_t *b, size_t len) {
    uint32_t diff = 0;
    for (size_t i = 0; i < len; ++i) {
        diff |= (uint32_t)(a[i] ^ b[i]);
    }
    return (uint8_t)(ct_eq_u32(diff, 0U) & 0xFFU);
}

/* Constant-time select: out[i] = mask ? a[i] : b[i] (mask must be 0xFF or 0x00) */
static inline void ct_select_bytes(uint8_t *out, const uint8_t *a, const uint8_t *b,
                                   size_t len, uint8_t mask) {
    uint8_t inv = (uint8_t)(~mask);
    for (size_t i = 0; i < len; ++i) {
        out[i] = (uint8_t)((a[i] & mask) | (b[i] & inv));
    }
}

/* -------------------------------------------------------------------------
 * Little-Endian Helpers
 * ------------------------------------------------------------------------- */
static inline uint32_t load_le32(const uint8_t *p) {
    return ((uint32_t)p[0])
         | ((uint32_t)p[1] << 8)
         | ((uint32_t)p[2] << 16)
         | ((uint32_t)p[3] << 24);
}

static inline uint64_t load_le64(const uint8_t *p) {
    return ((uint64_t)p[0])
         | ((uint64_t)p[1] << 8)
         | ((uint64_t)p[2] << 16)
         | ((uint64_t)p[3] << 24)
         | ((uint64_t)p[4] << 32)
         | ((uint64_t)p[5] << 40)
         | ((uint64_t)p[6] << 48)
         | ((uint64_t)p[7] << 56);
}

static inline void store_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFU);
    p[1] = (uint8_t)((v >> 8) & 0xFFU);
    p[2] = (uint8_t)((v >> 16) & 0xFFU);
    p[3] = (uint8_t)((v >> 24) & 0xFFU);
}

static inline void store_le64(uint8_t *p, uint64_t v) {
    p[0] = (uint8_t)(v & 0xFFU);
    p[1] = (uint8_t)((v >> 8) & 0xFFU);
    p[2] = (uint8_t)((v >> 16) & 0xFFU);
    p[3] = (uint8_t)((v >> 24) & 0xFFU);
    p[4] = (uint8_t)((v >> 32) & 0xFFU);
    p[5] = (uint8_t)((v >> 40) & 0xFFU);
    p[6] = (uint8_t)((v >> 48) & 0xFFU);
    p[7] = (uint8_t)((v >> 56) & 0xFFU);
}

/* -------------------------------------------------------------------------
 * GF(2)[X]/(X^n - 1) Polynomial Arithmetic, Fixed-Weight Sampling, and pi
 * ------------------------------------------------------------------------- */
void pihqc_poly_from_bytes(uint64_t *out, const uint8_t *in, const pihqc_params_t *p);
void pihqc_poly_to_bytes(uint8_t *out, const uint64_t *in, const pihqc_params_t *p);
void pihqc_code_from_bytes(uint64_t *out, const uint8_t *in, const pihqc_params_t *p);
void pihqc_code_to_bytes(uint8_t *out, const uint64_t *in, const pihqc_params_t *p);

void pihqc_poly_xor(uint64_t *out, const uint64_t *a, const uint64_t *b, uint32_t n_u64);
uint32_t pihqc_poly_weight(const uint64_t *a, uint32_t n_u64);

/* Workspace size in uint64_t words for pihqc_gf2x_mul_ws:
 * prod[2*n_u64] + Karatsuba scratch[4*n_u64 + 64] = 6*n_u64 + 64 words.
 */
#define PIHQC_GF2X_WS_U64(n_u64) (6U * (size_t)(n_u64) + 64U)
#define PIHQC_MAX_GF2X_WS_U64    (6U * (size_t)PIHQC_MAX_N_U64 + 64U)

/* Constant-time multiplication in F_2[X]/(X^n - 1): out = a * b mod (X^n - 1).
 * Uses hardware PMULL/PCLMUL Karatsuba when available, or constant-time
 * portable Karatsuba otherwise. Zero secret-dependent branches or memory accesses.
 * pihqc_gf2x_mul_ws uses caller-supplied heap workspace of PIHQC_GF2X_WS_U64(p->n_u64) words.
 * pihqc_gf2x_mul allocates/frees heap workspace internally (returns 0 on success, -1 on OOM).
 */
void pihqc_gf2x_mul_ws(uint64_t *out, const uint64_t *a, const uint64_t *b,
                       const pihqc_params_t *p, uint64_t *ws_u64);
int  pihqc_gf2x_mul(uint64_t *out, const uint64_t *a, const uint64_t *b,
                    const pihqc_params_t *p);

/* Constant-time support -> bit-vector conversion (zero secret-indexed accesses) */
void pihqc_support_to_poly_ct(uint64_t *out, const uint32_t *supp, uint32_t weight,
                              uint32_t n_u64);

/* Constant-time Sendrier fixed-weight sampler drawing from an already-finalized
 * SHAKE256 stream. Outputs exact Hamming weight `weight` in {0, ..., p->n - 1}.
 */
void pihqc_sample_fixed_weight_ct(uint64_t *out_poly, pihqc_keccak_ctx *xof,
                                  const pihqc_params_t *p, uint32_t weight);

/* Exact unbiased Lemire 32-bit rejection-sampled partial Fisher-Yates permutation.
 * Outputs perm_out[0 .. n_code - 1] with exact uniform marginal of S_n.
 * NOTE: xof MUST be seeded solely from PUBLIC values (u, salt, ek).
 * pihqc_sample_perm_unbiased_ws uses caller-supplied pool_ws[n] (zero stack bloat).
 * pihqc_sample_perm_unbiased allocates pool on heap (returns 0 on success, -1 on OOM).
 */
void pihqc_sample_perm_unbiased_ws(uint32_t *perm_out, pihqc_keccak_ctx *xof,
                                   uint32_t n, uint32_t n_code, uint32_t *pool_ws);
int  pihqc_sample_perm_unbiased(uint32_t *perm_out, pihqc_keccak_ctx *xof,
                                uint32_t n, uint32_t n_code);

/* Branchless truncated permutation gather: out[k] = in[perm[k]] for k in 0..n_code-1.
 * Memory indices depend solely on PUBLIC perm; bit ops are branchless.
 */
void pihqc_apply_perm_trunc(uint64_t *out_code, const uint64_t *in_poly,
                            const uint32_t *perm, uint32_t n_code);

/* -------------------------------------------------------------------------
 * Concatenated Error-Correcting Code: RS[n1, k_rs] + RM(1,7)^5
 * ------------------------------------------------------------------------- */
uint8_t pihqc_gf256_mul(uint8_t a, uint8_t b);
uint8_t pihqc_gf256_inv(uint8_t a);

void pihqc_rs_encode(uint8_t *cdw, const uint8_t *msg, const pihqc_params_t *p);
void pihqc_rs_decode(uint8_t *msg, const uint8_t *rcv, const pihqc_params_t *p);

void pihqc_rm5_encode_byte(uint64_t out_10u64[10], uint8_t msg_byte);
uint8_t pihqc_rm5_decode_byte(const uint64_t in_10u64[10]);

void pihqc_code_encode(uint64_t *out_code, const uint8_t *msg, const pihqc_params_t *p);
void pihqc_code_decode(uint8_t *out_msg, const uint64_t *in_code, const pihqc_params_t *p);

#endif /* PIHQC_INTERNAL_H */
