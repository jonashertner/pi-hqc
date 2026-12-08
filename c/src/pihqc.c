/*
 * pi-HQC Core KEM Implementation (SFO^notperp_m with u-Bound Public Permutation)
 * Supports canonical parameter sets: pi-HQC-128, pi-HQC-192, pi-HQC-256.
 * Zero external dependencies; strict C11.
 */

#include "pihqc_internal.h"
#include <string.h>

/* -------------------------------------------------------------------------
 * Canonical Parameter Tables (Locked to PI_HQC_SPEC.md)
 * ------------------------------------------------------------------------- */
static const pihqc_params_t PIHQC_PARAMS_128 = {
    .level          = PIHQC_LEVEL_128,
    .name           = "pi-HQC-128",
    .param_id       = 0x01U,
    .n              = PIHQC128_N,
    .n_bytes        = PIHQC128_N_BYTES,
    .n_u64          = (PIHQC128_N + 63U) / 64U,
    .last_u64_mask  = (1ULL << (PIHQC128_N & 63U)) - 1ULL,
    .last_byte_mask = (uint8_t)((1U << (PIHQC128_N & 7U)) - 1U),
    .n1             = PIHQC128_N1,
    .k_rs           = PIHQC128_K_RS,
    .delta          = PIHQC128_DELTA,
    .m_rm           = PIHQC128_M,
    .n2             = PIHQC128_N2,
    .n_code         = PIHQC128_N_CODE,
    .n_code_bytes   = PIHQC128_N_CODE_BYTES,
    .n_code_u64     = PIHQC128_N_CODE / 64U,
    .w              = PIHQC128_W,
    .wr             = PIHQC128_WR,
    .we             = PIHQC128_WE,
    .w_det          = PIHQC128_W_DET,
    .ek_bytes       = PIHQC128_EK_BYTES,
    .dk_bytes       = PIHQC128_DK_BYTES,
    .ct_bytes       = PIHQC128_CT_BYTES,
    .msg_bytes      = PIHQC128_MSG_BYTES
};

static const pihqc_params_t PIHQC_PARAMS_192 = {
    .level          = PIHQC_LEVEL_192,
    .name           = "pi-HQC-192",
    .param_id       = 0x03U,
    .n              = PIHQC192_N,
    .n_bytes        = PIHQC192_N_BYTES,
    .n_u64          = (PIHQC192_N + 63U) / 64U,
    .last_u64_mask  = (1ULL << (PIHQC192_N & 63U)) - 1ULL,
    .last_byte_mask = (uint8_t)((1U << (PIHQC192_N & 7U)) - 1U),
    .n1             = PIHQC192_N1,
    .k_rs           = PIHQC192_K_RS,
    .delta          = PIHQC192_DELTA,
    .m_rm           = PIHQC192_M,
    .n2             = PIHQC192_N2,
    .n_code         = PIHQC192_N_CODE,
    .n_code_bytes   = PIHQC192_N_CODE_BYTES,
    .n_code_u64     = PIHQC192_N_CODE / 64U,
    .w              = PIHQC192_W,
    .wr             = PIHQC192_WR,
    .we             = PIHQC192_WE,
    .w_det          = PIHQC192_W_DET,
    .ek_bytes       = PIHQC192_EK_BYTES,
    .dk_bytes       = PIHQC192_DK_BYTES,
    .ct_bytes       = PIHQC192_CT_BYTES,
    .msg_bytes      = PIHQC192_MSG_BYTES
};

static const pihqc_params_t PIHQC_PARAMS_256 = {
    .level          = PIHQC_LEVEL_256,
    .name           = "pi-HQC-256",
    .param_id       = 0x05U,
    .n              = PIHQC256_N,
    .n_bytes        = PIHQC256_N_BYTES,
    .n_u64          = (PIHQC256_N + 63U) / 64U,
    .last_u64_mask  = (1ULL << (PIHQC256_N & 63U)) - 1ULL,
    .last_byte_mask = (uint8_t)((1U << (PIHQC256_N & 7U)) - 1U),
    .n1             = PIHQC256_N1,
    .k_rs           = PIHQC256_K_RS,
    .delta          = PIHQC256_DELTA,
    .m_rm           = PIHQC256_M,
    .n2             = PIHQC256_N2,
    .n_code         = PIHQC256_N_CODE,
    .n_code_bytes   = PIHQC256_N_CODE_BYTES,
    .n_code_u64     = PIHQC256_N_CODE / 64U,
    .w              = PIHQC256_W,
    .wr             = PIHQC256_WR,
    .we             = PIHQC256_WE,
    .w_det          = PIHQC256_W_DET,
    .ek_bytes       = PIHQC256_EK_BYTES,
    .dk_bytes       = PIHQC256_DK_BYTES,
    .ct_bytes       = PIHQC256_CT_BYTES,
    .msg_bytes      = PIHQC256_MSG_BYTES
};

const pihqc_params_t *pihqc_get_params(pihqc_level_t level) {
    switch (level) {
        case PIHQC_LEVEL_128: return &PIHQC_PARAMS_128;
        case PIHQC_LEVEL_192: return &PIHQC_PARAMS_192;
        case PIHQC_LEVEL_256: return &PIHQC_PARAMS_256;
        default:              return NULL;
    }
}

/* -------------------------------------------------------------------------
 * Domain-Separated XOF / Hash Helpers (PI_HQC_SPEC.md Section 2.2)
 * ------------------------------------------------------------------------- */
static void expand_h(uint64_t *h, const uint8_t seed_ek[PIHQC_SEED_BYTES],
                     const pihqc_params_t *p) {
    uint8_t h_bytes[PIHQC256_N_BYTES];
    pihqc_keccak_ctx xof;
    pihqc_shake256_init(&xof);
    pihqc_shake256_absorb(&xof, (const uint8_t *)"h", 1U);
    pihqc_shake256_absorb(&xof, &p->param_id, 1U);
    pihqc_shake256_absorb(&xof, seed_ek, PIHQC_SEED_BYTES);
    pihqc_shake256_finalize(&xof);
    pihqc_shake256_squeeze(&xof, h_bytes, p->n_bytes);
    pihqc_poly_from_bytes(h, h_bytes, p);
}

static void expand_sk(uint64_t *x, uint64_t *y,
                      const uint8_t seed_dk[PIHQC_SEED_BYTES],
                      const pihqc_params_t *p) {
    pihqc_keccak_ctx xof;
    pihqc_shake256_init(&xof);
    pihqc_shake256_absorb(&xof, (const uint8_t *)"sk", 2U);
    pihqc_shake256_absorb(&xof, &p->param_id, 1U);
    pihqc_shake256_absorb(&xof, seed_dk, PIHQC_SEED_BYTES);
    pihqc_shake256_finalize(&xof);
    pihqc_sample_fixed_weight_ct(x, &xof, p, p->w);
    pihqc_sample_fixed_weight_ct(y, &xof, p, p->w);
    pihqc_secure_zero(&xof, sizeof(xof));
}

static void expand_noise(uint64_t *r1, uint64_t *r2, uint64_t *e,
                         const uint8_t *msg, const uint8_t *ek,
                         const uint8_t salt[PIHQC_SALT_BYTES],
                         const pihqc_params_t *p) {
    pihqc_keccak_ctx xof;
    pihqc_shake256_init(&xof);
    pihqc_shake256_absorb(&xof, (const uint8_t *)"noise", 5U);
    pihqc_shake256_absorb(&xof, &p->param_id, 1U);
    pihqc_shake256_absorb(&xof, msg, p->msg_bytes);
    pihqc_shake256_absorb(&xof, ek, p->ek_bytes);
    pihqc_shake256_absorb(&xof, salt, PIHQC_SALT_BYTES);
    pihqc_shake256_finalize(&xof);
    pihqc_sample_fixed_weight_ct(r1, &xof, p, p->wr);
    pihqc_sample_fixed_weight_ct(r2, &xof, p, p->wr);
    pihqc_sample_fixed_weight_ct(e,  &xof, p, p->we);
    pihqc_secure_zero(&xof, sizeof(xof));
}

static void derive_perm(uint32_t *perm, const uint8_t *u_bytes,
                        const uint8_t salt[PIHQC_SALT_BYTES],
                        const uint8_t *ek, const pihqc_params_t *p) {
    /* CRITICAL SECURITY INVARIANT: All inputs (u, salt, ek) are 100% public */
    pihqc_keccak_ctx xof;
    pihqc_shake256_init(&xof);
    pihqc_shake256_absorb(&xof, (const uint8_t *)"perm", 4U);
    pihqc_shake256_absorb(&xof, &p->param_id, 1U);
    pihqc_shake256_absorb(&xof, u_bytes, p->n_bytes);
    pihqc_shake256_absorb(&xof, salt, PIHQC_SALT_BYTES);
    pihqc_shake256_absorb(&xof, ek, p->ek_bytes);
    pihqc_shake256_finalize(&xof);
    pihqc_sample_perm_unbiased(perm, &xof, p->n, p->n_code);
}

static void derive_key_ok(uint8_t ss[PIHQC_SS_BYTES], const uint8_t *msg,
                          const uint8_t *u_bytes, const uint8_t *v_bytes,
                          const uint8_t salt[PIHQC_SALT_BYTES],
                          const pihqc_params_t *p) {
    uint8_t digest[64];
    pihqc_keccak_ctx h;
    pihqc_sha3_512_init(&h);
    pihqc_sha3_512_absorb(&h, (const uint8_t *)"key", 3U);
    pihqc_sha3_512_absorb(&h, &p->param_id, 1U);
    pihqc_sha3_512_absorb(&h, msg, p->msg_bytes);
    pihqc_sha3_512_absorb(&h, u_bytes, p->n_bytes);
    pihqc_sha3_512_absorb(&h, v_bytes, p->n_code_bytes);
    pihqc_sha3_512_absorb(&h, salt, PIHQC_SALT_BYTES);
    pihqc_sha3_512_final(&h, digest);
    memcpy(ss, digest, PIHQC_SS_BYTES);
    pihqc_secure_zero(digest, sizeof(digest));
}

static void derive_key_rej(uint8_t ss[PIHQC_SS_BYTES],
                           const uint8_t sk_rej[PIHQC_SEED_BYTES],
                           const uint8_t *u_bytes, const uint8_t *v_bytes,
                           const uint8_t salt[PIHQC_SALT_BYTES],
                           const pihqc_params_t *p) {
    uint8_t digest[64];
    pihqc_keccak_ctx h;
    pihqc_sha3_512_init(&h);
    pihqc_sha3_512_absorb(&h, (const uint8_t *)"rej", 3U);
    pihqc_sha3_512_absorb(&h, &p->param_id, 1U);
    pihqc_sha3_512_absorb(&h, sk_rej, PIHQC_SEED_BYTES);
    pihqc_sha3_512_absorb(&h, u_bytes, p->n_bytes);
    pihqc_sha3_512_absorb(&h, v_bytes, p->n_code_bytes);
    pihqc_sha3_512_absorb(&h, salt, PIHQC_SALT_BYTES);
    pihqc_sha3_512_final(&h, digest);
    memcpy(ss, digest, PIHQC_SS_BYTES);
    pihqc_secure_zero(digest, sizeof(digest));
}

void pihqc_derive_perm_bench(pihqc_level_t level, uint32_t *perm_out,
                             const uint8_t *u_bytes,
                             const uint8_t salt[PIHQC_SALT_BYTES],
                             const uint8_t *ek) {
    const pihqc_params_t *p = pihqc_get_params(level);
    if (!p || !perm_out || !u_bytes || !salt || !ek) {
        return;
    }
    derive_perm(perm_out, u_bytes, salt, ek, p);
}

/* -------------------------------------------------------------------------
 * Core KeyGen, Encaps, Decaps (Derandomized + OS CSPRNG)
 * ------------------------------------------------------------------------- */
int pihqc_keygen_derand(pihqc_level_t level, uint8_t *ek, uint8_t *dk,
                        const uint8_t coins_kg[96]) {
    const pihqc_params_t *p = pihqc_get_params(level);
    if (!p || !ek || !dk || !coins_kg) {
        return -1;
    }

    const uint8_t *seed_ek = coins_kg;
    const uint8_t *seed_dk = coins_kg + PIHQC_SEED_BYTES;
    const uint8_t *sk_rej  = coins_kg + 2U * PIHQC_SEED_BYTES;

    uint64_t h[PIHQC_MAX_N_U64];
    uint64_t x[PIHQC_MAX_N_U64];
    uint64_t y[PIHQC_MAX_N_U64];
    uint64_t hy[PIHQC_MAX_N_U64];
    uint64_t s[PIHQC_MAX_N_U64];

    expand_h(h, seed_ek, p);
    expand_sk(x, y, seed_dk, p);
    pihqc_gf2x_mul(hy, h, y, p);
    pihqc_poly_xor(s, x, hy, p->n_u64);

    /* Pack ek = seed_ek || s */
    memcpy(ek, seed_ek, PIHQC_SEED_BYTES);
    pihqc_poly_to_bytes(ek + PIHQC_SEED_BYTES, s, p);

    /* Pack dk = seed_dk || sk_rej || ek */
    memcpy(dk, seed_dk, PIHQC_SEED_BYTES);
    memcpy(dk + PIHQC_SEED_BYTES, sk_rej, PIHQC_SEED_BYTES);
    memcpy(dk + 2U * PIHQC_SEED_BYTES, ek, p->ek_bytes);

    pihqc_secure_zero(x, sizeof(x));
    pihqc_secure_zero(y, sizeof(y));
    pihqc_secure_zero(hy, sizeof(hy));
    pihqc_secure_zero(s, sizeof(s));
    return 0;
}

int pihqc_keygen(pihqc_level_t level, uint8_t *ek, uint8_t *dk) {
    uint8_t coins[96];
    if (pihqc_randombytes(coins, sizeof(coins)) != 0) {
        return -2;
    }
    int rc = pihqc_keygen_derand(level, ek, dk, coins);
    pihqc_secure_zero(coins, sizeof(coins));
    return rc;
}

int pihqc_encaps_derand(pihqc_level_t level, uint8_t *ct, uint8_t *ss,
                        const uint8_t *ek, const uint8_t *coins_enc) {
    const pihqc_params_t *p = pihqc_get_params(level);
    if (!p || !ct || !ss || !ek || !coins_enc) {
        return -1;
    }

    const uint8_t *msg     = coins_enc;
    const uint8_t *salt    = coins_enc + p->msg_bytes;
    const uint8_t *seed_ek = ek;

    uint64_t h[PIHQC_MAX_N_U64];
    uint64_t s[PIHQC_MAX_N_U64];
    uint64_t r1[PIHQC_MAX_N_U64];
    uint64_t r2[PIHQC_MAX_N_U64];
    uint64_t e[PIHQC_MAX_N_U64];
    uint64_t tmp[PIHQC_MAX_N_U64];
    uint64_t u[PIHQC_MAX_N_U64];
    uint64_t v_raw[PIHQC_MAX_N_U64];
    uint64_t v_perm[PIHQC_MAX_N_CODE_U64];
    uint64_t cw[PIHQC_MAX_N_CODE_U64];
    uint64_t v[PIHQC_MAX_N_CODE_U64];
    uint32_t perm[PIHQC_MAX_N_CODE];

    uint8_t *u_bytes = ct;
    uint8_t *v_bytes = ct + p->n_bytes;
    uint8_t *salt_ct = ct + p->n_bytes + p->n_code_bytes;

    expand_h(h, seed_ek, p);
    pihqc_poly_from_bytes(s, ek + PIHQC_SEED_BYTES, p);
    expand_noise(r1, r2, e, msg, ek, salt, p);

    /* u = r1 + h * r2 */
    pihqc_gf2x_mul(tmp, h, r2, p);
    pihqc_poly_xor(u, r1, tmp, p->n_u64);
    pihqc_poly_to_bytes(u_bytes, u, p);

    /* Public u-bound coordinate permutation pi */
    derive_perm(perm, u_bytes, salt, ek, p);

    /* v = Encode(m) + Trunc_{n_code}(pi(s * r2 + e)) */
    pihqc_gf2x_mul(tmp, s, r2, p);
    pihqc_poly_xor(v_raw, tmp, e, p->n_u64);
    pihqc_apply_perm_trunc(v_perm, v_raw, perm, p->n_code);
    pihqc_code_encode(cw, msg, p);
    pihqc_poly_xor(v, cw, v_perm, p->n_code_u64);
    pihqc_code_to_bytes(v_bytes, v, p);

    memcpy(salt_ct, salt, PIHQC_SALT_BYTES);

    /* Shared secret K = H("key" || param_id || m || u || v || salt) */
    derive_key_ok(ss, msg, u_bytes, v_bytes, salt, p);

    pihqc_secure_zero(r1, sizeof(r1));
    pihqc_secure_zero(r2, sizeof(r2));
    pihqc_secure_zero(e, sizeof(e));
    pihqc_secure_zero(tmp, sizeof(tmp));
    pihqc_secure_zero(v_raw, sizeof(v_raw));
    pihqc_secure_zero(v_perm, sizeof(v_perm));
    pihqc_secure_zero(cw, sizeof(cw));
    return 0;
}

int pihqc_encaps(pihqc_level_t level, uint8_t *ct, uint8_t *ss, const uint8_t *ek) {
    const pihqc_params_t *p = pihqc_get_params(level);
    if (!p) {
        return -1;
    }
    uint8_t coins[PIHQC_MAX_K_RS + PIHQC_SALT_BYTES];
    if (pihqc_randombytes(coins, p->msg_bytes + PIHQC_SALT_BYTES) != 0) {
        return -2;
    }
    int rc = pihqc_encaps_derand(level, ct, ss, ek, coins);
    pihqc_secure_zero(coins, sizeof(coins));
    return rc;
}

int pihqc_decaps(pihqc_level_t level, uint8_t *ss, const uint8_t *ct, const uint8_t *dk) {
    const pihqc_params_t *p = pihqc_get_params(level);
    if (!p || !ss || !ct || !dk) {
        return -1;
    }

    const uint8_t *seed_dk = dk;
    const uint8_t *sk_rej  = dk + PIHQC_SEED_BYTES;
    const uint8_t *ek      = dk + 2U * PIHQC_SEED_BYTES;
    const uint8_t *seed_ek = ek;

    const uint8_t *u_bytes = ct;
    const uint8_t *v_bytes = ct + p->n_bytes;
    const uint8_t *salt    = ct + p->n_bytes + p->n_code_bytes;

    uint64_t h[PIHQC_MAX_N_U64];
    uint64_t s[PIHQC_MAX_N_U64];
    uint64_t x[PIHQC_MAX_N_U64];
    uint64_t y[PIHQC_MAX_N_U64];
    uint64_t u[PIHQC_MAX_N_U64];
    uint64_t uy[PIHQC_MAX_N_U64];
    uint64_t v[PIHQC_MAX_N_CODE_U64];
    uint64_t pi_uy[PIHQC_MAX_N_CODE_U64];
    uint64_t y_dec[PIHQC_MAX_N_CODE_U64];
    uint32_t perm[PIHQC_MAX_N_CODE];

    uint8_t  m_prime[PIHQC_MAX_K_RS];
    uint64_t r1p[PIHQC_MAX_N_U64];
    uint64_t r2p[PIHQC_MAX_N_U64];
    uint64_t ep[PIHQC_MAX_N_U64];
    uint64_t tmp[PIHQC_MAX_N_U64];
    uint64_t up[PIHQC_MAX_N_U64];
    uint64_t vp_raw[PIHQC_MAX_N_U64];
    uint64_t vp_perm[PIHQC_MAX_N_CODE_U64];
    uint64_t cwp[PIHQC_MAX_N_CODE_U64];
    uint64_t vp[PIHQC_MAX_N_CODE_U64];
    uint8_t  up_bytes[PIHQC256_N_BYTES];
    uint8_t  vp_bytes[PIHQC256_N_CODE_BYTES];
    uint8_t  k_ok[PIHQC_SS_BYTES];
    uint8_t  k_rej[PIHQC_SS_BYTES];

    expand_h(h, seed_ek, p);
    pihqc_poly_from_bytes(s, ek + PIHQC_SEED_BYTES, p);
    expand_sk(x, y, seed_dk, p);
    pihqc_poly_from_bytes(u, u_bytes, p);
    pihqc_code_from_bytes(v, v_bytes, p);

    /* Public u-bound permutation pi (computed once, reused in re-encryption) */
    derive_perm(perm, u_bytes, salt, ek, p);

    /* y_dec = v ^ Trunc_{n_code}(pi(u * y)) */
    pihqc_gf2x_mul(uy, u, y, p);
    pihqc_apply_perm_trunc(pi_uy, uy, perm, p->n_code);
    pihqc_poly_xor(y_dec, v, pi_uy, p->n_code_u64);

    /* Decode m' */
    pihqc_code_decode(m_prime, y_dec, p);

    /* Constant-time FO re-encryption (reusing pi: if u' != u, check already fails) */
    expand_noise(r1p, r2p, ep, m_prime, ek, salt, p);
    pihqc_gf2x_mul(tmp, h, r2p, p);
    pihqc_poly_xor(up, r1p, tmp, p->n_u64);
    pihqc_poly_to_bytes(up_bytes, up, p);

    pihqc_gf2x_mul(tmp, s, r2p, p);
    pihqc_poly_xor(vp_raw, tmp, ep, p->n_u64);
    pihqc_apply_perm_trunc(vp_perm, vp_raw, perm, p->n_code);
    pihqc_code_encode(cwp, m_prime, p);
    pihqc_poly_xor(vp, cwp, vp_perm, p->n_code_u64);
    pihqc_code_to_bytes(vp_bytes, vp, p);

    /* Constant-time full ciphertext verification (including canonical padding bits) */
    uint8_t ok_u = ct_memeq(up_bytes, u_bytes, p->n_bytes);
    uint8_t ok_v = ct_memeq(vp_bytes, v_bytes, p->n_code_bytes);
    uint8_t ok   = (uint8_t)(ok_u & ok_v);

    /* Always compute both keys and select in constant time (SFO^notperp_m) */
    derive_key_ok(k_ok, m_prime, u_bytes, v_bytes, salt, p);
    derive_key_rej(k_rej, sk_rej, u_bytes, v_bytes, salt, p);
    ct_select_bytes(ss, k_ok, k_rej, PIHQC_SS_BYTES, ok);

    pihqc_secure_zero(x, sizeof(x));
    pihqc_secure_zero(y, sizeof(y));
    pihqc_secure_zero(uy, sizeof(uy));
    pihqc_secure_zero(pi_uy, sizeof(pi_uy));
    pihqc_secure_zero(y_dec, sizeof(y_dec));
    pihqc_secure_zero(m_prime, sizeof(m_prime));
    pihqc_secure_zero(r1p, sizeof(r1p));
    pihqc_secure_zero(r2p, sizeof(r2p));
    pihqc_secure_zero(ep, sizeof(ep));
    pihqc_secure_zero(tmp, sizeof(tmp));
    pihqc_secure_zero(up, sizeof(up));
    pihqc_secure_zero(vp_raw, sizeof(vp_raw));
    pihqc_secure_zero(vp_perm, sizeof(vp_perm));
    pihqc_secure_zero(cwp, sizeof(cwp));
    pihqc_secure_zero(vp, sizeof(vp));
    pihqc_secure_zero(up_bytes, sizeof(up_bytes));
    pihqc_secure_zero(vp_bytes, sizeof(vp_bytes));
    pihqc_secure_zero(k_ok, sizeof(k_ok));
    pihqc_secure_zero(k_rej, sizeof(k_rej));
    return 0;
}

/* -------------------------------------------------------------------------
 * Explicit Adversarial Secret-Support Trial (Live Weak-Key Survival Proof)
 * ------------------------------------------------------------------------- */
int pihqc_test_explicit_key_trial(pihqc_level_t level,
                                  const uint32_t *supp_x,
                                  const uint32_t *supp_y,
                                  const uint8_t seed_ek[32],
                                  const uint8_t *coins_enc,
                                  uint32_t *out_err_weight,
                                  uint32_t *out_failed_rm_blocks) {
    const pihqc_params_t *p = pihqc_get_params(level);
    if (!p || !supp_x || !supp_y || !seed_ek || !coins_enc) {
        return -1;
    }

    uint64_t h[PIHQC_MAX_N_U64];
    uint64_t x[PIHQC_MAX_N_U64];
    uint64_t y[PIHQC_MAX_N_U64];
    uint64_t hy[PIHQC_MAX_N_U64];
    uint64_t s[PIHQC_MAX_N_U64];
    uint8_t  ek[PIHQC_MAX_EK_BYTES];
    uint8_t  ct[PIHQC_MAX_CT_BYTES];
    uint8_t  ss_enc[PIHQC_SS_BYTES];
    uint8_t  ss_dec[PIHQC_SS_BYTES];

    expand_h(h, seed_ek, p);
    pihqc_support_to_poly_ct(x, supp_x, p->w, p->n_u64);
    pihqc_support_to_poly_ct(y, supp_y, p->w, p->n_u64);
    pihqc_gf2x_mul(hy, h, y, p);
    pihqc_poly_xor(s, x, hy, p->n_u64);

    memcpy(ek, seed_ek, PIHQC_SEED_BYTES);
    pihqc_poly_to_bytes(ek + PIHQC_SEED_BYTES, s, p);

    /* Run genuine pi-HQC Encaps */
    if (pihqc_encaps_derand(level, ct, ss_enc, ek, coins_enc) != 0) {
        return -1;
    }

    /* Run genuine pi-HQC Decaps using explicit (x, y) */
    const uint8_t *u_bytes = ct;
    const uint8_t *v_bytes = ct + p->n_bytes;
    const uint8_t *salt    = ct + p->n_bytes + p->n_code_bytes;

    uint64_t u[PIHQC_MAX_N_U64];
    uint64_t uy[PIHQC_MAX_N_U64];
    uint64_t v[PIHQC_MAX_N_CODE_U64];
    uint64_t pi_uy[PIHQC_MAX_N_CODE_U64];
    uint64_t y_dec[PIHQC_MAX_N_CODE_U64];
    uint32_t perm[PIHQC_MAX_N_CODE];

    pihqc_poly_from_bytes(u, u_bytes, p);
    pihqc_code_from_bytes(v, v_bytes, p);
    derive_perm(perm, u_bytes, salt, ek, p);
    pihqc_gf2x_mul(uy, u, y, p);
    pihqc_apply_perm_trunc(pi_uy, uy, perm, p->n_code);
    pihqc_poly_xor(y_dec, v, pi_uy, p->n_code_u64);

    /* Optional diagnostics: compute exact wt(e') and failed RM(1,7)^5 blocks */
    if (out_err_weight || out_failed_rm_blocks) {
        uint64_t r1[PIHQC_MAX_N_U64], r2[PIHQC_MAX_N_U64], e[PIHQC_MAX_N_U64];
        uint64_t t1[PIHQC_MAX_N_U64], t2[PIHQC_MAX_N_U64], err_full[PIHQC_MAX_N_U64];
        expand_noise(r1, r2, e, coins_enc, ek, salt, p);
        pihqc_gf2x_mul(t1, x, r2, p);
        pihqc_gf2x_mul(t2, y, r1, p);
        pihqc_poly_xor(err_full, t1, t2, p->n_u64);
        pihqc_poly_xor(err_full, err_full, e, p->n_u64);
        if (out_err_weight) {
            *out_err_weight = pihqc_poly_weight(err_full, p->n_u64);
        }
        if (out_failed_rm_blocks) {
            uint8_t rs_true[PIHQC_MAX_N1];
            pihqc_rs_encode(rs_true, coins_enc, p);
            uint32_t failed = 0;
            for (uint32_t i = 0; i < p->n1; ++i) {
                uint8_t sym = pihqc_rm5_decode_byte(y_dec + (size_t)i * 10U);
                if (sym != rs_true[i]) {
                    failed++;
                }
            }
            *out_failed_rm_blocks = failed;
        }
    }

    uint8_t m_prime[PIHQC_MAX_K_RS];
    pihqc_code_decode(m_prime, y_dec, p);
    derive_key_ok(ss_dec, m_prime, u_bytes, v_bytes, salt, p);

    int ok = (memcmp(m_prime, coins_enc, p->msg_bytes) == 0) &&
             (memcmp(ss_dec, ss_enc, PIHQC_SS_BYTES) == 0);
    return ok ? 1 : 0;
}

/* -------------------------------------------------------------------------
 * Fixed-Level Convenience Wrappers
 * ------------------------------------------------------------------------- */
int pihqc128_keygen(uint8_t ek[PIHQC128_EK_BYTES], uint8_t dk[PIHQC128_DK_BYTES]) {
    return pihqc_keygen(PIHQC_LEVEL_128, ek, dk);
}
int pihqc128_encaps(uint8_t ct[PIHQC128_CT_BYTES], uint8_t ss[PIHQC_SS_BYTES],
                    const uint8_t ek[PIHQC128_EK_BYTES]) {
    return pihqc_encaps(PIHQC_LEVEL_128, ct, ss, ek);
}
int pihqc128_decaps(uint8_t ss[PIHQC_SS_BYTES], const uint8_t ct[PIHQC128_CT_BYTES],
                    const uint8_t dk[PIHQC128_DK_BYTES]) {
    return pihqc_decaps(PIHQC_LEVEL_128, ss, ct, dk);
}

int pihqc192_keygen(uint8_t ek[PIHQC192_EK_BYTES], uint8_t dk[PIHQC192_DK_BYTES]) {
    return pihqc_keygen(PIHQC_LEVEL_192, ek, dk);
}
int pihqc192_encaps(uint8_t ct[PIHQC192_CT_BYTES], uint8_t ss[PIHQC_SS_BYTES],
                    const uint8_t ek[PIHQC192_EK_BYTES]) {
    return pihqc_encaps(PIHQC_LEVEL_192, ct, ss, ek);
}
int pihqc192_decaps(uint8_t ss[PIHQC_SS_BYTES], const uint8_t ct[PIHQC192_CT_BYTES],
                    const uint8_t dk[PIHQC192_DK_BYTES]) {
    return pihqc_decaps(PIHQC_LEVEL_192, ss, ct, dk);
}

int pihqc256_keygen(uint8_t ek[PIHQC256_EK_BYTES], uint8_t dk[PIHQC256_DK_BYTES]) {
    return pihqc_keygen(PIHQC_LEVEL_256, ek, dk);
}
int pihqc256_encaps(uint8_t ct[PIHQC256_CT_BYTES], uint8_t ss[PIHQC_SS_BYTES],
                    const uint8_t ek[PIHQC256_EK_BYTES]) {
    return pihqc_encaps(PIHQC_LEVEL_256, ct, ss, ek);
}
int pihqc256_decaps(uint8_t ss[PIHQC_SS_BYTES], const uint8_t ct[PIHQC256_CT_BYTES],
                    const uint8_t dk[PIHQC256_DK_BYTES]) {
    return pihqc_decaps(PIHQC_LEVEL_256, ss, ct, dk);
}
