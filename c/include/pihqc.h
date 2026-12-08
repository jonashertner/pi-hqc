/*
 * pi-HQC: Unconditional Worst-Case Zero-Weak-Key Code-Based KEM
 * Reference C11 Public API Header (Zero External Dependencies)
 *
 * Implements canonical parameter sets locked in PI_HQC_SPEC.md:
 *   - pi-HQC-128 (NIST Level 1): n=26947, n1=28, k=16, delta=6,  m=5, w=67,  wr=67,  we=134
 *   - pi-HQC-192 (NIST Level 3): n=59083, n1=48, k=24, delta=12, m=5, w=101, wr=101, we=202
 *   - pi-HQC-256 (NIST Level 5): n=98869, n1=70, k=32, delta=19, m=5, w=132, wr=132, we=264
 */

#ifndef PIHQC_H
#define PIHQC_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Common sizes */
#define PIHQC_SEED_BYTES   32U
#define PIHQC_SALT_BYTES   16U
#define PIHQC_SS_BYTES     32U

/* -------------------------------------------------------------------------
 * Canonical Parameter Set 1: pi-HQC-128 (NIST Category 1)
 * ------------------------------------------------------------------------- */
#define PIHQC128_N            26947U
#define PIHQC128_N_BYTES      3369U   /* ceil(26947 / 8) */
#define PIHQC128_N1           28U
#define PIHQC128_K_RS         16U
#define PIHQC128_DELTA        6U
#define PIHQC128_M            5U
#define PIHQC128_N2           640U    /* 128 * 5 */
#define PIHQC128_N_CODE       17920U  /* 28 * 640 */
#define PIHQC128_N_CODE_BYTES 2240U   /* 17920 / 8 */
#define PIHQC128_W            67U
#define PIHQC128_WR           67U
#define PIHQC128_WE           134U
#define PIHQC128_W_DET        9112U   /* 2*w*wr + we */
#define PIHQC128_EK_BYTES     3401U   /* 32 + 3369 */
#define PIHQC128_DK_BYTES     3465U   /* 32 + 32 + 3401 */
#define PIHQC128_CT_BYTES     5625U   /* 3369 + 2240 + 16 */
#define PIHQC128_MSG_BYTES    16U

/* -------------------------------------------------------------------------
 * Canonical Parameter Set 2: pi-HQC-192 (NIST Category 3)
 * ------------------------------------------------------------------------- */
#define PIHQC192_N            59083U
#define PIHQC192_N_BYTES      7386U   /* ceil(59083 / 8) */
#define PIHQC192_N1           48U
#define PIHQC192_K_RS         24U
#define PIHQC192_DELTA        12U
#define PIHQC192_M            5U
#define PIHQC192_N2           640U
#define PIHQC192_N_CODE       30720U  /* 48 * 640 */
#define PIHQC192_N_CODE_BYTES 3840U   /* 30720 / 8 */
#define PIHQC192_W            101U
#define PIHQC192_WR           101U
#define PIHQC192_WE           202U
#define PIHQC192_W_DET        20604U  /* 2*w*wr + we */
#define PIHQC192_EK_BYTES     7418U   /* 32 + 7386 */
#define PIHQC192_DK_BYTES     7482U   /* 32 + 32 + 7418 */
#define PIHQC192_CT_BYTES     11242U  /* 7386 + 3840 + 16 */
#define PIHQC192_MSG_BYTES    24U

/* -------------------------------------------------------------------------
 * Canonical Parameter Set 3: pi-HQC-256 (NIST Category 5)
 * ------------------------------------------------------------------------- */
#define PIHQC256_N            98869U
#define PIHQC256_N_BYTES      12359U  /* ceil(98869 / 8) */
#define PIHQC256_N1           70U
#define PIHQC256_K_RS         32U
#define PIHQC256_DELTA        19U
#define PIHQC256_M            5U
#define PIHQC256_N2           640U
#define PIHQC256_N_CODE       44800U  /* 70 * 640 */
#define PIHQC256_N_CODE_BYTES 5600U   /* 44800 / 8 */
#define PIHQC256_W            132U
#define PIHQC256_WR           132U
#define PIHQC256_WE           264U
#define PIHQC256_W_DET        35112U  /* 2*w*wr + we */
#define PIHQC256_EK_BYTES     12391U  /* 32 + 12359 */
#define PIHQC256_DK_BYTES     12455U  /* 32 + 32 + 12391 */
#define PIHQC256_CT_BYTES     17975U  /* 12359 + 5600 + 16 */
#define PIHQC256_MSG_BYTES    32U

/* Maximums for static stack/buffer sizing */
#define PIHQC_MAX_N           PIHQC256_N
#define PIHQC_MAX_N_U64       1545U   /* ceil(98869 / 64) */
#define PIHQC_MAX_N1          PIHQC256_N1
#define PIHQC_MAX_K_RS        PIHQC256_K_RS
#define PIHQC_MAX_DELTA       PIHQC256_DELTA
#define PIHQC_MAX_N_CODE      PIHQC256_N_CODE
#define PIHQC_MAX_N_CODE_U64  700U    /* 44800 / 64 */
#define PIHQC_MAX_EK_BYTES    PIHQC256_EK_BYTES
#define PIHQC_MAX_DK_BYTES    PIHQC256_DK_BYTES
#define PIHQC_MAX_CT_BYTES    PIHQC256_CT_BYTES

typedef enum {
    PIHQC_LEVEL_128 = 1,
    PIHQC_LEVEL_192 = 3,
    PIHQC_LEVEL_256 = 5
} pihqc_level_t;

typedef struct {
    pihqc_level_t level;
    const char   *name;
    uint8_t       param_id;     /* 0x01, 0x03, 0x05 for domain separation */
    uint32_t      n;
    uint32_t      n_bytes;
    uint32_t      n_u64;
    uint64_t      last_u64_mask;
    uint8_t       last_byte_mask;
    uint32_t      n1;
    uint32_t      k_rs;
    uint32_t      delta;
    uint32_t      m_rm;
    uint32_t      n2;
    uint32_t      n_code;
    uint32_t      n_code_bytes;
    uint32_t      n_code_u64;
    uint32_t      w;
    uint32_t      wr;
    uint32_t      we;
    uint32_t      w_det;
    uint32_t      ek_bytes;
    uint32_t      dk_bytes;
    uint32_t      ct_bytes;
    uint32_t      msg_bytes;
} pihqc_params_t;

/* Retrieve immutable parameter descriptor (NULL if invalid level) */
const pihqc_params_t *pihqc_get_params(pihqc_level_t level);

/* -------------------------------------------------------------------------
 * Generic Level-Dispatched KEM API (uses OS CSPRNG: arc4random_buf / /dev/urandom)
 * Return 0 on success, negative error code on failure.
 * ------------------------------------------------------------------------- */
int pihqc_keygen(pihqc_level_t level, uint8_t *ek, uint8_t *dk);
int pihqc_encaps(pihqc_level_t level, uint8_t *ct, uint8_t *ss, const uint8_t *ek);
int pihqc_decaps(pihqc_level_t level, uint8_t *ss, const uint8_t *ct, const uint8_t *dk);

/* Deterministic (derandomized) KEM entrypoints for reproducible KATs & testing:
 *   coins_kg:  96 bytes = seed_ek (32) || seed_dk (32) || sk_rej (32)
 *   coins_enc: k_rs + 16 bytes = m (k_rs) || salt (16)
 */
int pihqc_keygen_derand(pihqc_level_t level, uint8_t *ek, uint8_t *dk,
                        const uint8_t coins_kg[96]);
int pihqc_encaps_derand(pihqc_level_t level, uint8_t *ct, uint8_t *ss,
                        const uint8_t *ek, const uint8_t *coins_enc);

/* Explicit-support test helper (for verifying weak-key survival on arbitrary
 * adversarial secret supports supp_x[w], supp_y[w] of weight w):
 * Builds (ek, x, y, h) and runs full Encaps -> Decaps with exact pi permutation,
 * returning 1 if recovered message m' == m and shared secrets match, 0 otherwise.
 */
int pihqc_test_explicit_key_trial(pihqc_level_t level,
                                  const uint32_t *supp_x,
                                  const uint32_t *supp_y,
                                  const uint8_t seed_ek[32],
                                  const uint8_t *coins_enc,
                                  uint32_t *out_err_weight,
                                  uint32_t *out_failed_rm_blocks);

/* Convenience fixed-level wrappers */
int pihqc128_keygen(uint8_t ek[PIHQC128_EK_BYTES], uint8_t dk[PIHQC128_DK_BYTES]);
int pihqc128_encaps(uint8_t ct[PIHQC128_CT_BYTES], uint8_t ss[PIHQC_SS_BYTES],
                    const uint8_t ek[PIHQC128_EK_BYTES]);
int pihqc128_decaps(uint8_t ss[PIHQC_SS_BYTES], const uint8_t ct[PIHQC128_CT_BYTES],
                    const uint8_t dk[PIHQC128_DK_BYTES]);

int pihqc192_keygen(uint8_t ek[PIHQC192_EK_BYTES], uint8_t dk[PIHQC192_DK_BYTES]);
int pihqc192_encaps(uint8_t ct[PIHQC192_CT_BYTES], uint8_t ss[PIHQC_SS_BYTES],
                    const uint8_t ek[PIHQC192_EK_BYTES]);
int pihqc192_decaps(uint8_t ss[PIHQC_SS_BYTES], const uint8_t ct[PIHQC192_CT_BYTES],
                    const uint8_t dk[PIHQC192_DK_BYTES]);

int pihqc256_keygen(uint8_t ek[PIHQC256_EK_BYTES], uint8_t dk[PIHQC256_DK_BYTES]);
int pihqc256_encaps(uint8_t ct[PIHQC256_CT_BYTES], uint8_t ss[PIHQC_SS_BYTES],
                    const uint8_t ek[PIHQC256_EK_BYTES]);
int pihqc256_decaps(uint8_t ss[PIHQC_SS_BYTES], const uint8_t ct[PIHQC256_CT_BYTES],
                    const uint8_t dk[PIHQC256_DK_BYTES]);

/* -------------------------------------------------------------------------
 * Standalone FIPS 202 Keccak API (SHAKE256, SHA3-256, SHA3-512)
 * ------------------------------------------------------------------------- */
typedef struct {
    uint64_t s[25];
    uint8_t  buf[168];
    size_t   rate;
    size_t   pos;
    uint8_t  finalized;
} pihqc_keccak_ctx;

void pihqc_shake256_init(pihqc_keccak_ctx *ctx);
void pihqc_shake256_absorb(pihqc_keccak_ctx *ctx, const uint8_t *in, size_t len);
void pihqc_shake256_finalize(pihqc_keccak_ctx *ctx);
void pihqc_shake256_squeeze(pihqc_keccak_ctx *ctx, uint8_t *out, size_t len);
void pihqc_shake256(uint8_t *out, size_t out_len, const uint8_t *in, size_t in_len);

void pihqc_sha3_256_init(pihqc_keccak_ctx *ctx);
void pihqc_sha3_256_absorb(pihqc_keccak_ctx *ctx, const uint8_t *in, size_t len);
void pihqc_sha3_256_final(pihqc_keccak_ctx *ctx, uint8_t out[32]);
void pihqc_sha3_256(uint8_t out[32], const uint8_t *in, size_t in_len);

void pihqc_sha3_512_init(pihqc_keccak_ctx *ctx);
void pihqc_sha3_512_absorb(pihqc_keccak_ctx *ctx, const uint8_t *in, size_t len);
void pihqc_sha3_512_final(pihqc_keccak_ctx *ctx, uint8_t out[64]);
void pihqc_sha3_512(uint8_t out[64], const uint8_t *in, size_t in_len);

/* Cryptographic CSPRNG and secure memory wiping */
int  pihqc_randombytes(uint8_t *buf, size_t len);
void pihqc_secure_zero(void *ptr, size_t len);

/* Exposed timing hook for benchmarking pi generation alone */
void pihqc_derive_perm_bench(pihqc_level_t level,
                             uint32_t *perm_out,
                             const uint8_t *u_bytes,
                             const uint8_t salt[PIHQC_SALT_BYTES],
                             const uint8_t *ek);

#ifdef __cplusplus
}
#endif

#endif /* PIHQC_H */
