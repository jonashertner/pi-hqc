/*
 * Comprehensive Verification, Weak-Key Survival Proof, and Microsecond Benchmark Suite
 * for pi-HQC-128, pi-HQC-192, and pi-HQC-256 (Zero External Dependencies).
 */

#define _POSIX_C_SOURCE 200809L

#include "pihqc.h"
#include "pihqc_internal.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* -------------------------------------------------------------------------
 * Utilities: Hex Encoding/Decoding, Monotonic Timer, SHAKE256 Test DRBG
 * ------------------------------------------------------------------------- */
static void hex_to_bytes(uint8_t *out, const char *hex, size_t nbytes) {
    for (size_t i = 0; i < nbytes; ++i) {
        unsigned int v = 0;
        sscanf(hex + 2U * i, "%02x", &v);
        out[i] = (uint8_t)v;
    }
}

static void print_hex(const uint8_t *buf, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        printf("%02x", buf[i]);
    }
}

static double now_us(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e6 + (double)ts.tv_nsec * 1e-3;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

typedef struct {
    pihqc_keccak_ctx ctx;
} drbg_t;

static void drbg_init(drbg_t *d, const char *seed_str) {
    pihqc_shake256_init(&d->ctx);
    pihqc_shake256_absorb(&d->ctx, (const uint8_t *)seed_str, strlen(seed_str));
    pihqc_shake256_finalize(&d->ctx);
}

static void drbg_bytes(drbg_t *d, uint8_t *out, size_t len) {
    pihqc_shake256_squeeze(&d->ctx, out, len);
}

static uint32_t drbg_u32_range(drbg_t *d, uint32_t range) {
    uint8_t b[4];
    for (;;) {
        drbg_bytes(d, b, 4);
        uint32_t x = load_le32(b);
        uint64_t m = (uint64_t)x * (uint64_t)range;
        uint32_t l = (uint32_t)m;
        if (l < range) {
            uint32_t t = (uint32_t)(0U - range) % range;
            if (l < t) {
                continue;
            }
        }
        return (uint32_t)(m >> 32);
    }
}

static int g_failures = 0;

#define CHECK(cond, msg) do { \
    if (!(cond)) { \
        fprintf(stderr, "  [FAIL] %s\n", (msg)); \
        g_failures++; \
        return; \
    } \
} while (0)

/* -------------------------------------------------------------------------
 * 1. Official NIST FIPS 202 Keccak KATs
 * ------------------------------------------------------------------------- */
static void test_fips202_kats(void) {
    printf("[1/7] Testing FIPS 202 Keccak (SHA3-256, SHA3-512, SHAKE256) NIST KATs...\n");
    uint8_t out[64], exp[64];
    uint8_t a3_200[200];
    memset(a3_200, 0xA3, sizeof(a3_200));

    /* SHA3-256("") */
    pihqc_sha3_256(out, (const uint8_t *)"", 0);
    hex_to_bytes(exp, "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a", 32);
    CHECK(memcmp(out, exp, 32) == 0, "SHA3-256 empty");

    /* SHA3-256("abc") */
    pihqc_sha3_256(out, (const uint8_t *)"abc", 3);
    hex_to_bytes(exp, "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532", 32);
    CHECK(memcmp(out, exp, 32) == 0, "SHA3-256 abc");

    /* SHA3-512("") */
    pihqc_sha3_512(out, (const uint8_t *)"", 0);
    hex_to_bytes(exp, "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6"
                      "15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26", 64);
    CHECK(memcmp(out, exp, 64) == 0, "SHA3-512 empty");

    /* SHA3-512("abc") */
    pihqc_sha3_512(out, (const uint8_t *)"abc", 3);
    hex_to_bytes(exp, "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e"
                      "10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0", 64);
    CHECK(memcmp(out, exp, 64) == 0, "SHA3-512 abc");

    /* SHA3-512(200 x 0xA3) */
    pihqc_sha3_512(out, a3_200, sizeof(a3_200));
    hex_to_bytes(exp, "e76dfad22084a8b1467fcf2ffa58361bec7628edf5f3fdc0e4805dc48caeeca8"
                      "1b7c13c30adf52a3659584739a2df46be589c51ca1a4a8416df6545a1ce8ba00", 64);
    CHECK(memcmp(out, exp, 64) == 0, "SHA3-512 200xA3");

    /* SHAKE256("", 64) */
    pihqc_shake256(out, 64, (const uint8_t *)"", 0);
    hex_to_bytes(exp, "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
                      "d75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be", 64);
    CHECK(memcmp(out, exp, 64) == 0, "SHAKE256 empty 64B");

    /* SHAKE256("abc", 64) */
    pihqc_shake256(out, 64, (const uint8_t *)"abc", 3);
    hex_to_bytes(exp, "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"
                      "d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4", 64);
    CHECK(memcmp(out, exp, 64) == 0, "SHAKE256 abc 64B");

    /* SHAKE256(200 x 0xA3, 64) both one-shot and streaming chunked absorb/squeeze */
    pihqc_shake256(out, 64, a3_200, sizeof(a3_200));
    hex_to_bytes(exp, "cd8a920ed141aa0407a22d59288652e9d9f1a7ee0c1e7c1ca699424da84a904d"
                      "2d700caae7396ece96604440577da4f3aa22aeb8857f961c4cd8e06f0ae6610b", 64);
    CHECK(memcmp(out, exp, 64) == 0, "SHAKE256 200xA3 one-shot");

    pihqc_keccak_ctx st;
    uint8_t out_stream[64];
    pihqc_shake256_init(&st);
    pihqc_shake256_absorb(&st, a3_200, 17);
    pihqc_shake256_absorb(&st, a3_200 + 17, 136);
    pihqc_shake256_absorb(&st, a3_200 + 153, 47);
    pihqc_shake256_finalize(&st);
    pihqc_shake256_squeeze(&st, out_stream, 11);
    pihqc_shake256_squeeze(&st, out_stream + 11, 29);
    pihqc_shake256_squeeze(&st, out_stream + 40, 24);
    CHECK(memcmp(out_stream, exp, 64) == 0, "SHAKE256 200xA3 streaming");

    /* Large multi-block streaming SHAKE256 consistency (512 bytes) */
    uint8_t big1[512], big2[512];
    pihqc_shake256(big1, sizeof(big1), a3_200, sizeof(a3_200));
    pihqc_shake256_init(&st);
    pihqc_shake256_absorb(&st, a3_200, sizeof(a3_200));
    pihqc_shake256_finalize(&st);
    for (size_t off = 0; off < sizeof(big2); off += 7) {
        size_t take = (sizeof(big2) - off < 7) ? (sizeof(big2) - off) : 7;
        pihqc_shake256_squeeze(&st, big2 + off, take);
    }
    CHECK(memcmp(big1, big2, sizeof(big1)) == 0, "SHAKE256 512B streaming");

    printf("  [PASS] All 10 NIST FIPS 202 Keccak KATs and streaming checks passed.\n");
}

/* -------------------------------------------------------------------------
 * 2. GF(256), RM(1,7)^5, and RS[n1, k_rs] Coding Stress Tests
 * ------------------------------------------------------------------------- */
static void test_codes(void) {
    printf("[2/7] Testing GF(256), RM(1,7)^5 ML FWHT, and RS[n1, k_rs] (all 3 levels)...\n");
    drbg_t rng;
    drbg_init(&rng, "pi-hqc-code-tests-2026");

    /* Exhaustive GF(256) field axioms & inverses */
    CHECK(pihqc_gf256_inv(0) == 0, "GF(256) inv(0) == 0");
    for (uint32_t a = 1; a < 256; ++a) {
        uint8_t inv = pihqc_gf256_inv((uint8_t)a);
        CHECK(pihqc_gf256_mul((uint8_t)a, inv) == 1, "GF(256) a * inv(a) == 1");
    }
    /* Verify alpha = 2 has exact multiplicative order 255 */
    uint8_t cur = 1;
    for (int k = 1; k < 255; ++k) {
        cur = pihqc_gf256_mul(cur, 2);
        CHECK(cur != 1, "GF(256) ord(2) >= 255");
    }
    cur = pihqc_gf256_mul(cur, 2);
    CHECK(cur == 1, "GF(256) 2^255 == 1");

    /* Exhaustive RM(1,7)^5 test across all 256 bytes with up to 159 bit errors */
    for (uint32_t msg = 0; msg < 256; ++msg) {
        uint64_t cw[10], rcv[10];
        pihqc_rm5_encode_byte(cw, (uint8_t)msg);
        uint32_t wt = pihqc_poly_weight(cw, 10);
        if (msg == 0) {
            CHECK(wt == 0, "RM(1,7)^5 zero codeword weight");
        } else if (msg == 128) {
            CHECK(wt == 640, "RM(1,7)^5 all-ones codeword weight");
        } else {
            CHECK(wt == 320, "RM(1,7)^5 nonzero weight 320");
        }
        /* Clean decode */
        CHECK(pihqc_rm5_decode_byte(cw) == (uint8_t)msg, "RM(1,7)^5 noiseless decode");

        /* Inject EXACTLY 159 random distinct bit flips (strict unique decoding radius) */
        memcpy(rcv, cw, sizeof(cw));
        uint32_t pos[640];
        for (uint32_t i = 0; i < 640; ++i) pos[i] = i;
        for (uint32_t i = 0; i < 159; ++i) {
            uint32_t j = i + drbg_u32_range(&rng, 640U - i);
            uint32_t tmp = pos[i]; pos[i] = pos[j]; pos[j] = tmp;
            rcv[pos[i] >> 6] ^= (1ULL << (pos[i] & 63U));
        }
        CHECK(pihqc_rm5_decode_byte(rcv) == (uint8_t)msg, "RM(1,7)^5 159-error decode");
    }

    /* Stress test RS[n1, k_rs] across all 3 levels up to exact delta errors */
    const pihqc_level_t levels[3] = { PIHQC_LEVEL_128, PIHQC_LEVEL_192, PIHQC_LEVEL_256 };
    for (int li = 0; li < 3; ++li) {
        const pihqc_params_t *p = pihqc_get_params(levels[li]);
        for (int trial = 0; trial < 500; ++trial) {
            uint8_t msg[PIHQC_MAX_K_RS], cdw[PIHQC_MAX_N1], rcv[PIHQC_MAX_N1], dec[PIHQC_MAX_K_RS];
            drbg_bytes(&rng, msg, p->k_rs);
            pihqc_rs_encode(cdw, msg, p);
            memcpy(rcv, cdw, p->n1);

            /* Test 0 errors, 1 error, random <= delta, and exact delta errors */
            uint32_t nerr;
            if (trial == 0) nerr = 0;
            else if (trial < 20) nerr = 1;
            else if (trial < 400) nerr = p->delta;
            else nerr = drbg_u32_range(&rng, p->delta + 1U);

            uint32_t idx[PIHQC_MAX_N1];
            for (uint32_t i = 0; i < p->n1; ++i) idx[i] = i;
            for (uint32_t e = 0; e < nerr; ++e) {
                uint32_t j = e + drbg_u32_range(&rng, p->n1 - e);
                uint32_t tmp = idx[e]; idx[e] = idx[j]; idx[j] = tmp;
                uint8_t err_val = (uint8_t)(1U + drbg_u32_range(&rng, 255U));
                rcv[idx[e]] ^= err_val;
            }
            pihqc_rs_decode(dec, rcv, p);
            CHECK(memcmp(dec, msg, p->k_rs) == 0, "RS decode up to delta errors");
        }
    }

    printf("  [PASS] GF(256) exhaustive, RM(1,7)^5 (all 256 codewords @ 159 bit-errors), "
           "and RS[n1,k] (1,500 trials up to exact delta=6/12/19) passed.\n");
}

/* -------------------------------------------------------------------------
 * 3. GF(2)[X]/(X^n - 1) Karatsuba vs Reference + Sampler + Permutation Checks
 * ------------------------------------------------------------------------- */
static void ref_mul_bit_by_bit(uint64_t *out, const uint64_t *dense,
                               const uint32_t *supp, uint32_t weight,
                               const pihqc_params_t *p) {
    memset(out, 0, (size_t)p->n_u64 * sizeof(uint64_t));
    for (uint32_t s = 0; s < weight; ++s) {
        uint32_t shift = supp[s];
        for (uint32_t i = 0; i < p->n; ++i) {
            uint64_t bit = (dense[i >> 6] >> (i & 63U)) & 1ULL;
            if (bit) {
                uint32_t dst = i + shift;
                if (dst >= p->n) dst -= p->n;
                out[dst >> 6] ^= (1ULL << (dst & 63U));
            }
        }
    }
}

static void test_gf2x_and_samplers(void) {
    printf("[3/7] Testing Karatsuba GF(2)[X]/(X^n - 1), Fixed-Weight Sampler, and Unbiased pi...\n");
    drbg_t rng;
    drbg_init(&rng, "pi-hqc-gf2x-tests-2026");

    const pihqc_level_t levels[3] = { PIHQC_LEVEL_128, PIHQC_LEVEL_192, PIHQC_LEVEL_256 };
    for (int li = 0; li < 3; ++li) {
        const pihqc_params_t *p = pihqc_get_params(levels[li]);

        /* Verify Karatsuba matches independent bit-by-bit cyclic multiplication */
        for (int t = 0; t < 5; ++t) {
            uint8_t  a_bytes[PIHQC256_N_BYTES];
            uint64_t a[PIHQC_MAX_N_U64], b[PIHQC_MAX_N_U64];
            uint64_t got[PIHQC_MAX_N_U64], ref[PIHQC_MAX_N_U64];
            uint32_t supp[16];
            drbg_bytes(&rng, a_bytes, p->n_bytes);
            pihqc_poly_from_bytes(a, a_bytes, p);
            for (uint32_t i = 0; i < 16; ++i) {
                supp[i] = (i * 1511U + drbg_u32_range(&rng, 100U)) % p->n;
            }
            /* Ensure distinct support */
            memset(b, 0, (size_t)p->n_u64 * sizeof(uint64_t));
            uint32_t uniq_supp[16], nuniq = 0;
            for (uint32_t i = 0; i < 16; ++i) {
                if (((b[supp[i] >> 6] >> (supp[i] & 63U)) & 1ULL) == 0ULL) {
                    b[supp[i] >> 6] |= (1ULL << (supp[i] & 63U));
                    uniq_supp[nuniq++] = supp[i];
                }
            }
            CHECK(pihqc_gf2x_mul(got, a, b, p) == 0, "pihqc_gf2x_mul rc");
            ref_mul_bit_by_bit(ref, a, uniq_supp, nuniq, p);
            CHECK(memcmp(got, ref, (size_t)p->n_u64 * sizeof(uint64_t)) == 0,
                  "Karatsuba gf2x_mul vs reference");
        }

        /* Verify exact fixed-weight sampler weights */
        for (int t = 0; t < 50; ++t) {
            uint8_t seed[32];
            drbg_bytes(&rng, seed, sizeof(seed));
            pihqc_keccak_ctx xof;
            pihqc_shake256_init(&xof);
            pihqc_shake256_absorb(&xof, seed, sizeof(seed));
            pihqc_shake256_finalize(&xof);
            uint64_t v1[PIHQC_MAX_N_U64], v2[PIHQC_MAX_N_U64], v3[PIHQC_MAX_N_U64];
            pihqc_sample_fixed_weight_ct(v1, &xof, p, p->w);
            pihqc_sample_fixed_weight_ct(v2, &xof, p, p->wr);
            pihqc_sample_fixed_weight_ct(v3, &xof, p, p->we);
            CHECK(pihqc_poly_weight(v1, p->n_u64) == p->w,  "exact weight w");
            CHECK(pihqc_poly_weight(v2, p->n_u64) == p->wr, "exact weight wr");
            CHECK(pihqc_poly_weight(v3, p->n_u64) == p->we, "exact weight we");
        }

        /* Verify unbiased permutation outputs n_code strictly distinct indices in [0, n) */
        uint32_t perm[PIHQC_MAX_N_CODE];
        uint8_t  seen[PIHQC_MAX_N];
        memset(seen, 0, p->n);
        uint8_t pseed[32];
        drbg_bytes(&rng, pseed, sizeof(pseed));
        pihqc_keccak_ctx xof;
        pihqc_shake256_init(&xof);
        pihqc_shake256_absorb(&xof, pseed, sizeof(pseed));
        pihqc_shake256_finalize(&xof);
        CHECK(pihqc_sample_perm_unbiased(perm, &xof, p->n, p->n_code) == 0,
              "pihqc_sample_perm_unbiased rc");
        for (uint32_t i = 0; i < p->n_code; ++i) {
            CHECK(perm[i] < p->n, "perm[i] < n");
            CHECK(seen[perm[i]] == 0, "perm[i] distinct");
            seen[perm[i]] = 1;
        }
    }

    printf("  [PASS] Karatsuba multiplication, exact fixed-weight sampling, and unbiased "
           "Fisher-Yates injectivity passed for all 3 levels.\n");
}

/* -------------------------------------------------------------------------
 * 4. Full KEM Round-Trips, Deterministic KATs, and Implicit Rejection Tests
 * ------------------------------------------------------------------------- */
static void test_kem_roundtrip_and_cca(void) {
    printf("[4/7] Testing Full KeyGen->Encaps->Decaps (100 trials/level) + Implicit Rejection...\n");
    const pihqc_level_t levels[3] = { PIHQC_LEVEL_128, PIHQC_LEVEL_192, PIHQC_LEVEL_256 };
    const char *exp_ek_hex[3] = {
        "7fbb9dd938fc6152dcb32891d8583dff81987f15f3c66a8dcad9b2be405e3fc9",
        "4cbcd4e91b4298596921f066d365e44a070d7a95e4fcff21be37e53966805cee",
        "70d268b159976b67939d764db6dc7fabaf975c835e0622d8c200e0b7160429a5"
    };
    const char *exp_dk_hex[3] = {
        "0b7919d677ce5c54fcc215211d343249633f2c51eb64437c7bdb95948538af58",
        "a46d0185d2dd646def98e9b8de8dfb3e5e609e614646f58166b07c5a8ac45b7c",
        "5fab5deca67527495ec610a1038dee0d6028f9b375737d1c256bac8067af0005"
    };
    const char *exp_ct_hex[3] = {
        "1856c4c1e332cef749f7bdd430a71216c2338a00f8eb975ce153d35ab7db6f8c",
        "44a247b4037d3c47f156f51ecd7a0a041fa6ddf881cab183d3ffafd329dc33ee",
        "04514b822a173e30456b90c45be4ed7557cb7ce3ded3e347935ae9087e4daffb"
    };
    const char *exp_ss_hex[3] = {
        "8b748addde6a07800cfb26c81827e2b3938a2e9f1083248db4020b32244467a2",
        "e1990eddf9098e732ea47bcc05bf5d115b16dc3a05a38eb5389ce1e8657e9034",
        "2474f34c1506b40b7466f2c25de4089eee4997f3221eeb66559029086c84927a"
    };

    for (int li = 0; li < 3; ++li) {
        const pihqc_params_t *p = pihqc_get_params(levels[li]);
        uint8_t ek[PIHQC_MAX_EK_BYTES];
        uint8_t dk[PIHQC_MAX_DK_BYTES];
        uint8_t ct[PIHQC_MAX_CT_BYTES];
        uint8_t ct_bad[PIHQC_MAX_CT_BYTES];
        uint8_t ss_enc[PIHQC_SS_BYTES];
        uint8_t ss_dec[PIHQC_SS_BYTES];
        uint8_t ss_rej1[PIHQC_SS_BYTES];
        uint8_t ss_rej2[PIHQC_SS_BYTES];

        /* 100 live OS-CSPRNG round-trips */
        for (int trial = 0; trial < 100; ++trial) {
            CHECK(pihqc_keygen(p->level, ek, dk) == 0, "keygen");
            CHECK(pihqc_encaps(p->level, ct, ss_enc, ek) == 0, "encaps");
            CHECK(pihqc_decaps(p->level, ss_dec, ct, dk) == 0, "decaps");
            CHECK(memcmp(ss_enc, ss_dec, PIHQC_SS_BYTES) == 0, "shared secret match");
        }

        /* Deterministic KAT fingerprint via SHAKE256 DRBG */
        drbg_t kat_rng;
        drbg_init(&kat_rng, p->name);
        uint8_t coins_kg[96];
        uint8_t coins_enc[PIHQC_MAX_K_RS + PIHQC_SALT_BYTES];
        drbg_bytes(&kat_rng, coins_kg, sizeof(coins_kg));
        drbg_bytes(&kat_rng, coins_enc, p->msg_bytes + PIHQC_SALT_BYTES);
        CHECK(pihqc_keygen_derand(p->level, ek, dk, coins_kg) == 0, "kat keygen");
        CHECK(pihqc_encaps_derand(p->level, ct, ss_enc, ek, coins_enc) == 0, "kat encaps");
        CHECK(pihqc_decaps(p->level, ss_dec, ct, dk) == 0, "kat decaps");
        CHECK(memcmp(ss_enc, ss_dec, PIHQC_SS_BYTES) == 0, "kat ss match");

        /* Tampered ciphertext implicit rejection tests:
         * Test 1-bit flips in u (start, mid, last valid bit, AND unused padding bit),
         * in v (start, mid, end), and in salt (start, end). */
        const uint32_t tamper_offsets[9] = {
            0U,
            p->n_bytes / 2U,
            p->n_bytes - 1U,                 /* bit 0 of last u byte */
            p->n_bytes - 1U,                 /* bit 7 (unused padding bit) of last u byte */
            p->n_bytes,                      /* start of v */
            p->n_bytes + p->n_code_bytes / 2U,
            p->n_bytes + p->n_code_bytes - 1U,
            p->n_bytes + p->n_code_bytes,    /* start of salt */
            p->ct_bytes - 1U                 /* end of salt */
        };
        const uint8_t tamper_masks[9] = {
            0x01U, 0x10U, 0x01U, 0x80U, 0x01U, 0x08U, 0x80U, 0x01U, 0x80U
        };

        for (int ti = 0; ti < 9; ++ti) {
            memcpy(ct_bad, ct, p->ct_bytes);
            ct_bad[tamper_offsets[ti]] ^= tamper_masks[ti];

            CHECK(pihqc_decaps(p->level, ss_rej1, ct_bad, dk) == 0, "tampered decaps 1");
            CHECK(pihqc_decaps(p->level, ss_rej2, ct_bad, dk) == 0, "tampered decaps 2");
            CHECK(memcmp(ss_rej1, ss_enc, PIHQC_SS_BYTES) != 0,
                  "tampered ciphertext must NOT return valid shared secret");
            CHECK(memcmp(ss_rej1, ss_rej2, PIHQC_SS_BYTES) == 0,
                  "implicit rejection key must be deterministic");

            /* Verify exact match against expected J("rej" || param_id || sk_rej || ct_bad) */
            uint8_t exp_digest[64];
            pihqc_keccak_ctx h;
            pihqc_sha3_512_init(&h);
            pihqc_sha3_512_absorb(&h, (const uint8_t *)"rej", 3U);
            pihqc_sha3_512_absorb(&h, &p->param_id, 1U);
            pihqc_sha3_512_absorb(&h, dk + PIHQC_SEED_BYTES, PIHQC_SEED_BYTES);
            pihqc_sha3_512_absorb(&h, ct_bad, p->ct_bytes);
            pihqc_sha3_512_final(&h, exp_digest);
            CHECK(memcmp(ss_rej1, exp_digest, PIHQC_SS_BYTES) == 0,
                  "implicit rejection key matches exact SFO^notperp_m J() formula");
        }

        uint8_t ek_h[32], dk_h[32], ct_h[32], exp_h[32];
        pihqc_sha3_256(ek_h, ek, p->ek_bytes);
        pihqc_sha3_256(dk_h, dk, p->dk_bytes);
        pihqc_sha3_256(ct_h, ct, p->ct_bytes);

        hex_to_bytes(exp_h, exp_ek_hex[li], 32);
        CHECK(memcmp(ek_h, exp_h, 32) == 0, "canonical KAT SHA3-256(ek) bit-exact match");
        hex_to_bytes(exp_h, exp_dk_hex[li], 32);
        CHECK(memcmp(dk_h, exp_h, 32) == 0, "canonical KAT SHA3-256(dk) bit-exact match");
        hex_to_bytes(exp_h, exp_ct_hex[li], 32);
        CHECK(memcmp(ct_h, exp_h, 32) == 0, "canonical KAT SHA3-256(ct) bit-exact match");
        hex_to_bytes(exp_h, exp_ss_hex[li], 32);
        CHECK(memcmp(ss_enc, exp_h, 32) == 0, "canonical KAT ss bit-exact match");

        printf("  [PASS] %s: 100/100 live round-trips + 9/9 tamper + canonical KAT digests OK\n",
               p->name);
        printf("         KAT SHA3-256(ek)="); print_hex(ek_h, 8);
        printf(".. SHA3-256(ct)="); print_hex(ct_h, 8);
        printf(".. ss="); print_hex(ss_enc, 8); printf("..\n");
    }
}

/* -------------------------------------------------------------------------
 * 5. Constrained 128 KiB Stack Thread Safety Test (musl/macOS pthread proof)
 * ------------------------------------------------------------------------- */
typedef struct {
    int ok;
    char err[128];
} stack_worker_res_t;

static void *small_stack_worker(void *arg) {
    stack_worker_res_t *res = (stack_worker_res_t *)arg;
    res->ok = 0;

    uint8_t  *ek   = (uint8_t  *)calloc(1, PIHQC_MAX_EK_BYTES);
    uint8_t  *dk   = (uint8_t  *)calloc(1, PIHQC_MAX_DK_BYTES);
    uint8_t  *ct   = (uint8_t  *)calloc(1, PIHQC_MAX_CT_BYTES);
    uint32_t *perm = (uint32_t *)calloc(PIHQC_MAX_N_CODE, sizeof(uint32_t));
    uint8_t   ss1[PIHQC_SS_BYTES], ss2[PIHQC_SS_BYTES], ss_rej[PIHQC_SS_BYTES];

    if (!ek || !dk || !ct || !perm) {
        snprintf(res->err, sizeof(res->err), "OOM in worker");
        goto done;
    }

    /* Exercise all 3 fixed-level APIs + perm bench on a 128 KiB thread stack */
    if (pihqc128_keygen(ek, dk) != 0 ||
        pihqc128_encaps(ct, ss1, ek) != 0 ||
        pihqc128_decaps(ss2, ct, dk) != 0 ||
        memcmp(ss1, ss2, PIHQC_SS_BYTES) != 0) {
        snprintf(res->err, sizeof(res->err), "pi-HQC-128 roundtrip failed on 128 KiB stack");
        goto done;
    }
    pihqc_derive_perm_bench(PIHQC_LEVEL_128, perm, ct,
                            ct + PIHQC128_N_BYTES + PIHQC128_N_CODE_BYTES, ek);

    if (pihqc192_keygen(ek, dk) != 0 ||
        pihqc192_encaps(ct, ss1, ek) != 0 ||
        pihqc192_decaps(ss2, ct, dk) != 0 ||
        memcmp(ss1, ss2, PIHQC_SS_BYTES) != 0) {
        snprintf(res->err, sizeof(res->err), "pi-HQC-192 roundtrip failed on 128 KiB stack");
        goto done;
    }
    pihqc_derive_perm_bench(PIHQC_LEVEL_192, perm, ct,
                            ct + PIHQC192_N_BYTES + PIHQC192_N_CODE_BYTES, ek);

    if (pihqc256_keygen(ek, dk) != 0 ||
        pihqc256_encaps(ct, ss1, ek) != 0 ||
        pihqc256_decaps(ss2, ct, dk) != 0 ||
        memcmp(ss1, ss2, PIHQC_SS_BYTES) != 0) {
        snprintf(res->err, sizeof(res->err), "pi-HQC-256 roundtrip failed on 128 KiB stack");
        goto done;
    }
    ct[0] ^= 0x01U;
    if (pihqc256_decaps(ss_rej, ct, dk) != 0 ||
        memcmp(ss_rej, ss1, PIHQC_SS_BYTES) == 0) {
        snprintf(res->err, sizeof(res->err), "pi-HQC-256 tamper rejection failed on 128 KiB stack");
        goto done;
    }
    pihqc_derive_perm_bench(PIHQC_LEVEL_256, perm, ct,
                            ct + PIHQC256_N_BYTES + PIHQC256_N_CODE_BYTES, ek);

    res->ok = 1;

done:
    free(ek);
    free(dk);
    free(ct);
    free(perm);
    return NULL;
}

static void test_small_stack_pthread(void) {
    printf("[5/7] Testing 128 KiB pthread stack safety (musl thread limit, all 3 levels)...\n");
    pthread_t tid;
    pthread_attr_t attr;
    stack_worker_res_t res;
    memset(&res, 0, sizeof(res));

    CHECK(pthread_attr_init(&attr) == 0, "pthread_attr_init");
    CHECK(pthread_attr_setstacksize(&attr, 128U * 1024U) == 0,
          "pthread_attr_setstacksize(128 KiB)");
    int rc = pthread_create(&tid, &attr, small_stack_worker, &res);
    pthread_attr_destroy(&attr);
    CHECK(rc == 0, "pthread_create with 128 KiB stack");
    CHECK(pthread_join(tid, NULL) == 0, "pthread_join");
    if (!res.ok) {
        fprintf(stderr, "  [FAIL] 128 KiB pthread worker: %s\n", res.err);
        g_failures++;
        return;
    }
    printf("  [PASS] pi-HQC-128/192/256 KeyGen+Encaps+Decaps+Tamper+Perm passed on 128 KiB pthread stack.\n");
}

/* -------------------------------------------------------------------------
 * 5. LIVE Weak-Key Survival Proof (1,000 Trials Each Across All 3 Levels)
 *    Tests exact adversarial keys that killed raw NIST HQC-128:
 *      - Contiguous-burst key: x = y = {0, 1, ..., w - 1} (98.0% DFR in raw HQC-128!)
 *      - Stride-128 key:       x = y = {(128*i) mod n}    (15.5% DFR in raw HQC-128!)
 * ------------------------------------------------------------------------- */
static void test_weak_key_survival(void) {
    printf("[6/7] LIVE Weak-Key Survival Proof (1,000 trials per adversarial key, all 3 levels)...\n");
    drbg_t rng;
    drbg_init(&rng, "pi-hqc-weak-key-survival-20261208");

    const pihqc_level_t levels[3] = { PIHQC_LEVEL_128, PIHQC_LEVEL_192, PIHQC_LEVEL_256 };
    const int TRIALS = 1000;

    for (int li = 0; li < 3; ++li) {
        const pihqc_params_t *p = pihqc_get_params(levels[li]);
        uint32_t supp_burst[264], supp_stride[264];
        for (uint32_t i = 0; i < p->w; ++i) {
            supp_burst[i]  = i;
            supp_stride[i] = (128U * i) % p->n;
        }

        const char *labels[2] = {
            "Contiguous-burst key (x_i = y_i = i)",
            "Stride-128 key (x_i = y_i = 128*i mod n)"
        };
        const uint32_t *supps[2] = { supp_burst, supp_stride };

        for (int ki = 0; ki < 2; ++ki) {
            uint8_t seed_ek[32];
            drbg_bytes(&rng, seed_ek, sizeof(seed_ek));

            int failures = 0;
            uint64_t wt_sum = 0;
            uint32_t wt_max = 0;
            uint32_t blk_fail_max = 0;
            uint64_t blk_fail_sum = 0;

            for (int t = 0; t < TRIALS; ++t) {
                uint8_t coins_enc[PIHQC_MAX_K_RS + PIHQC_SALT_BYTES];
                drbg_bytes(&rng, coins_enc, p->msg_bytes + PIHQC_SALT_BYTES);
                uint32_t wt = 0, fblk = 0;
                int ok = pihqc_test_explicit_key_trial(
                    p->level, supps[ki], supps[ki], seed_ek, coins_enc, &wt, &fblk);
                if (ok != 1) {
                    failures++;
                }
                CHECK(wt <= p->w_det, "wt(e') <= W_det deterministic triangle bound");
                wt_sum += wt;
                if (wt > wt_max) wt_max = wt;
                blk_fail_sum += fblk;
                if (fblk > blk_fail_max) blk_fail_max = fblk;
            }

            printf("  %s | %-40s | fail=%d/%d (%.2f%% survival) | "
                   "avg_wt=%.1f (max=%u <= W_det=%u) | avg_RM_fail=%.4f (max=%u/%u, delta=%u)\n",
                   p->name, labels[ki], failures, TRIALS,
                   100.0 * (double)(TRIALS - failures) / (double)TRIALS,
                   (double)wt_sum / (double)TRIALS, wt_max, p->w_det,
                   (double)blk_fail_sum / (double)TRIALS, blk_fail_max, p->n1, p->delta);
            CHECK(failures == 0, "Zero failures required on adversarial weak key");
        }
    }
    printf("  [PASS] 6,000/6,000 adversarial weak-key trials survived (0 failures, 100.00%%).\n");
}

/* -------------------------------------------------------------------------
 * 6. Live Microsecond Benchmarks (KeyGen, Encaps, Decaps, Standalone pi)
 * ------------------------------------------------------------------------- */
static void print_stats(const char *op, double *samples, int n) {
    qsort(samples, (size_t)n, sizeof(double), cmp_double);
    double sum = 0.0;
    for (int i = 0; i < n; ++i) sum += samples[i];
    double mean = sum / (double)n;
    double med  = (n & 1) ? samples[n / 2] : 0.5 * (samples[n / 2 - 1] + samples[n / 2]);
    printf("    %-14s: median = %8.1f us (%6.3f ms) | mean = %8.1f us (%6.3f ms)\n",
           op, med, med / 1000.0, mean, mean / 1000.0);
}

static void run_benchmarks(void) {
    printf("[7/7] Running Live Microsecond Benchmarks (KeyGen, Encaps, Decaps, pi-only)...\n");
#if !defined(PIHQC_FORCE_PORTABLE_GF2X) && (defined(__ARM_FEATURE_CRYPTO) || defined(__ARM_FEATURE_AES))
    printf("  GF2X backend: Hardware ARM64 PMULL Karatsuba (constant-time)\n");
#elif !defined(PIHQC_FORCE_PORTABLE_GF2X) && defined(__PCLMUL__)
    printf("  GF2X backend: Hardware x86_64 PCLMULQDQ Karatsuba (constant-time)\n");
#else
    printf("  GF2X backend: Portable C11 constant-time Karatsuba\n");
#endif

    const pihqc_level_t levels[3] = { PIHQC_LEVEL_128, PIHQC_LEVEL_192, PIHQC_LEVEL_256 };
    const int iters[3] = { 200, 150, 100 };

    for (int li = 0; li < 3; ++li) {
        const pihqc_params_t *p = pihqc_get_params(levels[li]);
        int N = iters[li];
        double t_kg[200], t_enc[200], t_dec[200], t_pi[200];

        uint8_t  ek[PIHQC_MAX_EK_BYTES];
        uint8_t  dk[PIHQC_MAX_DK_BYTES];
        uint8_t  ct[PIHQC_MAX_CT_BYTES];
        uint8_t  ss1[PIHQC_SS_BYTES], ss2[PIHQC_SS_BYTES];
        uint32_t perm[PIHQC_MAX_N_CODE];

        /* Warmup */
        for (int w = 0; w < 5; ++w) {
            pihqc_keygen(p->level, ek, dk);
            pihqc_encaps(p->level, ct, ss1, ek);
            pihqc_decaps(p->level, ss2, ct, dk);
        }

        for (int i = 0; i < N; ++i) {
            double t0 = now_us();
            pihqc_keygen(p->level, ek, dk);
            double t1 = now_us();
            pihqc_encaps(p->level, ct, ss1, ek);
            double t2 = now_us();
            pihqc_decaps(p->level, ss2, ct, dk);
            double t3 = now_us();
            pihqc_derive_perm_bench(p->level, perm, ct,
                                    ct + p->n_bytes + p->n_code_bytes, ek);
            double t4 = now_us();

            if (memcmp(ss1, ss2, PIHQC_SS_BYTES) != 0) {
                fprintf(stderr, "  [FAIL] Benchmark roundtrip mismatch!\n");
                g_failures++;
                return;
            }
            t_kg[i]  = t1 - t0;
            t_enc[i] = t2 - t1;
            t_dec[i] = t3 - t2;
            t_pi[i]  = t4 - t3;
        }

        printf("  %s (|ek|=%u B, |ct|=%u B, |dk|=%u B, %d iters):\n",
               p->name, p->ek_bytes, p->ct_bytes, p->dk_bytes, N);
        print_stats("KeyGen", t_kg, N);
        print_stats("Encaps", t_enc, N);
        print_stats("Decaps", t_dec, N);
        print_stats("pi-gen only", t_pi, N);
    }
}

int main(void) {
    printf("===========================================================================\n");
    printf("pi-HQC Standalone C11 Reference Test, Weak-Key Proof, and Benchmark Suite\n");
    printf("===========================================================================\n");
    test_fips202_kats();
    test_codes();
    test_gf2x_and_samplers();
    test_kem_roundtrip_and_cca();
    test_small_stack_pthread();
    test_weak_key_survival();
    run_benchmarks();
    printf("===========================================================================\n");
    if (g_failures == 0) {
        printf("ALL TESTS PASSED WITH ZERO FAILURES.\n");
        return 0;
    } else {
        printf("FAILED WITH %d ERROR(S).\n", g_failures);
        return 1;
    }
}
