/*
 * pi-vault: Triple-Hybrid Quantum-Proof File Sealer CLI
 *
 * Security Architecture (3 Independent Cryptographic Hardness Assumptions):
 *   1. Classical Elliptic Curve : X25519 (RFC 7748, 32 B pk / 32 B ct)
 *   2. Module-Lattice PQ KEM    : ML-KEM-1024 (NIST FIPS 203, 1568 B pk / 1568 B ct)
 *   3. Code-Based PQ KEM        : pi-HQC-256 (Lean-4-Certified Worst-Case Zero-Weak-Key
 *                                 DFR < 2^-256.58, 12391 B pk / 17975 B ct)
 *
 * Combiner: Domain-separated SHA3-512 (NIST SP 800-56C / RFC 9180 / IETF hybrid style)
 *           binding all 3 shared secrets, all 3 ciphertexts, recipient PK hash, and file salt.
 * Bulk AEAD: Streaming AES-256-GCM (64 KiB chunks) with per-chunk AAD binding header hash,
 *            chunk index, final-chunk flag, and chunk plaintext length.
 */

#define _POSIX_C_SOURCE 200809L
#ifdef __APPLE__
#define _DARWIN_C_SOURCE 1
#endif

#include "pihqc.h"
#include "pihqc_internal.h"

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#include <openssl/err.h>
#include <openssl/evp.h>

/* Wire-format constants */
#define PIV_PUB_MAGIC       "PIVPUB01"
#define PIV_SEC_MAGIC       "PIVSEC01"
#define PIV_FILE_MAGIC      "PIVAULT1"
#define PIV_VERSION         1U
#define PIV_SUITE_TRIPLE_L5 0x0105U
#define PIV_CHUNK_SIZE      65536U
#define PIV_MAX_CHUNK_SIZE  (16U * 1024U * 1024U)
#define PIV_TAG_BYTES       16U
#define PIV_NONCE_BYTES     12U
#define PIV_FILE_SALT_BYTES 16U

#define X25519_PK_BYTES     32U
#define X25519_SK_BYTES     32U
#define X25519_CT_BYTES     32U
#define X25519_SS_BYTES     32U

#define MLKEM1024_PK_BYTES  1568U
#define MLKEM1024_SK_BYTES  3168U
#define MLKEM1024_CT_BYTES  1568U
#define MLKEM1024_SS_BYTES  32U

#define PIV_RAW_PUB_BYTES   (X25519_PK_BYTES + MLKEM1024_PK_BYTES + PIHQC256_EK_BYTES) /* 13991 B */
#define PIV_PUB_HDR_BYTES   16U
#define PIV_PUB_FILE_BYTES  (PIV_PUB_HDR_BYTES + PIV_RAW_PUB_BYTES)                    /* 14007 B */

#define PIV_SEC_HDR_BYTES   16U
#define PIV_SEC_BODY_BYTES  (X25519_SK_BYTES + X25519_PK_BYTES + MLKEM1024_SK_BYTES + \
                             MLKEM1024_PK_BYTES + PIHQC256_DK_BYTES)                   /* 17255 B */
#define PIV_SEC_FILE_BYTES  (PIV_SEC_HDR_BYTES + PIV_SEC_BODY_BYTES)                   /* 17271 B */

#define PIV_HDR_META_BYTES  80U
#define PIV_HDR_CT_BYTES    (X25519_CT_BYTES + MLKEM1024_CT_BYTES + PIHQC256_CT_BYTES) /* 19575 B */
#define PIV_HDR_TOTAL_BYTES (PIV_HDR_META_BYTES + PIV_HDR_CT_BYTES)                    /* 19655 B */

static const char PIV_COMBINER_DOMAIN[] =
    "pi-vault-v1|X25519+ML-KEM-1024+pi-HQC-256|AES-256-GCM";

/* -------------------------------------------------------------------------
 * Utility Helpers
 * ------------------------------------------------------------------------- */
static void print_hex_bytes(const uint8_t *buf, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        printf("%02x", buf[i]);
    }
}

static void print_ossl_err(const char *context) {
    fprintf(stderr, "error: %s\n", context);
    ERR_print_errors_fp(stderr);
}

static int open_input_regular(const char *path, FILE **out_fp, struct stat *out_st) {
    int fd = open(path, O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) {
        if (errno == ELOOP) {
            fprintf(stderr, "error: refusing to follow symbolic link '%s'\n", path);
        } else {
            fprintf(stderr, "error: cannot open '%s': %s\n", path, strerror(errno));
        }
        return -1;
    }
    struct stat st;
    if (fstat(fd, &st) != 0) {
        fprintf(stderr, "error: cannot stat '%s': %s\n", path, strerror(errno));
        close(fd);
        return -1;
    }
    if (!S_ISREG(st.st_mode)) {
        fprintf(stderr, "error: refusing to read non-regular file '%s'\n", path);
        close(fd);
        return -1;
    }
    FILE *fp = fdopen(fd, "rb");
    if (!fp) {
        fprintf(stderr, "error: fdopen failed on '%s': %s\n", path, strerror(errno));
        close(fd);
        return -1;
    }
    if (out_st) {
        *out_st = st;
    }
    *out_fp = fp;
    return 0;
}

static int read_exact_file(const char *path, uint8_t *buf, size_t expected_len) {
    FILE *f = NULL;
    struct stat st;
    if (open_input_regular(path, &f, &st) != 0) {
        return -1;
    }
    if (st.st_size < 0 || (uint64_t)st.st_size != (uint64_t)expected_len) {
        fclose(f);
        fprintf(stderr, "error: invalid file size for '%s' (expected exactly %zu bytes)\n",
                path, expected_len);
        return -1;
    }
    size_t got = fread(buf, 1, expected_len, f);
    int extra = fgetc(f);
    fclose(f);
    if (got != expected_len || extra != EOF) {
        fprintf(stderr, "error: invalid file size for '%s' (expected exactly %zu bytes)\n",
                path, expected_len);
        return -1;
    }
    return 0;
}

static int write_exact_fd(int fd, const uint8_t *buf, size_t len) {
    size_t off = 0;
    while (off < len) {
        ssize_t n = write(fd, buf + off, len - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        off += (size_t)n;
    }
    return 0;
}

static int check_target_not_symlink(const char *path) {
    struct stat st;
    if (lstat(path, &st) == 0) {
        if (S_ISLNK(st.st_mode)) {
            fprintf(stderr, "error: refusing to overwrite symbolic link '%s'\n", path);
            return -1;
        }
        if (!S_ISREG(st.st_mode)) {
            fprintf(stderr, "error: refusing to overwrite non-regular file '%s'\n", path);
            return -1;
        }
    } else if (errno != ENOENT) {
        fprintf(stderr, "error: cannot inspect target path '%s': %s\n", path, strerror(errno));
        return -1;
    }
    return 0;
}

static int create_sibling_temp(const char *target_path, mode_t mode,
                               char *tmp_path_out, size_t tmp_cap) {
    const char *slash = strrchr(target_path, '/');
    size_t dir_len = slash ? (size_t)(slash - target_path + 1) : 0U;

    for (int attempt = 0; attempt < 16; ++attempt) {
        uint8_t rnd[8];
        if (pihqc_randombytes(rnd, sizeof(rnd)) != 0) {
            fprintf(stderr, "error: CSPRNG failed creating temporary file\n");
            return -1;
        }
        int n = snprintf(tmp_path_out, tmp_cap,
                         "%.*s.pivault.tmp.%02x%02x%02x%02x%02x%02x%02x%02x",
                         (int)dir_len, dir_len ? target_path : "",
                         rnd[0], rnd[1], rnd[2], rnd[3],
                         rnd[4], rnd[5], rnd[6], rnd[7]);
        if (n < 0 || (size_t)n >= tmp_cap) {
            fprintf(stderr, "error: output path too long for temporary sibling file\n");
            return -1;
        }
        int fd = open(tmp_path_out, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, mode);
        if (fd < 0) {
            if (errno == EEXIST) {
                continue;
            }
            fprintf(stderr, "error: cannot create temporary file '%s': %s\n",
                    tmp_path_out, strerror(errno));
            return -1;
        }
        if (fchmod(fd, mode) != 0) {
            fprintf(stderr, "error: fchmod failed on '%s': %s\n", tmp_path_out, strerror(errno));
            close(fd);
            unlink(tmp_path_out);
            return -1;
        }
        return fd;
    }
    fprintf(stderr, "error: could not allocate unique temporary file next to '%s'\n", target_path);
    return -1;
}

static int commit_temp_file(const char *tmp_path, const char *out_path, int force) {
    if (check_target_not_symlink(out_path) != 0) {
        return -1;
    }
    if (force) {
        if (rename(tmp_path, out_path) != 0) {
            fprintf(stderr, "error: atomic rename failed for '%s': %s\n", out_path, strerror(errno));
            return -1;
        }
        return 0;
    }
    if (link(tmp_path, out_path) == 0) {
        if (unlink(tmp_path) != 0) {
            fprintf(stderr, "warning: could not remove temporary file '%s': %s\n",
                    tmp_path, strerror(errno));
        }
        return 0;
    }
    if (errno == EEXIST) {
        fprintf(stderr, "error: refusing to overwrite existing '%s' (pass -f or --force to overwrite)\n",
                out_path);
        return -1;
    }
    if (errno == EPERM || errno == ENOTSUP) {
        struct stat st;
        if (lstat(out_path, &st) == 0) {
            fprintf(stderr, "error: refusing to overwrite existing '%s' (pass -f or --force to overwrite)\n",
                    out_path);
            return -1;
        }
        if (errno != ENOENT) {
            fprintf(stderr, "error: cannot inspect '%s': %s\n", out_path, strerror(errno));
            return -1;
        }
        if (rename(tmp_path, out_path) != 0) {
            fprintf(stderr, "error: atomic rename failed for '%s': %s\n", out_path, strerror(errno));
            return -1;
        }
        return 0;
    }
    fprintf(stderr, "error: failed to commit '%s': %s\n", out_path, strerror(errno));
    return -1;
}

static int write_file_mode(const char *path, const uint8_t *buf, size_t len,
                           mode_t mode, int force) {
    if (check_target_not_symlink(path) != 0) {
        return -1;
    }
    int flags = O_WRONLY | O_CREAT | O_NOFOLLOW | (force ? O_TRUNC : O_EXCL);
    int fd = open(path, flags, mode);
    if (fd < 0) {
        if (errno == EEXIST) {
            fprintf(stderr, "error: refusing to overwrite existing '%s' (pass -f or --force to overwrite)\n",
                    path);
        } else if (errno == ELOOP) {
            fprintf(stderr, "error: refusing to follow symbolic link '%s'\n", path);
        } else {
            fprintf(stderr, "error: cannot create '%s': %s\n", path, strerror(errno));
        }
        return -1;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
        fprintf(stderr, "error: refusing to write to non-regular file '%s'\n", path);
        close(fd);
        return -1;
    }
    if (fchmod(fd, mode) != 0) {
        fprintf(stderr, "error: fchmod failed on '%s': %s\n", path, strerror(errno));
        close(fd);
        if (!force) unlink(path);
        return -1;
    }
    if (write_exact_fd(fd, buf, len) != 0) {
        fprintf(stderr, "error: write failed on '%s': %s\n", path, strerror(errno));
        close(fd);
        if (!force) unlink(path);
        return -1;
    }
    if (fsync(fd) != 0) {
        fprintf(stderr, "error: fsync failed on '%s': %s\n", path, strerror(errno));
        close(fd);
        if (!force) unlink(path);
        return -1;
    }
    if (close(fd) != 0) {
        fprintf(stderr, "error: close failed on '%s': %s\n", path, strerror(errno));
        return -1;
    }
    return 0;
}

static int is_all_zero_ct(const uint8_t *buf, size_t len) {
    uint32_t acc = 0;
    for (size_t i = 0; i < len; ++i) {
        acc |= buf[i];
    }
    return (acc == 0U);
}

static void compute_pk_hash(uint8_t pk_hash[32],
                            const uint8_t pk_x25519[X25519_PK_BYTES],
                            const uint8_t pk_mlkem[MLKEM1024_PK_BYTES],
                            const uint8_t pk_pihqc[PIHQC256_EK_BYTES]) {
    pihqc_keccak_ctx ctx;
    pihqc_sha3_256_init(&ctx);
    pihqc_sha3_256_absorb(&ctx, pk_x25519, X25519_PK_BYTES);
    pihqc_sha3_256_absorb(&ctx, pk_mlkem, MLKEM1024_PK_BYTES);
    pihqc_sha3_256_absorb(&ctx, pk_pihqc, PIHQC256_EK_BYTES);
    pihqc_sha3_256_final(&ctx, pk_hash);
}

/* Domain-separated SHA3-512 Triple-Hybrid KEM Combiner (IND-CCA2 preserving) */
static void derive_master_key(uint8_t master64[64],
                              const uint8_t ss_x25519[X25519_SS_BYTES],
                              const uint8_t ss_mlkem[MLKEM1024_SS_BYTES],
                              const uint8_t ss_pihqc[PIHQC_SS_BYTES],
                              const uint8_t ct_x25519[X25519_CT_BYTES],
                              const uint8_t ct_mlkem[MLKEM1024_CT_BYTES],
                              const uint8_t ct_pihqc[PIHQC256_CT_BYTES],
                              const uint8_t pk_hash[32],
                              const uint8_t file_salt[PIV_FILE_SALT_BYTES]) {
    pihqc_keccak_ctx ctx;
    pihqc_sha3_512_init(&ctx);
    pihqc_sha3_512_absorb(&ctx, (const uint8_t *)PIV_COMBINER_DOMAIN,
                          sizeof(PIV_COMBINER_DOMAIN) - 1U);
    pihqc_sha3_512_absorb(&ctx, ss_x25519, X25519_SS_BYTES);
    pihqc_sha3_512_absorb(&ctx, ss_mlkem,  MLKEM1024_SS_BYTES);
    pihqc_sha3_512_absorb(&ctx, ss_pihqc,  PIHQC_SS_BYTES);
    pihqc_sha3_512_absorb(&ctx, ct_x25519, X25519_CT_BYTES);
    pihqc_sha3_512_absorb(&ctx, ct_mlkem,  MLKEM1024_CT_BYTES);
    pihqc_sha3_512_absorb(&ctx, ct_pihqc,  PIHQC256_CT_BYTES);
    pihqc_sha3_512_absorb(&ctx, pk_hash,   32U);
    pihqc_sha3_512_absorb(&ctx, file_salt, PIV_FILE_SALT_BYTES);
    pihqc_sha3_512_final(&ctx, master64);
}

static void build_chunk_nonce_and_aad(uint8_t nonce[PIV_NONCE_BYTES],
                                      uint8_t aad[45],
                                      const uint8_t nonce_prefix[4],
                                      const uint8_t header_hash[32],
                                      uint64_t chunk_idx,
                                      uint8_t final_flag,
                                      uint32_t pt_len) {
    memcpy(nonce, nonce_prefix, 4U);
    store_le64(nonce + 4U, chunk_idx);

    memcpy(aad, header_hash, 32U);
    store_le64(aad + 32U, chunk_idx);
    aad[40] = final_flag;
    store_le32(aad + 41U, pt_len);
}

/* -------------------------------------------------------------------------
 * Subcommand 1: keygen -o <prefix> [-f|--force]
 * ------------------------------------------------------------------------- */
static int cmd_keygen(const char *prefix, int force) {
    int rc = 1;
    EVP_PKEY *x_kp = NULL;
    EVP_PKEY *m_kp = NULL;

    uint8_t x_pk[X25519_PK_BYTES], x_sk[X25519_SK_BYTES];
    uint8_t m_pk[MLKEM1024_PK_BYTES], m_sk[MLKEM1024_SK_BYTES];
    uint8_t h_ek[PIHQC256_EK_BYTES], h_dk[PIHQC256_DK_BYTES];
    uint8_t pub_file[PIV_PUB_FILE_BYTES];
    uint8_t sec_file[PIV_SEC_FILE_BYTES];
    uint8_t pk_hash[32];

    char pub_path[4096], sec_path[4096];
    if (snprintf(pub_path, sizeof(pub_path), "%s.pub", prefix) >= (int)sizeof(pub_path) ||
        snprintf(sec_path, sizeof(sec_path), "%s.sec", prefix) >= (int)sizeof(sec_path)) {
        fprintf(stderr, "error: output path prefix too long\n");
        goto cleanup;
    }

    /* Fail fast on symlinks or non-regular targets before generating keys */
    if (check_target_not_symlink(pub_path) != 0 ||
        check_target_not_symlink(sec_path) != 0) {
        goto cleanup;
    }

    size_t len = 0;

    /* 1. X25519 keygen */
    x_kp = EVP_PKEY_Q_keygen(NULL, NULL, "X25519");
    if (!x_kp) { print_ossl_err("X25519 keygen"); goto cleanup; }
    len = sizeof(x_pk);
    if (EVP_PKEY_get_raw_public_key(x_kp, x_pk, &len) != 1 || len != X25519_PK_BYTES) {
        print_ossl_err("X25519 get_raw_public_key"); goto cleanup;
    }
    len = sizeof(x_sk);
    if (EVP_PKEY_get_raw_private_key(x_kp, x_sk, &len) != 1 || len != X25519_SK_BYTES) {
        print_ossl_err("X25519 get_raw_private_key"); goto cleanup;
    }

    /* 2. ML-KEM-1024 (FIPS 203) keygen */
    m_kp = EVP_PKEY_Q_keygen(NULL, NULL, "ML-KEM-1024");
    if (!m_kp) { print_ossl_err("ML-KEM-1024 keygen"); goto cleanup; }
    len = sizeof(m_pk);
    if (EVP_PKEY_get_raw_public_key(m_kp, m_pk, &len) != 1 || len != MLKEM1024_PK_BYTES) {
        print_ossl_err("ML-KEM-1024 get_raw_public_key"); goto cleanup;
    }
    len = sizeof(m_sk);
    if (EVP_PKEY_get_raw_private_key(m_kp, m_sk, &len) != 1 || len != MLKEM1024_SK_BYTES) {
        print_ossl_err("ML-KEM-1024 get_raw_private_key"); goto cleanup;
    }

    /* 3. pi-HQC-256 (Lean-4-certified worst-case zero-weak-key code-based KEM) keygen */
    if (pihqc256_keygen(h_ek, h_dk) != 0) {
        fprintf(stderr, "error: pi-HQC-256 keygen failed\n");
        goto cleanup;
    }

    /* Serialize <prefix>.pub */
    memset(pub_file, 0, PIV_PUB_HDR_BYTES);
    memcpy(pub_file, PIV_PUB_MAGIC, 8U);
    pub_file[8]  = (uint8_t)(PIV_VERSION & 0xFFU);
    pub_file[9]  = (uint8_t)((PIV_VERSION >> 8) & 0xFFU);
    pub_file[10] = (uint8_t)(PIV_SUITE_TRIPLE_L5 & 0xFFU);
    pub_file[11] = (uint8_t)((PIV_SUITE_TRIPLE_L5 >> 8) & 0xFFU);
    store_le32(pub_file + 12U, PIV_RAW_PUB_BYTES);

    size_t off = PIV_PUB_HDR_BYTES;
    memcpy(pub_file + off, x_pk, X25519_PK_BYTES);   off += X25519_PK_BYTES;
    memcpy(pub_file + off, m_pk, MLKEM1024_PK_BYTES); off += MLKEM1024_PK_BYTES;
    memcpy(pub_file + off, h_ek, PIHQC256_EK_BYTES);

    /* Serialize <prefix>.sec */
    memset(sec_file, 0, PIV_SEC_HDR_BYTES);
    memcpy(sec_file, PIV_SEC_MAGIC, 8U);
    sec_file[8]  = (uint8_t)(PIV_VERSION & 0xFFU);
    sec_file[9]  = (uint8_t)((PIV_VERSION >> 8) & 0xFFU);
    sec_file[10] = (uint8_t)(PIV_SUITE_TRIPLE_L5 & 0xFFU);
    sec_file[11] = (uint8_t)((PIV_SUITE_TRIPLE_L5 >> 8) & 0xFFU);
    store_le32(sec_file + 12U, PIV_SEC_BODY_BYTES);

    off = PIV_SEC_HDR_BYTES;
    memcpy(sec_file + off, x_sk, X25519_SK_BYTES);    off += X25519_SK_BYTES;
    memcpy(sec_file + off, x_pk, X25519_PK_BYTES);    off += X25519_PK_BYTES;
    memcpy(sec_file + off, m_sk, MLKEM1024_SK_BYTES); off += MLKEM1024_SK_BYTES;
    memcpy(sec_file + off, m_pk, MLKEM1024_PK_BYTES); off += MLKEM1024_PK_BYTES;
    memcpy(sec_file + off, h_dk, PIHQC256_DK_BYTES);

    if (write_file_mode(pub_path, pub_file, sizeof(pub_file), 0644, force) != 0) goto cleanup;
    if (write_file_mode(sec_path, sec_file, sizeof(sec_file), 0600, force) != 0) {
        unlink(pub_path);
        goto cleanup;
    }

    compute_pk_hash(pk_hash, x_pk, m_pk, h_ek);
    printf("Generated pi-vault Triple-Hybrid Keypair (X25519 + ML-KEM-1024 + pi-HQC-256):\n");
    printf("  Public key  : %s (%zu bytes; %u bytes raw = %.2f KB)\n",
           pub_path, sizeof(pub_file), PIV_RAW_PUB_BYTES, (double)PIV_RAW_PUB_BYTES / 1000.0);
    printf("    - X25519      : %u bytes\n", X25519_PK_BYTES);
    printf("    - ML-KEM-1024 : %u bytes\n", MLKEM1024_PK_BYTES);
    printf("    - pi-HQC-256  : %u bytes\n", PIHQC256_EK_BYTES);
    printf("  Secret key  : %s (%zu bytes, mode 0600)\n", sec_path, sizeof(sec_file));
    printf("  Fingerprint : "); print_hex_bytes(pk_hash, 32U); printf("\n");
    rc = 0;

cleanup:
    EVP_PKEY_free(x_kp);
    EVP_PKEY_free(m_kp);
    pihqc_secure_zero(x_sk, sizeof(x_sk));
    pihqc_secure_zero(m_sk, sizeof(m_sk));
    pihqc_secure_zero(h_dk, sizeof(h_dk));
    pihqc_secure_zero(sec_file, sizeof(sec_file));
    return rc;
}

/* -------------------------------------------------------------------------
 * Subcommand 2: encrypt -r <recipient.pub> -i <in> -o <out> [-f|--force]
 * ------------------------------------------------------------------------- */
static int cmd_encrypt(const char *pub_path, const char *in_path,
                       const char *out_path, int force) {
    int rc = 1;
    FILE *fin = NULL;
    int out_fd = -1;
    int tmp_created = 0;
    char tmp_path[4096];
    EVP_PKEY *x_eph = NULL, *x_peer = NULL, *m_peer = NULL;
    EVP_PKEY_CTX *x_ctx = NULL, *m_ctx = NULL;
    EVP_CIPHER_CTX *aead = NULL;

    uint8_t pub_file[PIV_PUB_FILE_BYTES];
    uint8_t hdr[PIV_HDR_TOTAL_BYTES];
    uint8_t pk_hash[32], header_hash[32];
    uint8_t file_salt[PIV_FILE_SALT_BYTES];

    uint8_t ct_x25519[X25519_CT_BYTES], ss_x25519[X25519_SS_BYTES];
    uint8_t ct_mlkem[MLKEM1024_CT_BYTES], ss_mlkem[MLKEM1024_SS_BYTES];
    uint8_t ct_pihqc[PIHQC256_CT_BYTES], ss_pihqc[PIHQC_SS_BYTES];
    uint8_t master64[64];
    uint8_t nonce[PIV_NONCE_BYTES];
    memset(nonce, 0, sizeof(nonce));

    uint8_t *cur_buf  = NULL;
    uint8_t *next_buf = NULL;
    uint8_t *ct_buf   = NULL;

    if (check_target_not_symlink(out_path) != 0) goto cleanup;
    if (!force) {
        struct stat out_st;
        if (lstat(out_path, &out_st) == 0) {
            fprintf(stderr, "error: refusing to overwrite existing '%s' (pass -f or --force to overwrite)\n",
                    out_path);
            goto cleanup;
        }
    }

    if (read_exact_file(pub_path, pub_file, sizeof(pub_file)) != 0) goto cleanup;
    uint16_t pub_ver   = (uint16_t)pub_file[8] | ((uint16_t)pub_file[9] << 8);
    uint16_t pub_suite = (uint16_t)pub_file[10] | ((uint16_t)pub_file[11] << 8);
    if (memcmp(pub_file, PIV_PUB_MAGIC, 8U) != 0 ||
        pub_ver != PIV_VERSION ||
        pub_suite != PIV_SUITE_TRIPLE_L5 ||
        load_le32(pub_file + 12U) != PIV_RAW_PUB_BYTES) {
        fprintf(stderr, "error: invalid recipient public key format in '%s'\n", pub_path);
        goto cleanup;
    }

    const uint8_t *pk_x25519 = pub_file + PIV_PUB_HDR_BYTES;
    const uint8_t *pk_mlkem  = pk_x25519 + X25519_PK_BYTES;
    const uint8_t *pk_pihqc  = pk_mlkem + MLKEM1024_PK_BYTES;

    compute_pk_hash(pk_hash, pk_x25519, pk_mlkem, pk_pihqc);
    if (pihqc_randombytes(file_salt, sizeof(file_salt)) != 0) {
        fprintf(stderr, "error: CSPRNG failed\n");
        goto cleanup;
    }

    /* 1. X25519 ephemeral-static ECDH */
    x_eph = EVP_PKEY_Q_keygen(NULL, NULL, "X25519");
    if (!x_eph) { print_ossl_err("X25519 ephemeral keygen"); goto cleanup; }
    size_t len = sizeof(ct_x25519);
    if (EVP_PKEY_get_raw_public_key(x_eph, ct_x25519, &len) != 1 || len != X25519_CT_BYTES) {
        print_ossl_err("X25519 get ephemeral pk"); goto cleanup;
    }
    x_peer = EVP_PKEY_new_raw_public_key_ex(NULL, "X25519", NULL, pk_x25519, X25519_PK_BYTES);
    if (!x_peer) { print_ossl_err("X25519 load peer pk"); goto cleanup; }
    x_ctx = EVP_PKEY_CTX_new_from_pkey(NULL, x_eph, NULL);
    if (!x_ctx || EVP_PKEY_derive_init(x_ctx) <= 0 || EVP_PKEY_derive_set_peer(x_ctx, x_peer) <= 0) {
        print_ossl_err("X25519 derive init"); goto cleanup;
    }
    len = sizeof(ss_x25519);
    if (EVP_PKEY_derive(x_ctx, ss_x25519, &len) <= 0 || len != X25519_SS_BYTES ||
        is_all_zero_ct(ss_x25519, X25519_SS_BYTES)) {
        print_ossl_err("X25519 derive (or low-order public key)"); goto cleanup;
    }

    /* 2. ML-KEM-1024 (FIPS 203) encapsulation */
    m_peer = EVP_PKEY_new_raw_public_key_ex(NULL, "ML-KEM-1024", NULL, pk_mlkem, MLKEM1024_PK_BYTES);
    if (!m_peer) { print_ossl_err("ML-KEM-1024 load peer pk"); goto cleanup; }
    m_ctx = EVP_PKEY_CTX_new_from_pkey(NULL, m_peer, NULL);
    if (!m_ctx || EVP_PKEY_encapsulate_init(m_ctx, NULL) <= 0) {
        print_ossl_err("ML-KEM-1024 encaps init"); goto cleanup;
    }
    size_t m_ct_len = sizeof(ct_mlkem), m_ss_len = sizeof(ss_mlkem);
    if (EVP_PKEY_encapsulate(m_ctx, ct_mlkem, &m_ct_len, ss_mlkem, &m_ss_len) <= 0 ||
        m_ct_len != MLKEM1024_CT_BYTES || m_ss_len != MLKEM1024_SS_BYTES) {
        print_ossl_err("ML-KEM-1024 encaps"); goto cleanup;
    }

    /* 3. pi-HQC-256 encapsulation */
    if (pihqc256_encaps(ct_pihqc, ss_pihqc, pk_pihqc) != 0) {
        fprintf(stderr, "error: pi-HQC-256 encaps failed\n");
        goto cleanup;
    }

    /* 4. Triple-Hybrid SHA3-512 combiner */
    derive_master_key(master64, ss_x25519, ss_mlkem, ss_pihqc,
                      ct_x25519, ct_mlkem, ct_pihqc, pk_hash, file_salt);
    const uint8_t *aead_key     = master64;
    const uint8_t *nonce_prefix = master64 + 32U;

    /* 5. Build 19,655-byte authenticated header */
    memset(hdr, 0, PIV_HDR_META_BYTES);
    memcpy(hdr, PIV_FILE_MAGIC, 8U);
    hdr[8]  = (uint8_t)(PIV_VERSION & 0xFFU);
    hdr[9]  = (uint8_t)((PIV_VERSION >> 8) & 0xFFU);
    hdr[10] = (uint8_t)(PIV_SUITE_TRIPLE_L5 & 0xFFU);
    hdr[11] = (uint8_t)((PIV_SUITE_TRIPLE_L5 >> 8) & 0xFFU);
    store_le32(hdr + 12U, PIV_CHUNK_SIZE);
    memcpy(hdr + 16U, pk_hash, 32U);
    memcpy(hdr + 48U, file_salt, PIV_FILE_SALT_BYTES);
    store_le32(hdr + 64U, X25519_CT_BYTES);
    store_le32(hdr + 68U, MLKEM1024_CT_BYTES);
    store_le32(hdr + 72U, PIHQC256_CT_BYTES);
    store_le32(hdr + 76U, 0U);

    size_t off = PIV_HDR_META_BYTES;
    memcpy(hdr + off, ct_x25519, X25519_CT_BYTES);   off += X25519_CT_BYTES;
    memcpy(hdr + off, ct_mlkem,  MLKEM1024_CT_BYTES); off += MLKEM1024_CT_BYTES;
    memcpy(hdr + off, ct_pihqc,  PIHQC256_CT_BYTES);

    pihqc_sha3_256(header_hash, hdr, sizeof(hdr));

    /* 6. Stream chunks through AES-256-GCM into an atomic sibling temp file */
    if (open_input_regular(in_path, &fin, NULL) != 0) goto cleanup;

    out_fd = create_sibling_temp(out_path, 0644, tmp_path, sizeof(tmp_path));
    if (out_fd < 0) goto cleanup;
    tmp_created = 1;

    if (write_exact_fd(out_fd, hdr, sizeof(hdr)) != 0) {
        fprintf(stderr, "error: failed writing header to '%s'\n", tmp_path);
        goto cleanup;
    }

    cur_buf  = (uint8_t *)malloc(PIV_CHUNK_SIZE);
    next_buf = (uint8_t *)malloc(PIV_CHUNK_SIZE);
    ct_buf   = (uint8_t *)malloc(PIV_CHUNK_SIZE);
    aead     = EVP_CIPHER_CTX_new();
    if (!cur_buf || !next_buf || !ct_buf || !aead) {
        fprintf(stderr, "error: out of memory\n");
        goto cleanup;
    }

    size_t cur_len = fread(cur_buf, 1, PIV_CHUNK_SIZE, fin);
    if (ferror(fin)) {
        fprintf(stderr, "error: read failure on '%s'\n", in_path);
        goto cleanup;
    }

    uint64_t chunk_idx = 0;
    uint64_t total_pt  = 0;

    for (;;) {
        size_t next_len = 0;
        uint8_t final_flag = 1U;
        if (cur_len > 0) {
            next_len = fread(next_buf, 1, PIV_CHUNK_SIZE, fin);
            if (ferror(fin)) {
                fprintf(stderr, "error: read failure on '%s'\n", in_path);
                goto cleanup;
            }
            final_flag = (next_len == 0) ? 1U : 0U;
        }

        uint8_t aad[45], tag[PIV_TAG_BYTES], prefix[5];
        build_chunk_nonce_and_aad(nonce, aad, nonce_prefix, header_hash,
                                  chunk_idx, final_flag, (uint32_t)cur_len);

        int outl = 0, finl = 0;
        if (EVP_EncryptInit_ex(aead, EVP_aes_256_gcm(), NULL, NULL, NULL) != 1 ||
            EVP_CIPHER_CTX_ctrl(aead, EVP_CTRL_GCM_SET_IVLEN, PIV_NONCE_BYTES, NULL) != 1 ||
            EVP_EncryptInit_ex(aead, NULL, NULL, aead_key, nonce) != 1 ||
            EVP_EncryptUpdate(aead, NULL, &outl, aad, (int)sizeof(aad)) != 1) {
            print_ossl_err("AES-256-GCM chunk init");
            goto cleanup;
        }
        if (cur_len > 0) {
            if (EVP_EncryptUpdate(aead, ct_buf, &outl, cur_buf, (int)cur_len) != 1 ||
                (size_t)outl != cur_len) {
                print_ossl_err("AES-256-GCM chunk encrypt");
                goto cleanup;
            }
        }
        if (EVP_EncryptFinal_ex(aead, ct_buf + cur_len, &finl) != 1 || finl != 0 ||
            EVP_CIPHER_CTX_ctrl(aead, EVP_CTRL_GCM_GET_TAG, PIV_TAG_BYTES, tag) != 1) {
            print_ossl_err("AES-256-GCM chunk final/tag");
            goto cleanup;
        }

        store_le32(prefix, (uint32_t)cur_len);
        prefix[4] = final_flag;
        if (write_exact_fd(out_fd, prefix, sizeof(prefix)) != 0 ||
            (cur_len > 0 && write_exact_fd(out_fd, ct_buf, cur_len) != 0) ||
            write_exact_fd(out_fd, tag, sizeof(tag)) != 0) {
            fprintf(stderr, "error: write failure on '%s'\n", tmp_path);
            goto cleanup;
        }

        total_pt += (uint64_t)cur_len;
        chunk_idx++;

        if (final_flag == 1U) {
            break;
        }
        uint8_t *swap = cur_buf;
        cur_buf = next_buf;
        next_buf = swap;
        cur_len = next_len;
    }
    pihqc_secure_zero(nonce, sizeof(nonce));

    if (fsync(out_fd) != 0) {
        fprintf(stderr, "error: fsync failed on '%s': %s\n", tmp_path, strerror(errno));
        goto cleanup;
    }
    if (close(out_fd) != 0) {
        out_fd = -1;
        fprintf(stderr, "error: close failed on '%s': %s\n", tmp_path, strerror(errno));
        goto cleanup;
    }
    out_fd = -1;

    if (commit_temp_file(tmp_path, out_path, force) != 0) {
        goto cleanup;
    }
    tmp_created = 0;

    printf("Sealed '%s' -> '%s' (%llu plaintext bytes, %llu chunk(s), %u B hybrid header).\n",
           in_path, out_path, (unsigned long long)total_pt,
           (unsigned long long)chunk_idx, PIV_HDR_TOTAL_BYTES);
    rc = 0;

cleanup:
    if (fin) fclose(fin);
    if (out_fd >= 0) close(out_fd);
    if (tmp_created) unlink(tmp_path);
    if (cur_buf)  { pihqc_secure_zero(cur_buf, PIV_CHUNK_SIZE);  free(cur_buf); }
    if (next_buf) { pihqc_secure_zero(next_buf, PIV_CHUNK_SIZE); free(next_buf); }
    if (ct_buf)   { free(ct_buf); }
    EVP_CIPHER_CTX_free(aead);
    EVP_PKEY_CTX_free(x_ctx);
    EVP_PKEY_CTX_free(m_ctx);
    EVP_PKEY_free(x_eph);
    EVP_PKEY_free(x_peer);
    EVP_PKEY_free(m_peer);
    pihqc_secure_zero(ss_x25519, sizeof(ss_x25519));
    pihqc_secure_zero(ss_mlkem, sizeof(ss_mlkem));
    pihqc_secure_zero(ss_pihqc, sizeof(ss_pihqc));
    pihqc_secure_zero(master64, sizeof(master64));
    pihqc_secure_zero(nonce, sizeof(nonce));
    return rc;
}

/* -------------------------------------------------------------------------
 * Subcommand 3: decrypt -k <alice.sec> -i <in.pivault> -o <out> [-f|--force]
 * ------------------------------------------------------------------------- */
static int cmd_decrypt(const char *sec_path, const char *in_path,
                       const char *out_path, int force) {
    int rc = 1;
    FILE *fin = NULL;
    int out_fd = -1;
    int tmp_created = 0;
    char tmp_path[4096];
    EVP_PKEY *x_priv = NULL, *x_eph = NULL, *m_priv = NULL;
    EVP_PKEY_CTX *x_ctx = NULL, *m_ctx = NULL;
    EVP_CIPHER_CTX *aead = NULL;

    uint8_t sec_file[PIV_SEC_FILE_BYTES];
    uint8_t hdr[PIV_HDR_TOTAL_BYTES];
    uint8_t my_pk_hash[32], header_hash[32];
    uint8_t ss_x25519[X25519_SS_BYTES];
    uint8_t ss_mlkem[MLKEM1024_SS_BYTES];
    uint8_t ss_pihqc[PIHQC_SS_BYTES];
    uint8_t master64[64];
    uint8_t nonce[PIV_NONCE_BYTES];
    memset(nonce, 0, sizeof(nonce));

    uint8_t *ct_buf = NULL;
    uint8_t *pt_buf = NULL;
    uint32_t chunk_size = 0;

    if (check_target_not_symlink(out_path) != 0) goto cleanup;

    if (read_exact_file(sec_path, sec_file, sizeof(sec_file)) != 0) goto cleanup;
    uint16_t sec_ver   = (uint16_t)sec_file[8] | ((uint16_t)sec_file[9] << 8);
    uint16_t sec_suite = (uint16_t)sec_file[10] | ((uint16_t)sec_file[11] << 8);
    if (memcmp(sec_file, PIV_SEC_MAGIC, 8U) != 0 ||
        sec_ver != PIV_VERSION ||
        sec_suite != PIV_SUITE_TRIPLE_L5 ||
        load_le32(sec_file + 12U) != PIV_SEC_BODY_BYTES) {
        fprintf(stderr, "error: invalid secret key format in '%s'\n", sec_path);
        goto cleanup;
    }

    const uint8_t *x_sk = sec_file + PIV_SEC_HDR_BYTES;
    const uint8_t *x_pk = x_sk + X25519_SK_BYTES;
    const uint8_t *m_sk = x_pk + X25519_PK_BYTES;
    const uint8_t *m_pk = m_sk + MLKEM1024_SK_BYTES;
    const uint8_t *h_dk = m_pk + MLKEM1024_PK_BYTES;
    const uint8_t *h_ek = h_dk + 2U * PIHQC_SEED_BYTES; /* dk = seed_dk || sk_rej || ek */

    compute_pk_hash(my_pk_hash, x_pk, m_pk, h_ek);

    if (open_input_regular(in_path, &fin, NULL) != 0) goto cleanup;
    if (fread(hdr, 1, sizeof(hdr), fin) != sizeof(hdr)) {
        fprintf(stderr, "error: truncated or unreadable pi-vault header in '%s'\n", in_path);
        goto cleanup;
    }

    uint16_t version  = (uint16_t)hdr[8] | ((uint16_t)hdr[9] << 8);
    uint16_t suite_id = (uint16_t)hdr[10] | ((uint16_t)hdr[11] << 8);
    chunk_size = load_le32(hdr + 12U);
    const uint8_t *hdr_pk_hash = hdr + 16U;
    const uint8_t *file_salt   = hdr + 48U;
    uint32_t ct_x_len = load_le32(hdr + 64U);
    uint32_t ct_m_len = load_le32(hdr + 68U);
    uint32_t ct_h_len = load_le32(hdr + 72U);

    if (memcmp(hdr, PIV_FILE_MAGIC, 8U) != 0 || version != PIV_VERSION ||
        suite_id != PIV_SUITE_TRIPLE_L5 ||
        chunk_size == 0U || chunk_size > PIV_MAX_CHUNK_SIZE ||
        ct_x_len != X25519_CT_BYTES || ct_m_len != MLKEM1024_CT_BYTES ||
        ct_h_len != PIHQC256_CT_BYTES) {
        fprintf(stderr, "error: invalid or unsupported pi-vault container header\n");
        goto cleanup;
    }

    if (ct_memeq(hdr_pk_hash, my_pk_hash, 32U) != 0xFFU) {
        fprintf(stderr, "error: recipient key fingerprint mismatch (wrong secret key or tampered header)\n");
        goto cleanup;
    }

    const uint8_t *ct_x25519 = hdr + PIV_HDR_META_BYTES;
    const uint8_t *ct_mlkem  = ct_x25519 + X25519_CT_BYTES;
    const uint8_t *ct_pihqc  = ct_mlkem + MLKEM1024_CT_BYTES;

    pihqc_sha3_256(header_hash, hdr, sizeof(hdr));

    /* 1. X25519 decapsulation */
    x_priv = EVP_PKEY_new_raw_private_key_ex(NULL, "X25519", NULL, x_sk, X25519_SK_BYTES);
    x_eph  = EVP_PKEY_new_raw_public_key_ex(NULL, "X25519", NULL, ct_x25519, X25519_CT_BYTES);
    if (!x_priv || !x_eph) { print_ossl_err("X25519 key import"); goto cleanup; }
    x_ctx = EVP_PKEY_CTX_new_from_pkey(NULL, x_priv, NULL);
    if (!x_ctx || EVP_PKEY_derive_init(x_ctx) <= 0 || EVP_PKEY_derive_set_peer(x_ctx, x_eph) <= 0) {
        print_ossl_err("X25519 derive init"); goto cleanup;
    }
    size_t len = sizeof(ss_x25519);
    if (EVP_PKEY_derive(x_ctx, ss_x25519, &len) <= 0 || len != X25519_SS_BYTES ||
        is_all_zero_ct(ss_x25519, X25519_SS_BYTES)) {
        print_ossl_err("X25519 decaps"); goto cleanup;
    }

    /* 2. ML-KEM-1024 decapsulation */
    m_priv = EVP_PKEY_new_raw_private_key_ex(NULL, "ML-KEM-1024", NULL, m_sk, MLKEM1024_SK_BYTES);
    if (!m_priv) { print_ossl_err("ML-KEM-1024 load sk"); goto cleanup; }
    m_ctx = EVP_PKEY_CTX_new_from_pkey(NULL, m_priv, NULL);
    if (!m_ctx || EVP_PKEY_decapsulate_init(m_ctx, NULL) <= 0) {
        print_ossl_err("ML-KEM-1024 decaps init"); goto cleanup;
    }
    size_t m_ss_len = sizeof(ss_mlkem);
    if (EVP_PKEY_decapsulate(m_ctx, ss_mlkem, &m_ss_len, ct_mlkem, MLKEM1024_CT_BYTES) <= 0 ||
        m_ss_len != MLKEM1024_SS_BYTES) {
        print_ossl_err("ML-KEM-1024 decaps"); goto cleanup;
    }

    /* 3. pi-HQC-256 decapsulation */
    if (pihqc256_decaps(ss_pihqc, ct_pihqc, h_dk) != 0) {
        fprintf(stderr, "error: pi-HQC-256 decaps failed\n");
        goto cleanup;
    }

    /* 4. Triple-Hybrid SHA3-512 combiner (binds recipient's own my_pk_hash) */
    derive_master_key(master64, ss_x25519, ss_mlkem, ss_pihqc,
                      ct_x25519, ct_mlkem, ct_pihqc, my_pk_hash, file_salt);
    const uint8_t *aead_key     = master64;
    const uint8_t *nonce_prefix = master64 + 32U;

    /* 5. Authenticated streaming AES-256-GCM decryption into atomic 0600 sibling temp file */
    out_fd = create_sibling_temp(out_path, 0600, tmp_path, sizeof(tmp_path));
    if (out_fd < 0) goto cleanup;
    tmp_created = 1;

    ct_buf = (uint8_t *)malloc(chunk_size);
    pt_buf = (uint8_t *)malloc(chunk_size);
    aead   = EVP_CIPHER_CTX_new();
    if (!ct_buf || !pt_buf || !aead) {
        fprintf(stderr, "error: out of memory\n");
        goto cleanup;
    }

    uint64_t chunk_idx = 0;
    uint64_t total_pt  = 0;
    int saw_final      = 0;

    for (;;) {
        uint8_t prefix[5];
        size_t got = fread(prefix, 1, sizeof(prefix), fin);
        if (got != sizeof(prefix)) {
            fprintf(stderr, "error: authentication failed (truncated stream before final chunk)\n");
            goto cleanup;
        }
        uint32_t pt_len    = load_le32(prefix);
        uint8_t final_flag = prefix[4];
        if (pt_len > chunk_size || final_flag > 1U) {
            fprintf(stderr, "error: authentication failed (corrupted chunk framing)\n");
            goto cleanup;
        }

        if (pt_len > 0 && fread(ct_buf, 1, pt_len, fin) != pt_len) {
            fprintf(stderr, "error: authentication failed (truncated chunk payload)\n");
            goto cleanup;
        }
        uint8_t tag[PIV_TAG_BYTES];
        if (fread(tag, 1, sizeof(tag), fin) != sizeof(tag)) {
            fprintf(stderr, "error: authentication failed (truncated chunk GCM tag)\n");
            goto cleanup;
        }

        uint8_t aad[45];
        build_chunk_nonce_and_aad(nonce, aad, nonce_prefix, header_hash,
                                  chunk_idx, final_flag, pt_len);

        int outl = 0, finl = 0;
        if (EVP_DecryptInit_ex(aead, EVP_aes_256_gcm(), NULL, NULL, NULL) != 1 ||
            EVP_CIPHER_CTX_ctrl(aead, EVP_CTRL_GCM_SET_IVLEN, PIV_NONCE_BYTES, NULL) != 1 ||
            EVP_DecryptInit_ex(aead, NULL, NULL, aead_key, nonce) != 1 ||
            EVP_DecryptUpdate(aead, NULL, &outl, aad, (int)sizeof(aad)) != 1) {
            print_ossl_err("AES-256-GCM decrypt init");
            goto cleanup;
        }
        if (pt_len > 0) {
            if (EVP_DecryptUpdate(aead, pt_buf, &outl, ct_buf, (int)pt_len) != 1 ||
                (uint32_t)outl != pt_len) {
                print_ossl_err("AES-256-GCM decrypt update");
                goto cleanup;
            }
        }
        if (EVP_CIPHER_CTX_ctrl(aead, EVP_CTRL_GCM_SET_TAG, PIV_TAG_BYTES, tag) != 1 ||
            EVP_DecryptFinal_ex(aead, pt_buf + pt_len, &finl) != 1 || finl != 0) {
            fprintf(stderr, "error: AEAD TAG VERIFICATION FAILED at chunk %llu "
                            "(tampered header, ciphertext, or wrong key)\n",
                    (unsigned long long)chunk_idx);
            goto cleanup;
        }

        if (pt_len > 0 && write_exact_fd(out_fd, pt_buf, pt_len) != 0) {
            fprintf(stderr, "error: write failed on '%s'\n", tmp_path);
            goto cleanup;
        }

        total_pt += (uint64_t)pt_len;
        chunk_idx++;

        if (final_flag == 1U) {
            if (fgetc(fin) != EOF) {
                fprintf(stderr, "error: authentication failed (trailing unauthenticated data after final chunk)\n");
                goto cleanup;
            }
            saw_final = 1;
            break;
        }
    }
    pihqc_secure_zero(nonce, sizeof(nonce));

    if (!saw_final) {
        fprintf(stderr, "error: missing final chunk\n");
        goto cleanup;
    }

    if (fsync(out_fd) != 0) {
        fprintf(stderr, "error: fsync failed on '%s': %s\n", tmp_path, strerror(errno));
        goto cleanup;
    }
    if (close(out_fd) != 0) {
        out_fd = -1;
        fprintf(stderr, "error: close failed on '%s': %s\n", tmp_path, strerror(errno));
        goto cleanup;
    }
    out_fd = -1;

    if (commit_temp_file(tmp_path, out_path, force) != 0) {
        goto cleanup;
    }
    tmp_created = 0;

    printf("Verified and decrypted '%s' -> '%s' (%llu plaintext bytes, %llu chunk(s) authenticated).\n",
           in_path, out_path, (unsigned long long)total_pt, (unsigned long long)chunk_idx);
    rc = 0;

cleanup:
    if (fin) fclose(fin);
    if (out_fd >= 0) close(out_fd);
    if (tmp_created) unlink(tmp_path); /* Never touch pre-existing out_path on failure */
    if (ct_buf) free(ct_buf);
    if (pt_buf) { pihqc_secure_zero(pt_buf, chunk_size); free(pt_buf); }
    EVP_CIPHER_CTX_free(aead);
    EVP_PKEY_CTX_free(x_ctx);
    EVP_PKEY_CTX_free(m_ctx);
    EVP_PKEY_free(x_priv);
    EVP_PKEY_free(x_eph);
    EVP_PKEY_free(m_priv);
    pihqc_secure_zero(sec_file, sizeof(sec_file));
    pihqc_secure_zero(ss_x25519, sizeof(ss_x25519));
    pihqc_secure_zero(ss_mlkem, sizeof(ss_mlkem));
    pihqc_secure_zero(ss_pihqc, sizeof(ss_pihqc));
    pihqc_secure_zero(master64, sizeof(master64));
    pihqc_secure_zero(nonce, sizeof(nonce));
    return rc;
}

/* -------------------------------------------------------------------------
 * Subcommand 4: inspect -i <file.pivault>
 * ------------------------------------------------------------------------- */
static int cmd_inspect(const char *in_path) {
    struct stat st;
    FILE *f = NULL;
    if (open_input_regular(in_path, &f, &st) != 0) {
        return 1;
    }
    uint8_t hdr[PIV_HDR_TOTAL_BYTES];
    if (fread(hdr, 1, sizeof(hdr), f) != sizeof(hdr)) {
        fclose(f);
        fprintf(stderr, "error: '%s' is smaller than a valid pi-vault header\n", in_path);
        return 1;
    }
    fclose(f);

    if (memcmp(hdr, PIV_FILE_MAGIC, 8U) != 0) {
        fprintf(stderr, "error: '%s' does not have a PIVAULT1 header\n", in_path);
        return 1;
    }

    uint16_t version    = (uint16_t)hdr[8] | ((uint16_t)hdr[9] << 8);
    uint16_t suite_id   = (uint16_t)hdr[10] | ((uint16_t)hdr[11] << 8);
    uint32_t chunk_size = load_le32(hdr + 12U);
    uint32_t ct_x_len   = load_le32(hdr + 64U);
    uint32_t ct_m_len   = load_le32(hdr + 68U);
    uint32_t ct_h_len   = load_le32(hdr + 72U);

    uint8_t hdr_hash[32];
    pihqc_sha3_256(hdr_hash, hdr, sizeof(hdr));

    long long payload_bytes = (long long)st.st_size - (long long)PIV_HDR_TOTAL_BYTES;

    printf("===========================================================================\n");
    printf("pi-vault Quantum-Safety Manifest: %s\n", in_path);
    printf("===========================================================================\n");
    printf("  Container Format   : PIVAULT1 (version %u, suite 0x%04x)\n", version, suite_id);
    printf("  Total File Size    : %lld bytes (%u B header + %lld B authenticated payload)\n",
           (long long)st.st_size, PIV_HDR_TOTAL_BYTES, payload_bytes);
    printf("  Recipient PK Hash  : "); print_hex_bytes(hdr + 16U, 32U); printf("\n");
    printf("  Header SHA3-256    : "); print_hex_bytes(hdr_hash, 32U); printf("\n");
    printf("  File Salt (128-b)  : "); print_hex_bytes(hdr + 48U, 16U); printf("\n");
    printf("  -------------------------------------------------------------------------\n");
    printf("  Triple-Hybrid Key Encapsulation (3 Independent Hardness Assumptions):\n");
    printf("    [1] Elliptic Curve (Classical)    : X25519 (RFC 7748)\n");
    printf("        Ciphertext = %u bytes | Assumption: Curve25519 ECDLP\n", ct_x_len);
    printf("    [2] Module-Lattice (Post-Quantum) : ML-KEM-1024 (NIST FIPS 203, Level 5)\n");
    printf("        Ciphertext = %u bytes | Assumption: Module-LWE\n", ct_m_len);
    printf("    [3] Code-Based (Post-Quantum)     : pi-HQC-256 (NIST Level 5, n=98869)\n");
    printf("        Ciphertext = %u bytes | Assumption: Quasi-Cyclic Syndrome Decoding\n", ct_h_len);
    printf("        DFR Guarantee: Lean-4-Certified Unconditional Worst-Case < 2^-256.58\n");
    printf("        Weak Keys: ZERO (immune to module-lattice quantum algorithms)\n");
    printf("  -------------------------------------------------------------------------\n");
    printf("  KEM Combiner       : Domain-Separated SHA3-512 (SP 800-56C / RFC 9180 style)\n");
    printf("                       Binds all 3 secrets, all 3 ciphertexts, PK hash & salt\n");
    printf("  Bulk AEAD Cipher   : AES-256-GCM (streaming %u B chunks)\n", chunk_size);
    printf("                       Per-chunk AAD binds Header Hash + Chunk Index + Final Flag\n");
    printf("===========================================================================\n");
    return 0;
}

static void usage(const char *prog) {
    fprintf(stderr,
        "pi-vault: Triple-Hybrid Quantum-Proof File Sealer (X25519 + ML-KEM-1024 + pi-HQC-256)\n"
        "Usage:\n"
        "  %s keygen  -o <prefix> [-f|--force]\n"
        "  %s encrypt -r <recipient.pub> -i <infile> -o <outfile.pivault> [-f|--force]\n"
        "  %s decrypt -k <recipient.sec> -i <infile.pivault> -o <outfile> [-f|--force]\n"
        "  %s inspect -i <infile.pivault>\n",
        prog, prog, prog, prog);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        usage(argv[0]);
        return 1;
    }
    const char *cmd = argv[1];
    const char *opt_r = NULL, *opt_k = NULL, *opt_i = NULL, *opt_o = NULL;
    int opt_force = 0;

    for (int i = 2; i < argc; ++i) {
        if (strcmp(argv[i], "-r") == 0 && i + 1 < argc) {
            opt_r = argv[++i];
        } else if (strcmp(argv[i], "-k") == 0 && i + 1 < argc) {
            opt_k = argv[++i];
        } else if (strcmp(argv[i], "-i") == 0 && i + 1 < argc) {
            opt_i = argv[++i];
        } else if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) {
            opt_o = argv[++i];
        } else if (strcmp(argv[i], "-f") == 0 || strcmp(argv[i], "--force") == 0) {
            opt_force = 1;
        } else {
            usage(argv[0]);
            return 1;
        }
    }

    if (strcmp(cmd, "keygen") == 0) {
        if (!opt_o) { usage(argv[0]); return 1; }
        return cmd_keygen(opt_o, opt_force);
    } else if (strcmp(cmd, "encrypt") == 0) {
        if (!opt_r || !opt_i || !opt_o) { usage(argv[0]); return 1; }
        return cmd_encrypt(opt_r, opt_i, opt_o, opt_force);
    } else if (strcmp(cmd, "decrypt") == 0) {
        if (!opt_k || !opt_i || !opt_o) { usage(argv[0]); return 1; }
        return cmd_decrypt(opt_k, opt_i, opt_o, opt_force);
    } else if (strcmp(cmd, "inspect") == 0) {
        if (!opt_i) { usage(argv[0]); return 1; }
        return cmd_inspect(opt_i);
    } else {
        usage(argv[0]);
        return 1;
    }
}
