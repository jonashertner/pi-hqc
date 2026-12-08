#!/usr/bin/env python3
"""
Hostile Counterexample Script:
1. Proves sharpness of the triangle-inequality weight bound W_det = 2*w*wr + we on
   official NIST HQC-128 (constructs an explicit valid (x, y, r1, r2, e) with
   wt(x*r2 + y*r1 + e) == 9975 == W_det > n/2, causing 100% decoding failure).
2. Constructs an EXPLICIT VALID WEAK KEY (x, y) (stride-128 aligned, weight w=66)
   for official NIST HQC-128 (n=17669, n1=46, delta=15, m=3) and measures its
   EMPIRICAL DFR under 100% HONEST UNIFORM RANDOM (r1, r2, e), demonstrating
   catastrophic weak-key collapse in raw cyclic HQC versus 0-weak-key immunity in pi-HQC!
"""
import random


def poly_mul_mod_xn_1(supp_a: list, supp_b: list, n: int) -> bytearray:
    """Multiply two binary polynomials in F_2[X]/(X^n - 1) given by their support lists."""
    res = bytearray(n)
    for i in supp_a:
        for j in supp_b:
            idx = i + j
            if idx >= n:
                idx -= n
            res[idx] ^= 1
    return res


def fwht_128(a: list) -> list:
    """Exact 128-point Fast Walsh-Hadamard Transform."""
    v = list(a)
    h = 1
    while h < 128:
        for i in range(0, 128, h * 2):
            for j in range(i, i + h):
                x = v[j]
                y = v[j + h]
                v[j] = x + y
                v[j + h] = x - y
        h *= 2
    return v


def rm_block_fails(err_bits: bytearray, start: int, m: int) -> bool:
    """
    Exact ML (nearest-codeword / Hadamard) decoder check for RM(1, 7)^m on all-zero codeword.
    Decoding fails (or ties) iff max_{c != 0} <z, c> >= <z, 0>, equivalently
    max_{u != 0} |A_hat(u)| >= A_hat(0) or -A_hat(0) >= A_hat(0).
    """
    # Majority sum per RM coordinate j in 0..127: a_j = sum_{r=0}^{m-1} (1 - 2*err[start + r*128 + j])
    a = [0] * 128
    for r in range(m):
        base = start + r * 128
        for j in range(128):
            a[j] += 1 if err_bits[base + j] == 0 else -1
    wht = fwht_128(a)
    s0 = wht[0]
    if s0 <= 0:
        return True  # all-ones codeword beats or ties 0
    for u in range(1, 128):
        if abs(wht[u]) >= s0:
            return True
    return False


def test_sharpness_W_det():
    n, w, wr, we = 17669, 66, 75, 75
    W_det = 2 * w * wr + we
    # Construct disjoint pairwise sums mod n:
    # Put x = {0, 1, ..., 65}, r2 = {0, 66, 2*66, ..., 74*66} -> x*r2 covers {0 .. 4949} with ZERO collisions!
    # Put y = {0, 1, ..., 65}, r1 = {4950, 4950+66, ..., 4950+74*66} -> y*r1 covers {4950 .. 9899} with ZERO collisions!
    # Put e = {9900 .. 9974} -> disjoint from {0 .. 9899}!
    x = list(range(w))
    r2 = [k * w for k in range(wr)]
    y = list(range(w))
    r1 = [w * wr + k * w for k in range(wr)]
    e = list(range(2 * w * wr, 2 * w * wr + we))
    assert len(x) == w and len(y) == w and len(r1) == wr and len(r2) == wr and len(e) == we
    assert max(e) < n
    prod1 = poly_mul_mod_xn_1(x, r2, n)
    prod2 = poly_mul_mod_xn_1(y, r1, n)
    err = bytearray(n)
    for i in range(n):
        err[i] = prod1[i] ^ prod2[i]
    for idx in e:
        err[idx] ^= 1
    wt = sum(err)
    print(f"[Sharpness Test on NIST HQC-128 (n={n}, w={w}, wr={wr}, we={we})]")
    print(f"  Constructed valid (x, y, r1, r2, e) achieves wt(e') = {wt} == W_det = {W_det} ({wt/n:.4%} > 50%!)")
    assert wt == W_det
    failed_blocks = sum(1 for b in range(46) if rm_block_fails(err, b * 384, 3))
    print(f"  Failed RM(1,7)^3 blocks: {failed_blocks}/46 (RS threshold delta=15) -> DECODING {'FAILS' if failed_blocks > 15 else 'SUCCEEDS'}")


def test_weak_key_raw_vs_pi(trials: int = 500):
    rng = random.Random(20261208)
    n, w, wr, we = 17669, 66, 75, 75
    n1, delta, m = 46, 15, 3

    # Weak key 1: stride-128 aligned (kills m=3 repetition diversity!)
    x_stride = [(128 * i) % n for i in range(w)]
    y_stride = [(128 * i) % n for i in range(w)]

    # Weak key 2: tight contiguous burst {0..65} (concentrates block correlations!)
    x_burst = list(range(w))
    y_burst = list(range(w))

    # Control: typical random key
    x_rand = rng.sample(range(n), w)
    y_rand = rng.sample(range(n), w)

    print(f"\n[Weak-Key Simulation on Official NIST HQC-128 (n={n}, m={m}, n1={n1}, delta={delta}, {trials} honest random (r1,r2,e) trials)]")
    for label, xk, yk in [
        ("Stride-128 weak key (x_i = y_i = 128*i)", x_stride, y_stride),
        ("Contiguous-burst key (x_i = y_i = i)", x_burst, y_burst),
        ("Typical random key", x_rand, y_rand),
    ]:
        raw_rs_fails = 0
        raw_blk_fails_sum = 0
        raw_max_blk = 0
        pi_blk_fails_sum = 0
        pi_rs_fails = 0
        wt_sum = 0
        for _ in range(trials):
            r1 = rng.sample(range(n), wr)
            r2 = rng.sample(range(n), wr)
            e = rng.sample(range(n), we)
            p1 = poly_mul_mod_xn_1(xk, r2, n)
            p2 = poly_mul_mod_xn_1(yk, r1, n)
            err = bytearray(n)
            for idx in range(n):
                err[idx] = p1[idx] ^ p2[idx]
            for idx in e:
                err[idx] ^= 1
            wt_sum += sum(err)
            fb = sum(1 for b in range(n1) if rm_block_fails(err, b * 384, m))
            raw_blk_fails_sum += fb
            if fb > raw_max_blk:
                raw_max_blk = fb
            if fb > delta:
                raw_rs_fails += 1
            # Now apply a random permutation pi to THE EXACT SAME error vector err:
            perm = list(err)
            rng.shuffle(perm)
            perm_ba = bytearray(perm)
            fb_pi = sum(1 for b in range(n1) if rm_block_fails(perm_ba, b * 384, m))
            pi_blk_fails_sum += fb_pi
            if fb_pi > delta:
                pi_rs_fails += 1
        print(f"  {label}:")
        print(f"    avg wt(e')={wt_sum/trials:.1f} ({wt_sum/trials/n:.4f}*n)")
        print(f"    RAW HQC-128: avg failed blocks = {raw_blk_fails_sum/trials:.3f}/46 (max={raw_max_blk}), "
              f"EMPIRICAL DFR = {raw_rs_fails}/{trials} ({raw_rs_fails/trials:.4%})")
        print(f"    WITH pi    : avg failed blocks = {pi_blk_fails_sum/trials:.3f}/46, "
              f"EMPIRICAL DFR = {pi_rs_fails}/{trials} ({pi_rs_fails/trials:.4%})")


if __name__ == "__main__":
    test_sharpness_W_det()
    test_weak_key_raw_vs_pi(trials=400)
