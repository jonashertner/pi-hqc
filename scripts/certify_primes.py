#!/usr/bin/env python3
"""
Lucas Primality & Primitive-Root-2 Certificate Generator and Verifier for pi-HQC.

For each prime n (both canonical pi-HQC-128/192/256 winners and CompactPK alternatives):
1. Computes complete prime factorization of n - 1 = prod q_i^{e_i}.
2. Verifies Lucas primality criterion with base a = 2 (which SIMULTANEOUSLY proves
   BOTH Nat.Prime n AND orderOf (2 : ZMod n) = n - 1!!):
     - 2^(n - 1) == 1 (mod n)
     - For every prime q | (n - 1): 2^((n - 1) / q) != 1 (mod n)
3. Recursively builds a complete Pratt / Lucas primality certificate tree for EVERY
   prime factor q > 2 (finding the smallest primitive root witness a_q for each q,
   and recursing on prime factors of q - 1 down to base prime 2!).
4. Outputs clean Lean 4 ready witness tables and verifies every single congruence
   independently with exact Python integer arithmetic.
"""


def factorize(m: int) -> list:
    """Return sorted list of (prime, exponent) pairs for m >= 1."""
    res = []
    d = 2
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            res.append((d, e))
        d += 1 if d == 2 else 2
    if m > 1:
        res.append((m, 1))
    return res


def find_lucas_witness(p: int, prefer_base: int | None = None) -> tuple:
    """
    Find a primitive root a mod p (preferring prefer_base if valid) and verify
    the Lucas criterion:
      a^(p-1) == 1 (mod p), and for all prime q | (p-1), a^((p-1)/q) != 1 (mod p).
    Returns (a, factors_of_p_minus_1, checks_list).
    """
    assert p >= 2
    if p == 2:
        return (1, [], [])
    phi = p - 1
    facs = factorize(phi)
    candidates = ([prefer_base] if prefer_base is not None else []) + list(range(2, p))
    for a in candidates:
        if pow(a, phi, p) != 1:
            continue
        checks = []
        ok = True
        for q, _ in facs:
            exp = phi // q
            rem = pow(a, exp, p)
            if rem == 1:
                ok = False
                break
            checks.append((q, exp, rem))
        if ok:
            return (a, facs, checks)
    raise ValueError(f"{p} is NOT prime (no Lucas primitive-root witness exists)!")


def build_pratt_tree(p: int, prefer_base: int | None = None, memo: dict | None = None) -> dict:
    """Recursively build and independently verify a complete Pratt/Lucas certificate tree for p."""
    if memo is None:
        memo = {}
    if p in memo and prefer_base is None:
        return memo[p]
    if p == 2:
        cert = {"p": 2, "base_case": True}
        memo[2] = cert
        return cert
    a, facs, checks = find_lucas_witness(p, prefer_base=prefer_base)
    # Independent arithmetic verification of factorization and congruences:
    prod = 1
    for q, e in facs:
        prod *= q ** e
    assert prod == p - 1, f"Factorization mismatch for {p - 1}"
    assert pow(a, p - 1, p) == 1, f"Fermat check failed for a={a}, p={p}"
    for q, exp, rem in checks:
        assert q * exp == p - 1
        assert pow(a, exp, p) == rem
        assert 1 < rem < p
    children = {q: build_pratt_tree(q, memo=memo) for q, _ in facs}
    cert = {
        "p": p,
        "witness_a": a,
        "p_minus_1": p - 1,
        "factors": facs,
        "checks": checks,
        "children": children,
    }
    memo[p] = cert
    return cert


def print_cert_tree(cert: dict, indent: int = 0, printed: set | None = None):
    if printed is None:
        printed = set()
    pad = "  " * indent
    p = cert["p"]
    if p == 2:
        print(f"{pad}- Prime 2 (base case)")
        return
    fac_str = " * ".join(f"{q}^{e}" if e > 1 else f"{q}" for q, e in cert["factors"])
    a = cert["witness_a"]
    print(f"{pad}- Prime {p}: witness a = {a}, {p} - 1 = {cert['p_minus_1']} = {fac_str}, "
          f"{a}^{cert['p_minus_1']} mod {p} = 1")
    for q, exp, rem in cert["checks"]:
        print(f"{pad}    q = {q:4d}: {a}^{exp:5d} mod {p} = {rem:5d} (!= 1)")
    for q, _ in cert["factors"]:
        if q == 2:
            continue
        if q not in printed:
            printed.add(q)
            print_cert_tree(cert["children"][q], indent + 1, printed)


def verify_order_2_exact(n: int) -> None:
    """
    Independent double-check: verifies ord_n(2) == n - 1 directly by computing
    all powers 2^k mod n for k = 1 .. n - 1 and asserting first hit of 1 is at n - 1!
    """
    val = 1
    for k in range(1, n):
        val = (val * 2) % n
        if val == 1:
            assert k == n - 1, f"ord_{n}(2) = {k} != {n - 1}!"
            return
    raise AssertionError(f"2^(n-1) != 1 mod {n}")


def main():
    canonical = [
        ("pi-HQC-128 (Canonical)", 26947),
        ("pi-HQC-192 (Canonical)", 59083),
        ("pi-HQC-256 (Canonical)", 98869),
    ]
    compact_pk = [
        ("pi-HQC-128-CompactPK", 25037),
        ("pi-HQC-192-CompactPK", 53653),
        ("pi-HQC-256-CompactPK", 89101),
    ]

    print("=" * 90)
    print("COMPLETE LUCAS PRIMALITY & PRIMITIVE-ROOT-2 CERTIFICATES FOR pi-HQC")
    print("=" * 90)
    for group_name, group in [("CANONICAL PARAMETER SETS", canonical), ("COMPACT-PK ALTERNATIVES", compact_pk)]:
        print(f"\n### {group_name} ###")
        for label, n in group:
            print(f"\n[{label}: n = {n}]")
            cert = build_pratt_tree(n, prefer_base=2)
            assert cert["witness_a"] == 2, f"2 is NOT a primitive root mod {n}!"
            # Also brute-force check exact multiplicative order of 2 mod n!
            verify_order_2_exact(n)
            print(f"  VERIFIED: Nat.Prime {n} AND orderOf (2 : ZMod {n}) = {n - 1} (brute-force + Lucas exact match!)")
            print(f"  Quadratic non-residue check: {n} mod 8 = {n % 8} (in {{3, 5}})")
            print_cert_tree(cert, indent=1)

    print("\n" + "=" * 90)
    print("LEAN 4 READY WITNESS SUMMARY (ZERO-SORRY LUCAS + PRIMITIVE ROOT 2)")
    print("=" * 90)
    for label, n in canonical + compact_pk:
        cert = build_pratt_tree(n, prefer_base=2)
        q_list = [q for q, _ in cert["factors"]]
        exp_rem = [(q, exp, rem) for q, exp, rem in cert["checks"]]
        print(f"  {label:24s}: n = {n:5d}, prime_factors(n-1) = {q_list}, checks = {exp_rem}")


if __name__ == "__main__":
    main()
