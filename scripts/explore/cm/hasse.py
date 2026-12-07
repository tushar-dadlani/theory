"""The "Hasse-invariant pinning" route of docs/cm_continuation_scoping.md §2.4, checked numerically.

    python3 hasse.py [PMAX]     (default 600; ~5 min, O(p^2 log p) per prime)

For y^2 = f(x), f a monic cubic over Z and p an odd good prime:
  (1)  a_p = A_p (mod p),  A_p := [x^(p-1)] f(x)^((p-1)/2)     (Euler's criterion + sum_x x^k = -[p-1 | k])
  (2)  for p >= 17 the Hasse bound |a_p| <= 2 sqrt p pins a_p as the unique t = A_p (mod p) with |t| <= 2 sqrt p
       (both |a_p|, |Tr psi(p)| <= 2 sqrt p and 4 sqrt p < p).  So a_p = Tr psi((pi)) follows from the CONGRUENCE
       Tr psi((pi)) = A_p (mod p), no point count needed beyond (1) and Hasse (BSDSharp already has Hasse).
  (3)  j = 1728, 0: A_p is ONE binomial coefficient (or 0), the classical Gauss/Jacobi congruences; for the other j,
       A_p is a genuine sum (a truncated 2F1 at a CM value) -- printed: number of nonzero terms of f^m at x^(p-1).
"""
import sys
from math import isqrt
from ec import ap, primes_upto, invariants
from cm_table import BASE, CM


def short_cubic(a):
    """Monic f with y^2 = f(x) isomorphic over Z[1/6] to the model a: f = x^3 - 27 c4 x - 54 c6."""
    I = invariants(a)
    return [-54 * I["c6"], -27 * I["c4"], 0, 1]       # coefficients of 1, x, x^2, x^3


def poly_pow_coeff(f, m, k, p):
    """[x^k] f^m mod p, plus the number of nonzero monomial contributions (multinomial expansion support)."""
    # dynamic programming on the power, truncated at degree k, mod p
    res = [1]
    base = [c % p for c in f]
    e = m
    acc = [1]
    while e:
        if e & 1:
            acc = mulp(acc, base, k, p)
        base = mulp(base, base, k, p)
        e >>= 1
    return acc[k] if k < len(acc) else 0


def mulp(a, b, k, p):
    out = [0] * min(len(a) + len(b) - 1, k + 1)
    for i, x in enumerate(a):
        if x == 0 or i > k:
            continue
        for j, y in enumerate(b):
            if i + j > k:
                break
            out[i + j] = (out[i + j] + x * y) % p
    return out


def terms_at(f, m, k):
    """Number of (i, j, l) with i + j + l = m (powers of the constant, x and x^3 terms; f has no x^2 term) and
    j + 3l = k, with nonzero coefficient pattern -- the length of the sum A_p."""
    c0, c1, c2, c3 = f
    n = 0
    for l in range(0, m + 1):
        j = k - 3 * l
        i = m - j - l
        if j < 0 or i < 0:
            continue
        if (j and c1 == 0) or (i and c0 == 0):
            continue
        n += 1
    return n


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    P = [p for p in primes_upto(PMAX) if p >= 5]
    for j, D, dK, f0 in CM:
        a = BASE[j][1]
        f = short_cubic(a)
        disc = invariants(a)["disc"]
        ok1 = ok2 = 0
        lens = set()
        for p in P:
            if disc % p == 0:
                continue
            m = (p - 1) // 2
            A = poly_pow_coeff(f, m, p - 1, p)
            t = ap(a, p)
            assert (t - A) % p == 0, (j, p)
            ok1 += 1
            if p >= 17:
                r = A % p
                cands = [x for x in (r, r - p) if x * x <= 4 * p]
                assert cands == [t], (j, p, cands, t)
                ok2 += 1
            if p < 200:
                lens.add(terms_at(f, m, p - 1))
        print("j = %-20d (1) ok at %d primes, (2) pinned at %d primes, #terms of A_p for p < 200: %s" % (
            j, ok1, ok2, sorted(lens)))


if __name__ == "__main__":
    main()
