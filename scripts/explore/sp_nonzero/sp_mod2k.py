"""2-adic structure of Birch's sum S_p for primes p = 1 (mod 8)  (docs/sp_nonzero_scoping.md, section 2).

S_p = sum_{0<a<p} (a/p) kappa(4a/p), the same recursion as Lean K41.S / scripts/explore/arith.py (re-implemented
here with a per-prime residue table, about 4x faster).  Tunnell's identity is NOT assumed: c = (2B - A)/2 is
computed independently from ternary theta counts and only compared.

Checks, over all primes p = 1 (mod 8) below N:
  (F1)  Im S_p = 0                                     [proved: HeckeC3Cx.S_im_zero]
  (F2)  16 | S_p                                        [proved: sixteen_dvd_birch_uncond]
  (F3)  family (p != x^2+32y^2):  S_p = 16 (mod 32)    [target]
  (F4)  family:  S_p = 16 (mod 128)  and  S_p/16 is an odd perfect square
  (F5)  e = 1 (p = x^2+32y^2):  S_p = 0 (mod 64)       (so S_p mod 32 = 16(1-e) exactly)
  (F6)  delta(p) = 1  <=>  family  (Barrucand-Cohn / zhao_iff in another guise)
  (T)   S_p = c^2                                       [Tunnell, compared, not assumed]
  (M16) S_p = (h + 8(1 - q4))^2 (mod 128)              [conjectures.md M16, h = h(-4p)]
Then a functional-dependence search: is sqrt(S_p/16) mod 8 (family) a function of small residue features?

Usage: python3 -I sp_mod2k.py [N=20000]     (N = 20000: about 2-4 minutes, one core, < 100 MB)
"""
import os
import sys
from itertools import combinations
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "c3prime"))
from c3lib import primes_upto, theta_diag, classno_4N_mod8_1, is_x2_plus_ky2, two_squares, delta  # noqa: E402

IP = [(1, 0), (0, 1), (-1, 0), (0, -1)]


def kap(p, q):
    """kappa(p/q) in Z[i] as a pair; identical to arith.kap."""
    k = (2 * p + q) // (2 * q)
    r = p - k * q
    u = IP[k % 4]
    if r == 0:
        return u
    z = kap(-q, 2 * r) if r > 0 else kap(q, -2 * r)
    a, b = 1 - z[0], -z[1]
    return (u[0] * a - u[1] * b, u[0] * b + u[1] * a)


def birch(p):
    qr = bytearray(p)
    for x in range(1, (p + 1) // 2):
        qr[x * x % p] = 1
    re = im = 0
    for a in range(1, p):
        c = kap(4 * a, p)
        if qr[a]:
            re += c[0]; im += c[1]
        else:
            re -= c[0]; im -= c[1]
    return re, im


def v2(n):
    if n == 0:
        return 99
    k = 0
    while n % 2 == 0:
        n //= 2; k += 1
    return k


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    A = theta_diag([1, 2, 8], N)
    B = theta_diag([1, 2, 32], N)
    H = classno_4N_mod8_1(N)
    rows = []
    for p in primes_upto(N):
        if p % 8 != 1:
            continue
        re, im = birch(p)
        a0, b0 = two_squares(p)          # a0 odd, b0 even
        e = 1 if is_x2_plus_ky2(p, 32) else 0
        q4 = 1 if is_x2_plus_ky2(p, 64) else 0
        c = (2 * B[p] - A[p]) // 2
        rows.append(dict(p=p, re=re, im=im, e=e, q4=q4, d=delta(p), h=H[p], c=c, a0=a0, b0=b0))
    fam = [r for r in rows if r["e"] == 0]
    e1 = [r for r in rows if r["e"] == 1]
    print(f"primes p = 1 (8) below {N}: {len(rows)};  family (p != x^2+32y^2): {len(fam)};  e = 1: {len(e1)}")

    def report(name, bad):
        print(f"  {name:58s} failures: {len(bad)} {bad[:6]}")

    report("(F1) Im S_p = 0", [r["p"] for r in rows if r["im"]])
    report("(F2) 16 | S_p", [r["p"] for r in rows if r["re"] % 16])
    report("(F3) family: S_p = 16 mod 32", [r["p"] for r in fam if r["re"] % 32 != 16])
    report("(F4) family: S_p = 16 mod 128", [r["p"] for r in fam if r["re"] % 128 != 16])
    sq = lambda n: n >= 0 and isqrt(n) ** 2 == n
    report("(F4') family: S_p/16 odd square", [r["p"] for r in fam if not (sq(r["re"] // 16) and (r["re"] // 16) % 2)])
    report("(F5) e=1: S_p = 0 mod 64", [r["p"] for r in e1 if r["re"] % 64])
    report("(F6) delta(p)=1 <=> e=0", [r["p"] for r in rows if r["d"] != 1 - r["e"]])
    report("(T) S_p = c^2 (Tunnell, compared)", [r["p"] for r in rows if r["re"] != r["c"] ** 2])
    report("(M16) S_p = (h+8(1-q4))^2 mod 128", [r["p"] for r in rows if (r["re"] - (r["h"] + 8 * (1 - r["q4"])) ** 2) % 128])

    # valuation histograms
    from collections import Counter
    print("  v2(S_p), family:", sorted(Counter(v2(r["re"]) for r in fam).items()))
    print("  v2(S_p), e = 1 :", sorted(Counter(v2(r["re"]) for r in e1).items()), " (99 = S_p = 0)")
    print("  S_p/16 values, family (smallest 12 distinct):", sorted(set(r["re"] // 16 for r in fam))[:12])
    print("  S_p mod 256, family:", sorted(Counter(r["re"] % 256 for r in fam).items()))

    # functional dependence search for t = sqrt(S_p/16) mod 8 and for (c/4) mod 8 (signed)
    feats = {
        "p%16": lambda r: r["p"] % 16, "p%32": lambda r: r["p"] % 32, "q4": lambda r: r["q4"],
        "h%16": lambda r: r["h"] % 16, "h%32": lambda r: r["h"] % 32,
        "a0%16": lambda r: r["a0"] % 16, "b0%32": lambda r: r["b0"] % 32,
    }

    def search(target, label):
        found = []
        for k in (1, 2, 3):
            for fs in combinations(feats, k):
                tab, ok = {}, True
                for r in fam:
                    key = tuple(feats[f](r) for f in fs)
                    t = target(r)
                    if tab.setdefault(key, t) != t:
                        ok = False; break
                if ok:
                    found.append(fs)
            if found:
                break
        print(f"  {label}: determined by {found[:6] if found else 'no feature set of size <= 3'}")

    search(lambda r: isqrt(r["re"] // 16) % 8, "sqrt(S_p/16) mod 8")
    search(lambda r: isqrt(r["re"] // 16) % 4, "sqrt(S_p/16) mod 4")
    search(lambda r: (r["c"] // 4) % 8, "signed c/4 mod 8")
    search(lambda r: (r["c"] // 4) % 4, "signed c/4 mod 4")
    search(lambda r: r["re"] % 512, "S_p mod 512")


if __name__ == "__main__":
    main()
