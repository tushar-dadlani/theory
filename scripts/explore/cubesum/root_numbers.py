"""F3 numerics: conductor and root number of x^3 + y^3 = N for every cube-free N, in closed form.

Closed form (the finite-adelic product formula of BSDAdelSextic*/BSDAdelCubeAll*, evaluated):
write N = 2^a 3^j m, gcd(m, 6) = 1, a, j <= 2, t = prod_{l | m} l (the tame conductor), and

    b = 0, 2, 1          for j = 0, 1, 2          (v_3 class of D = -432 N^2 mod 3, reduced by 3^6)
    c = e9(4^a m^2) mod 3                         (e9(+-1) = 0, e9(+-2) = 1, e9(+-4) = 2)
    s3 = (1 if c = 0 else -1) if b = 0, -1 if b = 1, +1 if b = 2
    eps(N) = s3 * chi_{-3}(2^{[a > 0]} t),        chi_{-3}(n) = +1 if n = 1 (mod 3), -1 if n = 2
    cond(N) = 4^{[a > 0]} * (1 if (b, c) = (0, 2) else 3) * (3^{1 if b = 0 else 2} t)^2

Checked against (1) the known prime table (cond 9p^2 for p = 2, 7 mod 9 else 27p^2;
eps = +1 for p = 1, 2, 5 mod 9, -1 for p = 4, 7, 8), (2) the numerical functional equation
(cslib.conductor_root, an from the minimal model) for every cube-free N <= NNUM, and (3) optionally
the Lean evaluation of the local-data expressions (s3X * lam3X(t) * lamTm(f3X), resp. the D-route
expression), lines "N route D eps_re eps_im cond" from a `#eval` dump given as argv[2].

Run: python3 -I root_numbers.py [NNUM] [lean_dump]
"""
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cslib import conductor_root, cubefree  # noqa: E402


def e9(n):
    r = n % 9
    if r in (1, 8):
        return 0
    if r in (2, 7):
        return 1
    if r in (4, 5):
        return 2
    return 0


def split(N):
    a = j = 0
    while N % 2 == 0:
        N //= 2
        a += 1
    while N % 3 == 0:
        N //= 3
        j += 1
    return a, j, N


def tame(m):
    t, q = 1, 5
    while m > 1:
        if q * q > m:
            t *= m
            break
        if m % q == 0:
            t *= q
            while m % q == 0:
                m //= q
        q += 2
    return t


def chi3(n):
    return 1 if n % 3 == 1 else -1


def closed(N):
    a, j, m = split(N)
    t = tame(m)
    b = {0: 0, 1: 2, 2: 1}[j]
    c = e9(4 ** a * m * m) % 3
    s3 = (1 if c == 0 else -1) if b == 0 else (-1 if b == 1 else 1)
    eps = s3 * chi3((2 if a > 0 else 1) * t)
    Q = 3 ** (1 if b == 0 else 2) * t
    cond = (4 if a > 0 else 1) * (1 if (b, c) == (0, 2) else 3) * Q * Q
    return cond, eps


def is_cubefree(n):
    return cubefree(n) == (n, 1)


def isprime(n):
    if n < 2:
        return False
    q = 2
    while q * q <= n:
        if n % q == 0:
            return False
        q += 1
    return True


def main():
    nnum = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    lean = {}
    if len(sys.argv) > 2:
        for line in open(sys.argv[2]):
            w = line.split()
            if len(w) >= 6 and w[0].isdigit():
                lean[int(w[0])] = (int(w[5]), int(w[3]), int(w[4]))
    bad = 0
    # (1) prime table
    for p in range(5, 2000):
        if isprime(p):
            cond, eps = closed(p)
            kc = 9 * p * p if p % 9 in (2, 7) else 27 * p * p
            ke = 1 if p % 9 in (1, 2, 5) else -1
            if (cond, eps) != (kc, ke):
                print("PRIME MISMATCH", p, cond, eps, kc, ke)
                bad += 1
    print("prime table p < 2000: ok" if bad == 0 else "prime table: %d mismatches" % bad)
    # (3) Lean dump
    if lean:
        nb = 0
        for N, (lc, er, ei) in sorted(lean.items()):
            cond, eps = closed(N)
            if (lc, er, ei) != (cond, eps, 0):
                print("LEAN MISMATCH", N, (lc, er, ei), (cond, eps))
                nb += 1
        print("Lean dump: %d values, %d mismatches" % (len(lean), nb))
        bad += nb
    # (2) numerical FE
    nb = 0
    cnt = 0
    for N in range(1, nnum + 1):
        if not is_cubefree(N):
            continue
        cond, eps = closed(N)
        C, e, d, _ = conductor_root(N)
        cnt += 1
        tag = "ok" if (C, e) == (cond, eps) else "MISMATCH"
        if tag != "ok":
            nb += 1
        print("N=%4d  closed (%8d, %+d)  numeric (%s, %s, defect %.1e)  %s" % (N, cond, eps, C, e, d or 0, tag))
    print("numerical FE: %d cube-free N <= %d, %d mismatches" % (cnt, nnum, nb))
    bad += nb
    print("TOTAL MISMATCHES", bad)


if __name__ == "__main__":
    main()
