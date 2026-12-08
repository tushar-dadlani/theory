"""Q2 supplement: probe of the Rodriguez Villegas-Zagier criterion for p = 1 (mod 9).

    python3 -I family.py 2000 && python3 -I rvz_probe.py      (needs family.json from family.py; ~1 min)

Polynomials (recursion as recalled from Rodriguez Villegas-Zagier, "Which primes are sums of two cubes?",
1995 -- the recursion is *recalled, not copied*; treat it as a conjecture tested here):
    f_0 = 1,  f_{n+1}(x) = -(1 - 8x^3) f_n'(x) - (16n + 3) x^2 f_n(x) - 4n(2n - 1) x f_{n-1}(x).
Test: for every prime p = 1 (mod 9) below 2000, with t_p = sqrt(L(E_p,1)/(9 Omega_p)) from family.py,
    f_{(p-1)/3}(0) = 0 (mod p)   <=>   t_p = 0   <=>   L(E_p, 1) = 0.
Also tries normalisations f_{(p-1)/3}(0) = +-c(p) t_p (mod p) for c(p) in a small family
(factorials, binomials, L^i M^j 2^a 3^b with 4p = L^2 + 27 M^2); none fits, so the exact RVZ identity
for S_p is not reproduced here.
"""
import json
import os
from math import isqrt, factorial


def f_at0(nmax, p):
    f = [[1]]
    for n in range(nmax):
        cur = f[-1]
        d = [(i * cur[i]) % p for i in range(1, len(cur))] or [0]
        new = [0] * (len(cur) + 3)
        for i, c in enumerate(d):
            new[i] -= c
            new[i + 3] += 8 * c
        for i, c in enumerate(cur):
            new[i + 2] -= (16 * n + 3) * c
        if n > 0:
            for i, c in enumerate(f[-2]):
                new[i + 1] -= 4 * n * (2 * n - 1) * c
        f.append([c % p for c in new])
        if len(f) > 2:
            f[-3] = None
    return f[nmax][0]


def LM(p):
    for M in range(1, isqrt(4 * p // 27) + 1):
        L2 = 4 * p - 27 * M * M
        L = isqrt(L2)
        if L * L == L2:
            return L, M


def main():
    rows = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "family.json")))
    R = [r for r in rows if r["cls"] == 1]
    agree, bad, data = 0, [], []
    for r in R:
        p = r["p"]
        assert r["r_int"] % 9 == 0 and isqrt(r["r_int"] // 9) ** 2 == r["r_int"] // 9
        t = isqrt(r["r_int"] // 9)
        a = f_at0((p - 1) // 3, p)
        if (a == 0) == (t == 0):
            agree += 1
        else:
            bad.append(p)
        if t:
            data.append((p, t, a))
    print("p = 1 mod 9, p < 2000: %d primes, L(1)/Omega = 9 t^2 with t in %s" % (
        len(R), sorted(set(isqrt(r["r_int"] // 9) for r in R))))
    print("f_{(p-1)/3}(0) = 0 mod p  <=>  L(E_p,1) = 0:  %d agree (%d zeros), disagree at %s" % (
        agree, sum(1 for r in R if r["r_int"] == 0), bad or "none"))
    good = None
    for p, t, a in data:
        n = (p - 1) // 3
        L, M = LM(p)
        base = {"1": 1, "n!": factorial(n), "(2n)!": factorial(2 * n), "C(2n,n)": factorial(2 * n) // factorial(n) ** 2}
        s = set()
        for k, v in base.items():
            for i in range(-2, 3):
                for j in range(-2, 3):
                    for e2 in range(-4, 5):
                        for e3 in range(-6, 7):
                            c = v * pow(L, i, p) * pow(M, j, p) * pow(2, e2, p) * pow(3, e3, p) % p
                            if (a - c * t) % p == 0 or (a + c * t) % p == 0:
                                s.add((k, i, j, e2, e3))
        good = s if good is None else good & s
    print("normalisations f(0) = +-c(p) t valid on all %d nonzero cases: %s" % (len(data), sorted(good) or "none"))


if __name__ == "__main__":
    main()
