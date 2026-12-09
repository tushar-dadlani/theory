"""Finite-field certificate for S_p = 0 (docs/rvz_scoping.md, section 4, route T).

    python3 -I rvz_modl_cert.py [PMAX] [NPRIMES]      (default 500, 3; ~1 min)

Identity (verified numerically in rvz_reproduce.py):
    S_p = 2 T_p / (3 p^{2/3}),   T_p = sum_{x in (O/p)^*} chi(x) / (X(x . P_1) - 12),
where P_1 is the image of Omega_1/p on E_1 : Y^2 = X^3 - 432 (X = 4 wp_O(z)/Omega_1^2), O acts by CM
([omega](X, Y) = (omega X, Y)), and (12, -36) is the real 3-torsion point.  Hence T_p^3 = (27/8) p^2 S_p^3 in Q.

For a prime pi = 1 + 3 p beta of O (l = N(pi) prime) the Frobenius of E_1 mod (pi) is [pi] = [1] on E[3p],
so E[p] lies in E_1(F_l).  Reducing T_p modulo (pi) (omega -> omega~, the root of x^2 + x + 1 with
pi(omega~) = 0 mod l) gives
    T~ = sum_{a, b mod p} chi(a + b omega)~ / (X([a] P + [b] [omega] P) - 12)  in F_l
for ANY O/p-generator P of E[p] (changing P multiplies T~ by a cube root of unity).
This script checks, for every prime p = 1 (mod 9) below PMAX,
  * T~ = 0 in F_l for the S_p = 0 primes, for NPRIMES different l;
  * T~^3 = (27/8) p^2 S_p^3 (mod l) with S_p in {1, 4} (from the L-value) at the other primes, a check of the whole
    chain (analytic identity, CM normalisation, lambda-integrality away from 6p).
It also reports the companion sum with chi-bar (the E_{p^2} side).
"""
import sys
import os
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rvzlib import chi_table, cube_root_unity, primes_upto, L_central, OMEGA1  # noqa: E402


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def split_primes(p, count, start=1):
    """pi = 1 + 3p(b1 + b2 omega), l = N(pi) prime; returns [(l, A, B)] with pi = A + B omega."""
    out = []
    r = start
    while len(out) < count:
        for b1 in range(-r, r + 1):
            for b2 in range(-r, r + 1):
                if max(abs(b1), abs(b2)) != r:
                    continue
                A, B = 1 + 3 * p * b1, 3 * p * b2
                l = A * A - A * B + B * B
                if is_prime(l) and p * p * 9 * (b1 * b1 - b1 * b2 + b2 * b2) % (p ** 3) != 0:
                    if all(l != o[0] for o in out):
                        out.append((l, A, B))
        r += 1
    return out[:count]


# ---------------------------------------------------------------- curve arithmetic over F_l (affine, None = O)

def ec_add(P, Q, l):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % l == 0:
            return None
        lam = 3 * x1 * x1 * pow(2 * y1, l - 2, l) % l
    else:
        lam = (y2 - y1) * pow(x2 - x1, l - 2, l) % l
    x3 = (lam * lam - x1 - x2) % l
    return (x3, (lam * (x1 - x3) - y1) % l)


def ec_mul(k, P, l):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, l)
        P = ec_add(P, P, l)
        k >>= 1
    return R


def sqrt_mod(a, l):
    """Tonelli-Shanks."""
    a %= l
    if a == 0:
        return 0
    if pow(a, (l - 1) // 2, l) != 1:
        return None
    q, s = l - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (l - 1) // 2, l) != l - 1:
        z += 1
    m, c, t, r = s, pow(z, q, l), pow(a, q, l), pow(a, (q + 1) // 2, l)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % l
            i += 1
        b = pow(c, 1 << (m - i - 1), l)
        m, c, t, r = i, b * b % l, t * b * b % l, r * b % l
    return r


def torsion_basis(p, l, A, B):
    """omega~ and an O/p-generator P of E_1[p] over F_l."""
    # omega~ : root of x^2 + x + 1 with A + B omega~ = 0 (mod l)
    s = sqrt_mod(-3, l)
    om = None
    for w in ((-1 + s) * pow(2, l - 2, l) % l, (-1 - s) * pow(2, l - 2, l) % l):
        if (A + B * w) % l == 0:
            om = w
    assert om is not None
    order = (A - 1) ** 2 - (A - 1) * B + B * B          # N(pi - 1) = #E_1(F_l)
    w0 = cube_root_unity(p)
    x = 2
    while True:
        x += 1
        y = sqrt_mod(x ** 3 - 432, l)
        if y is None:
            continue
        R = (x, y)
        assert ec_mul(order, R, l) is None, "group order mismatch"
        P = ec_mul(order // (p * p), R, l)
        if P is None or ec_mul(p, P, l) is not None:
            continue
        Pw = (om * P[0] % l, P[1])                     # [omega] P
        if ec_mul(w0, P, l) == Pw or ec_mul(w0 * w0 % p, P, l) == Pw:
            continue                                   # eigenvector (in ker pi or ker pi-bar)
        return om, P, Pw


def T_mod_l(p, l, A, B, chi):
    om, P, Pw = torsion_basis(p, l, A, B)
    mult = [None]
    for _ in range(p - 1):
        mult.append(ec_add(mult[-1], P, l))
    multw = [None]
    for _ in range(p - 1):
        multw.append(ec_add(multw[-1], Pw, l))
    omp = [1, om, om * om % l]
    T, Tbar = 0, 0
    for (a, b), j in chi.items():
        Q = ec_add(mult[a], multw[b], l)
        inv = pow(Q[0] - 12, l - 2, l)
        T += omp[j] * inv
        Tbar += omp[(-j) % 3] * inv
    return T % l, Tbar % l


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 500
    NPR = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    print("p     S_p   l (pi = 1 + 3p beta)        T~ (mod l)          check")
    for p in primes_upto(PMAX):
        if p % 9 != 1:
            continue
        t0 = time.time()
        S = round(L_central(p, 27 * p * p) * p ** (1 / 3) / (9 * OMEGA1))
        chi = chi_table(p)
        for (l, A, B) in split_primes(p, NPR):
            T, Tb = T_mod_l(p, l, A, B, chi)
            rhs = 27 * p * p * S ** 3 * pow(8, l - 2, l) % l
            ok = (pow(T, 3, l) == rhs)
            print("%-5d %-5d %-26d %-20d %s%s" % (p, S, l, T, "T^3 = 27p^2 S^3/8 ok" if ok else "MISMATCH",
                                                 "   [chi-bar sum %s]" % ("0" if Tb == 0 else "nonzero")))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
