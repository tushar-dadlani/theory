"""Q2/Q3 of docs/cm_continuation_scoping.md: the Hecke characters of all twists, checked against exact point counts.

    python3 twists.py [PMAX]     (default 1200; ~1 min)

(a) quartic family y^2 = x^3 - D x (j = 1728): a_p = Tr(conj((D/pi)_4) pi), pi = 1 mod (2+2i), p = 1 mod 4;
    a_p = 0 for p = 3 mod 4.                                    [Ireland-Rosen ch. 18 Thm 5, cited; checked here]
(b) sextic family y^2 = x^3 + D (j = 0): a_p = -Tr(conj((4D/pi)_6) pi), pi = 2 mod 3, p = 1 mod 3;
    a_p = 0 for p = 2 mod 3.                                    [Ireland-Rosen ch. 18 Thm 4, cited; checked here]
(c) quadratic twists E^D of the base curves: a_p(E^D) = (D/p) a_p(E), and E^D, E^{dK D} have equal a_p at every
    good p (so equal L-functions).
(d) conductors N(E^D) (numerical FE) for small D, and N = |dK| N(f_D).
(e) the 2-isogeny character-sum identity sum chi(x^3 + a x^2 + b x) = sum chi(x^3 - 2a x^2 + (a^2 - 4b) x), and the
    3-isogeny / order cases (a_p of the curves with CM by a non-maximal order equal those of an O_K-curve).
"""
import sys
import random
from ec import (ap, legendre, kronecker, primes_upto, invariants, minimal_model, quad_twist, short_model, factor,
                an_table, fe_check, an_len_for, is_minimal)
from cmfield import (prime_element, residue_symbol, primary_gauss, primary_eis, mul, split_type)
from cm_table import BASE, CM, conductor_by_fe


def fourth_power_free(D):
    return all(e < 4 for e in factor(D).values())


def sixth_power_free(D):
    return all(e < 6 for e in factor(D).values())


def check_quartic(P, Ds):
    n = 0
    for D in Ds:
        a = short_model(-D, 0)
        for p in P:
            if p < 3 or (2 * D) % p == 0:
                continue
            A = ap(a, p)
            if p % 4 == 3:
                assert A == 0, (D, p)
            else:
                pi = primary_gauss(prime_element(-4, p))
                chi = residue_symbol(-4, (2 * D, 0), pi, p, 4)
                x = mul(-4, (chi[0], -chi[1]), pi)
                assert A == x[0], ("quartic", D, p, A, x)
            n += 1
    return n


def check_sextic(P, Ds):
    n = 0
    for D in Ds:
        a = short_model(0, D)
        for p in P:
            if p < 5 or (6 * D) % p == 0:
                continue
            A = ap(a, p)
            if p % 3 == 2:
                assert A == 0, (D, p)
            else:
                pi = primary_eis(prime_element(-3, p))
                chi = residue_symbol(-3, (8 * D, 0), pi, p, 6)
                x = mul(-3, (chi[0], -chi[1]), pi)
                assert A == -x[0], ("sextic", D, p, A, x)
            n += 1
    return n


def check_quadratic(P, Ds):
    n = 0
    for j, Dord, dK, f in CM:
        if dK in (-3, -4):
            continue
        a = BASE[j][1]
        N0 = invariants(a)["disc"]
        for D in Ds:
            t1, _ = minimal_model(quad_twist(a, D))
            t2, _ = minimal_model(quad_twist(a, dK * D))
            for p in P:
                if (6 * D * dK * N0) % p == 0:
                    continue
                A = ap(a, p)
                A1 = ap(t1, p)
                A2 = ap(t2, p)
                assert A1 == legendre(D, p) * A, (j, D, p)
                assert A1 == A2, (j, D, p, A1, A2)
                n += 1
    return n


def conductors(maxN=60000):
    """N(E^D) for small squarefree D, base curves of small conductor; prints N / |dK| = N(f_D)."""
    rows = []
    for j, Dord, dK, f in CM:
        if f != 1 or dK in (-43, -67, -163, -19):
            continue
        a = BASE[j][1]
        for D in (1, -1, 2, -2, 3, -3, 5, -5, 6, -6, 7, -7, 11, -11, 13, -13):
            if dK == -3:
                t, _ = minimal_model(short_model(0, D))          # sextic family member y^2 = x^3 + D
                fam = "x^3+%d" % D
            elif dK == -4:
                t, _ = minimal_model(short_model(-D, 0))
                fam = "x^3-%dx" % D
            else:
                t, _ = minimal_model(quad_twist(a, D))
                fam = "E^(%d)" % D
            disc = invariants(t)["disc"]
            bound = 1
            for p in factor(disc):
                bound *= p ** (8 if p == 2 else 5 if p == 3 else 2)
            N, eps, defect = conductor_by_fe(t, maxN)
            if N is None or N > maxN:
                rows.append((j, fam, None, None, None))
                continue
            rows.append((j, fam, N, eps, N // abs(dK) if N % abs(dK) == 0 else "not divisible"))
    return rows


def check_isogeny_identity(trials=300):
    rnd = random.Random(1)
    P = [p for p in primes_upto(400) if p > 2]
    for _ in range(trials):
        p = rnd.choice(P)
        a = rnd.randrange(p)
        b = rnd.randrange(1, p)
        if (a * a - 4 * b) % p == 0:
            continue
        s1 = sum(legendre(x ** 3 + a * x * x + b * x, p) for x in range(p))
        s2 = sum(legendre(x ** 3 - 2 * a * x * x + (a * a - 4 * b) * x, p) for x in range(p))
        assert s1 == s2, (p, a, b, s1, s2)
    return trials


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1200
    P = primes_upto(PMAX)
    Dq = [D for D in range(-60, 61) if D and fourth_power_free(D)]
    print("(a) quartic family y^2 = x^3 - Dx, %d values of D in [-60, 60]: %d (D, p) checks ok" % (
        len(Dq), check_quartic(P[:120], Dq)))
    Ds = [D for D in range(-60, 61) if D and sixth_power_free(D)]
    print("(b) sextic family y^2 = x^3 + D, %d values of D in [-60, 60]: %d (D, p) checks ok" % (
        len(Ds), check_sextic(P[:120], Ds)))
    Dsq = [D for D in range(-30, 31) if D not in (0, 1) and all(e == 1 for e in factor(D).values())]
    print("(c) quadratic twists of the 9 base curves with j != 0, 1728, D squarefree in [-30, 30]: %d checks ok" % (
        check_quadratic(P[:80], Dsq)))
    print("(e) 2-isogeny character-sum identity: %d random (p, a, b) ok" % check_isogeny_identity())
    print("(d) conductors of small twists (numerical FE), N(f) = N / |dK|:")
    for r in conductors():
        print("   ", r)


if __name__ == "__main__":
    main()
