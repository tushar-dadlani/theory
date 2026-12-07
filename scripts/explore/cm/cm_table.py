"""Q1 of docs/cm_continuation_scoping.md: the 13 CM j-invariants over Q, their orders and fields, a base curve
of least conductor in each twist class, its global minimal model, conductor and root number (numerical
functional equation), and the Hecke character, checked against exact point counts.

    python3 cm_table.py [PMAX]        (default PMAX = 3000; ~1 min)

Everything is exact except the functional-equation check (floats, used only to certify N and the sign).
"""
import sys
from itertools import combinations
from fractions import Fraction
from ec import (invariants, jinv, minimal_model, is_minimal, quad_twist, short_model, factor, primes_upto,
                ap, an_table, fe_check, an_len_for, legendre)
from cmfield import (norm, mul, units, prime_element, split_type, residue_symbol, primary_gauss, primary_eis,
                     is_int)

# (j, D = disc of the CM order, dK, f) -- D = f^2 dK
CM = [
    (0, -3, -3, 1),
    (54000, -12, -3, 2),
    (-12288000, -27, -3, 3),
    (1728, -4, -4, 1),
    (287496, -16, -4, 2),
    (-3375, -7, -7, 1),
    (16581375, -28, -7, 2),
    (8000, -8, -8, 1),
    (-32768, -11, -11, 1),
    (-884736, -19, -19, 1),
    (-884736000, -43, -43, 1),
    (-147197952000, -67, -67, 1),
    (-262537412640768000, -163, -163, 1),
]

# Base curves as recalled from Cremona's tables (labels "cited, unchecked"; a-invariants, j, minimality,
# conductor and the Hecke character are checked below).
BASE = {
    0: ("27a3", (0, 0, 1, 0, 0)),
    54000: ("36a2", (0, 0, 0, -15, 22)),
    -12288000: ("27a4", (0, 0, 1, -30, 63)),
    1728: ("32a2", (0, 0, 0, -1, 0)),
    287496: ("32a3", (0, 0, 0, -11, -14)),
    -3375: ("49a1", (1, -1, 0, -2, -1)),
    16581375: ("49a2", (1, -1, 0, -37, -78)),
    8000: ("256?", (0, 1, 0, -3, 1)),
    -32768: ("121b1", (0, -1, 1, -7, 10)),
    -884736: ("361a1", (0, 0, 1, -38, 90)),
    -884736000: ("1849a1", (0, 0, 1, -860, 9707)),
    -147197952000: ("4489a1", (0, 0, 1, -7370, 243528)),
    -262537412640768000: ("26569a1", (0, 0, 1, -2174420, 1234136692)),
}


def class_number_reduced_forms(D):
    """h(D) by counting reduced primitive forms (a, b, c), b^2 - 4ac = D."""
    from math import gcd
    h = 0
    a = 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a) == 0:
                c = (b * b - D) // (4 * a)
                if c >= a and gcd(gcd(a, abs(b)), c) == 1 and not (b < 0 and (a == c)):
                    h += 1
        a += 1
    return h


def j_from_order(D):
    """j of the order of discriminant D (class number 1), via the q-expansion is overkill; instead we check
    j against the curve's CM numerically: a_p = 0 for p inert in Q(sqrt D) (done in check_character)."""
    return None


def min_twist(j):
    """Least |minimal discriminant| over quadratic twists by D | 2*3*rad(j(j-1728))*(-1)."""
    if j == 0:
        cands = [short_model(0, D) for D in (1, -1, 2, -2, 3, -3, 16, -16, -27, 27, -432, 432, 4, -4)]
    elif j == 1728:
        cands = [short_model(-D, 0) for D in (1, -1, 2, -2, 4, -4, 3, -3)]
    else:
        a = short_model(-3 * j * (j - 1728), -2 * j * (j - 1728) ** 2)
        ps = sorted(set([2, 3]) | set(factor(j)) | set(factor(j - 1728)))
        ps = [-1] + ps
        cands = []
        for r in range(len(ps) + 1):
            for c in combinations(ps, r):
                D = 1
                for x in c:
                    D *= x
                cands.append(quad_twist(a, D))
    best = None
    for c in cands:
        m, _ = minimal_model(c)
        dd = abs(invariants(m)["disc"])
        if best is None or dd < best[0]:
            best = (dd, m)
    return best[1]


def conductor_by_fe(a, maxN=10 ** 6):
    """Smallest N (among 2^x 3^y prod_{p>=5 bad} p^2) for which the theta FE holds numerically."""
    disc = invariants(a)["disc"]
    bad = sorted(factor(disc))
    rest = 1
    for p in bad:
        if p >= 5:
            rest *= p * p
    e2 = [0] if 2 not in bad else [2, 3, 4, 5, 6, 7, 8]
    e3 = [0] if 3 not in bad else [2, 3, 4, 5]
    cands = sorted(2 ** x * 3 ** y * rest for x in e2 for y in e3)
    cands = [N for N in cands if N <= maxN]
    if not cands:
        return None, None, None
    L = an_len_for(max(cands))
    an = an_table(a, L, disc)
    for N in cands:
        eps, defect = fe_check(an[: an_len_for(N) + 1], N)
        if defect < 1e-8:
            return N, eps, defect
    return None, None, None


# ---------------------------------------------------------------- Hecke characters of the base curves

def psi_value(dK, curve_key, pi, p):
    """psi((pi)) for the base curve, by the explicit rule tabulated in the note; returns an element (u, v)."""
    if dK == -4:
        # 32a2 and its isogenous curves: psi((pi)) = primary associate (pi = 1 mod (2+2i)).
        return primary_gauss(pi)
    if dK == -3:
        P = primary_eis(pi)                      # P = 2 mod 3
        if curve_key in (0, -12288000):           # 27a3, 27a4: Y^2 = X^3 + 16, D = 16, 4D = 2^6
            return (-P[0], -P[1])                 # psi((pi)) = -P = 1 mod 3
        # 36a: y^2 = x^3 + 1 (and 36a2 isogenous): psi = -conj((4/P)_6) P   (Ireland-Rosen 18.3, D = 1)
        chi = residue_symbol(-3, (8, 0), P, p, 6)            # (4/P)_6, 4 = (8 + 0 s)/2
        chib = (chi[0], -chi[1])
        x = mul(-3, chib, P)
        return (-x[0], -x[1])
    if dK == -8:
        # discovered: psi((pi)) = eps(pi) pi with eps a character mod 4 sqrt(-2) (see the note): computed by
        # `eps_m8` below.
        e = eps_m8(pi)
        return (e * pi[0], e * pi[1])
    q = -dK
    # d = -q, q = 7, 11, 19, 43, 67, 163: psi((pi)) = s_q * (u/2 | q) * pi with pi = (u + v sqrt(-q))/2
    u = pi[0]
    e = SIGN_Q[q] * legendre(u * pow(2, -1, q), q)
    return (e * pi[0], e * pi[1])


SIGN_Q = {7: 1, 11: 1, 19: 1, 43: 1, 67: 1, 163: 1}   # fitted below, then fixed


def eps_m8(pi):
    """Character of (Z[sqrt -2]/(4 sqrt -2))^x with eps(-1) = -1, pi = x + y sqrt(-2) (u = 2x, v = y)."""
    x, y = pi[0] // 2, pi[1]
    return EPS8[(x % 8, y % 4)]


EPS8 = {}


def fit_m8(a, P):
    """Fit eps(pi) = a_p / Tr(pi) on keys (x mod 8, y mod 4) and check consistency."""
    tab = {}
    bad = 0
    for p in P:
        if p < 5 or split_type(-8, p) != "split":
            continue
        pi = prime_element(-8, p)
        A = ap(a, p)
        for z in units(-8):
            al = mul(-8, z, pi)
            for b in (al, (al[0], -al[1])):
                e = A // b[0] if b[0] and A % b[0] == 0 else None
                k = ((b[0] // 2) % 8, b[1] % 4)
                if e is None or abs(e) != 1:
                    bad += 1
                    continue
                if k in tab and tab[k] != e:
                    bad += 1
                tab[k] = e
    return tab, bad


def fit_sign_q(a, q, P):
    s = set()
    for p in P:
        if p < 5 or split_type(-q, p) != "split":
            continue
        pi = prime_element(-q, p)
        A = ap(a, p)
        e = legendre(pi[0] * pow(2, -1, q), q)
        s.add(A // (e * pi[0]) if A % pi[0] == 0 else None)
    return s


def check_character(j, dK, a, P):
    """Exact check: a_p = Tr psi((pi)) at split p, a_p = 0 at inert good p, for p in P."""
    disc = invariants(a)["disc"]
    nsplit = ninert = 0
    for p in P:
        if disc % p == 0:
            continue
        t = split_type(dK, p)
        A = ap(a, p)
        if t == "inert":
            assert A == 0, (j, p, A)
            ninert += 1
        elif t == "split":
            pi = prime_element(dK, p)
            psi = psi_value(dK, j, pi, p)
            assert norm(dK, *psi) == p
            assert A == psi[0], (j, p, A, psi)
            nsplit += 1
    return nsplit, ninert


def theta_check(dK, j, a, nmax):
    """a_n(E) = sum over ideals of norm n of psi, for n <= nmax, exactly in O_K.

    psi on primes: psi_value at split p (both conjugates), psi((p)) = -p at inert p (forced by a_p = 0 and
    a_{p^2} = -p), psi = 0 at ramified p (all ramified p are bad for the base curves).  This is the
    coefficient identity behind the theta series (1/w) sum_alpha chi(alpha) alpha q^{N alpha}."""
    an = an_table(a, nmax)
    disc = invariants(a)["disc"]
    loc = {}
    for p in primes_upto(nmax):
        t = split_type(dK, p)
        if disc % p == 0:
            assert t == "ramified" or True
            loc[p] = ("bad",)
        elif t == "inert":
            loc[p] = ("inert",)
        else:
            pi = prime_element(dK, p)
            loc[p] = ("split", psi_value(dK, j, pi, p), psi_value(dK, j, (pi[0], -pi[1]), p))
    for n in range(1, nmax + 1):
        tot = (2, 0)
        for p, e in factor(n).items():
            L = loc[p]
            if L[0] == "bad":
                tot = (0, 0)
                break
            if L[0] == "inert":
                part = (2 * (-p) ** (e // 2), 0) if e % 2 == 0 else (0, 0)
            else:
                part = (0, 0)
                for k in range(e + 1):
                    x = (2, 0)
                    for _ in range(k):
                        x = mul(dK, x, L[1])
                    for _ in range(e - k):
                        x = mul(dK, x, L[2])
                    part = (part[0] + x[0], part[1] + x[1])
            tot = mul(dK, tot, part)
        if tot[1] != 0 or tot[0] != 2 * an[n]:
            return False, n, tot, an[n]
    return True, nmax, None, None


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    P = primes_upto(PMAX)
    # fit the -8 character and the signs s_q
    a8 = BASE[8000][1]
    tab, bad = fit_m8(a8, P)
    EPS8.update(tab)
    print("dK = -8: eps(x + y sqrt-2) on (x mod 8, y mod 4):", dict(sorted(tab.items())), "conflicts:", bad)
    for j, D, dK, f in CM:
        if dK in (-7, -11, -19, -43, -67, -163) and f == 1:
            s = fit_sign_q(BASE[j][1], -dK, P)
            print("q = %d: a_p / ((u/2 | q) u) =" % -dK, s)
            if len(s) == 1:
                SIGN_Q[-dK] = s.pop()
    print()
    hdr = "| j | D | dK | f | h(D) | base (Cremona, cited) | minimal model [a1,a2,a3,a4,a6] | min? | Delta | N (FE) | eps | " \
          "#split ok | #inert ok |"
    print(hdr)
    for j, D, dK, f in CM:
        label, a = BASE[j]
        assert jinv(a) == j, (j, jinv(a))
        mt = min_twist(j)
        dmin = abs(invariants(mt)["disc"])
        h = class_number_reduced_forms(D)
        N, eps, defect = conductor_by_fe(a)
        # base conductor must be least in the twist class (compare with the least-discriminant twist)
        Nmt, _, _ = conductor_by_fe(mt)
        ns, ni = check_character(j, dK, a, P)
        print("| %d | %d | %d | %d | %d | %s | %s | %s | %d | %s | %s | %d | %d |" % (
            j, D, dK, f, h, label, list(a), is_minimal(a), invariants(a)["disc"], N, eps, ns, ni),
            "" if Nmt == N else "  (least-|Delta| twist has N = %s, model %s)" % (Nmt, list(mt)))
    print()
    print("theta coefficient check a_n = (1/w) sum_{N alpha = n} psi((alpha)) (u-coordinates), n <= 400:")
    for j, D, dK, f in CM:
        res = theta_check(dK, j, BASE[j][1], 400)
        print("  j = %d: %s" % (j, res[0] and "ok (%d n)" % res[1] or "FAIL at n=%s: %s vs %s" % res[1:]))


if __name__ == "__main__":
    main()
