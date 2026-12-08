"""Local-global factorisation of conductor and root number for the sextic and quartic twists
(docs/adelic_scoping.md, section 6).

For each curve (sextic y^2 = x^3 + D over Z[omega], quartic y^2 = x^3 - Dx over Z[i], cube sums
x^3 + y^3 = N as the sextic D = -432 N^2):

 (a) a_p from the Hecke character = exact point count, good p <= 200;
 (b) the local components lambda_l of lambda = psi/id (CRT from the global lambda, which is computed by
     factoring in O, independently of any local formula), their conductors f_l, boxes q_l, kappa_l and
     Gauss sums tau_l;
 (c) the LOCAL identity  L_l(gamma) = [kappa_l | gamma] N(kappa_l) conj lambda_l(gamma/kappa_l) tau_l
     (all gamma mod q_l for q_l <= 27, 30 random gamma otherwise);
 (d) lambda(beta) = prod_l lambda_l(beta) on 40 random beta;
 (e) the conductor N = |d_K| N(f), f = prod f_l: numerical FE defect < 1e-8 at N, and > 1e-4 at
     N * l0 and N / l0 (l0 = 3 resp. 2, when an integer);
 (f) the root number: W := prod_l tau_l lambda_l(f/f_l) equals eps_FE * conj(f)  (|W - eps conj f| < 1e-6);
 (g) for small Q = prod q_l: the GLOBAL box identity
         L_Q(gamma) = sum_{beta mod Q} lambda(beta) e(<beta, gamma>/Q)
                    = [kappa | gamma] N(kappa) conj lambda(gamma/kappa) W
     with lambda(beta) computed by factoring every beta (no CRT used);
 (h) l >= 5: the classical local root number (Rohrlich, cited) equals
         eps_l(E) = chi_K(l)^{a_l} lambda_l(delta) tau_l / conj(f_l),   delta = 2i resp. sqrt(-3);
     with that formula at every unramified l (including l = 2 for Z[omega]), the factor at the ramified
     prime l0 forced by eps = -prod_l eps_l(E) depends only on the class of D in Q_{l0}^x / (Q_{l0}^x)^k
     (k = 6 resp. 4): locality check, and the resulting table is printed.

Run: python3 -I local_global.py [quick]
"""
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from hecke import Curve, Assembly, fe, rohrlich  # noqa: E402
from cmring import factor_int  # noqa: E402

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "cm"))

CNT = {}


def bump(k, n=1):
    CNT[k] = CNT.get(k, 0) + n


def chiK(R, l):
    """chi_K(l) for l unramified in K (note: legendre(., 2) would return 1, wrongly, at l = 2)."""
    if R.name == "w":
        return 1 if l % 3 == 1 else -1
    return 1 if l % 4 == 1 else -1


def delta(R):
    return (0, 2) if R.name == "i" else (1, 2)


def eps_loc(C, A, l):
    """eps_l(E) at an unramified l by the formula of (h)."""
    R, Lc = C.R, A.loc[l]
    if Lc.q == 1:
        return 1
    return Lc.tau() / R.toC(R.conj(Lc.f)) * R.toC(Lc.val(delta(R))) * chiK(R, l) ** Lc.exps[0]


def rnd(z):
    return complex(round(z.real, 6), round(z.imag, 6))


def local_class(C):
    l0 = C.R.ram
    t, v = C.D, 0
    while t % l0 == 0:
        t //= l0
        v += 1
    if C.kind == "sextic":
        return (v % 6, t % 9)              # Q_3^x / 6th powers: valuation mod 6, unit mod 9
    return (v % 4, t % 16)                 # Q_2^x / 4th powers: valuation mod 4, unit mod 16


def class2_sextic(C):
    t, v = C.D, 0
    while t % 2 == 0:
        t //= 2
        v += 1
    return (v % 6, t % 8)                  # Q_2^x / 6th powers (cubing is onto Z_2^x): v mod 6, unit mod 8


def run_curve(C, rng, tables, global_Q_max=150):
    R = C.R
    bump("a_p = point count", C.check_ap(200))
    A = Assembly(C)
    # (c) local identities
    for l, Lc in A.loc.items():
        if Lc.q == 1:
            bump("unramified bad place (q_l = 1)")
            continue
        q = Lc.q
        if q <= 27:
            gs = [(a, b) for a in range(q) for b in range(q)]
        else:
            gs = [(rng.randrange(q), rng.randrange(q)) for _ in range(30)] + [Lc.kappa, (0, 0)]
        bump("local identity L_l(gamma)", Lc.check_local_identity(gs))
    # (d) product
    betas = [(rng.randrange(-500, 500), rng.randrange(-500, 500)) for _ in range(40)]
    betas = [b for b in betas if b != (0, 0)]
    bump("lambda = prod lambda_l", A.check_product(betas))
    # (e) conductor
    eps, d = fe(C, A.N)
    assert d < 1e-8, (C, A.N, d)
    bump("FE holds at N = |d_K| N(f)")
    l0 = R.ram
    for Nw in (A.N * l0, A.N // l0 if A.N % l0 == 0 else None):
        if Nw is None:
            continue
        _, dw = fe(C, Nw)
        assert dw > 1e-4, (C, Nw, dw)
        bump("FE fails at N*l0, N/l0")
    # (f) root number
    target = eps * R.toC(R.conj(A.f))
    assert abs(A.W - target) < 1e-6 * abs(target), (C, A.W, target)
    bump("W = eps * conj(f)")
    # (g) global box identity
    if A.Q <= global_Q_max:
        gs = [(rng.randrange(A.Q), rng.randrange(A.Q)) for _ in range(6)]
        gs += [A.kappa, R.mul(A.kappa, (1, 1)), (1, 0), (0, 1)]
        bump("global box identity L_Q(gamma)", A.check_global_identity(gs))
    # (h) classical local root numbers
    prod = 1
    for l in A.loc:
        if l == l0:
            continue
        el = eps_loc(C, A, l)
        assert abs(abs(el) - 1) < 1e-9 and abs(el.imag) < 1e-9, (C, l, el)
        if l >= 5:
            assert abs(el - rohrlich(C, l)) < 1e-9, (C, l, el, rohrlich(C, l))
            bump("eps_l(E) = Rohrlich, l >= 5")
        prod *= el
    e0 = rnd(-eps / prod)
    key = local_class(C)
    tab0 = tables.setdefault((C.kind, "l0"), {})
    a0 = A.loc[l0].exps[0] if l0 in A.loc else 0
    tab0.setdefault(key, set()).add((e0.real, a0, A.loc[l0].Nl if l0 in A.loc else 1))
    if C.kind == "sextic":
        e2 = rnd(eps_loc(C, A, 2)) if 2 in A.loc else 1
        a2 = A.loc[2].exps[0] if 2 in A.loc else 0
        tables.setdefault(("sextic", "2"), {}).setdefault(class2_sextic(C), set()).add(
            (complex(e2).real, a2, A.loc[2].Nl if 2 in A.loc else 1))
    return A, eps


def sixth_free(D):
    return D != 0 and all(e < 6 for e in factor_int(abs(D)).values())


def fourth_free(D):
    return D != 0 and all(e < 4 for e in factor_int(abs(D)).values())


def main(quick=False):
    t0 = time.time()
    rng = random.Random(20261208)
    tables = {}
    rows = []
    SB = 25 if quick else 60
    QB = 30 if quick else 80
    NB = 25 if quick else 60
    sextic = [D for D in range(-SB, SB + 1) if sixth_free(D)]
    gap = [16 * E for E in range(-27, 28) if E % 4 == 1 and sixth_free(16 * E)]
    sextic += [D for D in gap if D not in sextic]
    cube = list(range(1, NB + 1)) + ([] if quick else [65, 70, 77, 91])
    quart = [D for D in range(-QB, QB + 1) if fourth_free(D)]
    print("sextic D:", len(sextic), " (D = 16 mod 64 among them:", sum(1 for D in sextic if D % 64 == 16), ")")
    for D in sextic:
        C = Curve("sextic", D)
        A, eps = run_curve(C, rng, tables)
        rows.append(("sextic", D, A.N, eps, A.kappa))
        bump("curves: sextic")
    print("  done", round(time.time() - t0), "s")
    print("cube sums x^3 + y^3 = N:", len(cube))
    for N in cube:
        C = Curve("sextic", -432 * N * N)
        A, eps = run_curve(C, rng, tables)
        rows.append(("cube", N, A.N, eps, A.kappa))
        bump("curves: cube sums")
    print("  done", round(time.time() - t0), "s")
    print("quartic D:", len(quart))
    for D in quart:
        C = Curve("quartic", D)
        A, eps = run_curve(C, rng, tables)
        rows.append(("quartic", D, A.N, eps, A.kappa))
        bump("curves: quartic")
    print("  done", round(time.time() - t0), "s")

    # locality: the forced factor at l0 (and the formula at 2 for Z[omega]) depends only on the local class
    print("\nLocal tables (class -> {(eps_l, conductor exponent of lambda, N_l)}):")
    for k in sorted(tables):
        tab = tables[k]
        bad = [c for c, s in tab.items() if len(s) != 1]
        bump("locality classes (%s at %s)" % k, len(tab))
        print(" ", k, "classes:", len(tab), "non-local classes:", bad)
        for c in sorted(tab):
            print("    ", c, sorted(tab[c]))
        assert not bad

    # cube sums: conductor and root number by p mod 9 (prime N), and composite N
    print("\nCube sums x^3 + y^3 = N: conductor, its 3-part, eps, kappa (kappa = +-sqrt(-3) iff N = +-2 mod 9)")
    for kind, N, cond, eps, kap in rows:
        if kind == "cube":
            print("   N=%3d  N mod 9=%d  cond=%d  3-part=%d  eps=%+d  kappa=%s" % (
                N, N % 9, cond, 3 ** factor_int(cond).get(3, 0), eps, kap))

    print("\nCheck counts:")
    for k in sorted(CNT):
        print("  %-45s %d" % (k, CNT[k]))
    print("total time %.0f s" % (time.time() - t0))


if __name__ == "__main__":
    main(quick=len(sys.argv) > 1 and sys.argv[1] == "quick")
