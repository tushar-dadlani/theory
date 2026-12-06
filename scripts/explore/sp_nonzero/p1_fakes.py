"""Probe P1, part 2: an explicit "fake" solution of every LINEAR relation with the wrong digit
(docs/sp_nonzero_probe_p1.md, section 4).

Unknowns: values F(tau + w) at 2-power torsion tau and p-torsion w (CRT labels (x, y) in F_p^2).
Relations imposed (all homogeneous in the perturbation g = F - E):
  (Dist-p)  sum over a pi-row / pibar-column of the level-3 values = pi resp. pibar times an axis value;
  (Dist-2)  g(z) + g(z + t0) = (1+i) g((1+i) z) at every level (levels 3, 4, 5 checked here);
  ([i])     g([zeta] z) = zeta^-1 g(z);   (odd)  g(-z) = -g(z);   (conj)  conj g(z) = g(conj z);
  (mu4)     every mu4-orbit unit stays a unit: w_O -> w_O + d_O with d_O in (1+i) Z[i].
The fake: d_O = (1+i) d'_O with d' = sum over mu4-translates of the "rectangle"
    +1 at (x1, x1), (x2, x2),   -1 at (x1, x2), (x2, x1),       x1 square, x2 non-square mod p,
put evenly on each orbit at level 3 (g(u2 + w) = d_O / 2), zero on the axes, the antisymmetric part and
levels <= 2, and lifted to level k >= 4 by  g(tau, w) = (1+i)/2 * g((1+i) tau, (1+i) w)  (proved (paper):
this lift preserves Dist-2, Dist-p, [i], odd, conj).  Route C: p S_p = (1+i)^7 tau_p W with
W = W_H - (corrections untouched by g), so  Delta S_p = 16 tau_p D / p,  D = sum_{O in H} d'_O,
and the digit flips iff D is odd (tau_p^2 = p, so tau_p is a 2-adic unit).

The script builds g exactly over Q(i) (Fractions) for levels 3..5 and checks every relation listed,
then prints D.   usage: python3 -I p1_fakes.py P1 [P2 ...]   (p <= 241: seconds)
"""
import sys
from fractions import Fraction as Fr

sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),
                                              '..', 'l4'))
from probe_modl import Labels, primary  # noqa: E402

# Gaussian rationals as pairs of Fractions
def gm(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def ga(a, b): return (a[0] + b[0], a[1] + b[1])
ZERO, ONE, I, OPI = (Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(0), Fr(1)), (Fr(1), Fr(1))
HALF_OPI = (Fr(1, 2), Fr(1, 2))
def conjg(a): return (a[0], -a[1])


def gauss_mod(k):
    """Gaussian integers mod (1+i)^k as canonical reps; the 2-adic module E[(1+i)^k] ~ O/(1+i)^k."""
    m = 2 ** ((k + 1) // 2)
    pk = (1, 0)
    for _ in range(k):
        pk = (pk[0] - pk[1], pk[0] + pk[1])
    n = pk[0] ** 2 + pk[1] ** 2

    def red(a):
        for x in range(m):
            for y in range(m):
                d = (a[0] - x, a[1] - y)
                c = (d[0] * pk[0] + d[1] * pk[1], d[1] * pk[0] - d[0] * pk[1])
                if c[0] % n == 0 and c[1] % n == 0:
                    return (x, y)
    return red


def build(p):
    lab = Labels(p)
    rp = lab.rp
    leg = lambda t: pow(t % p, (p - 1) // 2, p) == 1
    x1 = next(t for t in range(2, p) if leg(t))
    x2 = next(t for t in range(2, p) if not leg(t))
    rect = {(x1, x1): 1, (x2, x2): 1, (x1, x2): -1, (x2, x1): -1}
    dprime = {}
    for k in range(4):
        zx, zy = pow(rp, k, p), pow(-rp, k, p)
        for (x, y), v in rect.items():
            key = ((zx * x) % p, (zy * y) % p)
            dprime[key] = dprime.get(key, 0) + v
    return lab, dprime


def check(p, KM=5):
    lab, dp = build(p)
    rp = lab.rp
    a0, b0 = primary(p)
    pix, piy = lab.coords(a0, b0)            # pi as a label
    # level-3 values with 2-part u2:  g3(w) = (1+i)/2 * d'(w)   (orbit sum 2(1+i)d'_O, i.e. d_O = (1+i)d'_O)
    def g3(w):
        return gm(HALF_OPI, (Fr(dp.get(w, 0)), Fr(0)))
    # 2-parts at level k are Gaussian units eps mod (1+i)^k times tau_k; tau_3 = u2, (1+i)tau_k = tau_{k-1}
    reds = {k: gauss_mod(k) for k in range(3, KM + 1)}
    mul = lambda u, v: (u[0] * v[0] % p, u[1] * v[1] % p)
    zeta_lab = {(1, 0): (1, 1), (0, 1): (rp, (-rp) % p), (-1, 0): (p - 1, p - 1), (0, -1): ((-rp) % p, rp)}
    gl = lambda a, b: lab.coords(a, b)     # Gaussian integer -> label
    memo = {}

    def g(k, eps, w):
        """g(eps tau_k + w); eps a Gaussian unit mod (1+i)^k."""
        eps = reds[k](eps)
        key = (k, eps, w)
        if key in memo:
            return memo[key]
        if w[0] == 0 or w[1] == 0:
            v = ZERO
        elif k == 3:
            z = next(z for z in zeta_lab if reds[3](gm_int(z, (1, 0))) == eps)  # eps = zeta mod (1+i)^3
            zl = zeta_lab[z]
            zinv = conjg((Fr(z[0]), Fr(z[1])))
            v = gm(zinv, g3(mul((pow(zl[0], p - 2, p), pow(zl[1], p - 2, p)), w)))
        else:
            v = gm(HALF_OPI, g(k - 1, eps, mul(gl(1, 1), w)))   # (1+i)(eps tau_k) = eps tau_{k-1}
        memo[key] = v
        return v

    fails = 0
    for k in range(3, KM + 1):
        mk = 2 ** ((k + 1) // 2)
        units = sorted({reds[k]((x, y)) for x in range(mk) for y in range(mk) if (x + y) % 2})
        # t0 = (1+i)^(k-1) tau_k:  eps tau + t0 = (eps + (1+i)^(k-1)) tau
        pk1 = (1, 0)
        for _ in range(k - 1):
            pk1 = gm_int(pk1, (1, 1))
        for eps in units:
            for x in range(p):
                for y in range(p):
                    if x == 0 and y == 0:
                        continue
                    w = (x, y)
                    # Dist-2 (only for k >= 4; at k = 3 it reads g(u2+w) - g(u2-w) = (1+i) g(level 2) = 0)
                    lhs = ga(g(k, eps, w), g(k, (eps[0] + pk1[0], eps[1] + pk1[1]), w))
                    rhs = gm(OPI, g(k - 1, eps, mul(gl(1, 1), w))) if k >= 4 else ZERO
                    if lhs != rhs:
                        fails += 1
                    # [i]
                    if g(k, gm_int(eps, (0, 1)), mul(zeta_lab[(0, 1)], w)) != gm((Fr(0), Fr(-1)), g(k, eps, w)):
                        fails += 1
                    # conj: conj(eps tau_k + w) = conj(eps) conj(tau_k) + conj(w); conj(tau_k) = c_k tau_k
            # Dist-p rows/columns at this level: sum over x of g(eps tau, (x, y)) = pi * g(pi eps tau, pi w)
            for y in range(1, p):
                s = ZERO
                for x in range(p):
                    s = ga(s, g(k, eps, (x, y)))
                rhs = gm((Fr(a0), Fr(b0)), g(k, gm_int(eps, (a0, b0)), mul((pix, piy), (0, y))))
                if s != rhs:
                    fails += 1
                s = ZERO
                for x in range(p):
                    s = ga(s, g(k, eps, (y, x)))
                if s != ZERO:
                    fails += 1
    # conj symmetry (level 3, where it is a condition on d'): d'(x, y) = d'(y, x)
    fails += sum(1 for (x, y), v in dp.items() if dp.get((y, x), 0) != v)
    # mu4 unit condition: orbit change d_O = (1+i) d'_O, d' integral and constant on orbits
    orbit_const = all(dp.get(((pow(rp, 1, p) * x) % p, (-rp * y) % p), 0) == v for (x, y), v in dp.items())
    leg = lambda t: pow(t % p, (p - 1) // 2, p) == 1
    D = sum(v for (x, y), v in dp.items() if leg(x) and leg(y)) // 4     # sum over orbits in H
    return fails, orbit_const, D


def gm_int(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def main():
    for p in [int(a) for a in sys.argv[1:]] or [17, 41, 73, 89, 97, 113]:
        a0, b0 = primary(p)
        delta = 1 if (p % 16 == 1) != (b0 % 8 == 0) else 0
        fails, oc, D = check(p, 5 if p < 120 else 4)
        print('p=%d delta=%d  relation failures: %d  orbit-constant: %s  D = sum_{O in H} d\'_O = %d  -> Delta S_p = 16*tau_p*D/p: digit %s'
              % (p, delta, fails, oc, D, 'FLIPS' if D % 2 else 'kept'), flush=True)


if __name__ == '__main__':
    main()
