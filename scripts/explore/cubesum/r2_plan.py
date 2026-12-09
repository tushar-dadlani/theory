"""The analytic half of rank-2 BSD for x³ + y³ = p, p ≡ 1 (mod 9) prime: the plan for a choice-free certificate
Λ_p''(1) ≠ 0 (BSDCubeDer2nd1-3, generator der2_gen.py), and the verdict on Λ_p(1) = 0.

Formula.  E: y² + y = x³ + k, 4k + 1 = −27p² (the minimal model of x³ + y³ = p), aₙ = aₙ(E), conductor
N = 27p² (p ≡ 1 mod 9: scale scC, κ = 1, the same as p ≡ 4, 5, 8).  The root number is ε = +1 (rootCS_prime), so
in the Mellin form of BSDeMellin3
    Λ(w) = I(w) + I(2 − w),   I(v) = ∫_0^∞ e^{vu} Ψ(u) du,   Ψ(u) = Σ aₙ e^{−λ₀ n eᵘ},  λ₀ = 2π/√N,
    Λ'(1) = I'(1) − I'(1) = 0      (automatic),
    Λ''(1) = 2 I''(1),             I''(1) = Σₙ aₙ ∫_0^∞ u² e^{u − λₙ eᵘ} du = Σₙ aₙ · 2 G₂(λₙ)/λₙ,
where λₙ = 2πn/√N and G₂(x) = ∫_1^∞ e^{−xt} log t dt/t = ∫_0^∞ u e^{−x eᵘ} du (integrate by parts:
∫ u² eᵘ e^{−λeᵘ} du = (2/λ) ∫ u e^{−λeᵘ} du).  Hence, if Λ(1) = 0,
    L''(E, 1) = (2π/√N) Λ''(1) = 4 Σ (aₙ/n) G₂(2πn/√N)          (cslib.Lderiv(an, N, 2)).

Rational special-function bounds (BSDCubeDer2nd2, on the grid λₘ = β e^{−ℓ}(m+1) of BSDCubeDer2):
  * Tₘ(x) = ∫_0^∞ e^{xu − λₘeᵘ} du; with ε = 1/(k+1), k + 1 = 2(k₂ + 1) (so 2ε = 1/(k₂+1)):
      Tₘ(1 + x) − Tₘ(1) = ιₘ x Tₘ(x)                                   (TQ_diff, integration by parts),
      u² ≤ (k+1)² (e^{εu} − 1)²   ⇒  Jₘ := ∫ u² e^{u − λₘeᵘ} ≤ 2(k+1) ιₘ D⁺ₘ,   D⁺ₘ = Tₘ(2ε) − Tₘ(ε),
      u² ≥ (k+1)² (1 − e^{−εu})² ⇒  Jₘ ≥ 2(k+1) ιₘ D⁻ₘ,                       D⁻ₘ = Tₘ(−ε) − Tₘ(−2ε);
  * D± telescoped along the grid (e^{−a} − e^{−b} between (b−a)e^{−b} and (b−a)e^{−a}, times e^{xu} − e^{yu} ≥ 0):
      D⁺ₘ ≤ D⁺ₘ₊₁ + (2ε Tₘ(2ε) − ε Tₘ(ε))/(m+1),    D⁻ₘ ≥ D⁻ₘ₊₁ + (2ε Tₘ₊₁(−2ε) − ε Tₘ₊₁(−ε))/(m+2),
    with the Tₘ(±ε), Tₘ(±2ε) from the T tables of BSDCubeDer2 (TabsE at k and at k₂);
  * tail m > N0: |aₙ| ≤ 12n, u² ≤ C eᵘ (C = 0.5414 ≥ 4e^{−2}), Tₘ(2) = ιₘ e^{−λₘ}(1 + ιₘ):
      term ≥ −12 C (0.90033 eH)(1 + Um(N0+1)) r^{m+1}, summed geometrically.

Verdict on Λ(1) = 0 (exact): NOT provable with the repo's tools.  See VERDICT below.

Run: python3 r2_plan.py [p ...]   (default: the eight targets; ~1 min)
"""
import math
import os
import sys
from math import sqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cert_gen import an_table  # noqa: E402
from cslib import Lderiv  # noqa: E402

VERDICT = """\
Verdict on Λ_p(1) = 0 exactly (p ≡ 1 mod 9, ε = +1): out of reach; the rank-2 instances stay CONDITIONAL on it.
  * ε = +1 does not force Λ(1) = 0: Λ(1) = 2 I(1) = 2 Σ aₙ ∫_0^∞ e^{u − λₙeᵘ} du = 2 Σ aₙ e^{−λₙ}/λₙ is an
    infinite series; in floating point |L(E_p, 1)| ≈ 1e-16 (roundoff), which certifies nothing.  An exact zero
    needs an algebraic formula for L(E_p, 1).
  * Route 1, Rodriguez Villegas-Zagier (1995) / Waldspurger: L(E_p,1) = (period)·S_p² with S_p a trace of a modular
    function at CM points.  The repo has only a numerical probe (rvz_probe.py: the recalled recursion
    f_{(p-1)/3}(0) ≡ 0 (mod p) ⟺ L(E_p,1) = 0 holds for all 47 primes p ≡ 1 (mod 9) below 2000), and the exact
    identity S_p ≡ c(p) f_{(p-1)/3}(0) was NOT reproduced (docs/cubesum_scoping.md §2.3).  No Lean theta-lift /
    half-integral-weight layer exists; halfpoint.py is unrelated (a 2-descent point search for 1729).
  * Route 1', Hecke/Damerell: L(ψ̄,1)/Ω = Σ_{x ∈ (O/𝔣)^×/μ₆} χ̄(x) E₁*(x/𝔣) needs Kronecker-Eisenstein values at
    torsion points of the CM lattice (ray class field of degree ~p²); no template (scoping B5, risk H, 10-25 kloc).
  * Route 1'', rationality: L(E,1)/Ω ∈ (1/d)ℤ with explicit d (Manin-Drinfeld / modular symbols, or Damerell
    integrality) + a certificate |L(1)/Ω| < 1/d.  The repo has neither modularity of E_p as a modular-symbol
    statement nor the denominator bound.
  * Route 2, Gross-Zagier + Kolyvagin from rank ≥ 2: not available (and only gives order ≥ 2 via BSD-type theorems).
  * The n = 41 rank-2 case got Λ(1) = 0 from Birch's formula for a *Dirichlet* twist of 32a2 (BSD41ZeroCx*,
    S41_eq).  E_p (p ≡ 1 mod 9) is an anticyclotomic cubic twist of 27a: no over-ℚ Birch sum.
  So the deliverable is the conditional bridge `order_two_of_zero (h0 : Λ 1 = 0)` plus the unconditional
  certificate Λ''(1) # 0 (which with Λ'(1) = 0 gives order ≤ 2 unconditionally)."""

TARGETS = [19, 37, 127, 163, 271, 379, 397, 433]


def G2(x):
    """G₂(x) = ∫_0^∞ u e^{−x eᵘ} du."""
    if x < 5:
        EU = 0.5772156649015329
        L = math.log(x)
        s = L * L / 2 + EU * L + EU ** 2 / 2 + math.pi ** 2 / 12
        t = 1.0
        for n in range(1, 300):
            t *= -x / n
            s += t / (n * n)
            if abs(t) < 1e-20:
                break
        return s
    # ∫_0^∞ u e^{−x eᵘ} du, substitution, Simpson on [0, U]
    U, Kq = 6.0, 2400
    h = U / Kq
    s = 0.0
    for i in range(Kq + 1):
        u = i * h
        w = 1 if i in (0, Kq) else (4 if i % 2 else 2)
        s += w * u * math.exp(-x * math.exp(u))
    return s * h / 3


def values(p, an=None):
    N = 27 * p * p
    s = sqrt(N)
    nmax = int(16 * s) + 10
    a = an or an_table(p, nmax)
    lam0 = 2 * math.pi / s
    L0 = 2 * sum(a[n] / n * math.exp(-lam0 * n) for n in range(1, min(len(a), nmax + 1)))
    I2 = sum(a[n] * 2 * G2(lam0 * n) / (lam0 * n) for n in range(1, min(len(a), nmax + 1)) if a[n])
    L2, _ = Lderiv(a, N, 2)
    absI2 = sum(abs(a[n]) * 2 * G2(lam0 * n) / (lam0 * n) for n in range(1, min(len(a), nmax + 1)) if a[n])
    return dict(N=N, L1=L0, I2=I2, L2=L2, absI2=absI2, check=lam0 * 2 * I2)


def plan(p, frac=0.05):
    """The certificate design of der2_gen.py (an exact mirror of BSDCubeDer2nd2/3): the shortest head
    (steps of 0.05 √N from 1.3 √N) with d2Cc ≥ frac · I''(1)."""
    import der2_gen
    return der2_gen.plan(p, frac=frac)


if __name__ == "__main__":
    ps = [int(x) for x in sys.argv[1:]] or TARGETS
    print(VERDICT)
    print()
    print(f"{'p':>4} {'N':>8} {'L(1)':>9} {'L″(1)':>8} {'I″(1)':>10} {'Σ|.|/I″':>8} "
          f"{'N0':>6} {'N0/√N':>6} {'d2Cc':>10} {'Cc/I″':>6} {'T':>12}")
    for p in ps:
        assert p % 9 == 1
        v = values(p)
        d = plan(p)
        print(f"{p:>4} {v['N']:>8} {v['L1']:9.1e} {v['L2']:8.4f} {v['I2']:10.3f} {v['absI2'] / v['I2']:8.2f} "
              f"{d['N0']:>6} {d['N0'] / sqrt(v['N']):6.2f} {float(d['Cc']):10.3f} {float(d['Cc']) / v['I2']:6.3f} "
              f"{str(d['T']):>12}", flush=True)
