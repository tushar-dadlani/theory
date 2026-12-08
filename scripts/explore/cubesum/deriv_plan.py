"""The analytic half of rank-1 BSD for x³ + y³ = p, p ≡ 4, 7, 8 (mod 9): the plan for a choice-free
certificate Λ_p'(1) ≠ 0 (BSDCubeDer1-3, generator der_gen.py).

Formula.  E: y² + y = x³ + k, 4k + 1 = −27p² (the minimal model of x³ + y³ = p), aₙ = aₙ(E), conductor
N = 27p² (p ≡ 4, 8 mod 9, scale scC, κ = 1) or N = 9p² (p ≡ 7 mod 9, scale scK, κ = √−3).  The root number is
ε = −1 (rootCS_prime), so Λ(s) = (√N/2π)^s Γ(s) L(E, s) has Λ(1) = 0 and, in the Mellin form of BSDeMellin3,
    Λ(w) = I(w) − I(2 − w),   I(v) = ∫_0^∞ e^{vu} Ψ(u) du,   Ψ(u) = Σ aₙ e^{−λ₀ n eᵘ},  λ₀ = 2π/√N,
    Λ'(1) = 2 I'(1),          I'(1) = Σₙ aₙ ∫_0^∞ u e^{u − λₙ eᵘ} du = Σₙ aₙ E₁(λₙ)/λₙ,  λₙ = 2πn/√N,
i.e. L'(E, 1) = (2π/√N) Λ'(1) = 2 Σ (aₙ/n) E₁(2πn/√N).

Rational special-function bounds (BSDCubeDer2 = BSDp5Gen4 on the grid λₘ = β e^{−ℓ}(m+1), e^ℓ = √(N/32),
β = 2π/√32 ∈ [1.1106, 1.1108]):
  * ιₘ = 1/λₘ ∈ [0.90025 eL/(m+1), 0.90033 eH/(m+1)];
  * e^{−λₘ} ≤ r^{m+1} (r = a/(a+b+1) ≥ e^{−1.1106 fL}, one Taylor check) and ≥ e0^{m+1};
  * Tₘ(x) = ∫_0^∞ e^{xu − λₘeᵘ} du at x = ±ε (ε = 1/(k+1)): rational tables Uₘ ≥ Tₘ(ε), Lₘ ≤ Tₘ(−ε),
    telescoped along the grid: Tₘ ≤ Tₘ₊₁ + (e^{−λₘ} + εTₘ)/(m+1) and Tₘ ≥ Tₘ₊₁ + (e^{−λₘ₊₁} − εTₘ₊₁)/(m+2);
  * term m ≥ −|aₙ| ιₘ Tₘ(ε) (aₙ < 0) and ≥ aₙ ιₘ Tₘ(−ε) (aₙ ≥ 0), from u ≤ (k+1)(e^{εu} − 1) and
    u ≥ (k+1)(1 − e^{−εu});
  * tail m > N0: |aₙ| ≤ 12n gives term ≥ −12 (0.90033 eH)² /(N0+2) · r^{m+1}, summed geometrically.

Run: python3 -I deriv_plan.py   (prints L'(1), I'(1) and the planned head length N0 per prime)
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cert_gen import an_table  # noqa: E402

EULER = 0.5772156649015329


def E1(x):
    """The exponential integral E₁(x), x > 0 (series for x < 2, continued fraction otherwise)."""
    if x < 2:
        s, t = 0.0, 1.0
        for k in range(1, 90):
            t *= -x / k
            s -= t / k
        return -EULER - math.log(x) + s
    f = 0.0
    for k in range(80, 0, -1):
        f = k / (1 + k / (x + f))
    return math.exp(-x) / (x + f)


def conductor(p):
    return 9 * p * p if p % 9 == 7 else 27 * p * p


def deriv_values(p, nmax=None):
    """(L'(E,1), I'(1)) numerically."""
    N = conductor(p)
    s = math.sqrt(N)
    nmax = nmax or int(6 * s) + 10
    a = an_table(p, nmax)
    lam0 = 2 * math.pi / s
    I1 = sum(a[n] * E1(lam0 * n) / (lam0 * n) for n in range(1, nmax + 1))
    return 2 * lam0 * I1, I1


TARGETS = [7, 13, 17, 31, 43, 53, 61, 67, 71, 79, 89, 97]

if __name__ == "__main__":
    ps = [int(x) for x in sys.argv[1:]] or TARGETS
    print(f"{'p':>4} {'p%9':>3} {'N':>7} {'scale':>5} {'L1(1)':>8} {'I1(1)':>9} {'N0 plan':>8}")
    for p in ps:
        N = conductor(p)
        L1, I1 = deriv_values(p)
        print(f"{p:>4} {p % 9:>3} {N:>7} {'scK' if p % 9 == 7 else 'scC':>5} {L1:8.4f} {I1:9.4f} "
              f"{int(1.0 * math.sqrt(N)):>8}")
