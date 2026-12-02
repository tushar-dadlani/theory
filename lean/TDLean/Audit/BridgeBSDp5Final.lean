import TDLean.Audit.BridgeBSDp5Rank
import TDLean.Audit.BridgeBSDp5L

/-!
# BSD (rank part) for `E_p : y² = x³ − p²x`, primes `p ≡ 5 (mod 8)`: the parametric bridge (classical)

* **`rank_Ep5`**: `rank E_p(ℚ) = 1` for every prime `p ≡ 5 (mod 8)` with a rational point
  `(x, y)`, `y ≠ 0` (2-descent and height descent, `BridgeBSDp5Rank.rank_eq_one`);
* **`BSD_Ep5_of_point_deriv`**: given such a point and a certificate `Re Λ_p′(1) ≥ 1/(k+1)` for
  the tower derivative of `Λ_p` (`MCx.LamPD`, `Millennium/BSDp5LOne1`),
  `∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`. Everything else is uniform in `p`: the
  root number `−1` gives `Λ_p(1) = 0` (`MCx.LamP_one_zero_odd`), the continuation `FP_eq_L`, the
  minimal model `Wp_minimal`;
* **`rank_E13`**: `rank E₁₃(ℚ) = 1` (the point `(−36/25, 1938/125)`), unconditionally;
* `rank_E29`, `rank_E37` likewise;
* `BSD_E13_of_deriv`: BSD for `E₁₃` from the derivative certificate.
-/

namespace TDLean.Audit.BridgeBSDp5

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank (Ep Wp_minimal)
open TDLean.Audit.BridgeBSDp5L (BSDAt_Wp_of_rank_one)
open TDLean.Factor.EuclidLoop (IsPrime)

/-- **`rank E_p(ℚ) = 1`** from one rational point with `y ≠ 0`, `p ≡ 5 (mod 8)` prime. -/
theorem rank_Ep5 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 5) {x y : ℚ}
    (hxy : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    Module.rank ℤ (Ep p).toAffine.Point = 1 :=
  rank_eq_one hp h8 (ns (by have := hp.1; omega) hxy) hy

/-- **BSD (rank part) for `y² = x³ − p²x`, `p ≡ 5 (mod 8)` prime**, given a rational point of
infinite order (any point with `y ≠ 0`) and a certificate `Re Λ_p′(1) ≥ 1/(k+1)`. -/
theorem BSD_Ep5_of_point_deriv {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 5) {x y : ℚ}
    (hxy : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x) (hy : y ≠ 0) {k : ℕ}
    (hre : R.Le (R.ofQ (Q.invSucc k))
      (MCx.LamPD p (MCx.rootNP p) (MCx.cP p) (MCx.cP_bd (by omega)) MCx.oneB).re) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  ⟨CF.Wp p, Wp_minimal hp (by omega),
    BSDAt_Wp_of_rank_one hp (by omega) h8 (rank_Ep5 hp h8 hxy hy) hre⟩

theorem isPrime_13' : IsPrime 13 := Nat.prime_def.mp (by decide)

/-- **`rank E₁₃(ℚ) = 1`**: `y² = x³ − 169x` has the point `(−36/25, 1938/125)`. -/
theorem rank_E13 : Module.rank ℤ (Ep 13).toAffine.Point = 1 :=
  rank_Ep5 isPrime_13' (by decide) (x := -36 / 25) (y := 1938 / 125) (by norm_num) (by norm_num)

/-- BSD for `y² = x³ − 169x`, given the derivative certificate. -/
theorem BSD_E13_of_deriv {k : ℕ}
    (hre : R.Le (R.ofQ (Q.invSucc k))
      (MCx.LamPD 13 (MCx.rootNP 13) (MCx.cP 13) (MCx.cP_bd (by omega)) MCx.oneB).re) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 13) ∧ BSDAt W (Ep 13) :=
  BSD_Ep5_of_point_deriv isPrime_13' (by decide) (x := -36 / 25) (y := 1938 / 125) (by norm_num)
    (by norm_num) hre

theorem isPrime_29 : IsPrime 29 := Nat.prime_def.mp (by decide)
theorem isPrime_37 : IsPrime 37 := Nat.prime_def.mp (by decide)

/-- **`rank E₂₉(ℚ) = 1`**: `y² = x³ − 841x` has the point `(−4900/13², 6930/13³)`. -/
theorem rank_E29 : Module.rank ℤ (Ep 29).toAffine.Point = 1 :=
  rank_Ep5 isPrime_29 (by decide) (x := -4900 / 169) (y := 6930 / 2197) (by norm_num) (by norm_num)

/-- **`rank E₃₇(ℚ) = 1`**: `y² = x³ − 1369x` has the point `(−1764/145², 32672766/145³)`. -/
theorem rank_E37 : Module.rank ℤ (Ep 37).toAffine.Point = 1 :=
  rank_Ep5 isPrime_37 (by decide) (x := -1764 / 21025) (y := 32672766 / 3048625) (by norm_num)
    (by norm_num)

end TDLean.Audit.BridgeBSDp5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_Ep5_of_point_deriv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_Ep5_of_point_deriv

/-- info: 'TDLean.Audit.BridgeBSDp5.rank_E13' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.rank_E13
