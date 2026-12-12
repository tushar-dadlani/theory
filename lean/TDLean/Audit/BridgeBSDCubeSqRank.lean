import TDLean.Millennium.BSDCubeSPLSq
import TDLean.Audit.BridgeBSDCubeRank

/-!
# Bridge: `x³ + y³ = p²` has rank `0` over `ℚ` for every prime `p ≡ 2, 5 (mod 9)`, `p ≠ 2` (classical)

`x³ + y³ = p²` is `Ecs (p²) = EQ (−432p⁴) : Y² = X³ − 432p⁴` (the `Ecs` of `BridgeBSDCubeRank` at `p²`; `p²` is
cube-free, so no normal form is needed). From the choice-free `CS.curve_pointsSq`:

* `Ecs_sq_trivial`: `E(ℚ) = 0`; **`Ecs_sq_rank`**: `Module.rank ℤ E(ℚ) = 0`;
* **`Ecs_sq_minimal`**: `y² + y = x³ − (27p⁴ + 1)/4` is a global minimal model (`−432p⁴` is sixth-power-free and
  `≡ 16 (mod 64)`, `BSDSMinimal.WX_minimal`);
* **`bsdRank_Ecs_sq_iff`**: the rank half of BSD for `x³ + y³ = p²` is exactly `L(E, 1) ≠ 0`.

Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeRank

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Millennium.BSD TDLean.Audit.BSDSMinimal
open TDLean.Audit.BSDHyp
open TDLean.Factor.EuclidLoop (IsPrime)

theorem Ecs_sq_affine {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) (h2 : p ≠ 2) {x y : ℚ}
    (h : (Ecs (p ^ 2)).toAffine.Equation x y) : False := by
  rw [Affine.equation_iff] at h
  simp only [Ecs, EQ] at h
  have hy2 : y ^ 2 = x ^ 3 - 432 * ((p : ℚ) ^ 2) ^ 2 := by push_cast at h; linear_combination h
  set X : ℤ := x.num * y.den
  set Y : ℤ := y.num * x.den
  set Z : ℤ := x.den * y.den
  have hZ0 : (Z : ℚ) ≠ 0 := by simp [Z]
  have hZ : Z ≠ 0 := by exact_mod_cast hZ0
  have hX : (X : ℚ) = x * Z := by
    simp only [X, Z]; push_cast; rw [← Rat.mul_den_eq_num x]; ring
  have hY : (Y : ℚ) = y * Z := by
    simp only [Y, Z]; push_cast; rw [← Rat.mul_den_eq_num y]; ring
  have heq : Y ^ 2 * Z = X ^ 3 - 432 * ((p : ℤ) ^ 2) ^ 2 * Z ^ 3 := by
    have : ((Y ^ 2 * Z : ℤ) : ℚ) = ((X ^ 3 - 432 * ((p : ℤ) ^ 2) ^ 2 * Z ^ 3 : ℤ) : ℚ) := by
      push_cast; rw [hX, hY]; linear_combination (Z : ℚ) ^ 3 * hy2
    exact_mod_cast this
  exact CS.curve_pointsSq hp h9 h2 X Y Z hZ heq

/-- **`x³ + y³ = p²` has no rational point but `O`** (`p ≡ 2, 5 mod 9`, `p ≠ 2`). -/
theorem Ecs_sq_trivial {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) (h2 : p ≠ 2)
    (P : (Ecs (p ^ 2)).toAffine.Point) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y h => exact (Ecs_sq_affine hp h9 h2 h.1).elim

/-- **`x³ + y³ = p²` has rank `0` over `ℚ`** for every prime `p ≡ 2, 5 (mod 9)`, `p ≠ 2`. -/
theorem Ecs_sq_rank {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) (h2 : p ≠ 2) :
    Module.rank ℤ (Ecs (p ^ 2)).toAffine.Point = 0 :=
  rank_eq_zero_iff.mpr fun P => ⟨1, one_ne_zero, by rw [Ecs_sq_trivial hp h9 h2 P, smul_zero]⟩

/-- `−432p⁴ = −2⁴3³p⁴` is sixth-power-free for a prime `p ≥ 5`. -/
theorem sixfree_Ecs_sq {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    SixthPowerFree (-432 * ((p ^ 2 : ℕ) : ℤ) ^ 2) := by
  intro q hq hd
  have hd' : q ^ 6 ∣ 2 ^ 4 * 3 ^ 3 * p ^ 4 := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_natCast, show (p ^ 2) ^ 2 = p ^ 4 by ring] at this
    simpa using this
  by_cases hqp : q = p
  · subst hqp
    have h4 : q ^ 2 * q ^ 4 ∣ 2 ^ 4 * 3 ^ 3 * q ^ 4 := by rw [← pow_add]; exact hd'
    have h4' : q ^ 2 ∣ 2 ^ 4 * 3 ^ 3 :=
      Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos 4) h4
    have hq1 : q ∣ 2 ^ 4 * 3 ^ 3 := dvd_trans (dvd_pow_self q (by norm_num)) h4'
    rcases (Nat.Prime.dvd_mul hp).mp hq1 with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
  · have hc : Nat.Coprime (q ^ 6) (p ^ 4) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hp).mpr hqp)
    have h432 : q ^ 6 ∣ 2 ^ 4 * 3 ^ 3 := hc.dvd_of_dvd_mul_right hd'
    have hle : q ^ 6 ≤ 432 := Nat.le_of_dvd (by norm_num) (by simpa using h432)
    have hq2 := hq.two_le
    by_cases hq3 : 3 ≤ q
    · have : 3 ^ 6 ≤ q ^ 6 := Nat.pow_le_pow_left hq3 6
      norm_num at this; omega
    · have : q = 2 := by omega
      subst this
      norm_num at h432

/-- **`y² + y = x³ − (27p⁴ + 1)/4` is a global minimal model of `x³ + y³ = p²`** for every prime `p ≥ 5`. -/
theorem Ecs_sq_minimal {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    IsMinimalModel (WX (-(27 * ((p ^ 2 : ℕ) : ℤ) ^ 2 + 1) / 4)) (Ecs (p ^ 2)) := by
  have hpP := isPrime_natCS hp
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpP).mp
        (even_iff_two_dvd.mp h)).symm h2
    · exact Nat.odd_iff.mp h
  have hodd2 : (p ^ 2) % 2 = 1 := by rw [Nat.pow_mod, hodd]
  have e := Ecs_D16 hodd2
  have h6 := sixfree_Ecs_sq hpP h2 h3
  rw [e] at h6
  have := WX_minimal _ h6
  unfold Ecs
  rwa [← e] at this

/-- **The rank half of BSD for `x³ + y³ = p²` is exactly `L(E, 1) ≠ 0`** (`p ≡ 2, 5 mod 9`, `p ≠ 2`). -/
theorem bsdRank_Ecs_sq_iff {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) (h2 : p ≠ 2) :
    BSDRankHyp (Ecs (p ^ 2)) ↔ ∀ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs (p ^ 2)) →
      ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 3 / 2 < s.re → F s = L W s) → F 1 ≠ 0 :=
  forall_congr' fun W => imp_congr_right fun _ => rankAt_iff_of_rank_zero (Ecs_sq_rank hp h9 h2)

/-! ## Guards -/

/-- info: 'TDLean.Millennium.BSD.CS.curve_pointsSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CS.curve_pointsSq

/-- info: 'TDLean.Audit.BridgeBSDCubeRank.Ecs_sq_rank' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ecs_sq_rank

/-- info: 'TDLean.Audit.BridgeBSDCubeRank.Ecs_sq_minimal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ecs_sq_minimal

/-- info: 'TDLean.Audit.BridgeBSDCubeRank.bsdRank_Ecs_sq_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bsdRank_Ecs_sq_iff

end TDLean.Audit.BridgeBSDCubeRank
