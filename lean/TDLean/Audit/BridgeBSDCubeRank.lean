import TDLean.Millennium.BSDCubeSPL
import TDLean.Audit.BSDSMinimal
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Bridge: `x³ + y³ = p` has rank `0` over `ℚ` for every prime `p ≡ 2, 5 (mod 9)` (classical)

`E_p : x³ + y³ = p` is `Ecs p := EQ (−432p²) : Y² = X³ − 432p²` (`X = 12p/(x + y)`,
`Y = 36p(x − y)/(x + y)`). The choice-free `CS.curve_pointsCS` (Sylvester–Pépin–Lucas, integer
projective points) gives, for every prime `p ≡ 2, 5 (mod 9)`:

* `Ecs_affine`: an affine rational point forces `p = 2` and is `(12, 0)` (`1³ + 1³ = 2`);
* `Ecs_two_torsion`: `P + P = 0` for every rational point (`E_p(ℚ) = 0` for `p ≠ 2`,
  `E_2(ℚ) = ℤ/2`);
* **`Ecs_rank`**: `Module.rank ℤ (Ecs p)(ℚ) = 0`;
* **`Ecs_minimal`**: for odd `p`, `y² + y = x³ − (27p² + 1)/4` (`WX`, via `X = 4x`, `Y = 8y + 4`)
  is a global minimal model (`BSDSMinimal.WX_minimal`: `−432p²` is sixth-power-free and
  `≡ 16 (mod 64)`); **`Ecs2_minimal`**: `y² = x³ − 27` is a global minimal model of `Ecs 2`
  (`Y² = X³ − 1728`, scaled by `u = 2`);
* **`rank_Ecs`**: `∃ W, IsMinimalModel W (Ecs p) ∧ Module.rank ℤ (Ecs p)(ℚ) = 0`, the form of
  `rank_Ep`;
* **`bsdRank_Ecs_iff`**: `BSDRankHyp (Ecs p)` (`Audit/BSDHyp`) is equivalent to: every entire
  continuation of `L W` (`W` any global minimal model) is nonzero at `1`. So the rank half of BSD
  for `x³ + y³ = p` is exactly `L(E_p, 1) ≠ 0`.

Classical tier (mathlib's `ℚ`, point group, `Module.rank`, `padicValRat`).
-/

namespace TDLean.Audit.BridgeBSDCubeRank

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Millennium.BSD TDLean.Audit.BSDSMinimal
open TDLean.Audit.BSDHyp
open TDLean.Factor.EuclidLoop (IsPrime)

/-- `x³ + y³ = p` in Weierstrass form: `Y² = X³ − 432p²` over `ℚ`. -/
def Ecs (p : ℕ) : WeierstrassCurve ℚ := EQ (-432 * (p : ℤ) ^ 2)

theorem Ecs_affine {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) {x y : ℚ}
    (h : (Ecs p).toAffine.Equation x y) : p = 2 ∧ y = 0 ∧ x = 12 := by
  rw [Affine.equation_iff] at h
  simp only [Ecs, EQ] at h
  have hy2 : y ^ 2 = x ^ 3 - 432 * (p : ℚ) ^ 2 := by push_cast at h; linear_combination h
  set X : ℤ := x.num * y.den
  set Y : ℤ := y.num * x.den
  set Z : ℤ := x.den * y.den
  have hZ0 : (Z : ℚ) ≠ 0 := by simp [Z]
  have hZ : Z ≠ 0 := by exact_mod_cast hZ0
  have hX : (X : ℚ) = x * Z := by
    simp only [X, Z]; push_cast; rw [← Rat.mul_den_eq_num x]; ring
  have hY : (Y : ℚ) = y * Z := by
    simp only [Y, Z]; push_cast; rw [← Rat.mul_den_eq_num y]; ring
  have heq : Y ^ 2 * Z = X ^ 3 - 432 * (p : ℤ) ^ 2 * Z ^ 3 := by
    have : ((Y ^ 2 * Z : ℤ) : ℚ) = ((X ^ 3 - 432 * (p : ℤ) ^ 2 * Z ^ 3 : ℤ) : ℚ) := by
      push_cast; rw [hX, hY]; linear_combination (Z : ℚ) ^ 3 * hy2
    exact_mod_cast this
  obtain ⟨hp2, hY0, hXZ⟩ := CS.curve_pointsCS hp h9 X Y Z hZ heq
  refine ⟨hp2, ?_, ?_⟩
  · have : (Y : ℚ) = 0 := by rw [hY0]; simp
    rw [hY] at this
    exact (mul_eq_zero.mp this).resolve_right hZ0
  · have : (X : ℚ) = 12 * Z := by rw [hXZ]; push_cast; ring
    rw [hX] at this
    exact mul_right_cancel₀ hZ0 this

/-- Every rational point of `x³ + y³ = p` is `2`-torsion (`p ≡ 2, 5 mod 9` prime). -/
theorem Ecs_two_torsion {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5)
    (P : (Ecs p).toAffine.Point) : P + P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hy := (Ecs_affine hp h9 h.1).2.1
    have hneg : -(Point.some x y h) = Point.some x y h := by
      rw [Point.neg_some]
      congr 1
      simp [Affine.negY, Ecs, EQ, hy]
    calc Point.some x y h + Point.some x y h = Point.some x y h + -(Point.some x y h) := by
          rw [hneg]
      _ = 0 := add_neg_cancel _

/-- For `p ≠ 2` there is no affine rational point at all: `E_p(ℚ) = 0`. -/
theorem Ecs_trivial {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) (h2 : p ≠ 2)
    (P : (Ecs p).toAffine.Point) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y h => exact absurd (Ecs_affine hp h9 h.1).1 h2

/-- **`x³ + y³ = p` has rank `0` over `ℚ` for every prime `p ≡ 2, 5 (mod 9)`.** -/
theorem Ecs_rank {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) :
    Module.rank ℤ (Ecs p).toAffine.Point = 0 :=
  rank_eq_zero_iff.mpr fun P => ⟨2, by decide, by rw [two_smul]; exact Ecs_two_torsion hp h9 P⟩

/-! ## Minimal models -/

theorem isPrime_natCS {p : ℕ} (hp : IsPrime p) : p.Prime := Nat.prime_def.mpr hp

/-- `−432p² = −2⁴3³p²` is sixth-power-free for a prime `p ≥ 5`. -/
theorem sixfree_Ecs {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    SixthPowerFree (-432 * (p : ℤ) ^ 2) := by
  intro q hq hd
  have hd' : q ^ 6 ∣ 2 ^ 4 * 3 ^ 3 * p ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_natCast] at this
    simpa using this
  by_cases hqp : q = p
  · subst hqp
    have h4 : q ^ 4 * q ^ 2 ∣ 2 ^ 4 * 3 ^ 3 * q ^ 2 := by rw [← pow_add]; exact hd'
    have h4' : q ^ 4 ∣ 2 ^ 4 * 3 ^ 3 :=
      Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos 2) h4
    have hq1 : q ∣ 2 ^ 4 * 3 ^ 3 := dvd_trans (dvd_pow_self q (by norm_num)) h4'
    rcases (Nat.Prime.dvd_mul hp).mp hq1 with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
  · have hc : Nat.Coprime (q ^ 6) (p ^ 2) :=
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

theorem Ecs_D16 {p : ℕ} (hodd : p % 2 = 1) :
    -432 * (p : ℤ) ^ 2 = 64 * (-(27 * (p : ℤ) ^ 2 + 1) / 4) + 16 := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (p : ℤ) = 2 * j + 1 := ⟨(p : ℤ) / 2, by omega⟩
  rw [hj]
  have e : -(27 * (2 * j + 1) ^ 2 + 1) = 4 * (-27 * j ^ 2 - 27 * j - 7) := by ring
  rw [e, Int.mul_ediv_cancel_left _ (by norm_num)]
  ring

/-- **`y² + y = x³ − (27p² + 1)/4` is a global minimal model of `x³ + y³ = p`** for every prime
`p ≥ 5` (`X = 4x`, `Y = 8y + 4`). -/
theorem Ecs_minimal {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    IsMinimalModel (WX (-(27 * (p : ℤ) ^ 2 + 1) / 4)) (Ecs p) := by
  have hpP := isPrime_natCS hp
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpP).mp
        (even_iff_two_dvd.mp h)).symm h2
    · exact Nat.odd_iff.mp h
  have e := Ecs_D16 hodd
  have h6 := sixfree_Ecs hpP h2 h3
  rw [e] at h6
  have := WX_minimal _ h6
  unfold Ecs
  rwa [← e] at this

/-- The variable change `X = 4X'`, `Y = 8Y'` (`u = 2`) from `Y² = X³ − 1728` to `Y² = X³ − 27`. -/
theorem Ecs2_change :
    (⟨Units.mk0 2 (by norm_num), 0, 0, 0⟩ : VariableChange ℚ) • Ecs 2 = EQ (-27) := by
  ext
  · rw [variableChange_a₁]; simp [Ecs, EQ]
  · rw [variableChange_a₂]; simp [Ecs, EQ]
  · rw [variableChange_a₃]; simp [Ecs, EQ]
  · rw [variableChange_a₄]; simp [Ecs, EQ]
  · rw [variableChange_a₆]; simp [Ecs, EQ]; norm_num

/-- A global minimal model is unchanged by a change of variables of the curve over `ℚ`. -/
theorem minimal_of_change {E E' : WeierstrassCurve ℚ} (C : VariableChange ℚ) (hC : C • E = E')
    {W : WeierstrassCurve ℤ} (h : IsMinimalModel W E') : IsMinimalModel W E := by
  have key : ∀ W' : WeierstrassCurve ℤ, IsModelOf W' E ↔ IsModelOf W' E' := by
    intro W'
    constructor
    · rintro ⟨C', hC'⟩
      exact ⟨C' * C⁻¹, by rw [mul_smul, ← hC, inv_smul_smul, hC']⟩
    · rintro ⟨C', hC'⟩
      exact ⟨C' * C, by rw [mul_smul, hC, hC']⟩
  exact ⟨(key W).mpr h.1, fun W' hW' => h.2 W' ((key W').mp hW')⟩

theorem sixfree27 : SixthPowerFree (-27) := by
  intro q hq hd
  have := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow, Int.natAbs_natCast] at this
  have hle : q ^ 6 ≤ 27 := Nat.le_of_dvd (by norm_num) (by simpa using this)
  have : 2 ^ 6 ≤ q ^ 6 := Nat.pow_le_pow_left hq.two_le 6
  norm_num at this; omega

/-- **`y² = x³ − 27` is a global minimal model of `x³ + y³ = 2`** (`Y² = X³ − 1728`). -/
theorem Ecs2_minimal : IsMinimalModel (SX.ED (-27)) (Ecs 2) := by
  have h := WS_minimal (-27) (by norm_num) sixfree27
  unfold WS at h
  rw [if_neg (by decide)] at h
  exact minimal_of_change _ Ecs2_change h

/-- **Rank `0` for `x³ + y³ = p`, `p ≡ 2, 5 (mod 9)` prime**, in the form of `rank_Ep`: a global
minimal model exists and `rank E(ℚ) = 0`. -/
theorem rank_Ecs {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs p) ∧
      Module.rank ℤ (Ecs p).toAffine.Point = 0 := by
  by_cases h2 : p = 2
  · subst h2; exact ⟨_, Ecs2_minimal, Ecs_rank hp h9⟩
  · exact ⟨_, Ecs_minimal hp h2 (by omega), Ecs_rank hp h9⟩

/-! ## The rank half of BSD is `L(E_p, 1) ≠ 0` -/

/-- With `rank E(ℚ) = 0`, `RankAt W E` says exactly that every entire continuation of `L W` is
nonzero at `1`. -/
theorem rankAt_iff_of_rank_zero {W : WeierstrassCurve ℤ} {E : WeierstrassCurve ℚ}
    (h0 : Module.rank ℤ E.toAffine.Point = 0) :
    RankAt W E ↔ ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 3 / 2 < s.re → F s = L W s) →
      F 1 ≠ 0 := by
  constructor
  · intro hR F hF hFL
    obtain ⟨r, hr, ho⟩ := hR F hF hFL
    rw [h0] at hr
    have hr0 : r = 0 := by exact_mod_cast hr.symm
    subst hr0
    have := analyticOrderAt_eq_zero.mp (by simpa using ho)
    exact this.resolve_left (not_not.mpr (hF.analyticAt 1))
  · intro hN F hF hFL
    refine ⟨0, by rw [h0]; simp, ?_⟩
    have := analyticOrderAt_eq_zero.mpr (Or.inr (hN F hF hFL))
    simpa using this

/-- **The rank half of BSD for `x³ + y³ = p` is exactly `L(E_p, 1) ≠ 0`** (`p ≡ 2, 5 mod 9`). -/
theorem bsdRank_Ecs_iff {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 2 ∨ p % 9 = 5) :
    BSDRankHyp (Ecs p) ↔ ∀ W : WeierstrassCurve ℤ, IsMinimalModel W (Ecs p) →
      ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ s : ℂ, 3 / 2 < s.re → F s = L W s) → F 1 ≠ 0 :=
  forall_congr' fun W => imp_congr_right fun _ => rankAt_iff_of_rank_zero (Ecs_rank hp h9)

/-! ## Guards -/

/-- info: 'TDLean.Millennium.BSD.CS.curve_pointsCS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CS.curve_pointsCS

/-- info: 'TDLean.Millennium.BSD.CS.spl_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CS.spl_int

/-- info: 'TDLean.Audit.BridgeBSDCubeRank.Ecs_rank' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ecs_rank

/-- info: 'TDLean.Audit.BridgeBSDCubeRank.rank_Ecs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_Ecs

/-- info: 'TDLean.Audit.BridgeBSDCubeRank.bsdRank_Ecs_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bsdRank_Ecs_iff

end TDLean.Audit.BridgeBSDCubeRank
