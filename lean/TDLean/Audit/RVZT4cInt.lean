import TDLean.Audit.RVZT4cModel

/-!
# RVZ T4c: integrality of `4·3^{4/3}/(X − 12)` at the `p`-torsion of `E₁ : Y² = X³ − 432`

Route T, milestone M3, item T4c of `docs/rvz_scoping.md` §4.1.

Let `K` be a field of characteristic 0 and `s ∈ K` with `s³ = 3`. For every affine point `P = (X, Y)` of
`E₁ : Y² = X³ − 432` over `K` with `n • P = 0`, `n` odd, `3 ∤ n`:

  `X ≠ 12` and `12s/(X − 12) = 4·3^{4/3}/(X − 12)` is an algebraic integer   (`T4c_integral`).

Proof (as in the scoping doc, but without any localisation argument):
* in the `ξ`-model `Wm s : η² − η = ξ³ + s²ξ² + sξ` (`X = 12 + u²ξ`, `u = 2s²`, `u² = 12s`) the point has
  `preΨₙ^{Wm}(ξ) = 0` (T4a `zsmul_some_eq_zero_iff_preΨ_odd` on `E₁` and `preΨ_eval_odd`);
* `preΨₙ^{Wm}` has coefficients in `ℤ[s]`, which is integral over `ℤ` (`Wm s` is defined over the integral
  closure `A` of `ℤ` in `K`);
* its constant term is `preΨₙ^{Wm}(0) = χ₃(n) = ±1` (`preΨ_Wm_zero`: T4b, `ψₙ(12, −36) = χ₃(n)·72^{(n²−1)/3}`,
  and `u^{n² − 1} = 72^{(n²−1)/3}`);
* so `1/ξ` is a root of the reversed polynomial, which is monic up to the unit `±1`: `1/ξ` is integral over `A`,
  hence over `ℤ`.
Classical (Audit tier).
-/

open Polynomial WeierstrassCurve TDLean.Millennium.RVZEds

namespace TDLean.Audit.RVZT4c

variable {K : Type*} [Field K] [CharZero K] {s : K} (hs : s ^ 3 = 3)
include hs

lemma s_ne_zero : s ≠ 0 := by
  rintro rfl; norm_num at hs

lemma uu_ne_zero : uu s ≠ 0 := by
  unfold uu; exact mul_ne_zero two_ne_zero (pow_ne_zero _ (s_ne_zero hs))

lemma uu_cube : uu s ^ 3 = 72 := by
  unfold uu; linear_combination 8 * (s ^ 3 + 3) * hs

lemma uu_sq : uu s ^ 2 = 12 * s := by
  unfold uu; linear_combination 4 * s * hs

lemma isIntegral_s : IsIntegral ℤ s :=
  ⟨X ^ 3 - C 3, monic_X_pow_sub_C _ (by norm_num), by simp [hs]⟩

omit [CharZero K] hs in
/-- `E₁`'s `preΨₙ` over `K`, evaluated at `12`, is the cast of `edsF n` (`n` odd). -/
lemma E1K_preΨ_eval_twelve (m : ℕ) :
    ((E1K K).preΨ ((2 * m + 1 : ℕ) : ℤ)).eval 12 = (edsF (2 * m + 1) : K) := by
  rw [E1K, baseChange, map_preΨ, eval_map, ← RVZEdsBridge.E1_preΨ_odd m,
    show (12 : K) = algebraMap ℤ K 12 by simp, eval₂_hom]
  simp

/-- **Constant term.** `preΨₙ^{Wm}(0) = χ₃(n)` for odd `n` with `3 ∤ n`. -/
theorem preΨ_Wm_zero (m : ℕ) (h3 : (2 * m + 1) % 3 ≠ 0) :
    ((Wm s).preΨ ((2 * m + 1 : ℕ) : ℤ)).eval 0 = (chi3 (2 * m + 1) : K) := by
  have key := preΨ_eval_odd hs m 0
  rw [mul_zero, add_zero, E1K_preΨ_eval_twelve m, edsF] at key
  set n := 2 * m + 1 with hn
  have hdiv : n ^ 2 = 1 + 3 * ((n * n - 1) / 3) := by
    have h1 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2 : (n * n - 1) % 3 = 0 := by
      rcases mod3_cases n with h | h | h
      · exact absurd (by omega) h3
      · rw [h]; ring_nf; omega
      · rw [h]; ring_nf; omega
    rw [sq]; omega
  rw [hdiv, pow_add, pow_one, pow_mul, uu_cube hs] at key
  have hne : uu s * (72 : K) ^ ((n * n - 1) / 3) ≠ 0 :=
    mul_ne_zero (uu_ne_zero hs) (pow_ne_zero _ (by norm_num))
  apply mul_left_cancel₀ hne
  push_cast at key
  linear_combination -key

omit hs in
lemma chi3_sq (n : ℕ) (h3 : n % 3 ≠ 0) : chi3 n * chi3 n = 1 := by
  unfold chi3
  rcases mod3_cases n with h | h | h
  · exact absurd (by omega) h3
  · rw [if_pos (by omega)]; norm_num
  · rw [if_neg (by omega), if_pos (by omega)]; norm_num

omit hs in
/-- The model `Wm s` over the integral closure of `ℤ` in `K`. -/
noncomputable def WA (sA : integralClosure ℤ K) : WeierstrassCurve (integralClosure ℤ K) :=
  ⟨0, sA ^ 2, -1, sA, 0⟩

omit hs in
lemma Wm_eq_map (sA : integralClosure ℤ K) (hsA : (sA : K) = s) :
    Wm s = (WA sA).map (algebraMap (integralClosure ℤ K) K) := by
  subst hsA
  ext <;> simp [Wm, WA] <;> rfl

omit hs in
/-- A nonzero root `ξ` of `g ∈ A[X]` whose constant term is a unit `c` with `c² = 1` has `1/ξ` integral
over `A` (root of the reversed polynomial, made monic by `C c`). -/
lemma isIntegral_inv_of_root {A : Type*} [CommRing A] [IsDomain A] [Algebra A K] (g : A[X]) {c : A}
    (hc : g.coeff 0 = c) (hcc : c * c = 1) {ξ : K} (hξ : ξ ≠ 0)
    (hg : eval₂ (algebraMap A K) ξ g = 0) : IsIntegral A ξ⁻¹ := by
  have hcne : g.coeff 0 ≠ 0 := by
    rw [hc]; rintro h0; rw [h0, zero_mul] at hcc; exact zero_ne_one hcc
  haveI : Invertible ξ := invertibleOfNonzero hξ
  have hrev : eval₂ (algebraMap A K) ξ⁻¹ g.reverse = 0 := by
    have := (eval₂_reverse_eq_zero_iff (algebraMap A K) ξ g).mpr hg
    rwa [invOf_eq_inv] at this
  have hmonic : (C c * g.reverse).Monic := by
    rw [Monic.def, leadingCoeff_C_mul_of_isUnit (IsUnit.of_mul_eq_one c hcc), reverse_leadingCoeff,
      trailingCoeff_eq_coeff_zero hcne, hc, hcc]
  exact ⟨C c * g.reverse, hmonic, by rw [eval₂_mul, hrev, mul_zero]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The integrality step: a nonzero root `ξ` of `preΨₙ^{Wm}` whose constant term `c` has `c² = 1`
has `1/ξ` integral over `ℤ`. -/
lemma core_integral (n : ℤ) {ξ : K} (hξ0 : ξ ≠ 0) (hroot : ((Wm s).preΨ n).eval ξ = 0) {c : K}
    (hc0 : ((Wm s).preΨ n).eval 0 = c) (hchi : c * c = 1) : IsIntegral ℤ ξ⁻¹ := by
  let sA : integralClosure ℤ K := ⟨s, isIntegral_s hs⟩
  let g := (WA sA).preΨ n
  have hmap : g.map (algebraMap (integralClosure ℤ K) K) = (Wm s).preΨ n := by
    rw [Wm_eq_map sA rfl, map_preΨ]
  have hinj : Function.Injective (algebraMap (integralClosure ℤ K) K) := Subtype.val_injective
  have hcK : algebraMap (integralClosure ℤ K) K (g.coeff 0) = c := by
    have h1 : (g.map (algebraMap (integralClosure ℤ K) K)).coeff 0 = c := by
      rw [hmap, coeff_zero_eq_eval_zero, hc0]
    rwa [coeff_map] at h1
  have hcc : g.coeff 0 * g.coeff 0 = 1 := by
    apply hinj; rw [map_mul, hcK, hchi, map_one]
  have hg0 : eval₂ (algebraMap (integralClosure ℤ K) K) ξ g = 0 := by
    rw [← eval_map, hmap, hroot]
  have hint : IsIntegral (integralClosure ℤ K) ξ⁻¹ := isIntegral_inv_of_root g rfl hcc hξ0 hg0
  exact isIntegral_trans _ hint


/-- **T4c.** For `P = (X, Y) ∈ E₁(K)` with `n • P = 0`, `n` odd, `3 ∤ n`: `X ≠ 12` and
`12s/(X − 12)` (`= 4·3^{4/3}/(X − 12)`) is an algebraic integer. -/
theorem T4c_integral [DecidableEq K] (m : ℕ) (h3 : (2 * m + 1) % 3 ≠ 0) {X Y : K}
    (h : (E1K K).toAffine.Nonsingular X Y)
    (htor : ((2 * m + 1 : ℕ) : ℤ) • Affine.Point.some X Y h = 0) :
    X ≠ 12 ∧ IsIntegral ℤ (12 * s / (X - 12)) := by
  set n : ℤ := ((2 * m + 1 : ℕ) : ℤ) with hn
  have hu := uu_ne_zero hs
  -- the ξ-coordinate
  set ξ := (X - 12) / uu s ^ 2 with hξ
  have hX : 12 + uu s ^ 2 * ξ = X := by
    rw [hξ, mul_div_cancel₀ _ (pow_ne_zero 2 hu)]; ring
  have hroot : ((Wm s).preΨ n).eval ξ = 0 := by
    have h0 := ((E1K K).zsmul_some_eq_zero_iff_preΨ_odd h m).mp htor
    have key := preΨ_eval_odd hs m ξ
    rw [hX, h0, mul_zero] at key
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hu)
  have hc0 : ((Wm s).preΨ n).eval 0 = (chi3 (2 * m + 1) : K) := preΨ_Wm_zero hs m h3
  have hchi : (chi3 (2 * m + 1) : K) * (chi3 (2 * m + 1) : K) = 1 := by
    exact_mod_cast chi3_sq _ h3
  have hc0ne : ((Wm s).preΨ n).eval 0 ≠ 0 := by
    rw [hc0]; intro h0; rw [h0, zero_mul] at hchi; exact zero_ne_one hchi
  have hξ0 : ξ ≠ 0 := by
    rintro h0; rw [h0] at hroot; exact hc0ne hroot
  have hX12 : X ≠ 12 := by
    intro h12; apply hξ0; rw [hξ, h12, sub_self, zero_div]
  refine ⟨hX12, ?_⟩
  -- 12s/(X − 12) = 1/ξ
  have hinv : 12 * s / (X - 12) = ξ⁻¹ := by
    rw [hξ, inv_div, uu_sq hs]
  rw [hinv]
  exact core_integral hs ((2 * m + 1 : ℕ) : ℤ) hξ0 hroot hc0 hchi

end TDLean.Audit.RVZT4c

/-! Axioms. -/
#print axioms TDLean.Audit.RVZT4c.preΨ_Wm_zero
#print axioms TDLean.Audit.RVZT4c.T4c_integral
