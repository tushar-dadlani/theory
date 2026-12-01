import TDLean.Millennium.BSD41Step
import TDLean.Millennium.BSD41CurveIndep
import TDLean.Millennium.BSD
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Bridge: `y² = x³ − 1681x` has rank `2` over `ℚ`

For mathlib's curve `E41 : y² = x³ − 1681x` (the congruent-number curve for `41`, conductor
`53792 = 2⁵ · 41²`, full rational 2-torsion `{O, (0, 0), (41, 0), (−41, 0)}`):

* **`E41_good`** (`BSD41Step`): for every rational point `R`, `2R ∈ ℤP₁ + ℤP₂`, `P₁ = (−9, 120)`,
  `P₂ = (841, 24360)` (the choice-free descent `CF41.desc41` on the reduced integer triple of `R`);
* `P12_indep` (`BSD41CurveIndep`): `aP₁ + bP₂ = 0 ⇒ a = b = 0` (none of the fifteen classes
  `ε₁P₁ + ε₂P₂ + T ≠ 0` is a double — the choice-free `CF41.no_half41` on integer triples — then
  infinite descent);
* **`E41_rank`**: `Module.rank ℤ E41(ℚ) = 2`;
* **`W41_minimal`**: `y² = x³ − 1681x` over `ℤ` (`Δ = 2⁶ · 41⁶`) is a global minimal model of `E41`.

Classical tier (mathlib's `ℚ`, the point group and `Module.rank`); the classical part is only the
translation between mathlib's points and integer triples and the group theory.
-/

namespace TDLean.Millennium.BSD

open WeierstrassCurve WeierstrassCurve.Affine
open Q41

/-- **`y² = x³ − 1681x` has rank `2` over `ℚ`.** -/
theorem E41_rank : Module.rank ℤ E41.toAffine.Point = 2 := by
  apply le_antisymm
  · set N := Submodule.span ℤ ({P1, P2} : Set Pt)
    have hN : Module.rank ℤ N ≤ 2 := by
      refine (rank_span_le _).trans ?_
      refine (Cardinal.mk_insert_le).trans ?_
      rw [Cardinal.mk_singleton]; norm_num
    have hmem : ∀ R : Pt, R + R ∈ N := by
      intro R
      obtain ⟨a, b, h⟩ := E41_good R
      rw [h]
      exact N.add_mem (N.smul_mem a (Submodule.subset_span (by simp)))
        (N.smul_mem b (Submodule.subset_span (by simp)))
    have := rank_le (R := ℤ) (M := E41.toAffine.Point) (n := 2) ?_
    · simpa using this
    intro s hs
    let w : s → N := fun i => ⟨(i : Pt) + (i : Pt), hmem i⟩
    have hw : LinearIndependent ℤ w := by
      rw [linearIndependent_iff'] at hs ⊢
      intro t g hg i hi
      have h2 : ∑ j ∈ t, (2 * g j) • (j : Pt) = 0 := by
        have := congrArg Subtype.val hg
        simp only [w, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at this
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm, mul_zsmul, two_zsmul]
      have := hs t (fun j => 2 * g j) h2 i hi
      simp only at this
      omega
    have hc := hw.cardinal_le_rank
    have : (s.card : Cardinal) ≤ 2 := by
      rw [← Cardinal.mk_coe_finset]; exact hc.trans hN
    exact_mod_cast this
  · have hli : LinearIndependent ℤ ![P1, P2] :=
      LinearIndependent.pair_iff.mpr fun s t h => P12_indep _ s t le_rfl h
    have := hli.cardinal_le_rank
    simpa using this

/-! ## The minimal model -/

/-- `y² = x³ − 1681x` over `ℤ`. -/
def W41 : WeierstrassCurve ℤ := ⟨0, 0, 0, -1681, 0⟩

theorem W41_disc : W41.Δ = 304006671424 := by decide

theorem W41_model : IsModelOf W41 E41 := by
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext <;> simp [E41, W41, WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma val_prime_le41 (p q : ℕ) [hp : Fact p.Prime] (hq : q.Prime) :
    padicValNat p q = if p = q then 1 else 0 := by
  split_ifs with h
  · subst h; exact padicValNat.self hp.out.one_lt
  · exact padicValNat.eq_zero_of_not_dvd fun hd => h ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp hd)

lemma val_disc41_le (p : ℕ) [hp : Fact p.Prime] : padicValNat p 304006671424 ≤ 6 := by
  rw [show (304006671424 : ℕ) = 2 ^ 6 * 41 ^ 6 by norm_num,
    padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.pow _ (by norm_num), padicValNat.pow _ (by norm_num),
    val_prime_le41 p 2 Nat.prime_two, val_prime_le41 p 41 (by decide)]
  split_ifs <;> omega

/-- **`y² = x³ − 1681x` is a global minimal model of `E41`.** -/
theorem W41_minimal : IsMinimalModel W41 E41 := by
  refine ⟨W41_model, fun W' ⟨C, hC⟩ p hp => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hΔ := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, Q41.E41_Δ, WeierstrassCurve.baseChange, map_Δ] at hΔ
  set u : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hu : u ≠ 0 := Units.ne_zero _
  have hD : ((W'.Δ : ℤ) : ℚ) = u ^ 12 * 304006671424 := by
    rw [hΔ]; simp
  have hv := congrArg (padicValRat p) hD
  rw [padicValRat.of_int, padicValRat.mul (pow_ne_zero _ hu) (by norm_num),
    padicValRat.pow hu] at hv
  have h6 : padicValRat p (304006671424 : ℚ) = (padicValNat p 304006671424 : ℤ) := by
    exact_mod_cast padicValRat.of_nat (p := p) (n := 304006671424)
  rw [h6] at hv
  have hle := val_disc41_le p
  have hW : padicValInt p W41.Δ = padicValNat p 304006671424 := by
    rw [W41_disc]; rfl
  rw [hW]
  have hu0 : 0 ≤ padicValRat p u := by
    by_contra h
    push_neg at h
    have : (0 : ℤ) ≤ (padicValInt p W'.Δ : ℤ) := Int.natCast_nonneg _
    omega
  omega

end TDLean.Millennium.BSD
