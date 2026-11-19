/-
  TDLean.Constructive.CxWeilPlace25 -- **W1013: the archimedean place alone is not positive on `PWL(2/5)`**
  (move 13, semi-local Weil forms; the first instance of the generic enclosure W1011–W1012 on a PWL test function).

  * `Cx.ge_neg_bd`, `Cx.ge_int0_lo` (helpers: a rational upper bound `U ≤ −δ·π⁺·g(0)` gives `≤ −δ·gwInt0`);
  * **`Cx.f40`** : `PWL (2/5)`, the odd function `Σ c_i·hat_i` (nine hats of half-width `2/25`,
    `c = (−10, −10, −9, −5, 0, 5, 9, 10, 10)`, scaled by the half-width), ten knots, 45 pairs;
  * **`Cx.arch_neg_P25`**: `Re gwInf(f40) ≤ −(3/100)·gwInt0(f40)` (value `−0.0343·π‖f‖²`; `gwInt0 = π·g(0) = π‖f‖²`),
    with `gwInt0(f40) ≥ 1/4`;
  * **`Cx.arch_not_pos_25`**: some `f ∈ PWL(2/5)` with sorted knots has `Re gwInf(f ∗ f̃) < 0`, i.e. the archimedean
    part of Weil's form (pole + log π + digamma) is not positive on `PWL(2/5)`. Below `a ≈ 0.373` it is (numerically,
    move-13 plan), and the full form with the prime 2 is positive there (numerically; `PWL(7/20)` proved, W994).

  The primes are needed for positivity from support about `0.373` on; this is the first formal statement of that
  necessity on a PWL class. Not progress on RH; RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecGEnc
import TDLean.Constructive.CxPWLClass

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

/-! ## Helpers -/

/-- `U ≤ −δ·π⁺·g` (rational) gives `R.ofQ U ≤ −δ·(π·g)`. -/
theorem ge_neg_bd {U δ g : Q} (hδ : Q.Le 0 δ) (hg : Q.Le 0 g) (hU : Q.Le U (-(δ * (piU * g)))) :
    R.Le (R.ofQ U) (-(R.ofQ δ * (R.pi * R.ofQ g))) := by
  have e : R.Eqv (R.ofQ (-(δ * (piU * g)))) (-(R.ofQ δ * (R.ofQ piU * R.ofQ g))) :=
    RE.eqv [] (e1 := .const (-(δ * (piU * g)))) (e2 := .neg (.mul (.const δ) (.mul (.const piU) (.const g))))
      fun v => Q.eqv_refl _
  refine R.le_trans (R.ofQ_le hU) (R.le_trans (R.le_of_eqv e) (R.neg_le_neg ?_))
  exact R.mul_le_mul_left' (R.ofQ_le hδ) (R.mul_le_mul_nonneg pi_in.2 (R.ofQ_le hg))

theorem ge_int0_lo (S : Spec) (hp : SpecPos S.L) {b : Q} (hb : Q.Le b (piL * gS0q S.L)) (hg : Q.Le 0 (gS0q S.L)) :
    R.Le (R.ofQ b) (gwInt0 S.adm).re := by
  have e : R.Eqv (R.ofQ (piL * gS0q S.L)) (R.ofQ piL * R.ofQ (gS0q S.L)) := ofQ_mul2 _ _
  exact R.le_trans (R.ofQ_le hb) (R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_nonneg pi_in.1 (R.ofQ_le hg))
    (R.le_of_eqv (R.eqv_symm (spInt0_val S hp).1))))

/-! ## The test function -/

abbrev w40a : Q := ⟨2, 5, by decide⟩

/-- The knots of `f40` (slope jumps of `Σ c_i·hat_i`, hats of half-width 2/25 centred on the grid, c = [-10, -10, -9, -5, 0, 5, 9, 10, 10]). -/
def f40K : List (Q × Q) := [(⟨-2, 5, by decide⟩, ⟨-10, 1, by decide⟩), (⟨-8, 25, by decide⟩, ⟨10, 1, by decide⟩), (⟨-6, 25, by decide⟩, ⟨1, 1, by decide⟩), (⟨-4, 25, by decide⟩, ⟨3, 1, by decide⟩), (⟨-2, 25, by decide⟩, ⟨1, 1, by decide⟩), (⟨2, 25, by decide⟩, ⟨-1, 1, by decide⟩), (⟨4, 25, by decide⟩, ⟨-3, 1, by decide⟩), (⟨6, 25, by decide⟩, ⟨-1, 1, by decide⟩), (⟨8, 25, by decide⟩, ⟨-10, 1, by decide⟩), (⟨2, 5, by decide⟩, ⟨10, 1, by decide⟩)]

/-- **`f40` is in the class `PWL w40a`.** -/
def f40 : PWL w40a where
  K := f40K
  s0 := CE.eqv [] (e1 := .add (.const ⟨-10, 1, by decide⟩) (.add (.const ⟨10, 1, by decide⟩) (.add (.const ⟨1, 1, by decide⟩) (.add (.const ⟨3, 1, by decide⟩) (.add (.const ⟨1, 1, by decide⟩) (.add (.const ⟨-1, 1, by decide⟩) (.add (.const ⟨-3, 1, by decide⟩) (.add (.const ⟨-1, 1, by decide⟩) (.add (.const ⟨-10, 1, by decide⟩) (.add (.const ⟨10, 1, by decide⟩) (.const 0))))))))))) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)
  s1 := CE.eqv [] (e1 := .add (.mul (.const ⟨-10, 1, by decide⟩) (.const ⟨-2, 5, by decide⟩)) (.add (.mul (.const ⟨10, 1, by decide⟩) (.const ⟨-8, 25, by decide⟩)) (.add (.mul (.const ⟨1, 1, by decide⟩) (.const ⟨-6, 25, by decide⟩)) (.add (.mul (.const ⟨3, 1, by decide⟩) (.const ⟨-4, 25, by decide⟩)) (.add (.mul (.const ⟨1, 1, by decide⟩) (.const ⟨-2, 25, by decide⟩)) (.add (.mul (.const ⟨-1, 1, by decide⟩) (.const ⟨2, 25, by decide⟩)) (.add (.mul (.const ⟨-3, 1, by decide⟩) (.const ⟨4, 25, by decide⟩)) (.add (.mul (.const ⟨-1, 1, by decide⟩) (.const ⟨6, 25, by decide⟩)) (.add (.mul (.const ⟨-10, 1, by decide⟩) (.const ⟨8, 25, by decide⟩)) (.add (.mul (.const ⟨10, 1, by decide⟩) (.const ⟨2, 5, by decide⟩)) (.const 0))))))))))) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)
  sup := by
    intro p hp
    simp only [f40K, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem f40_pos : SpecPos f40.spec.L := gePos_of _ (by decide +kernel)

theorem f40_posq : ∀ q, q ∈ f40.spec.L → Q.Le 0 q.1 := by
  have h : ∀ L : List (Q × Q), SpecPos L → ∀ q, q ∈ L → Q.Le 0 q.1 := by
    intro L; induction L with
    | nil => intro _ q hq; simp at hq
    | cons p L ih =>
      intro hL q hq
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact hL.1
      · exact ih hL.2 q hq'
  exact h _ f40_pos

theorem f40_B : Q.Le (spAbsq f40.spec.L) (mq 1039) := by decide +kernel

theorem f40_chk : (geOK f40.spec.L && geChOK f40.spec.L) = true := by decide +kernel

theorem f40_hi : Q.Le (geInfI f40.spec.L 20).2 (-(⟨3, 100, by decide⟩ * (piU * gS0q f40.spec.L))) := by decide +kernel

theorem f40_g0 : Q.Le ⟨1, 4, by decide⟩ (piL * gS0q f40.spec.L) := by decide +kernel

/-- **`Re gwInf(f40 ∗ f̃40) ≤ −(3/100)·gwInt0(f40)`**, and `gwInt0(f40) ≥ 1/4`. -/
theorem arch_neg_P25 :
    R.Le (gwInf f40.spec.adm).re (-(R.ofQ ⟨3, 100, by decide⟩ * (gwInt0 f40.spec.adm).re)) ∧
    R.Le (R.ofQ ⟨1, 4, by decide⟩) (gwInt0 f40.spec.adm).re := by
  have hc := f40_chk
  simp only [Bool.and_eq_true] at hc
  have hg : Q.Le 0 (gS0q f40.spec.L) := by decide +kernel
  have h1 := (geInf_in f40.spec f40_pos f40_B 20 hc.1 hc.2).1.2
  have h2 := ge_neg_bd (by decide) hg f40_hi
  have e : R.Eqv (-(R.ofQ ⟨3, 100, by decide⟩ * (R.pi * R.ofQ (gS0q f40.spec.L))))
      (-(R.ofQ ⟨3, 100, by decide⟩ * (gwInt0 f40.spec.adm).re)) :=
    R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm (spInt0_val f40.spec f40_pos).1))
  exact ⟨R.le_trans h1 (R.le_trans h2 (R.le_of_eqv e)), ge_int0_lo f40.spec f40_pos f40_g0 hg⟩

/-- **The archimedean part of Weil's form is not positive on `PWL(2/5)`**: there is a test function with sorted
    knots in `[−2/5, 2/5]` and `‖f‖² ≥ 1/(4π)` whose archimedean part is `≤ −(3/100)·π‖f‖² < 0`. -/
theorem arch_not_pos_25 : ∃ f : PWL w40a, (∀ q, q ∈ f.spec.L → Q.Le 0 q.1) ∧
    R.Le (R.ofQ ⟨1, 4, by decide⟩) (gwInt0 f.spec.adm).re ∧
    R.Le (gwInf f.spec.adm).re (-(R.ofQ ⟨3, 100, by decide⟩ * (gwInt0 f.spec.adm).re)) :=
  ⟨f40, f40_posq, arch_neg_P25.2, arch_neg_P25.1⟩

end Cx

end TDLean.Constructive
