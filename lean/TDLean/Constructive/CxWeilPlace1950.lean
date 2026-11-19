/-
  TDLean.Constructive.CxWeilPlace1950 -- **W1016: the archimedean place alone is not positive on `PWL(19/50)`**
  (move 13, item L6, negative half).

  * **`Cx.f1950`** : `PWL (19/50)`, the odd function `Σ c_i·hat_i` (79 hats of half-width `19/2000`, `c` piecewise
    linear in the index with nodes `0, 6, 14, 24, 39` and values `70, 100, 120, 100, 0`, odd), 10 knots, 45 pairs;
  * **`Cx.arch_neg_P1950`**: `Re gwInf(f1950) ≤ −(1/100)·gwInt0(f1950)` (value `≈ −0.0158·π‖f‖²`;
    `gwInt0 = π·g(0) = π‖f‖²`), with `gwInt0(f1950) ≥ 3/2`;
  * **`Cx.arch_not_pos_1950`**: some `f ∈ PWL(19/50)` with sorted knots has `Re gwInf(f ∗ f̃) < 0`.

  At support `19/50` the window `[−19/50, 19/50]` sees only the prime power `2` (`2·19/50 < log 3`), so the full form is
  `W_∞ + W_2` there (`Cx.CxWeilPrime1950`); this module shows that `W_∞` alone fails. Not progress on RH; RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilPlaceS

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

abbrev w1950a : Q := ⟨19, 50, by decide⟩

/-- The knots of `f1950` (slope jumps of `Σ c_i·hat_i`, 79 hats of half-width 19/2000; `c` odd and piecewise linear in the index with nodes 0, 6, 14, 24, 39 and values 70, 100, 120, 100, 0). -/
def f1950K : List (Q × Q) := [(⟨-19, 50, by decide⟩, ⟨70, 1, by decide⟩), (⟨-741, 2000, by decide⟩, ⟨-65, 1, by decide⟩), (⟨-627, 2000, by decide⟩, ⟨-5, 2, by decide⟩), (⟨-19, 80, by decide⟩, ⟨-9, 2, by decide⟩), (⟨-57, 400, by decide⟩, ⟨-14, 3, by decide⟩), (⟨57, 400, by decide⟩, ⟨14, 3, by decide⟩), (⟨19, 80, by decide⟩, ⟨9, 2, by decide⟩), (⟨627, 2000, by decide⟩, ⟨5, 2, by decide⟩), (⟨741, 2000, by decide⟩, ⟨65, 1, by decide⟩), (⟨19, 50, by decide⟩, ⟨-70, 1, by decide⟩)]

/-- **`f1950` is in the class `PWL w1950a`.** -/
def f1950 : PWL w1950a where
  K := f1950K
  s0 := CE.eqv [] (e1 := .add (.const ⟨70, 1, by decide⟩) (.add (.const ⟨-65, 1, by decide⟩) (.add (.const ⟨-5, 2, by decide⟩) (.add (.const ⟨-9, 2, by decide⟩) (.add (.const ⟨-14, 3, by decide⟩) (.add (.const ⟨14, 3, by decide⟩) (.add (.const ⟨9, 2, by decide⟩) (.add (.const ⟨5, 2, by decide⟩) (.add (.const ⟨65, 1, by decide⟩) (.add (.const ⟨-70, 1, by decide⟩) (.const 0))))))))))) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)
  s1 := CE.eqv [] (e1 := .add (.mul (.const ⟨70, 1, by decide⟩) (.const ⟨-19, 50, by decide⟩)) (.add (.mul (.const ⟨-65, 1, by decide⟩) (.const ⟨-741, 2000, by decide⟩)) (.add (.mul (.const ⟨-5, 2, by decide⟩) (.const ⟨-627, 2000, by decide⟩)) (.add (.mul (.const ⟨-9, 2, by decide⟩) (.const ⟨-19, 80, by decide⟩)) (.add (.mul (.const ⟨-14, 3, by decide⟩) (.const ⟨-57, 400, by decide⟩)) (.add (.mul (.const ⟨14, 3, by decide⟩) (.const ⟨57, 400, by decide⟩)) (.add (.mul (.const ⟨9, 2, by decide⟩) (.const ⟨19, 80, by decide⟩)) (.add (.mul (.const ⟨5, 2, by decide⟩) (.const ⟨627, 2000, by decide⟩)) (.add (.mul (.const ⟨65, 1, by decide⟩) (.const ⟨741, 2000, by decide⟩)) (.add (.mul (.const ⟨-70, 1, by decide⟩) (.const ⟨19, 50, by decide⟩)) (.const 0))))))))))) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)
  sup := by
    intro p hp
    simp only [f1950K, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


theorem f1950_pos : SpecPos f1950.spec.L := gePos_of _ (by decide +kernel)

theorem f1950_B : Q.Le (spAbsq f1950.spec.L) (mq 33849) := by decide +kernel

theorem f1950_chk : (geOK f1950.spec.L && geChOK f1950.spec.L) = true := by decide +kernel

theorem f1950_hi : Q.Le (geInfI f1950.spec.L 20).2 (-(⟨1, 100, by decide⟩ * (piU * gS0q f1950.spec.L))) := by decide +kernel

theorem f1950_g0 : Q.Le ⟨3, 2, by decide⟩ (piL * gS0q f1950.spec.L) := by decide +kernel

/-- **`Re gwInf(f1950 ∗ f̃1950) ≤ −(1/100)·gwInt0(f1950)`**, and `gwInt0(f1950) ≥ 3/2`. -/
theorem arch_neg_P1950 :
    R.Le (gwInf f1950.spec.adm).re (-(R.ofQ ⟨1, 100, by decide⟩ * (gwInt0 f1950.spec.adm).re)) ∧
    R.Le (R.ofQ ⟨3, 2, by decide⟩) (gwInt0 f1950.spec.adm).re := by
  have hc := f1950_chk
  simp only [Bool.and_eq_true] at hc
  have hg : Q.Le 0 (gS0q f1950.spec.L) := by decide +kernel
  have h1 := (geInf_in f1950.spec f1950_pos f1950_B 20 hc.1 hc.2).1.2
  have h2 := ge_neg_bd (by decide) hg f1950_hi
  have e : R.Eqv (-(R.ofQ ⟨1, 100, by decide⟩ * (R.pi * R.ofQ (gS0q f1950.spec.L))))
      (-(R.ofQ ⟨1, 100, by decide⟩ * (gwInt0 f1950.spec.adm).re)) :=
    R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm (spInt0_val f1950.spec f1950_pos).1))
  exact ⟨R.le_trans h1 (R.le_trans h2 (R.le_of_eqv e)), ge_int0_lo f1950.spec f1950_pos f1950_g0 hg⟩

/-- **The archimedean part of Weil's form is not positive on `PWL(19/50)`**: there is a test function with sorted
    knots in `[−19/50, 19/50]` and `π‖f‖² ≥ 3/2` whose archimedean part is `≤ −(1/100)·π‖f‖² < 0`. -/
theorem arch_not_pos_1950 : ∃ f : PWL w1950a, (∀ q, q ∈ f.spec.L → Q.Le 0 q.1) ∧
    R.Le (R.ofQ ⟨3, 2, by decide⟩) (gwInt0 f.spec.adm).re ∧
    R.Le (gwInf f.spec.adm).re (-(R.ofQ ⟨1, 100, by decide⟩ * (gwInt0 f.spec.adm).re)) :=
  ⟨f1950, specPos_mem _ f1950_pos, arch_neg_P1950.2, arch_neg_P1950.1⟩

end Cx

end TDLean.Constructive
