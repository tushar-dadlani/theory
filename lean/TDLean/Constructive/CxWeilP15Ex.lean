/-
  TDLean.Constructive.CxWeilP15Ex -- **W950: a concrete member of the class of `weil_pos_P15`** (Move 11).

  The hypothesis `hpos` of `Cx.weil_pos_P15` (W949) asks that every frequency of the pair list `pwlPr f.K` be
  nonnegative. The pair list contains `x_l − x_k` only for `k` before `l` in the knot list, so `hpos` holds whenever
  the knots are listed in increasing order: a normalisation, not a restriction. As a check that the theorem is not
  vacuous, the hat function of half-width `1/5` (knots `−1/5, 0, 1/5`, slope jumps `1, −2, 1`) is a member, and
  Weil's functional at it is nonnegative:

  * **`Cx.hat15`** : `PWL (1/5)`; **`Cx.hat15_pos`**: its pair list has nonnegative frequencies;
  * **`Cx.weil_nonneg_hat15`** : `0 ≤ Re gWArith hat15.spec.adm`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilP15Fin

namespace TDLean.Constructive

namespace Cx

/-- The hat function of half-width `1/5`: knots `−1/5, 0, 1/5` with slope jumps `1, −2, 1`. -/
def hat15K : List (Q × Q) := [(⟨-1, 5, by decide⟩, ⟨1, 1, by decide⟩), (⟨0, 1, by decide⟩, ⟨-2, 1, by decide⟩),
  (⟨1, 5, by decide⟩, ⟨1, 1, by decide⟩)]

/-- **The hat of half-width `1/5` is in the class `PWL (1/5)`.** -/
def hat15 : PWL p15a where
  K := hat15K
  s0 := CE.eqv [] (e1 := .add (.const ⟨1, 1, by decide⟩) (.add (.const ⟨-2, 1, by decide⟩)
      (.add (.const ⟨1, 1, by decide⟩) (.const 0)))) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)
  s1 := CE.eqv [] (e1 := .add (.mul (.const ⟨1, 1, by decide⟩) (.const ⟨-1, 5, by decide⟩))
      (.add (.mul (.const ⟨-2, 1, by decide⟩) (.const ⟨0, 1, by decide⟩))
      (.add (.mul (.const ⟨1, 1, by decide⟩) (.const ⟨1, 5, by decide⟩)) (.const 0)))) (e2 := .const 0)
      (fun v => by pwcer) (fun v => by pwcer)
  sup := by
    intro p hp
    simp only [hat15K, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide

/-- Its pair list has nonnegative frequencies (the knots are listed in increasing order). -/
theorem hat15_pos : ∀ q, q ∈ hat15.spec.L → Q.Le 0 q.1 := by
  intro q hq
  simp only [PWL.spec, hat15, hat15K, pwlPr, List.map, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> decide

/-- **Weil's functional at the hat of half-width `1/5` is nonnegative**, as an instance of `weil_nonneg_P15`. -/
theorem weil_nonneg_hat15 : R.Le (R.ofQ 0) (gWArith hat15.spec.adm).re :=
  weil_nonneg_P15 hat15 hat15_pos

end Cx

end TDLean.Constructive
