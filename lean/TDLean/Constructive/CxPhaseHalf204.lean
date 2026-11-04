/-
  TDLean.Constructive.CxPhaseHalf204 -- **the certified phase `B(204)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `252.592998632158`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert

namespace TDLean.Constructive

open Q

namespace Cx

-- Synchronous elaboration: with `Elab.async` each `decide +kernel` theorem is slower by ~0.3 s per
-- preceding theorem in the file (quadratic); see W575.
set_option Elab.async false
set_option linter.style.longLine false


abbrev t204p : Q := ⟨204, 1, by decide⟩

/-- The phase datum at `t = 204`. -/
def ph204 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨166465, 16, by decide⟩, ⟨349453292511071677276903, 37778931862957161709568, by decide⟩, ⟨1397813170044287011339067, 151115727451828646838272, by decide⟩, ⟨1, 408, by decide⟩, ⟨740761886536782024829, 302231454903657293676544, by decide⟩, 101⟩

theorem ph204_ok : phOK t204p ph204 && decide (Q.Le ⟨315739, 1250, by decide⟩ (phBox t204p ph204).1) && decide (Q.Le (phBox t204p ph204).2 ⟨631487, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(204) ∈ [252.59120, 252.59480]`.** -/
theorem phase_half204 : R.Le (R.ofQ ⟨315739, 1250, by decide⟩) (phE (R.ofQ t204p)).im ∧ R.Le (phE (R.ofQ t204p)).im (R.ofQ ⟨631487, 2500, by decide⟩) := by
  have h := ph204_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
