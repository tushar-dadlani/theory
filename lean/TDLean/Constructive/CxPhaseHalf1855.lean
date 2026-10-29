/-
  TDLean.Constructive.CxPhaseHalf1855 -- **the certified phase `B(371/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `220.833554097554`.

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


abbrev t1855p : Q := ⟨371, 2, by decide⟩

/-- The phase datum at `t = 371/2`. -/
def ph1855 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨68821, 8, by decide⟩, ⟨5476326772374010175955303, 604462909807314587353088, by decide⟩, ⟨5476326772374011384881123, 604462909807314587353088, by decide⟩, ⟨1, 371, by decide⟩, ⟨1629276134636634574527, 604462909807314587353088, by decide⟩, 91⟩

theorem ph1855_ok : phOK t1855p ph1855 && decide (Q.Le ⟨552079, 2500, by decide⟩ (phBox t1855p ph1855).1) && decide (Q.Le (phBox t1855p ph1855).2 ⟨441671, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(371/2) ∈ [220.83160, 220.83550]`.** -/
theorem phase_half1855 : R.Le (R.ofQ ⟨552079, 2500, by decide⟩) (phE (R.ofQ t1855p)).im ∧ R.Le (phE (R.ofQ t1855p)).im (R.ofQ ⟨441671, 2000, by decide⟩) := by
  have h := ph1855_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
