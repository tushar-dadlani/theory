/-
  TDLean.Constructive.CxPhaseHalf1565 -- **the certified phase `B(313/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `172.946251331033`.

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


abbrev t1565p : Q := ⟨313, 2, by decide⟩

/-- The phase datum at `t = 313/2`. -/
def ph1565 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨48985, 8, by decide⟩, ⟨329425782810065704271539, 37778931862957161709568, by decide⟩, ⟨1317703131240263119317611, 151115727451828646838272, by decide⟩, ⟨1, 313, by decide⟩, dy 3862369668837356975223, 77⟩

theorem ph1565_ok : phOK t1565p ph1565 && decide (Q.Le ⟨21618, 125, by decide⟩ (phBox t1565p ph1565).1) && decide (Q.Le (phBox t1565p ph1565).2 ⟨864743, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(313/2) ∈ [172.94400, 172.94860]`.** -/
theorem phase_half1565 : R.Le (R.ofQ ⟨21618, 125, by decide⟩) (phE (R.ofQ t1565p)).im ∧ R.Le (phE (R.ofQ t1565p)).im (R.ofQ ⟨864743, 5000, by decide⟩) := by
  have h := ph1565_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
