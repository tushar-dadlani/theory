/-
  TDLean.Constructive.CxPhaseHalf1965 -- **the certified phase `B(393/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `239.611917215794`.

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


abbrev t1965p : Q := ⟨393, 2, by decide⟩

/-- The phase datum at `t = 393/2`. -/
def ph1965 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨77225, 8, by decide⟩, ⟨5545969548167308978680465, 604462909807314587353088, by decide⟩, ⟨5545969548167310187606285, 604462909807314587353088, by decide⟩, ⟨1, 393, by decide⟩, ⟨1538070242378254512813, 604462909807314587353088, by decide⟩, 97⟩

theorem ph1965_ok : phOK t1965p ph1965 && decide (Q.Le ⟨2396101, 10000, by decide⟩ (phBox t1965p ph1965).1) && decide (Q.Le (phBox t1965p ph1965).2 ⟨1198069, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(393/2) ∈ [239.61010, 239.61380]`.** -/
theorem phase_half1965 : R.Le (R.ofQ ⟨2396101, 10000, by decide⟩) (phE (R.ofQ t1965p)).im ∧ R.Le (phE (R.ofQ t1965p)).im (R.ofQ ⟨1198069, 5000, by decide⟩) := by
  have h := ph1965_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
