/-
  TDLean.Constructive.CxPhaseHalf16975 -- **the certified phase `B(679/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `194.519573770112`.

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


abbrev t16975p : Q := ⟨679, 4, by decide⟩

/-- The phase datum at `t = 679/4`. -/
def ph16975 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨461045, 64, by decide⟩, ⟨5369061915222676514158107, 604462909807314587353088, by decide⟩, ⟨5369061915222677723083927, 604462909807314587353088, by decide⟩, ⟨2, 679, by decide⟩, ⟨1780445248029628906545, 604462909807314587353088, by decide⟩, 83⟩

theorem ph16975_ok : phOK t16975p ph16975 && decide (Q.Le ⟨972587, 5000, by decide⟩ (phBox t16975p ph16975).1) && decide (Q.Le (phBox t16975p ph16975).2 ⟨1945217, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(679/4) ∈ [194.51740, 194.52170]`.** -/
theorem phase_half16975 : R.Le (R.ofQ ⟨972587, 5000, by decide⟩) (phE (R.ofQ t16975p)).im ∧ R.Le (phE (R.ofQ t16975p)).im (R.ofQ ⟨1945217, 10000, by decide⟩) := by
  have h := ph16975_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
