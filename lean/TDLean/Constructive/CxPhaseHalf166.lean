/-
  TDLean.Constructive.CxPhaseHalf166 -- **the certified phase `B(166)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `188.359620354006`.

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


abbrev t166p : Q := ⟨166, 1, by decide⟩

/-- The phase datum at `t = 166`. -/
def ph166 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨110225, 16, by decide⟩, dy 10684111974904153744438555, dy 10684111974904156162290195, ⟨1, 332, by decide⟩, dy 3641331818276606036197, 82⟩

theorem ph166_ok : phOK t166p ph166 && decide (Q.Le ⟨75343, 400, by decide⟩ (phBox t166p ph166).1) && decide (Q.Le (phBox t166p ph166).2 ⟨941809, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(166) ∈ [188.35750, 188.36180]`.** -/
theorem phase_half166 : R.Le (R.ofQ ⟨75343, 400, by decide⟩) (phE (R.ofQ t166p)).im ∧ R.Le (phE (R.ofQ t166p)).im (R.ofQ ⟨941809, 5000, by decide⟩) := by
  have h := ph166_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
