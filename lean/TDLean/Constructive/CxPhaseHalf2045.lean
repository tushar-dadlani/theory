/-
  TDLean.Constructive.CxPhaseHalf2045 -- **the certified phase `B(409/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `253.463363239352`.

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


abbrev t2045p : Q := ⟨409, 2, by decide⟩

/-- The phase datum at `t = 409/2`. -/
def ph2045 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨83641, 8, by decide⟩, ⟨5594212090651409802849953, 604462909807314587353088, by decide⟩, ⟨5594212090651411011775773, 604462909807314587353088, by decide⟩, ⟨1, 409, by decide⟩, ⟨369475370003392961563, 151115727451828646838272, by decide⟩, 101⟩

theorem ph2045_ok : phOK t2045p ph2045 && decide (Q.Le ⟨316827, 1250, by decide⟩ (phBox t2045p ph2045).1) && decide (Q.Le (phBox t2045p ph2045).2 ⟨633663, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(409/2) ∈ [253.46160, 253.46520]`.** -/
theorem phase_half2045 : R.Le (R.ofQ ⟨316827, 1250, by decide⟩) (phE (R.ofQ t2045p)).im ∧ R.Le (phE (R.ofQ t2045p)).im (R.ofQ ⟨633663, 2500, by decide⟩) := by
  have h := ph2045_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
