/-
  TDLean.Constructive.CxPhaseHalf158 -- **the certified phase `B(158)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `175.361206985333`.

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


abbrev t158p : Q := ⟨158, 1, by decide⟩

/-- The phase datum at `t = 158`. -/
def ph158 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨99857, 16, by decide⟩, ⟨5282344379622680671653121, 604462909807314587353088, by decide⟩, dy 10564688759245363761157883, ⟨1, 316, by decide⟩, ⟨478212731042299515097, 151115727451828646838272, by decide⟩, 78⟩

theorem ph158_ok : phOK t158p ph158 && decide (Q.Le ⟨1753589, 10000, by decide⟩ (phBox t158p ph158).1) && decide (Q.Le (phBox t158p ph158).2 ⟨350727, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(158) ∈ [175.35890, 175.36350]`.** -/
theorem phase_half158 : R.Le (R.ofQ ⟨1753589, 10000, by decide⟩) (phE (R.ofQ t158p)).im ∧ R.Le (phE (R.ofQ t158p)).im (R.ofQ ⟨350727, 2000, by decide⟩) := by
  have h := ph158_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
