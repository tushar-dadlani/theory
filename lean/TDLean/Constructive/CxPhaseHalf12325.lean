/-
  TDLean.Constructive.CxPhaseHalf12325 -- **the certified phase `B(493/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `121.400635835631`.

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


abbrev t12325p : Q := ⟨493, 4, by decide⟩

/-- The phase datum at `t = 493/4`. -/
def ph12325 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨243053, 64, by decide⟩, ⟨2491037506530246688925469, 302231454903657293676544, by decide⟩, ⟨2491037506530247293388379, 302231454903657293676544, by decide⟩, ⟨2, 493, by decide⟩, ⟨2452168737686821261969, 604462909807314587353088, by decide⟩, 60⟩

theorem ph12325_ok : phOK t12325p ph12325 && decide (Q.Le ⟨1213977, 10000, by decide⟩ (phBox t12325p ph12325).1) && decide (Q.Le (phBox t12325p ph12325).2 ⟨242807, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(493/4) ∈ [121.39770, 121.40350]`.** -/
theorem phase_half12325 : R.Le (R.ofQ ⟨1213977, 10000, by decide⟩) (phE (R.ofQ t12325p)).im ∧ R.Le (phE (R.ofQ t12325p)).im (R.ofQ ⟨242807, 2000, by decide⟩) := by
  have h := ph12325_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
