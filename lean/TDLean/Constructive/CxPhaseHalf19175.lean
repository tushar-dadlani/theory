/-
  TDLean.Constructive.CxPhaseHalf19175 -- **the certified phase `B(767/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `231.464265218159`.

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


abbrev t19175p : Q := ⟨767, 4, by decide⟩

/-- The phase datum at `t = 767/4`. -/
def ph19175 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨588293, 64, by decide⟩, dy 11032774680929671972405559, dy 11032774680929674390257199, ⟨2, 767, by decide⟩, dy 3152341798289725582793, 94⟩

theorem ph19175_ok : phOK t19175p ph19175 && decide (Q.Le ⟨144664, 625, by decide⟩ (phBox t19175p ph19175).1) && decide (Q.Le (phBox t19175p ph19175).2 ⟨1157331, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(767/4) ∈ [231.46240, 231.46620]`.** -/
theorem phase_half19175 : R.Le (R.ofQ ⟨144664, 625, by decide⟩) (phE (R.ofQ t19175p)).im ∧ R.Le (phE (R.ofQ t19175p)).im (R.ofQ ⟨1157331, 5000, by decide⟩) := by
  have h := ph19175_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
