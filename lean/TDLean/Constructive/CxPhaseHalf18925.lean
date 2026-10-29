/-
  TDLean.Constructive.CxPhaseHalf18925 -- **the certified phase `B(757/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `227.199568195149`.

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


abbrev t18925p : Q := ⟨757, 4, by decide⟩

/-- The phase datum at `t = 757/4`. -/
def ph18925 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨573053, 64, by decide⟩, dy 11001044107659600828269209, dy 11001044107659603246120849, ⟨2, 757, by decide⟩, ⟨1596992082927394569401, 604462909807314587353088, by decide⟩, 93⟩

theorem ph18925_ok : phOK t18925p ph18925 && decide (Q.Le ⟨283997, 1250, by decide⟩ (phBox t18925p ph18925).1) && decide (Q.Le (phBox t18925p ph18925).2 ⟨454403, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(757/4) ∈ [227.19760, 227.20150]`.** -/
theorem phase_half18925 : R.Le (R.ofQ ⟨283997, 1250, by decide⟩) (phE (R.ofQ t18925p)).im ∧ R.Le (phE (R.ofQ t18925p)).im (R.ofQ ⟨454403, 2000, by decide⟩) := by
  have h := ph18925_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
