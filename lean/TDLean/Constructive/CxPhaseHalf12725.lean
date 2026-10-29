/-
  TDLean.Constructive.CxPhaseHalf12725 -- **the certified phase `B(509/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `127.385372363340`.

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


abbrev t12725p : Q := ⟨509, 4, by decide⟩

/-- The phase datum at `t = 509/4`. -/
def ph12725 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨259085, 64, by decide⟩, ⟨5020686088841747003371529, 604462909807314587353088, by decide⟩, dy 10041372177683496424594699, ⟨2, 509, by decide⟩, dy 4750175237963356522195, 62⟩

theorem ph12725_ok : phOK t12725p ph12725 && decide (Q.Le ⟨636913, 5000, by decide⟩ (phBox t12725p ph12725).1) && decide (Q.Le (phBox t12725p ph12725).2 ⟨636941, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(509/4) ∈ [127.38260, 127.38820]`.** -/
theorem phase_half12725 : R.Le (R.ofQ ⟨636913, 5000, by decide⟩) (phE (R.ofQ t12725p)).im ∧ R.Le (phE (R.ofQ t12725p)).im (R.ofQ ⟨636941, 5000, by decide⟩) := by
  have h := ph12725_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
