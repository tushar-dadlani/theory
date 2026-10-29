/-
  TDLean.Constructive.CxPhaseHalf1395 -- **the certified phase `B(279/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `146.096725553540`.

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


abbrev t1395p : Q := ⟨279, 2, by decide⟩

/-- The phase datum at `t = 279/2`. -/
def ph1395 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨38921, 8, by decide⟩, ⟨5131798037321928442643267, 604462909807314587353088, by decide⟩, ⟨5131798037321929651569087, 604462909807314587353088, by decide⟩, ⟨1, 279, by decide⟩, ⟨2166524449376271006105, 604462909807314587353088, by decide⟩, 68⟩

theorem ph1395_ok : phOK t1395p ph1395 && decide (Q.Le ⟨1460941, 10000, by decide⟩ (phBox t1395p ph1395).1) && decide (Q.Le (phBox t1395p ph1395).2 ⟨1460993, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(279/2) ∈ [146.09410, 146.09930]`.** -/
theorem phase_half1395 : R.Le (R.ofQ ⟨1460941, 10000, by decide⟩) (phE (R.ofQ t1395p)).im ∧ R.Le (phE (R.ofQ t1395p)).im (R.ofQ ⟨1460993, 10000, by decide⟩) := by
  have h := ph1395_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
