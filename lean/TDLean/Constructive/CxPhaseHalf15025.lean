/-
  TDLean.Constructive.CxPhaseHalf15025 -- **the certified phase `B(601/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `162.962114796884`.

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


abbrev t15025p : Q := ⟨601, 4, by decide⟩

/-- The phase datum at `t = 601/4`. -/
def ph15025 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨361205, 64, by decide⟩, ⟨5221542749384804376090387, 604462909807314587353088, by decide⟩, ⟨5221542749384805585016207, 604462909807314587353088, by decide⟩, ⟨2, 601, by decide⟩, dy 4023032802093262943965, 74⟩

theorem ph15025_ok : phOK t15025p ph15025 && decide (Q.Le ⟨1629597, 10000, by decide⟩ (phBox t15025p ph15025).1) && decide (Q.Le (phBox t15025p ph15025).2 ⟨325929, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(601/4) ∈ [162.95970, 162.96450]`.** -/
theorem phase_half15025 : R.Le (R.ofQ ⟨1629597, 10000, by decide⟩) (phE (R.ofQ t15025p)).im ∧ R.Le (phE (R.ofQ t15025p)).im (R.ofQ ⟨325929, 2000, by decide⟩) := by
  have h := ph15025_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
