/-
  TDLean.Constructive.CxPhaseHalf1015 -- **the certified phase `B(203/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `90.054871094188`.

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


abbrev t1015p : Q := ⟨203, 2, by decide⟩

/-- The phase datum at `t = 203/2`. -/
def ph1015 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨20605, 8, by decide⟩, dy 9494719028596185724745255, dy 9494719028596188142596895, ⟨1, 203, by decide⟩, ⟨2977625716600792603717, 604462909807314587353088, by decide⟩, 49⟩

theorem ph1015_ok : phOK t1015p ph1015 && decide (Q.Le ⟨450257, 5000, by decide⟩ (phBox t1015p ph1015).1) && decide (Q.Le (phBox t1015p ph1015).2 ⟨112573, 1250, by decide⟩) = true := by
  decide +kernel

/-- **`B(203/2) ∈ [90.05140, 90.05840]`.** -/
theorem phase_half1015 : R.Le (R.ofQ ⟨450257, 5000, by decide⟩) (phE (R.ofQ t1015p)).im ∧ R.Le (phE (R.ofQ t1015p)).im (R.ofQ ⟨112573, 1250, by decide⟩) := by
  have h := ph1015_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
