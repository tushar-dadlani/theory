/-
  TDLean.Constructive.CxPhaseHalf1795 -- **the certified phase `B(359/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `210.727103684724`.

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


abbrev t1795p : Q := ⟨359, 2, by decide⟩

/-- The phase datum at `t = 359/2`. -/
def ph1795 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨64441, 8, by decide⟩, dy 10873155967767191254463395, dy 10873155967767193672315035, ⟨1, 359, by decide⟩, dy 3367472682188067587149, 88⟩

theorem ph1795_ok : phOK t1795p ph1795 && decide (Q.Le ⟨2107251, 10000, by decide⟩ (phBox t1795p ph1795).1) && decide (Q.Le (phBox t1795p ph1795).2 ⟨2107291, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(359/2) ∈ [210.72510, 210.72910]`.** -/
theorem phase_half1795 : R.Le (R.ofQ ⟨2107251, 10000, by decide⟩) (phE (R.ofQ t1795p)).im ∧ R.Le (phE (R.ofQ t1795p)).im (R.ofQ ⟨2107291, 10000, by decide⟩) := by
  have h := ph1795_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
