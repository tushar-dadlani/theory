/-
  TDLean.Constructive.CxPhaseHalf180 -- **the certified phase `B(180)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `211.565523185120`.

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


abbrev t180p : Q := ⟨180, 1, by decide⟩

/-- The phase datum at `t = 180`. -/
def ph180 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨129601, 16, by decide⟩, dy 10879881515723035002954947, ⟨2719970378930759355201647, 302231454903657293676544, by decide⟩, ⟨1, 360, by decide⟩, dy 3358118639588656381775, 89⟩

theorem ph180_ok : phOK t180p ph180 && decide (Q.Le ⟨423127, 2000, by decide⟩ (phBox t180p ph180).1) && decide (Q.Le (phBox t180p ph180).2 ⟨84627, 400, by decide⟩) = true := by
  decide +kernel

/-- **`B(180) ∈ [211.56350, 211.56750]`.** -/
theorem phase_half180 : R.Le (R.ofQ ⟨423127, 2000, by decide⟩) (phE (R.ofQ t180p)).im ∧ R.Le (phE (R.ofQ t180p)).im (R.ofQ ⟨84627, 400, by decide⟩) := by
  have h := ph180_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
