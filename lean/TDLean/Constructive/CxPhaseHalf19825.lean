/-
  TDLean.Constructive.CxPhaseHalf19825 -- **the certified phase `B(793/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `242.628230782217`.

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


abbrev t19825p : Q := ⟨793, 4, by decide⟩

/-- The phase datum at `t = 793/4`. -/
def ph19825 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨628853, 64, by decide⟩, dy 11113376669146675216498027, dy 11113376669146677634349667, ⟨2, 793, by decide⟩, dy 3048986775203581860115, 98⟩

theorem ph19825_ok : phOK t19825p ph19825 && decide (Q.Le ⟨303283, 1250, by decide⟩ (phBox t19825p ph19825).1) && decide (Q.Le (phBox t19825p ph19825).2 ⟨2426301, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(793/4) ∈ [242.62640, 242.63010]`.** -/
theorem phase_half19825 : R.Le (R.ofQ ⟨303283, 1250, by decide⟩) (phE (R.ofQ t19825p)).im ∧ R.Le (phE (R.ofQ t19825p)).im (R.ofQ ⟨2426301, 10000, by decide⟩) := by
  have h := ph19825_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
