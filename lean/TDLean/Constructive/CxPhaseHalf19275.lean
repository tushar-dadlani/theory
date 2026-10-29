/-
  TDLean.Constructive.CxPhaseHalf19275 -- **the certified phase `B(771/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `233.174719352437`.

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


abbrev t19275p : Q := ⟨771, 4, by decide⟩

/-- The phase datum at `t = 771/4`. -/
def ph19275 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨594445, 64, by decide⟩, dy 11045351225721081904938383, dy 11045351225721084322790023, ⟨2, 771, by decide⟩, dy 3135987309988456061063, 95⟩

theorem ph19275_ok : phOK t19275p ph19275 && decide (Q.Le ⟨145733, 625, by decide⟩ (phBox t19275p ph19275).1) && decide (Q.Le (phBox t19275p ph19275).2 ⟨1165883, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(771/4) ∈ [233.17280, 233.17660]`.** -/
theorem phase_half19275 : R.Le (R.ofQ ⟨145733, 625, by decide⟩) (phE (R.ofQ t19275p)).im ∧ R.Le (phE (R.ofQ t19275p)).im (R.ofQ ⟨1165883, 5000, by decide⟩) := by
  have h := ph19275_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
