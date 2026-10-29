/-
  TDLean.Constructive.CxPhaseHalf715 -- **the certified phase `B(143/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `50.797501948694`.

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


abbrev t715p : Q := ⟨143, 2, by decide⟩

/-- The phase datum at `t = 143/2`. -/
def ph715 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨10225, 8, by decide⟩, dy 8647627048648461899387679, ⟨1080953381081058039654915, 151115727451828646838272, by decide⟩, ⟨1, 143, by decide⟩, ⟨4226944453975000351733, 604462909807314587353088, by decide⟩, 34⟩

theorem ph715_ok : phOK t715p ph715 && decide (Q.Le ⟨20317, 400, by decide⟩ (phBox t715p ph715).1) && decide (Q.Le (phBox t715p ph715).2 ⟨20321, 400, by decide⟩) = true := by
  decide +kernel

/-- **`B(143/2) ∈ [50.79250, 50.80250]`.** -/
theorem phase_half715 : R.Le (R.ofQ ⟨20317, 400, by decide⟩) (phE (R.ofQ t715p)).im ∧ R.Le (phE (R.ofQ t715p)).im (R.ofQ ⟨20321, 400, by decide⟩) := by
  have h := ph715_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
