/-
  TDLean.Constructive.CxPhaseHalf705 -- **the certified phase `B(141/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `49.585141870910`.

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


abbrev t705p : Q := ⟨141, 2, by decide⟩

/-- The phase datum at `t = 141/2`. -/
def ph705 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨9941, 8, by decide⟩, dy 8613573926184773103699191, dy 8613573926184775521550831, ⟨1, 141, by decide⟩, ⟨535862389565575204689, 75557863725914323419136, by decide⟩, 34⟩

theorem ph705_ok : phOK t705p ph705 && decide (Q.Le ⟨247901, 5000, by decide⟩ (phBox t705p ph705).1) && decide (Q.Le (phBox t705p ph705).2 ⟨495901, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(141/2) ∈ [49.58020, 49.59010]`.** -/
theorem phase_half705 : R.Le (R.ofQ ⟨247901, 5000, by decide⟩) (phE (R.ofQ t705p)).im ∧ R.Le (phE (R.ofQ t705p)).im (R.ofQ ⟨495901, 10000, by decide⟩) := by
  have h := ph705_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
