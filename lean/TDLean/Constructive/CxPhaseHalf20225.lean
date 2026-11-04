/-
  TDLean.Constructive.CxPhaseHalf20225 -- **the certified phase `B(809/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `249.551557865201`.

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


abbrev t20225p : Q := ⟨809, 4, by decide⟩

/-- The phase datum at `t = 809/4`. -/
def ph20225 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨654485, 64, by decide⟩, dy 11161674635912361272472205, ⟨5580837317956181845161923, 604462909807314587353088, by decide⟩, ⟨2, 809, by decide⟩, ⟨23349106859441956835, 9444732965739290427392, by decide⟩, 100⟩

theorem ph20225_ok : phOK t20225p ph20225 && decide (Q.Le ⟨2495497, 10000, by decide⟩ (phBox t20225p ph20225).1) && decide (Q.Le (phBox t20225p ph20225).2 ⟨1247767, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(809/4) ∈ [249.54970, 249.55340]`.** -/
theorem phase_half20225 : R.Le (R.ofQ ⟨2495497, 10000, by decide⟩) (phE (R.ofQ t20225p)).im ∧ R.Le (phE (R.ofQ t20225p)).im (R.ofQ ⟨1247767, 5000, by decide⟩) := by
  have h := ph20225_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
