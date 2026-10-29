/-
  TDLean.Constructive.CxPhaseHalf555 -- **the certified phase `B(111/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `32.314219423072`.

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


abbrev t555p : Q := ⟨111, 2, by decide⟩

/-- The phase datum at `t = 111/2`. -/
def ph555 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨6161, 8, by decide⟩, dy 8035189338904683725998527, dy 8035189338904686143850167, ⟨1, 111, by decide⟩, dy 10890928962433090439473, 26⟩

theorem ph555_ok : phOK t555p ph555 && decide (Q.Le ⟨161539, 5000, by decide⟩ (phBox t555p ph555).1) && decide (Q.Le (phBox t555p ph555).2 ⟨323207, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(111/2) ∈ [32.30780, 32.32070]`.** -/
theorem phase_half555 : R.Le (R.ofQ ⟨161539, 5000, by decide⟩) (phE (R.ofQ t555p)).im ∧ R.Le (phE (R.ofQ t555p)).im (R.ofQ ⟨323207, 10000, by decide⟩) := by
  have h := ph555_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
