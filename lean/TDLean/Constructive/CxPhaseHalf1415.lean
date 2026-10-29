/-
  TDLean.Constructive.CxPhaseHalf1415 -- **the certified phase `B(283/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `149.204028535388`.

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


abbrev t1415p : Q := ⟨283, 2, by decide⟩

/-- The phase datum at `t = 283/2`. -/
def ph1415 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨40045, 8, by decide⟩, ⟨5149007018422996446798639, 604462909807314587353088, by decide⟩, ⟨5149007018422997655724459, 604462909807314587353088, by decide⟩, ⟨1, 283, by decide⟩, dy 4271804904802319086643, 69⟩

theorem ph1415_ok : phOK t1415p ph1415 && decide (Q.Le ⟨298403, 2000, by decide⟩ (phBox t1415p ph1415).1) && decide (Q.Le (phBox t1415p ph1415).2 ⟨746033, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(283/2) ∈ [149.20150, 149.20660]`.** -/
theorem phase_half1415 : R.Le (R.ofQ ⟨298403, 2000, by decide⟩) (phE (R.ofQ t1415p)).im ∧ R.Le (phE (R.ofQ t1415p)).im (R.ofQ ⟨746033, 5000, by decide⟩) := by
  have h := ph1415_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
