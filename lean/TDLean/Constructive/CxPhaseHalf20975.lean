/-
  TDLean.Constructive.CxPhaseHalf20975 -- **the certified phase `B(839/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `262.638814216280`.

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


abbrev t20975p : Q := ⟨839, 4, by decide⟩

/-- The phase datum at `t = 839/4`. -/
def ph20975 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨703925, 64, by decide⟩, ⟨2812428105421139836231251, 302231454903657293676544, by decide⟩, ⟨2812428105421140440694161, 302231454903657293676544, by decide⟩, ⟨2, 839, by decide⟩, ⟨1440910047357854997721, 604462909807314587353088, by decide⟩, 103⟩

theorem ph20975_ok : phOK t20975p ph20975 && decide (Q.Le ⟨2626371, 10000, by decide⟩ (phBox t20975p ph20975).1) && decide (Q.Le (phBox t20975p ph20975).2 ⟨1313203, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(839/4) ∈ [262.63710, 262.64060]`.** -/
theorem phase_half20975 : R.Le (R.ofQ ⟨2626371, 10000, by decide⟩) (phE (R.ofQ t20975p)).im ∧ R.Le (phE (R.ofQ t20975p)).im (R.ofQ ⟨1313203, 5000, by decide⟩) := by
  have h := ph20975_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
