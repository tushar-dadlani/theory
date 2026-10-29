/-
  TDLean.Constructive.CxPhaseHalf57 -- **the certified phase `B(57)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `33.958055034175`.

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


abbrev t57p : Q := ⟨57, 1, by decide⟩

/-- The phase datum at `t = 57`. -/
def ph57 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨12997, 16, by decide⟩, dy 8099664108015224819489041, dy 8099664108015227237340681, ⟨1, 114, by decide⟩, dy 10604340468485631641895, 27⟩

theorem ph57_ok : phOK t57p ph57 && decide (Q.Le ⟨169759, 5000, by decide⟩ (phBox t57p ph57).1) && decide (Q.Le (phBox t57p ph57).2 ⟨339643, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(57) ∈ [33.95180, 33.96430]`.** -/
theorem phase_half57 : R.Le (R.ofQ ⟨169759, 5000, by decide⟩) (phE (R.ofQ t57p)).im ∧ R.Le (phE (R.ofQ t57p)).im (R.ofQ ⟨339643, 10000, by decide⟩) := by
  have h := ph57_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
