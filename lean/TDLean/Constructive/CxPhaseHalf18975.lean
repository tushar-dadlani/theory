/-
  TDLean.Constructive.CxPhaseHalf18975 -- **the certified phase `B(759/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `228.051193501500`.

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


abbrev t18975p : Q := ⟨759, 4, by decide⟩

/-- The phase datum at `t = 759/4`. -/
def ph18975 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨576085, 64, by decide⟩, dy 11007423622723994158822755, dy 11007423622723996576674395, ⟨2, 759, by decide⟩, ⟨199097994331416988475, 75557863725914323419136, by decide⟩, 93⟩

theorem ph18975_ok : phOK t18975p ph18975 && decide (Q.Le ⟨2280493, 10000, by decide⟩ (phBox t18975p ph18975).1) && decide (Q.Le (phBox t18975p ph18975).2 ⟨2280531, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(759/4) ∈ [228.04930, 228.05310]`.** -/
theorem phase_half18975 : R.Le (R.ofQ ⟨2280493, 10000, by decide⟩) (phE (R.ofQ t18975p)).im ∧ R.Le (phE (R.ofQ t18975p)).im (R.ofQ ⟨2280531, 10000, by decide⟩) := by
  have h := ph18975_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
