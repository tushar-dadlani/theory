/-
  TDLean.Constructive.CxPhaseHalf19575 -- **the certified phase `B(783/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `238.321592920953`.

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


abbrev t19575p : Q := ⟨783, 4, by decide⟩

/-- The phase datum at `t = 783/4`. -/
def ph19575 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨613093, 64, by decide⟩, ⟨2770673264646658022956441, 302231454903657293676544, by decide⟩, ⟨2770673264646658627419351, 302231454903657293676544, by decide⟩, ⟨2, 783, by decide⟩, ⟨771981603114904978307, 302231454903657293676544, by decide⟩, 96⟩

theorem ph19575_ok : phOK t19575p ph19575 && decide (Q.Le ⟨2383197, 10000, by decide⟩ (phBox t19575p ph19575).1) && decide (Q.Le (phBox t19575p ph19575).2 ⟨476647, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(783/4) ∈ [238.31970, 238.32350]`.** -/
theorem phase_half19575 : R.Le (R.ofQ ⟨2383197, 10000, by decide⟩) (phE (R.ofQ t19575p)).im ∧ R.Le (phE (R.ofQ t19575p)).im (R.ofQ ⟨476647, 2000, by decide⟩) := by
  have h := ph19575_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
