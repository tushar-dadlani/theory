/-
  TDLean.Constructive.CxPhaseHalf22525 -- **the certified phase `B(901/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `290.105605937800`.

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


abbrev t22525p : Q := ⟨901, 4, by decide⟩

/-- The phase datum at `t = 901/4`. -/
def ph22525 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨811805, 64, by decide⟩, dy 11422091156125963638352511, dy 11422091156125966056204151, ⟨2, 901, by decide⟩, dy 2683515724825784484411, 111⟩

theorem ph22525_ok : phOK t22525p ph22525 && decide (Q.Le ⟨36263, 125, by decide⟩ (phBox t22525p ph22525).1) && decide (Q.Le (phBox t22525p ph22525).2 ⟨2901073, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(901/4) ∈ [290.10400, 290.10730]`.** -/
theorem phase_half22525 : R.Le (R.ofQ ⟨36263, 125, by decide⟩) (phE (R.ofQ t22525p)).im ∧ R.Le (phE (R.ofQ t22525p)).im (R.ofQ ⟨2901073, 10000, by decide⟩) := by
  have h := ph22525_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
