/-
  TDLean.Constructive.CxPhaseHalf22175 -- **the certified phase `B(887/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `283.855451849687`.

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


abbrev t22175p : Q := ⟨887, 4, by decide⟩

/-- The phase datum at `t = 887/4`. -/
def ph22175 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨786773, 64, by decide⟩, dy 11384227123344581533684467, dy 11384227123344583951536107, ⟨2, 887, by decide⟩, dy 2725870960226783203703, 109⟩

theorem ph22175_ok : phOK t22175p ph22175 && decide (Q.Le ⟨1419269, 5000, by decide⟩ (phBox t22175p ph22175).1) && decide (Q.Le (phBox t22175p ph22175).2 ⟨2838571, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(887/4) ∈ [283.85380, 283.85710]`.** -/
theorem phase_half22175 : R.Le (R.ofQ ⟨1419269, 5000, by decide⟩) (phE (R.ofQ t22175p)).im ∧ R.Le (phE (R.ofQ t22175p)).im (R.ofQ ⟨2838571, 10000, by decide⟩) := by
  have h := ph22175_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
