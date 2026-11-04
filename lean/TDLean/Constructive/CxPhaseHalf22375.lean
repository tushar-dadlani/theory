/-
  TDLean.Constructive.CxPhaseHalf22375 -- **the certified phase `B(895/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `287.423613932667`.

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


abbrev t22375p : Q := ⟨895, 4, by decide⟩

/-- The phase datum at `t = 895/4`. -/
def ph22375 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨801029, 64, by decide⟩, dy 11405936265430407583721881, ⟨5702968132715205000786761, 604462909807314587353088, by decide⟩, ⟨2, 895, by decide⟩, ⟨675376428671815223755, 302231454903657293676544, by decide⟩, 110⟩

theorem ph22375_ok : phOK t22375p ph22375 && decide (Q.Le ⟨143711, 500, by decide⟩ (phBox t22375p ph22375).1) && decide (Q.Le (phBox t22375p ph22375).2 ⟨2874253, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(895/4) ∈ [287.42200, 287.42530]`.** -/
theorem phase_half22375 : R.Le (R.ofQ ⟨143711, 500, by decide⟩) (phE (R.ofQ t22375p)).im ∧ R.Le (phE (R.ofQ t22375p)).im (R.ofQ ⟨2874253, 10000, by decide⟩) := by
  have h := ph22375_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
