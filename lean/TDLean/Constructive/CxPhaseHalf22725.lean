/-
  TDLean.Constructive.CxPhaseHalf22725 -- **the certified phase `B(909/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `293.689358872163`.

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


abbrev t22725p : Q := ⟨909, 4, by decide⟩

/-- The phase datum at `t = 909/4`. -/
def ph22725 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨826285, 64, by decide⟩, ⟨5721732232538811025794009, 604462909807314587353088, by decide⟩, ⟨5721732232538812234719829, 604462909807314587353088, by decide⟩, ⟨2, 909, by decide⟩, dy 2659898501275763449779, 112⟩

theorem ph22725_ok : phOK t22725p ph22725 && decide (Q.Le ⟨2936877, 10000, by decide⟩ (phBox t22725p ph22725).1) && decide (Q.Le (phBox t22725p ph22725).2 ⟨293691, 1000, by decide⟩) = true := by
  decide +kernel

/-- **`B(909/4) ∈ [293.68770, 293.69100]`.** -/
theorem phase_half22725 : R.Le (R.ofQ ⟨2936877, 10000, by decide⟩) (phE (R.ofQ t22725p)).im ∧ R.Le (phE (R.ofQ t22725p)).im (R.ofQ ⟨293691, 1000, by decide⟩) := by
  have h := ph22725_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
