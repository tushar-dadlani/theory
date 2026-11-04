/-
  TDLean.Constructive.CxPhaseHalf22925 -- **the certified phase `B(917/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `297.281912928053`.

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


abbrev t22925p : Q := ⟨917, 4, by decide⟩

/-- The phase datum at `t = 917/4`. -/
def ph22925 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨840893, 64, by decide⟩, dy 11464650493612006170216119, dy 11464650493612008588067759, ⟨2, 917, by decide⟩, ⟨659173338450898695773, 302231454903657293676544, by decide⟩, 113⟩

theorem ph22925_ok : phOK t22925p ph22925 && decide (Q.Le ⟨2972803, 10000, by decide⟩ (phBox t22925p ph22925).1) && decide (Q.Le (phBox t22925p ph22925).2 ⟨594567, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(917/4) ∈ [297.28030, 297.28350]`.** -/
theorem phase_half22925 : R.Le (R.ofQ ⟨2972803, 10000, by decide⟩) (phE (R.ofQ t22925p)).im ∧ R.Le (phE (R.ofQ t22925p)).im (R.ofQ ⟨594567, 2000, by decide⟩) := by
  have h := ph22925_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
