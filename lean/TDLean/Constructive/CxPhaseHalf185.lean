/-
  TDLean.Constructive.CxPhaseHalf185 -- **the certified phase `B(185)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `219.987599605816`.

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


abbrev t185p : Q := ⟨185, 1, by decide⟩

/-- The phase datum at `t = 185`. -/
def ph185 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨136901, 16, by decide⟩, ⟨2736531918242804270789751, 302231454903657293676544, by decide⟩, ⟨2736531918242804875252661, 302231454903657293676544, by decide⟩, ⟨1, 370, by decide⟩, ⟨816839781117286559007, 302231454903657293676544, by decide⟩, 91⟩

theorem ph185_ok : phOK t185p ph185 && decide (Q.Le ⟨137491, 625, by decide⟩ (phBox t185p ph185).1) && decide (Q.Le (phBox t185p ph185).2 ⟨274987, 1250, by decide⟩) = true := by
  decide +kernel

/-- **`B(185) ∈ [219.98560, 219.98960]`.** -/
theorem phase_half185 : R.Le (R.ofQ ⟨137491, 625, by decide⟩) (phE (R.ofQ t185p)).im ∧ R.Le (phE (R.ofQ t185p)).im (R.ofQ ⟨274987, 1250, by decide⟩) := by
  have h := ph185_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
