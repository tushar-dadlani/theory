/-
  TDLean.Constructive.CxPhaseHalf955 -- **the certified phase `B(191/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `81.798912644601`.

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


abbrev t955p : Q := ⟨191, 2, by decide⟩

/-- The phase datum at `t = 191/2`. -/
def ph955 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨18241, 8, by decide⟩, ⟨2336849240561536642803395, 302231454903657293676544, by decide⟩, ⟨2336849240561537247266305, 302231454903657293676544, by decide⟩, ⟨1, 191, by decide⟩, ⟨1582349180141095227769, 302231454903657293676544, by decide⟩, 46⟩

theorem ph955_ok : phOK t955p ph955 && decide (Q.Le ⟨51122, 625, by decide⟩ (phBox t955p ph955).1) && decide (Q.Le (phBox t955p ph955).2 ⟨409013, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(191/2) ∈ [81.79520, 81.80260]`.** -/
theorem phase_half955 : R.Le (R.ofQ ⟨51122, 625, by decide⟩) (phE (R.ofQ t955p)).im ∧ R.Le (phE (R.ofQ t955p)).im (R.ofQ ⟨409013, 5000, by decide⟩) := by
  have h := ph955_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
