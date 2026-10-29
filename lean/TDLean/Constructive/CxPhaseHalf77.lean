/-
  TDLean.Constructive.CxPhaseHalf77 -- **the certified phase `B(77)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `57.587977627915`.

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


abbrev t77p : Q := ⟨77, 1, by decide⟩

/-- The phase datum at `t = 77`. -/
def ph77 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨23717, 16, by decide⟩, ⟨2206700246754467880386389, 302231454903657293676544, by decide⟩, dy 8826800987017873939397197, ⟨1, 154, by decide⟩, dy 7850057326880547660041, 37⟩

theorem ph77_ok : phOK t77p ph77 && decide (Q.Le ⟨287917, 5000, by decide⟩ (phBox t77p ph77).1) && decide (Q.Le (phBox t77p ph77).2 ⟨287963, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(77) ∈ [57.58340, 57.59260]`.** -/
theorem phase_half77 : R.Le (R.ofQ ⟨287917, 5000, by decide⟩) (phE (R.ofQ t77p)).im ∧ R.Le (phE (R.ofQ t77p)).im (R.ofQ ⟨287963, 5000, by decide⟩) := by
  have h := ph77_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
