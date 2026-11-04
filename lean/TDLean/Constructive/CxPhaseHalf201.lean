/-
  TDLean.Constructive.CxPhaseHalf201 -- **the certified phase `B(201)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `247.383731837675`.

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


abbrev t201p : Q := ⟨201, 1, by decide⟩

/-- The phase datum at `t = 201`. -/
def ph201 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨161605, 16, by decide⟩, ⟨2786671224826874232039689, 302231454903657293676544, by decide⟩, dy 11146684899307499346010397, ⟨1, 402, by decide⟩, ⟨1503635977645200459513, 604462909807314587353088, by decide⟩, 99⟩

theorem ph201_ok : phOK t201p ph201 && decide (Q.Le ⟨2473819, 10000, by decide⟩ (phBox t201p ph201).1) && decide (Q.Le (phBox t201p ph201).2 ⟨154616, 625, by decide⟩) = true := by
  decide +kernel

/-- **`B(201) ∈ [247.38190, 247.38560]`.** -/
theorem phase_half201 : R.Le (R.ofQ ⟨2473819, 10000, by decide⟩) (phE (R.ofQ t201p)).im ∧ R.Le (phE (R.ofQ t201p)).im (R.ofQ ⟨154616, 625, by decide⟩) := by
  have h := ph201_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
