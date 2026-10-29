/-
  TDLean.Constructive.CxPhaseHalf131 -- **the certified phase `B(131)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `133.053209027766`.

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


abbrev t131p : Q := ⟨131, 1, by decide⟩

/-- The phase datum at `t = 131`. -/
def ph131 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨68645, 16, by decide⟩, ⟨5055797202062523382360973, 604462909807314587353088, by decide⟩, ⟨5055797202062524591286793, 604462909807314587353088, by decide⟩, ⟨1, 262, by decide⟩, ⟨576774784902749637133, 151115727451828646838272, by decide⟩, 64⟩

theorem ph131_ok : phOK t131p ph131 && decide (Q.Le ⟨266101, 2000, by decide⟩ (phBox t131p ph131).1) && decide (Q.Le (phBox t131p ph131).2 ⟨1330559, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(131) ∈ [133.05050, 133.05590]`.** -/
theorem phase_half131 : R.Le (R.ofQ ⟨266101, 2000, by decide⟩) (phE (R.ofQ t131p)).im ∧ R.Le (phE (R.ofQ t131p)).im (R.ofQ ⟨1330559, 10000, by decide⟩) := by
  have h := ph131_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
