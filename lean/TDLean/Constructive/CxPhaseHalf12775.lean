/-
  TDLean.Constructive.CxPhaseHalf12775 -- **the certified phase `B(511/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `128.137926260761`.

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


abbrev t12775p : Q := ⟨511, 4, by decide⟩

/-- The phase datum at `t = 511/4`. -/
def ph12775 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨261125, 64, by decide⟩, ⟨2512713453788250097944681, 302231454903657293676544, by decide⟩, ⟨2512713453788250702407591, 302231454903657293676544, by decide⟩, ⟨2, 511, by decide⟩, dy 4731583744293243898561, 62⟩

theorem ph12775_ok : phOK t12775p ph12775 && decide (Q.Le ⟨1281351, 10000, by decide⟩ (phBox t12775p ph12775).1) && decide (Q.Le (phBox t12775p ph12775).2 ⟨1281407, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(511/4) ∈ [128.13510, 128.14070]`.** -/
theorem phase_half12775 : R.Le (R.ofQ ⟨1281351, 10000, by decide⟩) (phE (R.ofQ t12775p)).im ∧ R.Le (phE (R.ofQ t12775p)).im (R.ofQ ⟨1281407, 10000, by decide⟩) := by
  have h := ph12775_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
