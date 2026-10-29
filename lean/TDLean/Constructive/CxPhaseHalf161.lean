/-
  TDLean.Constructive.CxPhaseHalf161 -- **the certified phase `B(161)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `180.212413045503`.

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


abbrev t161p : Q := ⟨161, 1, by decide⟩

/-- The phase datum at `t = 161`. -/
def ph161 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨103685, 16, by decide⟩, ⟨1326270810797310315614517, 151115727451828646838272, by decide⟩, ⟨331567702699327654461493, 37778931862957161709568, by decide⟩, ⟨1, 322, by decide⟩, ⟨234650996324860188829, 75557863725914323419136, by decide⟩, 79⟩

theorem ph161_ok : phOK t161p ph161 && decide (Q.Le ⟨901051, 5000, by decide⟩ (phBox t161p ph161).1) && decide (Q.Le (phBox t161p ph161).2 ⟨1802147, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(161) ∈ [180.21020, 180.21470]`.** -/
theorem phase_half161 : R.Le (R.ofQ ⟨901051, 5000, by decide⟩) (phE (R.ofQ t161p)).im ∧ R.Le (phE (R.ofQ t161p)).im (R.ofQ ⟨1802147, 10000, by decide⟩) := by
  have h := ph161_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
