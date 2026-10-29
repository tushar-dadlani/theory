/-
  TDLean.Constructive.CxPhaseHalf114 -- **the certified phase `B(114)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `107.813264415993`.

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


abbrev t114p : Q := ⟨114, 1, by decide⟩

/-- The phase datum at `t = 114`. -/
def ph114 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨51985, 16, by decide⟩, dy 9775521390927081449687607, dy 9775521390927083867539247, ⟨1, 228, by decide⟩, ⟨1325568056792119404783, 302231454903657293676544, by decide⟩, 56⟩

theorem ph114_ok : phOK t114p ph114 && decide (Q.Le ⟨539051, 5000, by decide⟩ (phBox t114p ph114).1) && decide (Q.Le (phBox t114p ph114).2 ⟨269541, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(114) ∈ [107.81020, 107.81640]`.** -/
theorem phase_half114 : R.Le (R.ofQ ⟨539051, 5000, by decide⟩) (phE (R.ofQ t114p)).im ∧ R.Le (phE (R.ofQ t114p)).im (R.ofQ ⟨269541, 2500, by decide⟩) := by
  have h := ph114_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
