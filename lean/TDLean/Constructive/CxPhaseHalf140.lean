/-
  TDLean.Constructive.CxPhaseHalf140 -- **the certified phase `B(140)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `146.872215131369`.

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


abbrev t140p : Q := ⟨140, 1, by decide⟩

/-- The phase datum at `t = 140`. -/
def ph140 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨78401, 16, by decide⟩, ⟨2568061651280148571868237, 302231454903657293676544, by decide⟩, ⟨2568061651280149176331147, 302231454903657293676544, by decide⟩, ⟨1, 280, by decide⟩, dy 4317573855940127950119, 69⟩

theorem ph140_ok : phOK t140p ph140 && decide (Q.Le ⟨1468697, 10000, by decide⟩ (phBox t140p ph140).1) && decide (Q.Le (phBox t140p ph140).2 ⟨367187, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(140) ∈ [146.86970, 146.87480]`.** -/
theorem phase_half140 : R.Le (R.ofQ ⟨1468697, 10000, by decide⟩) (phE (R.ofQ t140p)).im ∧ R.Le (phE (R.ofQ t140p)).im (R.ofQ ⟨367187, 2500, by decide⟩) := by
  have h := ph140_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
