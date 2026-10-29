/-
  TDLean.Constructive.CxPhaseHalf130 -- **the certified phase `B(130)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `131.536473180702`.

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


abbrev t130p : Q := ⟨130, 1, by decide⟩

/-- The phase datum at `t = 130`. -/
def ph130 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨67601, 16, by decide⟩, dy 10093066986680681872589343, dy 10093066986680684290440983, ⟨1, 260, by decide⟩, ⟨1162422940860440275799, 302231454903657293676544, by decide⟩, 64⟩

theorem ph130_ok : phOK t130p ph130 && decide (Q.Le ⟨1315337, 10000, by decide⟩ (phBox t130p ph130).1) && decide (Q.Le (phBox t130p ph130).2 ⟨82212, 625, by decide⟩) = true := by
  decide +kernel

/-- **`B(130) ∈ [131.53370, 131.53920]`.** -/
theorem phase_half130 : R.Le (R.ofQ ⟨1315337, 10000, by decide⟩) (phE (R.ofQ t130p)).im ∧ R.Le (phE (R.ofQ t130p)).im (R.ofQ ⟨82212, 625, by decide⟩) := by
  have h := ph130_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
