/-
  TDLean.Constructive.CxPhaseHalf15075 -- **the certified phase `B(603/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `163.756132047370`.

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


abbrev t15075p : Q := ⟨603, 4, by decide⟩

/-- The phase datum at `t = 603/4`. -/
def ph15075 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨363613, 64, by decide⟩, ⟨5225559073598212000904385, 604462909807314587353088, by decide⟩, ⟨5225559073598213209830205, 604462909807314587353088, by decide⟩, ⟨2, 603, by decide⟩, dy 4009689507735642502899, 74⟩

theorem ph15075_ok : phOK t15075p ph15075 && decide (Q.Le ⟨1637537, 10000, by decide⟩ (phBox t15075p ph15075).1) && decide (Q.Le (phBox t15075p ph15075).2 ⟨327517, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(603/4) ∈ [163.75370, 163.75850]`.** -/
theorem phase_half15075 : R.Le (R.ofQ ⟨1637537, 10000, by decide⟩) (phE (R.ofQ t15075p)).im ∧ R.Le (phE (R.ofQ t15075p)).im (R.ofQ ⟨327517, 2000, by decide⟩) := by
  have h := ph15075_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
