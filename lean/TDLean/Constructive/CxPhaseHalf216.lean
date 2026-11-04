/-
  TDLean.Constructive.CxPhaseHalf216 -- **the certified phase `B(216)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `273.647513829728`.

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


abbrev t216p : Q := ⟨216, 1, by decide⟩

/-- The phase datum at `t = 216`. -/
def ph216 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨186625, 16, by decide⟩, ⟨2830176285110103024856057, 302231454903657293676544, by decide⟩, ⟨2830176285110103629318967, 302231454903657293676544, by decide⟩, ⟨1, 432, by decide⟩, dy 2798434398916465120851, 107⟩

theorem ph216_ok : phOK t216p ph216 && decide (Q.Le ⟨1368229, 5000, by decide⟩ (phBox t216p ph216).1) && decide (Q.Le (phBox t216p ph216).2 ⟨684123, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(216) ∈ [273.64580, 273.64920]`.** -/
theorem phase_half216 : R.Le (R.ofQ ⟨1368229, 5000, by decide⟩) (phE (R.ofQ t216p)).im ∧ R.Le (phE (R.ofQ t216p)).im (R.ofQ ⟨684123, 2500, by decide⟩) := by
  have h := ph216_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
