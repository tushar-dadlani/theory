/-
  TDLean.Constructive.CxPhaseHalf80 -- **the certified phase `B(80)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `61.375627363280`.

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


abbrev t80p : Q := ⟨80, 1, by decide⟩

/-- The phase datum at `t = 80`. -/
def ph80 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨25601, 16, by decide⟩, ⟨1114901307223878362469987, 151115727451828646838272, by decide⟩, ⟨557450653611939332350721, 75557863725914323419136, by decide⟩, ⟨1, 160, by decide⟩, dy 7555687992262151231669, 39⟩

theorem ph80_ok : phOK t80p ph80 && decide (Q.Le ⟨613713, 10000, by decide⟩ (phBox t80p ph80).1) && decide (Q.Le (phBox t80p ph80).2 ⟨3069, 50, by decide⟩) = true := by
  decide +kernel

/-- **`B(80) ∈ [61.37130, 61.38000]`.** -/
theorem phase_half80 : R.Le (R.ofQ ⟨613713, 10000, by decide⟩) (phE (R.ofQ t80p)).im ∧ R.Le (phE (R.ofQ t80p)).im (R.ofQ ⟨3069, 50, by decide⟩) := by
  have h := ph80_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
