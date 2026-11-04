/-
  TDLean.Constructive.CxPhaseHalf21175 -- **the certified phase `B(847/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `266.151597551168`.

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


abbrev t21175p : Q := ⟨847, 4, by decide⟩

/-- The phase datum at `t = 847/4`. -/
def ph21175 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨717413, 64, by decide⟩, ⟨5636328838008865439052329, 604462909807314587353088, by decide⟩, ⟨5636328838008866647978149, 604462909807314587353088, by decide⟩, ⟨2, 847, by decide⟩, dy 2854601116375762018833, 104⟩

theorem ph21175_ok : phOK t21175p ph21175 && decide (Q.Le ⟨2661499, 10000, by decide⟩ (phBox t21175p ph21175).1) && decide (Q.Le (phBox t21175p ph21175).2 ⟨2661533, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(847/4) ∈ [266.14990, 266.15330]`.** -/
theorem phase_half21175 : R.Le (R.ofQ ⟨2661499, 10000, by decide⟩) (phE (R.ofQ t21175p)).im ∧ R.Le (phE (R.ofQ t21175p)).im (R.ofQ ⟨2661533, 10000, by decide⟩) := by
  have h := ph21175_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
