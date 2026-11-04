/-
  TDLean.Constructive.CxPhaseHalf2115 -- **the certified phase `B(423/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `265.711981258339`.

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


abbrev t2115p : Q := ⟨423, 2, by decide⟩

/-- The phase datum at `t = 423/2`. -/
def ph2115 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨89465, 8, by decide⟩, dy 11269801399085032258385865, ⟨5634900699542517338118753, 604462909807314587353088, by decide⟩, ⟨1, 423, by decide⟩, ⟨714493834202340491537, 302231454903657293676544, by decide⟩, 104⟩

theorem ph2115_ok : phOK t2115p ph2115 && decide (Q.Le ⟨1328551, 5000, by decide⟩ (phBox t2115p ph2115).1) && decide (Q.Le (phBox t2115p ph2115).2 ⟨2657137, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(423/2) ∈ [265.71020, 265.71370]`.** -/
theorem phase_half2115 : R.Le (R.ofQ ⟨1328551, 5000, by decide⟩) (phE (R.ofQ t2115p)).im ∧ R.Le (phE (R.ofQ t2115p)).im (R.ofQ ⟨2657137, 10000, by decide⟩) := by
  have h := ph2115_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
