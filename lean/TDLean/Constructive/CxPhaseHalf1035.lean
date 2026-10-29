/-
  TDLean.Constructive.CxPhaseHalf1035 -- **the certified phase `B(207/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `92.846805266885`.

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


abbrev t1035p : Q := ⟨207, 2, by decide⟩

/-- The phase datum at `t = 207/2`. -/
def ph1035 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨21425, 8, by decide⟩, ⟨2385474248914459113610345, 302231454903657293676544, by decide⟩, ⟨2385474248914459718073255, 302231454903657293676544, by decide⟩, ⟨1, 207, by decide⟩, ⟨2920087959427723695703, 604462909807314587353088, by decide⟩, 50⟩

theorem ph1035_ok : phOK t1035p ph1035 && decide (Q.Le ⟨464217, 5000, by decide⟩ (phBox t1035p ph1035).1) && decide (Q.Le (phBox t1035p ph1035).2 ⟨928503, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(207/2) ∈ [92.84340, 92.85030]`.** -/
theorem phase_half1035 : R.Le (R.ofQ ⟨464217, 5000, by decide⟩) (phE (R.ofQ t1035p)).im ∧ R.Le (phE (R.ofQ t1035p)).im (R.ofQ ⟨928503, 10000, by decide⟩) := by
  have h := ph1035_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
