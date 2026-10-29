/-
  TDLean.Constructive.CxPhaseHalf1655 -- **the certified phase `B(331/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `187.541472970537`.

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


abbrev t1655p : Q := ⟨331, 2, by decide⟩

/-- The phase datum at `t = 331/2`. -/
def ph1655 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨54781, 8, by decide⟩, ⟨5338409182820384223030123, 604462909807314587353088, by decide⟩, ⟨5338409182820385431955943, 604462909807314587353088, by decide⟩, ⟨1, 331, by decide⟩, ⟨913083188477547085991, 302231454903657293676544, by decide⟩, 81⟩

theorem ph1655_ok : phOK t1655p ph1655 && decide (Q.Le ⟨1875393, 10000, by decide⟩ (phBox t1655p ph1655).1) && decide (Q.Le (phBox t1655p ph1655).2 ⟨1875437, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(331/2) ∈ [187.53930, 187.54370]`.** -/
theorem phase_half1655 : R.Le (R.ofQ ⟨1875393, 10000, by decide⟩) (phE (R.ofQ t1655p)).im ∧ R.Le (phE (R.ofQ t1655p)).im (R.ofQ ⟨1875437, 10000, by decide⟩) := by
  have h := ph1655_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
