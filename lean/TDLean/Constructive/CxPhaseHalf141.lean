/-
  TDLean.Constructive.CxPhaseHalf141 -- **the certified phase `B(141)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `148.425869788834`.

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


abbrev t141p : Q := ⟨141, 1, by decide⟩

/-- The phase datum at `t = 141`. -/
def ph141 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨79525, 16, by decide⟩, ⟨2572363842072016867617613, 302231454903657293676544, by decide⟩, ⟨2572363842072017472080523, 302231454903657293676544, by decide⟩, ⟨1, 282, by decide⟩, ⟨1071738255595092030547, 302231454903657293676544, by decide⟩, 69⟩

theorem ph141_ok : phOK t141p ph141 && decide (Q.Le ⟨1484233, 10000, by decide⟩ (phBox t141p ph141).1) && decide (Q.Le (phBox t141p ph141).2 ⟨371071, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(141) ∈ [148.42330, 148.42840]`.** -/
theorem phase_half141 : R.Le (R.ofQ ⟨1484233, 10000, by decide⟩) (phE (R.ofQ t141p)).im ∧ R.Le (phE (R.ofQ t141p)).im (R.ofQ ⟨371071, 2500, by decide⟩) := by
  have h := ph141_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
