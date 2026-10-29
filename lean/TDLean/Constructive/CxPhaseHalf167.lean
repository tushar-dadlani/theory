/-
  TDLean.Constructive.CxPhaseHalf167 -- **the certified phase `B(167)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `189.998171960497`.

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


abbrev t167p : Q := ⟨167, 1, by decide⟩

/-- The phase datum at `t = 167`. -/
def ph167 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨111557, 16, by decide⟩, ⟨1337329189883217657120767, 151115727451828646838272, by decide⟩, ⟨668664594941608979676111, 75557863725914323419136, by decide⟩, ⟨1, 334, by decide⟩, ⟨904881891706813758587, 302231454903657293676544, by decide⟩, 82⟩

theorem ph167_ok : phOK t167p ph167 && decide (Q.Le ⟨47499, 250, by decide⟩ (phBox t167p ph167).1) && decide (Q.Le (phBox t167p ph167).2 ⟨1900003, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(167) ∈ [189.99600, 190.00030]`.** -/
theorem phase_half167 : R.Le (R.ofQ ⟨47499, 250, by decide⟩) (phE (R.ofQ t167p)).im ∧ R.Le (phE (R.ofQ t167p)).im (R.ofQ ⟨1900003, 10000, by decide⟩) := by
  have h := ph167_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
