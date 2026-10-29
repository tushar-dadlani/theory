/-
  TDLean.Constructive.CxPhaseHalf645 -- **the certified phase `B(129/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `42.463625903018`.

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


abbrev t645p : Q := ⟨129, 2, by decide⟩

/-- The phase datum at `t = 129/2`. -/
def ph645 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨8321, 8, by decide⟩, dy 8398523939988062481853427, ⟨2099630984997016224926267, 302231454903657293676544, by decide⟩, ⟨1, 129, by decide⟩, ⟨4685665134414603335425, 604462909807314587353088, by decide⟩, 31⟩

theorem ph645_ok : phOK t645p ph645 && decide (Q.Le ⟨212291, 5000, by decide⟩ (phBox t645p ph645).1) && decide (Q.Le (phBox t645p ph645).2 ⟨424691, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(129/2) ∈ [42.45820, 42.46910]`.** -/
theorem phase_half645 : R.Le (R.ofQ ⟨212291, 5000, by decide⟩) (phE (R.ofQ t645p)).im ∧ R.Le (phE (R.ofQ t645p)).im (R.ofQ ⟨424691, 10000, by decide⟩) := by
  have h := ph645_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
