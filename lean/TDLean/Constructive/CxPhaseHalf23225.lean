/-
  TDLean.Constructive.CxPhaseHalf23225 -- **the certified phase `B(929/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `302.687078509469`.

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


abbrev t23225p : Q := ⟨929, 4, by decide⟩

/-- The phase datum at `t = 929/4`. -/
def ph23225 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨863045, 64, by decide⟩, ⟨1437010684958127445172731, 151115727451828646838272, by decide⟩, ⟨718505342479063873702093, 75557863725914323419136, by decide⟩, ⟨2, 929, by decide⟩, ⟨1301317493994077885825, 604462909807314587353088, by decide⟩, 115⟩

theorem ph23225_ok : phOK t23225p ph23225 && decide (Q.Le ⟨605371, 2000, by decide⟩ (phBox t23225p ph23225).1) && decide (Q.Le (phBox t23225p ph23225).2 ⟨3026887, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(929/4) ∈ [302.68550, 302.68870]`.** -/
theorem phase_half23225 : R.Le (R.ofQ ⟨605371, 2000, by decide⟩) (phE (R.ofQ t23225p)).im ∧ R.Le (phE (R.ofQ t23225p)).im (R.ofQ ⟨3026887, 10000, by decide⟩) := by
  have h := ph23225_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
