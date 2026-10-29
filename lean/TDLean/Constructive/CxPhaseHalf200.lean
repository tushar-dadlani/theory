/-
  TDLean.Constructive.CxPhaseHalf200 -- **the certified phase `B(200)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `245.652268429892`.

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


abbrev t200p : Q := ⟨200, 1, by decide⟩

/-- The phase datum at `t = 200`. -/
def ph200 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨160001, 16, by decide⟩, dy 11134625838883774912764505, dy 11134625838883777330616145, ⟨1, 400, by decide⟩, ⟨377788531571442604697, 151115727451828646838272, by decide⟩, 99⟩

theorem ph200_ok : phOK t200p ph200 && decide (Q.Le ⟨307063, 1250, by decide⟩ (phBox t200p ph200).1) && decide (Q.Le (phBox t200p ph200).2 ⟨2456541, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(200) ∈ [245.65040, 245.65410]`.** -/
theorem phase_half200 : R.Le (R.ofQ ⟨307063, 1250, by decide⟩) (phE (R.ofQ t200p)).im ∧ R.Le (phE (R.ofQ t200p)).im (R.ofQ ⟨2456541, 10000, by decide⟩) := by
  have h := ph200_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
