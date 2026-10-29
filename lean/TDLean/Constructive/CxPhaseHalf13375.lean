/-
  TDLean.Constructive.CxPhaseHalf13375 -- **the certified phase `B(535/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `137.243827262494`.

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


abbrev t13375p : Q := ⟨535, 4, by decide⟩

/-- The phase datum at `t = 535/4`. -/
def ph13375 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨286229, 64, by decide⟩, dy 10161824706469997199899027, dy 10161824706469999617750667, ⟨2, 535, by decide⟩, ⟨1129831951471483338231, 302231454903657293676544, by decide⟩, 65⟩

theorem ph13375_ok : phOK t13375p ph13375 && decide (Q.Le ⟨1372411, 10000, by decide⟩ (phBox t13375p ph13375).1) && decide (Q.Le (phBox t13375p ph13375).2 ⟨274493, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(535/4) ∈ [137.24110, 137.24650]`.** -/
theorem phase_half13375 : R.Le (R.ofQ ⟨1372411, 10000, by decide⟩) (phE (R.ofQ t13375p)).im ∧ R.Le (phE (R.ofQ t13375p)).im (R.ofQ ⟨274493, 2000, by decide⟩) := by
  have h := ph13375_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
