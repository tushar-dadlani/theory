/-
  TDLean.Constructive.CxPhaseHalf68 -- **the certified phase `B(68)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `46.585499931339`.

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


abbrev t68p : Q := ⟨68, 1, by decide⟩

/-- The phase datum at `t = 68`. -/
def ph68 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨18497, 16, by decide⟩, ⟨2131570483665874680235485, 302231454903657293676544, by decide⟩, ⟨2131570483665875284698395, 302231454903657293676544, by decide⟩, ⟨1, 136, by decide⟩, ⟨4444500121924368045299, 604462909807314587353088, by decide⟩, 33⟩

theorem ph68_ok : phOK t68p ph68 && decide (Q.Le ⟨116451, 2500, by decide⟩ (phBox t68p ph68).1) && decide (Q.Le (phBox t68p ph68).2 ⟨232953, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(68) ∈ [46.58040, 46.59060]`.** -/
theorem phase_half68 : R.Le (R.ofQ ⟨116451, 2500, by decide⟩) (phE (R.ofQ t68p)).im ∧ R.Le (phE (R.ofQ t68p)).im (R.ofQ ⟨232953, 5000, by decide⟩) := by
  have h := ph68_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
