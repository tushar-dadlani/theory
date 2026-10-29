/-
  TDLean.Constructive.CxPhaseHalf195 -- **the certified phase `B(195)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `237.032705439359`.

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


abbrev t195p : Q := ⟨195, 1, by decide⟩

/-- The phase datum at `t = 195`. -/
def ph195 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨152101, 16, by decide⟩, ⟨5536705763894309856163581, 604462909807314587353088, by decide⟩, dy 11073411527788622130178803, ⟨1, 390, by decide⟩, ⟨387475375068910322113, 151115727451828646838272, by decide⟩, 96⟩

theorem ph195_ok : phOK t195p ph195 && decide (Q.Le ⟨592577, 2500, by decide⟩ (phBox t195p ph195).1) && decide (Q.Le (phBox t195p ph195).2 ⟨1185173, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(195) ∈ [237.03080, 237.03460]`.** -/
theorem phase_half195 : R.Le (R.ofQ ⟨592577, 2500, by decide⟩) (phE (R.ofQ t195p)).im ∧ R.Le (phE (R.ofQ t195p)).im (R.ofQ ⟨1185173, 5000, by decide⟩) := by
  have h := ph195_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
