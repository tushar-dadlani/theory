/-
  TDLean.Constructive.CxPhaseHalf20775 -- **the certified phase `B(831/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `259.135566349354`.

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


abbrev t20775p : Q := ⟨831, 4, by decide⟩

/-- The phase datum at `t = 831/4`. -/
def ph20775 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨690565, 64, by decide⟩, ⟨2806636832935658515807809, 302231454903657293676544, by decide⟩, ⟨2806636832935659120270719, 302231454903657293676544, by decide⟩, ⟨2, 831, by decide⟩, dy 2909563141833934323141, 102⟩

theorem ph20775_ok : phOK t20775p ph20775 && decide (Q.Le ⟨1295669, 5000, by decide⟩ (phBox t20775p ph20775).1) && decide (Q.Le (phBox t20775p ph20775).2 ⟨2591373, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(831/4) ∈ [259.13380, 259.13730]`.** -/
theorem phase_half20775 : R.Le (R.ofQ ⟨1295669, 5000, by decide⟩) (phE (R.ofQ t20775p)).im ∧ R.Le (phE (R.ofQ t20775p)).im (R.ofQ ⟨2591373, 10000, by decide⟩) := by
  have h := ph20775_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
