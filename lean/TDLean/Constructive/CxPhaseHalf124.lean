/-
  TDLean.Constructive.CxPhaseHalf124 -- **the certified phase `B(124)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `122.517891955647`.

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


abbrev t124p : Q := ⟨124, 1, by decide⟩

/-- The phase datum at `t = 124`. -/
def ph124 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨61505, 16, by decide⟩, ⟨4989409147046437586428981, 604462909807314587353088, by decide⟩, ⟨4989409147046438795354801, 604462909807314587353088, by decide⟩, ⟨1, 248, by decide⟩, ⟨1218668616593978948871, 302231454903657293676544, by decide⟩, 61⟩

theorem ph124_ok : phOK t124p ph124 && decide (Q.Le ⟨24503, 200, by decide⟩ (phBox t124p ph124).1) && decide (Q.Le (phBox t124p ph124).2 ⟨153151, 1250, by decide⟩) = true := by
  decide +kernel

/-- **`B(124) ∈ [122.51500, 122.52080]`.** -/
theorem phase_half124 : R.Le (R.ofQ ⟨24503, 200, by decide⟩) (phE (R.ofQ t124p)).im ∧ R.Le (phE (R.ofQ t124p)).im (R.ofQ ⟨153151, 1250, by decide⟩) := by
  have h := ph124_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
