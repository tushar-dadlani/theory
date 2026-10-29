/-
  TDLean.Constructive.CxPhaseHalf135 -- **the certified phase `B(135)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `139.158035361744`.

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


abbrev t135p : Q := ⟨135, 1, by decide⟩

/-- The phase datum at `t = 135`. -/
def ph135 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨72901, 16, by decide⟩, ⟨2546079050101031755695589, 302231454903657293676544, by decide⟩, ⟨2546079050101032360158499, 302231454903657293676544, by decide⟩, ⟨1, 270, by decide⟩, dy 4477482562513331218719, 66⟩

theorem ph135_ok : phOK t135p ph135 && decide (Q.Le ⟨695777, 5000, by decide⟩ (phBox t135p ph135).1) && decide (Q.Le (phBox t135p ph135).2 ⟨1391607, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(135) ∈ [139.15540, 139.16070]`.** -/
theorem phase_half135 : R.Le (R.ofQ ⟨695777, 5000, by decide⟩) (phE (R.ofQ t135p)).im ∧ R.Le (phE (R.ofQ t135p)).im (R.ofQ ⟨1391607, 10000, by decide⟩) := by
  have h := ph135_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
