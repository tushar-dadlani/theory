/-
  TDLean.Constructive.CxPhaseHalf15275 -- **the certified phase `B(611/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `166.940465888280`.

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


abbrev t15275p : Q := ⟨611, 4, by decide⟩

/-- The phase datum at `t = 611/4`. -/
def ph15275 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨373325, 64, by decide⟩, ⟨5241492255725413422957495, 604462909807314587353088, by decide⟩, ⟨5241492255725414631883315, 604462909807314587353088, by decide⟩, ⟨2, 611, by decide⟩, ⟨494648732368058257709, 151115727451828646838272, by decide⟩, 75⟩

theorem ph15275_ok : phOK t15275p ph15275 && decide (Q.Le ⟨1669381, 10000, by decide⟩ (phBox t15275p ph15275).1) && decide (Q.Le (phBox t15275p ph15275).2 ⟨417357, 2500, by decide⟩) = true := by
  decide +kernel

/-- **`B(611/4) ∈ [166.93810, 166.94280]`.** -/
theorem phase_half15275 : R.Le (R.ofQ ⟨1669381, 10000, by decide⟩) (phE (R.ofQ t15275p)).im ∧ R.Le (phE (R.ofQ t15275p)).im (R.ofQ ⟨417357, 2500, by decide⟩) := by
  have h := ph15275_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
