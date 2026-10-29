/-
  TDLean.Constructive.CxPhaseHalf104 -- **the certified phase `B(104)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `93.547823088777`.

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


abbrev t104p : Q := ⟨104, 1, by decide⟩

/-- The phase datum at `t = 104`. -/
def ph104 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨43265, 16, by decide⟩, ⟨2388387261160105607349743, 302231454903657293676544, by decide⟩, ⟨2388387261160106211812653, 302231454903657293676544, by decide⟩, ⟨1, 208, by decide⟩, ⟨2906049291854538574239, 604462909807314587353088, by decide⟩, 51⟩

theorem ph104_ok : phOK t104p ph104 && decide (Q.Le ⟨233861, 2500, by decide⟩ (phBox t104p ph104).1) && decide (Q.Le (phBox t104p ph104).2 ⟨116939, 1250, by decide⟩) = true := by
  decide +kernel

/-- **`B(104) ∈ [93.54440, 93.55120]`.** -/
theorem phase_half104 : R.Le (R.ofQ ⟨233861, 2500, by decide⟩) (phE (R.ofQ t104p)).im ∧ R.Le (phE (R.ofQ t104p)).im (R.ofQ ⟨116939, 1250, by decide⟩) := by
  have h := ph104_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
