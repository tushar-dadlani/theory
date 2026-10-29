/-
  TDLean.Constructive.CxPhaseHalf60 -- **the certified phase `B(60)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `37.304450708293`.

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


abbrev t60p : Q := ⟨60, 1, by decide⟩

/-- The phase datum at `t = 60`. -/
def ph60 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨14401, 16, by decide⟩, dy 8223674614861114199883469, dy 8223674614861116617735109, ⟨1, 120, by decide⟩, ⟨314817144892347706869, 37778931862957161709568, by decide⟩, 29⟩

theorem ph60_ok : phOK t60p ph60 && decide (Q.Le ⟨372987, 10000, by decide⟩ (phBox t60p ph60).1) && decide (Q.Le (phBox t60p ph60).2 ⟨186551, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(60) ∈ [37.29870, 37.31020]`.** -/
theorem phase_half60 : R.Le (R.ofQ ⟨372987, 10000, by decide⟩) (phE (R.ofQ t60p)).im ∧ R.Le (phE (R.ofQ t60p)).im (R.ofQ ⟨186551, 5000, by decide⟩) := by
  have h := ph60_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
