/-
  TDLean.Constructive.CxPhaseHalf14975 -- **the certified phase `B(599/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `162.168929522327`.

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


abbrev t14975p : Q := ⟨599, 4, by decide⟩

/-- The phase datum at `t = 599/4`. -/
def ph14975 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨358805, 64, by decide⟩, ⟨5217513037696278469316641, 604462909807314587353088, by decide⟩, ⟨5217513037696279678242461, 604462909807314587353088, by decide⟩, ⟨2, 599, by decide⟩, ⟨504558149907862038475, 151115727451828646838272, by decide⟩, 73⟩

theorem ph14975_ok : phOK t14975p ph14975 && decide (Q.Le ⟨324333, 2000, by decide⟩ (phBox t14975p ph14975).1) && decide (Q.Le (phBox t14975p ph14975).2 ⟨1621713, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(599/4) ∈ [162.16650, 162.17130]`.** -/
theorem phase_half14975 : R.Le (R.ofQ ⟨324333, 2000, by decide⟩) (phE (R.ofQ t14975p)).im ∧ R.Le (phE (R.ofQ t14975p)).im (R.ofQ ⟨1621713, 10000, by decide⟩) := by
  have h := ph14975_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
