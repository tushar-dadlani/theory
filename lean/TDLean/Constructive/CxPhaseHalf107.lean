/-
  TDLean.Constructive.CxPhaseHalf107 -- **the certified phase `B(107)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `97.778972830682`.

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


abbrev t107p : Q := ⟨107, 1, by decide⟩

/-- The phase datum at `t = 107`. -/
def ph107 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨45797, 16, by decide⟩, ⟨4811153104137506456397013, 604462909807314587353088, by decide⟩, ⟨4811153104137507665322833, 604462909807314587353088, by decide⟩, ⟨1, 214, by decide⟩, dy 5649144955021771033281, 52⟩

theorem ph107_ok : phOK t107p ph107 && decide (Q.Le ⟨244439, 2500, by decide⟩ (phBox t107p ph107).1) && decide (Q.Le (phBox t107p ph107).2 ⟨977823, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(107) ∈ [97.77560, 97.78230]`.** -/
theorem phase_half107 : R.Le (R.ofQ ⟨244439, 2500, by decide⟩) (phE (R.ofQ t107p)).im ∧ R.Le (phE (R.ofQ t107p)).im (R.ofQ ⟨977823, 10000, by decide⟩) := by
  have h := ph107_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
