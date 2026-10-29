/-
  TDLean.Constructive.CxPhaseHalf101 -- **the certified phase `B(101)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `89.359951583064`.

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


abbrev t101p : Q := ⟨101, 1, by decide⟩

/-- The phase datum at `t = 101`. -/
def ph101 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨40805, 16, by decide⟩, ⟨1185347410926037520579991, 151115727451828646838272, by decide⟩, dy 9482779287408302582491569, ⟨1, 202, by decide⟩, ⟨2992366197730538591831, 604462909807314587353088, by decide⟩, 49⟩

theorem ph101_ok : phOK t101p ph101 && decide (Q.Le ⟨223391, 2500, by decide⟩ (phBox t101p ph101).1) && decide (Q.Le (phBox t101p ph101).2 ⟨178727, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(101) ∈ [89.35640, 89.36350]`.** -/
theorem phase_half101 : R.Le (R.ofQ ⟨223391, 2500, by decide⟩) (phE (R.ofQ t101p)).im ∧ R.Le (phE (R.ofQ t101p)).im (R.ofQ ⟨178727, 2000, by decide⟩) := by
  have h := ph101_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
