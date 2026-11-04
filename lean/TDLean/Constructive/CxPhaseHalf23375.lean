/-
  TDLean.Constructive.CxPhaseHalf23375 -- **the certified phase `B(935/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `305.396943074047`.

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


abbrev t23375p : Q := ⟨935, 4, by decide⟩

/-- The phase datum at `t = 935/4`. -/
def ph23375 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨874229, 64, by decide⟩, ⟨5755825515118645270489041, 604462909807314587353088, by decide⟩, dy 11511651030237292958829723, ⟨2, 935, by decide⟩, ⟨1292966819052329759599, 604462909807314587353088, by decide⟩, 115⟩

theorem ph23375_ok : phOK t23375p ph23375 && decide (Q.Le ⟨1526977, 5000, by decide⟩ (phBox t23375p ph23375).1) && decide (Q.Le (phBox t23375p ph23375).2 ⟨610797, 2000, by decide⟩) = true := by
  decide +kernel

/-- **`B(935/4) ∈ [305.39540, 305.39850]`.** -/
theorem phase_half23375 : R.Le (R.ofQ ⟨1526977, 5000, by decide⟩) (phE (R.ofQ t23375p)).im ∧ R.Le (phE (R.ofQ t23375p)).im (R.ofQ ⟨610797, 2000, by decide⟩) := by
  have h := ph23375_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
