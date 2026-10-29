/-
  TDLean.Constructive.CxPhaseHalf11075 -- **the certified phase `B(443/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `103.126927123957`.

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


abbrev t11075p : Q := ⟨443, 4, by decide⟩

/-- The phase datum at `t = 443/4`. -/
def ph11075 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨196253, 64, by decide⟩, dy 9705591157430181729517817, ⟨4852795578715092073684729, 604462909807314587353088, by decide⟩, ⟨2, 443, by decide⟩, dy 5457867296453582328665, 54⟩

theorem ph11075_ok : phOK t11075p ph11075 && decide (Q.Le ⟨1031237, 10000, by decide⟩ (phBox t11075p ph11075).1) && decide (Q.Le (phBox t11075p ph11075).2 ⟨1031301, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(443/4) ∈ [103.12370, 103.13010]`.** -/
theorem phase_half11075 : R.Le (R.ofQ ⟨1031237, 10000, by decide⟩) (phE (R.ofQ t11075p)).im ∧ R.Le (phE (R.ofQ t11075p)).im (R.ofQ ⟨1031301, 10000, by decide⟩) := by
  have h := ph11075_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
