/-
  TDLean.Constructive.CxPhaseHalf116 -- **the certified phase `B(116)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `110.720278518360`.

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


abbrev t116p : Q := ⟨116, 1, by decide⟩

/-- The phase datum at `t = 116`. -/
def ph116 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨53825, 16, by decide⟩, ⟨306799101548702678496153, 37778931862957161709568, by decide⟩, ⟨1227196406194811016216067, 151115727451828646838272, by decide⟩, ⟨1, 232, by decide⟩, ⟨1302713720680235108303, 302231454903657293676544, by decide⟩, 57⟩

theorem ph116_ok : phOK t116p ph116 && decide (Q.Le ⟨276793, 2500, by decide⟩ (phBox t116p ph116).1) && decide (Q.Le (phBox t116p ph116).2 ⟨1107233, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(116) ∈ [110.71720, 110.72330]`.** -/
theorem phase_half116 : R.Le (R.ofQ ⟨276793, 2500, by decide⟩) (phE (R.ofQ t116p)).im ∧ R.Le (phE (R.ofQ t116p)).im (R.ofQ ⟨1107233, 10000, by decide⟩) := by
  have h := ph116_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
