/-
  TDLean.Constructive.CxPhaseHalf14625 -- **the certified phase `B(585/4)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `156.640163654510`.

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


abbrev t14625p : Q := ⟨585, 4, by decide⟩

/-- The phase datum at `t = 585/4`. -/
def ph14625 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨342229, 64, by decide⟩, ⟨5188922569617307659337011, 604462909807314587353088, by decide⟩, ⟨5188922569617308868262831, 604462909807314587353088, by decide⟩, ⟨2, 585, by decide⟩, ⟨516632952814228786991, 151115727451828646838272, by decide⟩, 72⟩

theorem ph14625_ok : phOK t14625p ph14625 && decide (Q.Le ⟨1566377, 10000, by decide⟩ (phBox t14625p ph14625).1) && decide (Q.Le (phBox t14625p ph14625).2 ⟨783213, 5000, by decide⟩) = true := by
  decide +kernel

/-- **`B(585/4) ∈ [156.63770, 156.64260]`.** -/
theorem phase_half14625 : R.Le (R.ofQ ⟨1566377, 10000, by decide⟩) (phE (R.ofQ t14625p)).im ∧ R.Le (phE (R.ofQ t14625p)).im (R.ofQ ⟨783213, 5000, by decide⟩) := by
  have h := ph14625_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
