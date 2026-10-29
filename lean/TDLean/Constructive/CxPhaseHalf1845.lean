/-
  TDLean.Constructive.CxPhaseHalf1845 -- **the certified phase `B(369/2)`** (W572 instance): `B(t) = Im E(t)` for `π^{-w}Γ(w)`,
  `w = ¼ + it/2`, bracketed by `Cx.phase_box`. Reference value (without `Im ρ`): `219.142320805383`.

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


abbrev t1845p : Q := ⟨369, 2, by decide⟩

/-- The phase datum at `t = 369/2`. -/
def ph1845 : PhaseD := ⟨dy 1383893515487845792260377, ⟨691946757743924105056009, 604462909807314587353088, by decide⟩, ⟨68081, 8, by decide⟩, ⟨2734896035018315537101793, 302231454903657293676544, by decide⟩, ⟨2734896035018316141564703, 302231454903657293676544, by decide⟩, ⟨1, 369, by decide⟩, ⟨819053428236975514551, 302231454903657293676544, by decide⟩, 91⟩

theorem ph1845_ok : phOK t1845p ph1845 && decide (Q.Le ⟨2191403, 10000, by decide⟩ (phBox t1845p ph1845).1) && decide (Q.Le (phBox t1845p ph1845).2 ⟨2191443, 10000, by decide⟩) = true := by
  decide +kernel

/-- **`B(369/2) ∈ [219.14030, 219.14430]`.** -/
theorem phase_half1845 : R.Le (R.ofQ ⟨2191403, 10000, by decide⟩) (phE (R.ofQ t1845p)).im ∧ R.Le (phE (R.ofQ t1845p)).im (R.ofQ ⟨2191443, 10000, by decide⟩) := by
  have h := ph1845_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨R.le_trans (R.ofQ_le h.1.2) (phase_box _ h.1.1).1, R.le_trans (phase_box _ h.1.1).2 (R.ofQ_le h.2)⟩

end Cx

end TDLean.Constructive
