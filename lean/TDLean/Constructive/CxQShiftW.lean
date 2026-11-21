/-
  TDLean.Constructive.CxQShiftW -- **W1123: `RH ⇔ q(u) ≤ q(0)` for all `u ≥ 0` (a reformulation)** (move 16, option B,
  step 2, T8 of route T).

  `qSh u` is the arithmetic side of the explicit formula at the weight `cos(uz)·ĝ(z)` (W1100), i.e. the Weil functional
  of `(g(· − u) + g(· + u))/2` for the cubic B-spline `g = f ∗ f̃`.
  * **`Cx.qshift_rh`**: if `qSh` is bounded above on `u ≥ 0` then RH (`QsH` from `Cx.qa_bd` and `|C|`, then
    `Cx.qgr_rh`, W1122) — the smoothed Landau oscillation argument of `move16_h2.md` §1.2;
  * **`Cx.rh_iff_qshift`**: `RiemannHypothesis ↔ ∀ u ≥ 0, qSh u ≤ qSh 0` (with `Cx.rh_qshift_le`, W1100).

  This is a **reformulation** of RH with both directions proved; it is not progress on RH (RH is open).
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftV

namespace TDLean.Constructive

open Q

namespace Cx

/-- **`q` bounded above on `u ≥ 0` ⇒ RH.** -/
theorem qshift_rh (h : ∃ C : R, ∀ u : R, R.Le (R.ofQ 0) u → R.Le (qSh u) C) : RiemannHypothesis := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨M, hM⟩ := qa_bd (gedgeF_dec S0.adm).2
  exact qgr_rh ⟨(gedgeF_dec S0.adm).1, (gedgeF_dec S0.adm).2, M, hM, R.abs C, R.abs_nonneg C,
    fun u hu => R.le_trans (hC u hu) (R.le_abs_self' C)⟩

/-- **`RiemannHypothesis ↔ ∀ u ≥ 0, q(u) ≤ q(0)`** — a reformulation of RH (a smoothed Landau oscillation theorem),
  both directions proved; RH stays open. -/
theorem rh_iff_qshift : RiemannHypothesis ↔ ∀ u, R.Le (R.ofQ 0) u → R.Le (qSh u) (qSh (R.ofQ 0)) :=
  ⟨fun hRH u _ => rh_qshift_le hRH u, fun h => qshift_rh ⟨_, h⟩⟩

end Cx

end TDLean.Constructive
