/-
  TDLean.Constructive.CxWinRH -- **W1162: RH in sliding-window form (a reformulation)** (move 18).

  From the window decomposition `qSh u = poleW u + archW u − 2·winW u a b` (W1161, `Cx.qSh_window`) and the
  one-parameter criterion of move 16 (`Cx.rh_qshift_le`, `Cx.qshift_rh`):

  **`Cx.rh_iff_window : RiemannHypothesis ↔ ∃ C, ∀ u ≥ 0, ∀ a b, (∀ m < a, log(m+1) + 2 ≤ u) →
     u + 2 ≤ log(a+b+1) → ½(poleW u + archW u) − C ≤ winW u a b`**

  i.e. the prime-power sum over the multiplicative window `e^{u−2} < n < e^{u+2}` (weights
  `Λ(n)n^{−1/2}·(π/2)(g(log n + u) + g(log n − u))`) cancels half the pole term `π·cosh(u/2)·(ĝ(i/2) + ĝ(−i/2))`, up to the
  bounded archimedean term and a one-sided error bounded uniformly in `u` — as the window slides. The direct half takes
  `C = qSh(0)/2`; the converse uses only the windows `a = 0`, `b = 2^{2(B+2)}` (`Cx.win_cover`).
  `Cx.window_rh` (the converse alone) and `Cx.rh_window` (the direct half) are also stated.

  A reformulation of RH (equivalent to `rh_iff_qshift`); it is not progress on RH. RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinSum
import TDLean.Constructive.CxQShiftW
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "wq" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-- The window statement with constant `C`. -/
def WinBd (C : R) : Prop :=
  ∀ u : R, R.Le (R.ofQ 0) u → ∀ a b : Nat, (∀ m, m < a → R.Le (R.lnat m + R.ofQ (mq 2)) u) →
    R.Le (u + R.ofQ (mq 2)) (R.lnat (a + b)) →
    R.Le (R.ofQ (invSucc 1) * (poleW u + archW u) + -C) (winW u a b)

/-- **Under RH the window sums cancel half the pole up to `qSh(0)/2`** (RH assumed, not proved). -/
theorem rh_window (hRH : RiemannHypothesis) : WinBd (R.ofQ (invSucc 1) * qSh (R.ofQ 0)) := by
  intro u hu a b hlo hhi
  have hw := qSh_window u hu a b hlo hhi
  have hq : R.Le (poleW u + archW u + -(R.ofQ 2 * winW u a b)) (qSh (R.ofQ 0)) :=
    R.le_of_eqv_of_le (R.eqv_symm hw) (rh_qshift_le hRH u)
  generalize poleW u + archW u = P at hq ⊢
  generalize winW u a b = W at hq ⊢
  generalize qSh (R.ofQ 0) = q0 at hq ⊢
  have h1 : R.Le (R.ofQ (invSucc 1) * ((P + -(R.ofQ 2 * W)) + -q0)) (R.ofQ (invSucc 1) * (q0 + -q0)) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.add_le_add hq (R.le_refl _))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl W) h1) (R.le_of_eqv ?_))
  · exact RE.eqv [P, W, q0] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const (invSucc 1)) (.var 2))))
      (e2 := .add (.var 1) (.mul (.const (invSucc 1)) (.add (.add (.var 0) (.neg (.mul (.const 2) (.var 1)))) (.neg (.var 2)))))
      fun v => by wq
  · exact RE.eqv [W, q0] (e1 := .add (.var 0) (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.var 1))))) (e2 := .var 0)
      fun v => by wq

/-- **A uniform window bound implies RH** (via `qSh u ≤ 2C` and `qshift_rh`). -/
theorem window_rh {C : R} (h : WinBd C) : RiemannHypothesis := by
  refine qshift_rh ⟨R.ofQ (mq 2) * C, fun u hu => ?_⟩
  have hhi := win_cover u
  have hlo : ∀ m, m < 0 → R.Le (R.lnat m + R.ofQ (mq 2)) u := fun m hm => absurd hm (Nat.not_lt_zero m)
  have hb := h u hu 0 _ hlo hhi
  have hw := qSh_window u hu 0 _ hlo hhi
  refine R.le_of_eqv_of_le hw ?_
  generalize poleW u + archW u = P at hb ⊢
  generalize winW u 0 (2 ^ (2 * (R.bound u + 2))) = W at hb ⊢
  have h2 : R.Le (R.ofQ 2 * (R.ofQ (invSucc 1) * P + -C)) (R.ofQ 2 * W) :=
    R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hb
  refine R.le_trans (R.add_le_add (R.le_refl P) (R.neg_le_neg h2)) (R.le_of_eqv ?_)
  exact RE.eqv [P, C] (e1 := .add (.var 0) (.neg (.mul (.const 2) (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.var 1))))))
    (e2 := .mul (.const (mq 2)) (.var 1)) fun v => by wq

/-- **RH in sliding-window form** (a reformulation; RH stays open):
  `RH ↔ ∃ C, ∀ u ≥ 0, ∀ a b, [a, a+b) covers the window of u → ½(poleW u + archW u) − C ≤ winW u a b`. -/
theorem rh_iff_window : RiemannHypothesis ↔ ∃ C : R, ∀ u : R, R.Le (R.ofQ 0) u → ∀ a b : Nat,
    (∀ m, m < a → R.Le (R.lnat m + R.ofQ (mq 2)) u) → R.Le (u + R.ofQ (mq 2)) (R.lnat (a + b)) →
    R.Le (R.ofQ (invSucc 1) * (poleW u + archW u) + -C) (winW u a b) :=
  ⟨fun hRH => ⟨_, rh_window hRH⟩, fun ⟨_, h⟩ => window_rh h⟩

end Cx

end TDLean.Constructive
