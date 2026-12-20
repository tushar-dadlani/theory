/-
  TDLean.Constructive.CxWinSum -- **W1161: the window decomposition `qSh u = pole(u) + arch(u) − 2·(window sum)`**
  (move 18, the sliding-window form).

  * `Cx.gspl_hi`, `Cx.gspl_lo`: the cubic B-spline vanishes for `v ≥ 2` and for `v ≤ −2` (the second by the fourth
    difference of a cubic).
  * **`Cx.cw_prime_hi`** (`0 ≤ u`, `u + 2 ≤ log n`) and **`Cx.cw_prime_lo`** (`log n + 2 ≤ u`): the prime term
    `primeW u m` of `n = m + 1` vanishes. So for `u ≥ 0` only `e^{u−2} < n < e^{u+2}` contribute.
  * `Cx.winW u a b = Σ_{a ≤ m < a+b} primeW u m` (the window sum), `Cx.fullW u N = Σ_{m < N} primeW u m`,
    `Cx.archW u = Re(gwLogPi + gwPsi)(qAdm u)` (the `log π` and digamma terms; `log π` part in closed form,
    `Cx.cw_logpi`).
  * **`Cx.qSh_window`**: for `0 ≤ u` and a range `[a, a+b)` of `m` that covers the window
    (`∀ m < a, log(m+1) + 2 ≤ u` and `u + 2 ≤ log(a+b+1)`):
    `qSh u = poleW u + archW u − 2·winW u a b`.
  * **`Cx.win_cover`**: such a range exists for every real `u ≥ 0` (`a = 0`, `b = 2^{2(B+2)}`, `B` a bound of `u`).

  Units: Lean (`qSh = π·q`). An exact identity between explicit-formula terms; nothing here bears on RH. RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinFT
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "wq" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (-1 : Q).num = -1 from rfl,
    show (-1 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## The spline vanishes outside `(-2, 2)` -/

theorem gsum_resp5 {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : R} (h0 : R.Eqv a0 b0) (h1 : R.Eqv a1 b1) (h2 : R.Eqv a2 b2)
    (h3 : R.Eqv a3 b3) (h4 : R.Eqv a4 b4) : R.Eqv (gSum a0 a1 a2 a3 a4) (gSum b0 b1 b2 b3 b4) := by
  have s : ∀ {x y : R}, R.Eqv x y → R.Eqv (spCub x) (spCub y) := fun e =>
    R.mul_respects (R.neg_respects (R.mul_respects (R.mul_respects e e) e)) (R.eqv_refl _)
  exact R.add_respects (R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (s h0))
    (R.mul_respects (R.eqv_refl _) (s h1))) (R.mul_respects (R.eqv_refl _) (s h2))) (s h3)) (s h4)

theorem cw_ge_shift {v : R} {c : Q} (h : R.Le (R.ofQ (mq 2)) v) (hc : Q.Le 0 (mq 2 + c)) :
    R.Le (R.ofQ 0) (v + R.ofQ c) :=
  R.le_trans (R.le_trans (R.ofQ_le hc) (R.le_of_eqv (R.eqv_symm R.ofQ_add))) (R.add_le_add h (R.le_refl _))

theorem cw_le_shift {v : R} {c : Q} (h : R.Le v (R.ofQ (-mq 2))) (hc : Q.Le (-mq 2 + c) 0) :
    R.Le (v + R.ofQ c) (R.ofQ 0) :=
  R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le hc))

/-- **`g(v) = 0` for `v ≥ 2`.** -/
theorem gspl_hi {v : R} (h : R.Le (R.ofQ (mq 2)) v) : R.Eqv (gSpl v) (R.ofQ 0) := by
  have h0 : R.Le (R.ofQ 0) v := R.le_trans (R.ofQ_le (ofInt_nonneg 2)) h
  refine R.eqv_trans (gsum_resp5 (mneg_pos h0) (mneg_pos (cw_ge_shift h (by unfold Q.Le mq ofInt; decide))) (mneg_pos (cw_ge_shift h (by unfold Q.Le mq ofInt; decide)))
    (mneg_pos (cw_ge_shift h (by unfold Q.Le mq ofInt; decide))) (mneg_pos (cw_ge_shift h (by unfold Q.Le mq ofInt; decide)))) ?_
  exact RE.eqv []
    (e1 := .add (.add (.add (.add (.mul (.const (mq 6)) (.mul (.neg (.mul (.mul (.const 0) (.const 0)) (.const 0))) (.const (invSucc 5))))
      (.mul (.const (-mq 4)) (.mul (.neg (.mul (.mul (.const 0) (.const 0)) (.const 0))) (.const (invSucc 5)))))
      (.mul (.const (-mq 4)) (.mul (.neg (.mul (.mul (.const 0) (.const 0)) (.const 0))) (.const (invSucc 5)))))
      (.mul (.neg (.mul (.mul (.const 0) (.const 0)) (.const 0))) (.const (invSucc 5))))
      (.mul (.neg (.mul (.mul (.const 0) (.const 0)) (.const 0))) (.const (invSucc 5))))
    (e2 := .const 0) fun v => by wq

/-- **`g(v) = 0` for `v ≤ −2`** (`Σ_k a_k (v+k)³ = 0`, the fourth difference of a cubic). -/
theorem gspl_lo {v : R} (h : R.Le v (R.ofQ (-mq 2))) : R.Eqv (gSpl v) (R.ofQ 0) := by
  have h0 : R.Le v (R.ofQ 0) := R.le_trans h (R.ofQ_le (by unfold Q.Le mq ofInt; decide))
  refine R.eqv_trans (gsum_resp5 (mneg_neg h0) (mneg_neg (cw_le_shift h (by unfold Q.Le mq ofInt; decide))) (mneg_neg (cw_le_shift h (by unfold Q.Le mq ofInt; decide)))
    (mneg_neg (cw_le_shift h (by unfold Q.Le mq ofInt; decide))) (mneg_neg (cw_le_shift h (by unfold Q.Le mq ofInt; decide)))) ?_
  exact RE.eqv [v]
    (e1 := .add (.add (.add (.add (.mul (.const (mq 6)) (.mul (.neg (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.const (invSucc 5))))
      (.mul (.const (-mq 4)) (.mul (.neg (.mul (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1))) (.add (.var 0) (.const 1))))
        (.const (invSucc 5)))))
      (.mul (.const (-mq 4)) (.mul (.neg (.mul (.mul (.add (.var 0) (.const (-1))) (.add (.var 0) (.const (-1))))
        (.add (.var 0) (.const (-1))))) (.const (invSucc 5)))))
      (.mul (.neg (.mul (.mul (.add (.var 0) (.const (mq 2))) (.add (.var 0) (.const (mq 2)))) (.add (.var 0) (.const (mq 2)))))
        (.const (invSucc 5))))
      (.mul (.neg (.mul (.mul (.add (.var 0) (.const (-mq 2))) (.add (.var 0) (.const (-mq 2)))) (.add (.var 0) (.const (-mq 2)))))
        (.const (invSucc 5))))
    (e2 := .const 0) fun v => by wq

/-! ## The prime terms vanish outside the window -/

theorem cw_prime_zero {u : R} {m : Nat} (hp : R.Eqv (gSpl (R.lnat m + u)) (R.ofQ 0))
    (hm : R.Eqv (gSpl (R.lnat m + -u)) (R.ofQ 0)) : R.Eqv (primeW u m) (R.ofQ 0) := by
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (R.add_respects hp hm))))) ?_
  exact RE.eqv [R.vonM (m + 1), R.exp (-(R.lnat m * R.ofQ (invSucc 1))), R.pi]
    (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.const (invSucc 1)) (.mul (.var 2) (.add (.const 0) (.const 0))))))
    (e2 := .const 0) fun v => by wq

/-- **Above the window**: `primeW u m = 0` if `0 ≤ u` and `u + 2 ≤ log(m+1)`. -/
theorem cw_prime_hi {u : R} {m : Nat} (hu : R.Le (R.ofQ 0) u) (h : R.Le (u + R.ofQ (mq 2)) (R.lnat m)) :
    R.Eqv (primeW u m) (R.ofQ 0) := by
  have hp : R.Le (R.ofQ (mq 2)) (R.lnat m + u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 2)) (e2 := .add (.add (.const 0) (.const (mq 2))) (.const 0))
      fun v => by wq)) (R.add_le_add (R.le_trans (R.add_le_add hu (R.le_refl _)) h) hu)
  have hm : R.Le (R.ofQ (mq 2)) (R.lnat m + -u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .const (mq 2)) (e2 := .add (.add (.var 0) (.const (mq 2))) (.neg (.var 0)))
      fun v => by wq)) (R.add_le_add h (R.le_refl _))
  exact cw_prime_zero (gspl_hi hp) (gspl_hi hm)

/-- **Below the window**: `primeW u m = 0` if `log(m+1) + 2 ≤ u`. -/
theorem cw_prime_lo {u : R} {m : Nat} (h : R.Le (R.lnat m + R.ofQ (mq 2)) u) : R.Eqv (primeW u m) (R.ofQ 0) := by
  have hL := R.lnat_nonneg m
  have hp : R.Le (R.ofQ (mq 2)) (R.lnat m + u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 2)) (e2 := .add (.const 0) (.add (.const 0) (.const (mq 2))))
      fun v => by wq)) (R.add_le_add hL (R.le_trans (R.add_le_add hL (R.le_refl _)) h))
  have hm : R.Le (R.lnat m + -u) (R.ofQ (-mq 2)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h)) (R.le_of_eqv (RE.eqv [R.lnat m]
      (e1 := .add (.var 0) (.neg (.add (.var 0) (.const (mq 2))))) (e2 := .const (-mq 2)) fun v => by wq))
  exact cw_prime_zero (gspl_hi hp) (gspl_lo hm)

/-! ## Window sums -/

/-- **The window sum** `Σ_{a ≤ m < a+b} primeW u m` (prime powers `n = m + 1`). -/
def winW (u : R) (a : Nat) : Nat → R
  | 0 => R.ofQ 0
  | b + 1 => winW u a b + primeW u (a + b)

/-- `Σ_{m < N} primeW u m`. -/
def fullW (u : R) : Nat → R
  | 0 => R.ofQ 0
  | N + 1 => fullW u N + primeW u N

/-- **The archimedean part other than the pole**: `Re(gwLogPi + gwPsi)` at `cos(uz)·ĝ`. -/
abbrev archW (u : R) : R := (gwLogPi (qAdm u) + gwPsi (qAdm u)).re

theorem cw_dsum_re (u : R) : ∀ M, R.Eqv (dsum (gwPrimeT (qAdm u)) M).re (fullW u (M + 1))
  | 0 => R.eqv_trans (cw_prime u 0).1 (RE.eqv [primeW u 0] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by wq)
  | M + 1 => R.add_respects (cw_dsum_re u M) (cw_prime u (M + 1)).1

theorem cw_full_split (u : R) (a : Nat) : ∀ b, R.Eqv (fullW u (a + b)) (fullW u a + winW u a b)
  | 0 => RE.eqv [fullW u a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by wq
  | b + 1 => R.eqv_trans (R.add_respects (cw_full_split u a b) (R.eqv_refl _))
      (RE.eqv [fullW u a, winW u a b, primeW u (a + b)] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
        (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by wq)

theorem cw_full_zero (u : R) : ∀ a, (∀ m, m < a → R.Eqv (primeW u m) (R.ofQ 0)) → R.Eqv (fullW u a) (R.ofQ 0)
  | 0, _ => R.eqv_refl _
  | a + 1, h => R.eqv_trans (R.add_respects (cw_full_zero u a fun m hm => h m (Nat.lt_succ_of_lt hm)) (h a (Nat.lt_succ_self a)))
      (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by wq)

theorem cw_qsh_split (u : R) : R.Eqv (qSh u)
    ((gwPole (qAdm u)).re + archW u + -(R.ofQ 2 * (gwLam (qAdm u)).re)) :=
  RE.eqv [(gwPole (qAdm u)).re, (gwLogPi (qAdm u)).re, (gwPsi (qAdm u)).re, (gwLam (qAdm u)).re, (gwLam (qAdm u)).im]
    (e1 := .add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.add (.mul (.const 2) (.var 3)) (.neg (.mul (.const 0) (.var 4))))))
    (e2 := .add (.add (.var 0) (.add (.var 1) (.var 2))) (.neg (.mul (.const 2) (.var 3)))) fun v => by wq

/-- **The window decomposition.** For `0 ≤ u` and a range `[a, a+b)` of `m` covering the window
  `u − 2 < log(m+1) < u + 2`: `qSh u = poleW u + archW u − 2·winW u a b`. -/
theorem qSh_window (u : R) (hu : R.Le (R.ofQ 0) u) (a b : Nat)
    (hlo : ∀ m, m < a → R.Le (R.lnat m + R.ofQ (mq 2)) u) (hhi : R.Le (u + R.ofQ (mq 2)) (R.lnat (a + b))) :
    R.Eqv (qSh u) (poleW u + archW u + -(R.ofQ 2 * winW u a b)) := by
  have hz : ∀ m, a + b < m → Eqv (gwPrimeT (qAdm u) m) (ofR (R.ofQ 0)) := fun m hm =>
    eqv_trans (cw_prime u m) (ofR_respR (cw_prime_hi hu (R.le_trans hhi (R.lnat_le (Nat.le_of_lt hm)))))
  have hlam : R.Eqv (gwLam (qAdm u)).re (winW u a b) := by
    refine R.eqv_trans (gwLam_sum (qAdm u) hz).1 (R.eqv_trans (cw_dsum_re u (a + b)) ?_)
    refine R.eqv_trans (R.add_respects (cw_full_split u a b) (cw_prime_hi hu hhi)) ?_
    refine R.eqv_trans (R.add_respects (R.add_respects (cw_full_zero u a fun m hm => cw_prime_lo (hlo m hm))
      (R.eqv_refl _)) (R.eqv_refl _)) ?_
    exact RE.eqv [winW u a b] (e1 := .add (.add (.const 0) (.var 0)) (.const 0)) (e2 := .var 0) fun v => by wq
  exact R.eqv_trans (cw_qsh_split u) (R.add_respects (R.add_respects (cw_pole u).1 (R.eqv_refl _))
    (R.neg_respects (R.mul_respects (R.eqv_refl _) hlam)))

/-- **A covering range exists for every `u ≥ 0`**: `a = 0`, `b = 2^{2(B+2)}`. -/
theorem win_cover (u : R) : R.Le (u + R.ofQ (mq 2)) (R.lnat (0 + 2 ^ (2 * (R.bound u + 2)))) := by
  rw [Nat.zero_add]
  refine R.le_trans ?_ (lnat_ge_half (Nat.le_succ _))
  refine R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' u) (R.abs_le_bound u)) (R.le_refl _)) (R.le_of_eqv ?_)
  refine R.eqv_trans (mq_add _ _) (R.ofQ_eqv ?_)
  generalize R.bound u = B
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

end Cx

end TDLean.Constructive
