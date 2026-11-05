/-
  TDLean.PureReal.TrigPar -- **D2a: parity, the product formula, the alternating bound and the slope of
  `cos`, with no axioms at all** (the ingredients of `π`).

  * **parity** `cos(−t) = cos t`, `sin(−t) = −sin t` (`R.cos_neg`, `R.sin_neg`), by the flow argument of C7:
    `P = cos(−t) cos t − sin(−t) sin t` and `Q = sin(−t) cos t + cos(−t) sin t` have derivative `0`, so
    `P ≡ 1`, `Q ≡ 0`, and `cos(−t) = P cos t + Q sin t`, `sin(−t) = Q cos t − P sin t` (C4);
  * **`cos(x − y) − cos(x + y) = 2 sin x sin y`** (`R.cos_sub_cos`);
  * **the alternating bound** `sin q ≥ q − q³/6` for rational `q ∈ [0, 2]` (`R.sin_ge_cubic`) — no
    absolute error: past the cube the terms pair up as `q^{4j+5}/(4j+5)! − q^{4j+7}/(4j+7)! ≥ 0` (the
    coefficients `iᵏ` repeat with period 4, `cs_four`; the terms decrease, `tm_step2_le`);
  * `sin x ≥ 1/3` on `[1, 2]`, `sin y ≥ y/2` on `[0, 1]`, and **the slope** `cos p − cos(p + d) ≥ d/6` for
    rationals `1 ≤ p`, `0 ≤ d ≤ 1`, `p + d ≤ 2` (`R.cos_slope`).

  Guards: `TDLean/Audit/PureRealWave19.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Enclose

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace ParT

open RotT (nsin ncos nsin_eqv ncos_eqv)

theorem negx (x h : R) (M : Nat) (hx : R.Le (R.abs x) (R.ofQ (qn M))) (hh : R.Le (R.abs h) (R.ofQ (qn M))) :
    R.Le (R.abs (-(x + h))) (R.ofQ (qn (2 * M))) := R.abs_neg_mq (R.abs_add_mq hx hh)

theorem bndN {c : Nat → Q} (hc : CB c) {M : Nat} {z : R} {N : Nat} (hz : R.Le (R.abs z) (R.ofQ (qn N)))
    (hN : N ≤ 2 * M) : R.Le (R.abs (R.ser c hc z)) (R.ofQ (qn (rB M))) :=
  R.ser_bounded hc (2 * M) z (R.le_mq hz hN)

theorem dcn (M : Nat) : R.HasDerivOnR (fun t => R.cos (-t)) (fun t => R.sin (-t)) M (fun k => dC M * (k + 1)) :=
  R.HasDerivOnR.congr (R.HasDerivOnR.comp_neg (R.cos_hasDerivR M) R.cos_respects) fun t =>
    RE.eqv [R.sin (-t)] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun _ => by pring

theorem dsn (M : Nat) : R.HasDerivOnR (fun t => R.sin (-t)) (fun t => -R.cos (-t)) M (fun k => dC M * (k + 1)) :=
  R.HasDerivOnR.comp_neg (R.sin_hasDerivR M) R.sin_respects

/-- `P(t) = cos(−t) cos t + sin(−t)(−sin t)`. -/
def P (t : R) : R := R.cos (-t) * R.cos t + R.sin (-t) * nsin t
/-- `Q(t) = sin(−t) cos t + cos(−t) sin t`. -/
def Qf (t : R) : R := R.sin (-t) * R.cos t + R.cos (-t) * R.sin t

theorem P_respects {u v : R} (h : R.Eqv u v) : R.Eqv (P u) (P v) :=
  R.add_respects (R.mul_respects (R.cos_respects (R.neg_respects h)) (R.cos_respects h))
    (R.mul_respects (R.sin_respects (R.neg_respects h)) (R.ser_respects _ h))

theorem Q_respects {u v : R} (h : R.Eqv u v) : R.Eqv (Qf u) (Qf v) :=
  R.add_respects (R.mul_respects (R.sin_respects (R.neg_respects h)) (R.cos_respects h))
    (R.mul_respects (R.cos_respects (R.neg_respects h)) (R.sin_respects h))

theorem le2 (M : Nat) : M ≤ 2 * M := nle_two_mul M

theorem P_deriv (M : Nat) : ∃ ω : Nat → Nat, R.HasDerivOnR P (fun _ => R.ofQ 0) M ω := by
  have t1 := R.HasDerivOnR.mul (B := rB M) (dcn M) (R.cos_hasDerivR M)
    (fun x h hx hh => bndN cosC_bd (negx x h M hx hh) (Nat.le_refl _))
    (fun _ hx => bndN cosC_bd hx (le2 M))
    (fun _ hx => bndN sinC_bd (R.abs_neg_mq hx) (le2 M))
    (fun _ hx => R.abs_neg_mq (bndN sinC_bd hx (le2 M)))
  have t2 := R.HasDerivOnR.mul (B := rB M) (dsn M) (R.ser_hasDerivR (negC_bd sinC_bd) M)
    (fun x h hx hh => bndN sinC_bd (negx x h M hx hh) (Nat.le_refl _))
    (fun _ hx => bndN (negC_bd sinC_bd) hx (le2 M))
    (fun _ hx => R.abs_neg_mq (bndN cosC_bd (R.abs_neg_mq hx) (le2 M)))
    (fun _ hx => bndN (shiftC_bd (negC_bd sinC_bd)) hx (le2 M))
  refine ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add t1 t2) fun t => ?_⟩
  have e := R.add_respects (R.add_respects (R.eqv_refl (R.sin (-t) * R.cos t)) (R.eqv_refl (R.cos (-t) * -R.sin t)))
    (R.add_respects (R.mul_respects (R.eqv_refl (-R.cos (-t))) (nsin_eqv t))
      (R.mul_respects (R.eqv_refl (R.sin (-t))) (ncos_eqv t)))
  refine R.eqv_trans e ?_
  exact RE.eqv [R.cos (-t), R.sin (-t), R.cos t, R.sin t]
    (e1 := .add (.add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.neg (.var 3))))
      (.add (.mul (.neg (.var 0)) (.neg (.var 3))) (.mul (.var 1) (.neg (.var 2)))))
    (e2 := .const 0) fun _ => by pring

theorem Q_deriv (M : Nat) : ∃ ω : Nat → Nat, R.HasDerivOnR Qf (fun _ => R.ofQ 0) M ω := by
  have t1 := R.HasDerivOnR.mul (B := rB M) (dsn M) (R.cos_hasDerivR M)
    (fun x h hx hh => bndN sinC_bd (negx x h M hx hh) (Nat.le_refl _))
    (fun _ hx => bndN cosC_bd hx (le2 M))
    (fun _ hx => R.abs_neg_mq (bndN cosC_bd (R.abs_neg_mq hx) (le2 M)))
    (fun _ hx => R.abs_neg_mq (bndN sinC_bd hx (le2 M)))
  have t2 := R.HasDerivOnR.mul (B := rB M) (dcn M) (R.sin_hasDerivR M)
    (fun x h hx hh => bndN cosC_bd (negx x h M hx hh) (Nat.le_refl _))
    (fun _ hx => bndN sinC_bd hx (le2 M))
    (fun _ hx => bndN sinC_bd (R.abs_neg_mq hx) (le2 M))
    (fun _ hx => bndN cosC_bd hx (le2 M))
  exact ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add t1 t2) fun t =>
    RE.eqv [R.cos (-t), R.sin (-t), R.cos t, R.sin t]
      (e1 := .add (.add (.mul (.neg (.var 0)) (.var 2)) (.mul (.var 1) (.neg (.var 3))))
        (.add (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 2))))
      (e2 := .const 0) fun _ => by pring⟩

theorem neg_zero_eqv : R.Eqv (-R.ofQ 0) (R.ofQ 0) := RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by pring

theorem P_zero : R.Eqv (P (R.ofQ 0)) (R.ofQ 1) :=
  R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_trans (R.cos_respects neg_zero_eqv) R.cos_zero) R.cos_zero)
    (R.mul_respects (R.eqv_trans (R.sin_respects neg_zero_eqv) R.sin_zero) (R.eqv_trans (nsin_eqv _) (R.neg_respects R.sin_zero))))
    (RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.neg (.const 0)))) (e2 := .const 1)
      fun _ => by pring)

theorem Q_zero : R.Eqv (Qf (R.ofQ 0)) (R.ofQ 0) :=
  R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_trans (R.sin_respects neg_zero_eqv) R.sin_zero) R.cos_zero)
    (R.mul_respects (R.eqv_trans (R.cos_respects neg_zero_eqv) R.cos_zero) R.sin_zero))
    (RE.eqv [] (e1 := .add (.mul (.const 0) (.const 1)) (.mul (.const 1) (.const 0))) (e2 := .const 0)
      fun _ => by pring)

theorem P_const (t : R) : R.Eqv (P t) (R.ofQ 1) :=
  R.eqv_trans (RotT.const_at P_respects P_deriv t) P_zero
theorem Q_const (t : R) : R.Eqv (Qf t) (R.ofQ 0) :=
  R.eqv_trans (RotT.const_at Q_respects Q_deriv t) Q_zero

end ParT

open ParT in
/-- **`cos(−t) = cos t`.** -/
theorem R.cos_neg (t : R) : R.Eqv (R.cos (-t)) (R.cos t) := by
  -- `cos(−t)(cos² t + sin² t) = P cos t + Q sin t`
  have e1 : R.Eqv (R.cos (-t) * (R.cos t * R.cos t + R.sin t * R.sin t)) (P t * R.cos t + Qf t * R.sin t) := by
    refine R.eqv_trans ?_ (R.add_respects (R.mul_respects (R.add_respects (R.eqv_refl (R.cos (-t) * R.cos t))
      (R.mul_respects (R.eqv_refl (R.sin (-t))) (R.eqv_symm (RotT.nsin_eqv t)))) (R.eqv_refl _)) (R.eqv_refl _))
    exact RE.eqv [R.cos (-t), R.sin (-t), R.cos t, R.sin t]
      (e1 := .mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
      (e2 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.neg (.var 3)))) (.var 2))
        (.mul (.add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) (.var 3))) fun _ => by pring
  have e0 : R.Eqv (R.cos (-t)) (R.cos (-t) * (R.cos t * R.cos t + R.sin t * R.sin t)) :=
    R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.cos_sq_add_sin_sq t))
      (RE.eqv [R.cos (-t)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun _ => by pring))
  refine R.eqv_trans e0 (R.eqv_trans e1 (R.eqv_trans (R.add_respects (R.mul_respects (P_const t) (R.eqv_refl _))
    (R.mul_respects (Q_const t) (R.eqv_refl _))) ?_))
  exact RE.eqv [R.cos t, R.sin t] (e1 := .add (.mul (.const 1) (.var 0)) (.mul (.const 0) (.var 1))) (e2 := .var 0)
    fun _ => by pring

open ParT in
/-- **`sin(−t) = −sin t`.** -/
theorem R.sin_neg (t : R) : R.Eqv (R.sin (-t)) (-R.sin t) := by
  have e1 : R.Eqv (R.sin (-t) * (R.cos t * R.cos t + R.sin t * R.sin t)) (Qf t * R.cos t + -(P t * R.sin t)) := by
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.add_respects
      (R.eqv_refl (R.cos (-t) * R.cos t)) (R.mul_respects (R.eqv_refl (R.sin (-t))) (R.eqv_symm (RotT.nsin_eqv t))))
      (R.eqv_refl _))))
    exact RE.eqv [R.cos (-t), R.sin (-t), R.cos t, R.sin t]
      (e1 := .mul (.var 1) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
      (e2 := .add (.mul (.add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) (.var 2))
        (.neg (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.neg (.var 3)))) (.var 3)))) fun _ => by pring
  have e0 : R.Eqv (R.sin (-t)) (R.sin (-t) * (R.cos t * R.cos t + R.sin t * R.sin t)) :=
    R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.cos_sq_add_sin_sq t))
      (RE.eqv [R.sin (-t)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun _ => by pring))
  refine R.eqv_trans e0 (R.eqv_trans e1 (R.eqv_trans (R.add_respects (R.mul_respects (Q_const t) (R.eqv_refl _))
    (R.neg_respects (R.mul_respects (P_const t) (R.eqv_refl _)))) ?_))
  exact RE.eqv [R.cos t, R.sin t] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
    (e2 := .neg (.var 1)) fun _ => by pring

/-- **`cos(x − y) − cos(x + y) = 2 sin x sin y`.** -/
theorem R.cos_sub_cos (x y : R) :
    R.Eqv (R.cos (x + -y) + -R.cos (x + y)) (R.ofQ 2 * (R.sin x * R.sin y)) := by
  have a := R.cos_add x (-y)
  have b := R.cos_add x y
  refine R.eqv_trans (R.add_respects (R.eqv_trans a (R.add_respects (R.mul_respects (R.eqv_refl _) (R.cos_neg y))
    (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.sin_neg y))))) (R.neg_respects b)) ?_
  exact RE.eqv [R.cos x, R.sin x, R.cos y, R.sin y]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.neg (.var 3)))))
      (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))
    (e2 := .mul (.const 2) (.mul (.var 1) (.var 3))) fun _ => by pring

/-! ### `sin q ≥ q − q³/6` on `[0, 2]` -/

namespace ParT

/-- **The coefficients `iᵏ` repeat with period 4.** -/
theorem cs_four (k : Nat) : Q.Eqv (cs (k + 4)).1 (cs k).1 ∧ Q.Eqv (cs (k + 4)).2 (cs k).2 := by
  constructor
  · show Q.Eqv (-(-(cs k).1)) (cs k).1
    generalize (cs k).1 = a; pring
  · show Q.Eqv (-(-(cs k).2)) (cs k).2
    generalize (cs k).2 = a; pring

theorem sinC_period (r : Nat) : ∀ j, Q.Eqv (sinC (4 * j + r)) (sinC r)
  | 0 => by rw [Nat.mul_zero, Nat.zero_add]; exact Q.eqv_refl' _
  | j + 1 => by
    rw [show 4 * (j + 1) + r = (4 * j + r) + 4 by nring]
    exact Q.eqv_trans' (cs_four _).2 (sinC_period r j)

/-- The terms decrease: `q^{n+2}/(n+2)! ≤ qⁿ/n!` for `0 ≤ q ≤ 2`, `n ≥ 1`. -/
theorem tm_step2_le {q : Q} (h0 : Q.Le 0 q) (h2 : Q.Le q 2) {n : Nat} (hn : 1 ≤ n) : Q.Le (tm q (n + 2)) (tm q n) := by
  show Q.Le (tm q n * q * invSucc n * q * invSucc (n + 1)) (tm q n)
  have ht := tm_nonneg_of h0 n
  have qq : Q.Le (q * q) 4 := Q.le_of_le_of_eqv (Q.mul_le_mul h0 h2 h0 h2) (by decide)
  have II : Q.Le (invSucc n * invSucc (n + 1)) (invSucc 1 * invSucc 2) :=
    Q.mul_le_mul (Q.invSucc_nonneg _) (Q.invSucc_anti hn) (Q.invSucc_nonneg _) (Q.invSucc_anti (Nat.succ_le_succ hn))
  have f : Q.Le ((q * q) * (invSucc n * invSucc (n + 1))) 1 :=
    Q.le_trans (Q.mul_le_mul (Q.mul_nonneg h0 h0) qq (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)) II)
      (by decide)
  have e : Q.Eqv (tm q n * q * invSucc n * q * invSucc (n + 1)) (tm q n * ((q * q) * (invSucc n * invSucc (n + 1)))) := by
    generalize tm q n = t; generalize invSucc n = i; generalize invSucc (n + 1) = i'; pring
  exact Q.le_of_eqv_of_le (Q.eqv_symm' e) (Q.le_of_le_of_eqv (Q.mul_le_mul ht (Q.le_refl _)
    (Q.mul_nonneg (Q.mul_nonneg h0 h0) (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))) f)
    (show Q.Eqv (tm q n * 1) (tm q n) by generalize tm q n = t; pring))

theorem tys_succ (c : Nat → Q) (q : Q) (K : Nat) : tys c q (K + 1) = tys c q K + c (K + 1) * tm q (K + 1) := rfl

/-- `S_{K+1} = S_K` when the next coefficient is `0`. -/
theorem S_zero {q : Q} {K : Nat} (h : Q.Eqv (sinC (K + 1)) 0) : Q.Eqv (tys sinC q (K + 1)) (tys sinC q K) := by
  rw [tys_succ]
  exact Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (Q.mul_respects h (Q.eqv_refl' _)))
    (show Q.Eqv (tys sinC q K + 0 * tm q (K + 1)) (tys sinC q K) by generalize tys sinC q K = A; generalize tm q (K + 1) = t; pring)

theorem S_one {q : Q} {K : Nat} (h : Q.Eqv (sinC (K + 1)) 1) :
    Q.Eqv (tys sinC q (K + 1)) (tys sinC q K + tm q (K + 1)) := by
  rw [tys_succ]
  exact Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (Q.mul_respects h (Q.eqv_refl' _)))
    (show Q.Eqv (tys sinC q K + 1 * tm q (K + 1)) (tys sinC q K + tm q (K + 1)) by
      generalize tys sinC q K = A; generalize tm q (K + 1) = t; pring)

theorem S_neg {q : Q} {K : Nat} (h : Q.Eqv (sinC (K + 1)) (-1)) :
    Q.Eqv (tys sinC q (K + 1)) (tys sinC q K + -tm q (K + 1)) := by
  rw [tys_succ]
  exact Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (Q.mul_respects h (Q.eqv_refl' _)))
    (show Q.Eqv (tys sinC q K + -1 * tm q (K + 1)) (tys sinC q K + -tm q (K + 1)) by
      generalize tys sinC q K = A; generalize tm q (K + 1) = t; pring)

theorem sc0 (j : Nat) : Q.Eqv (sinC (4 * j + 0)) 0 := Q.eqv_trans' (sinC_period 0 j) (by decide)
theorem sc1 (j : Nat) : Q.Eqv (sinC (4 * j + 1)) 1 := Q.eqv_trans' (sinC_period 1 j) (by decide)
theorem sc2 (j : Nat) : Q.Eqv (sinC (4 * j + 2)) 0 := Q.eqv_trans' (sinC_period 2 j) (by decide)
theorem sc3 (j : Nat) : Q.Eqv (sinC (4 * j + 3)) (-1) := Q.eqv_trans' (sinC_period 3 j) (by decide)

/-- `D_{4j+3} = S_{4j+3} − (q − q³/6) ≥ 0`, and the next three partial sums too. -/
theorem D_all {q : Q} (h0 : Q.Le 0 q) (h2 : Q.Le q 2) : ∀ j,
    Q.Le (q - tm q 3) (tys sinC q (4 * j + 3)) ∧ Q.Le (q - tm q 3) (tys sinC q (4 * j + 3 + 1)) ∧
    Q.Le (q - tm q 3) (tys sinC q (4 * j + 3 + 2)) ∧ Q.Le (q - tm q 3) (tys sinC q (4 * j + 3 + 3))
  | j => by
    have base : Q.Le (q - tm q 3) (tys sinC q (4 * j + 3)) := by
      induction j with
      | zero =>
        refine Q.le_of_eqv ?_
        show Q.Eqv (q - tm q 3) (((0 * 1 + 1 * (1 * q * invSucc 0)) + -0 * tm q 2) + -1 * tm q 3)
        generalize tm q 2 = t2; generalize tm q 3 = t3; pring
      | succ j ih =>
        -- `S_{4j+7} = S_{4j+3} + t_{4j+5} − t_{4j+7} ≥ S_{4j+3}`
        have e4 := S_zero (q := q) (K := 4 * j + 3) (show Q.Eqv (sinC (4 * j + 3 + 1)) 0 by
          rw [show 4 * j + 3 + 1 = 4 * (j + 1) + 0 by nring]; exact sc0 _)
        have e5 := S_one (q := q) (K := 4 * j + 3 + 1) (show Q.Eqv (sinC (4 * j + 3 + 1 + 1)) 1 by
          rw [show 4 * j + 3 + 1 + 1 = 4 * (j + 1) + 1 by nring]; exact sc1 _)
        have e6 := S_zero (q := q) (K := 4 * j + 3 + 1 + 1) (show Q.Eqv (sinC (4 * j + 3 + 1 + 1 + 1)) 0 by
          rw [show 4 * j + 3 + 1 + 1 + 1 = 4 * (j + 1) + 2 by nring]; exact sc2 _)
        have e7 := S_neg (q := q) (K := 4 * j + 3 + 1 + 1 + 1) (show Q.Eqv (sinC (4 * j + 3 + 1 + 1 + 1 + 1)) (-1) by
          rw [show 4 * j + 3 + 1 + 1 + 1 + 1 = 4 * (j + 1) + 3 by nring]; exact sc3 _)
        have dec := tm_step2_le h0 h2 (n := 4 * j + 3 + 1 + 1) (Nat.le_add_left _ _)
        rw [show 4 * (j + 1) + 3 = 4 * j + 3 + 1 + 1 + 1 + 1 by nring]
        have chain : Q.Eqv (tys sinC q (4 * j + 3 + 1 + 1 + 1 + 1))
            (tys sinC q (4 * j + 3) + (tm q (4 * j + 3 + 1 + 1) + -tm q (4 * j + 3 + 1 + 1 + 1 + 1))) :=
          Q.eqv_trans' e7 (Q.eqv_trans' (Q.add_respects (Q.eqv_trans' e6 (Q.eqv_trans' e5
            (Q.add_respects e4 (Q.eqv_refl' _)))) (Q.eqv_refl' _))
            (by generalize tys sinC q (4 * j + 3) = A; generalize tm q (4 * j + 3 + 1 + 1) = t5
                generalize tm q (4 * j + 3 + 1 + 1 + 1 + 1) = t7; pring))
        exact Q.le_of_le_of_eqv (Q.le_trans ih (Q.le_add_of_nonneg_right (Q.sub_nonneg_of_le dec)))
          (Q.eqv_symm' chain)
    have e4 := S_zero (q := q) (K := 4 * j + 3) (show Q.Eqv (sinC (4 * j + 3 + 1)) 0 by
      rw [show 4 * j + 3 + 1 = 4 * (j + 1) + 0 by nring]; exact sc0 _)
    have e5 := S_one (q := q) (K := 4 * j + 3 + 1) (show Q.Eqv (sinC (4 * j + 3 + 1 + 1)) 1 by
      rw [show 4 * j + 3 + 1 + 1 = 4 * (j + 1) + 1 by nring]; exact sc1 _)
    have e6 := S_zero (q := q) (K := 4 * j + 3 + 1 + 1) (show Q.Eqv (sinC (4 * j + 3 + 1 + 1 + 1)) 0 by
      rw [show 4 * j + 3 + 1 + 1 + 1 = 4 * (j + 1) + 2 by nring]; exact sc2 _)
    have p5 : Q.Le (q - tm q 3) (tys sinC q (4 * j + 3 + 1 + 1)) :=
      Q.le_of_le_of_eqv (Q.le_trans base (Q.le_add_of_nonneg_right (tm_nonneg_of h0 _)))
        (Q.eqv_symm' (Q.eqv_trans' e5 (Q.add_respects e4 (Q.eqv_refl' _))))
    exact ⟨base, Q.le_of_le_of_eqv base (Q.eqv_symm' e4), p5, Q.le_of_le_of_eqv p5 (Q.eqv_symm' e6)⟩

/-- Every `m + 3` is `4j + 3`, `4j + 4`, `4j + 5` or `4j + 6` (no `mod`, no bounded `match`). -/
theorem decomp : ∀ m, ∃ j, m + 3 = 4 * j + 3 ∨ m + 3 = 4 * j + 3 + 1 ∨ m + 3 = 4 * j + 3 + 2 ∨ m + 3 = 4 * j + 3 + 3
  | 0 => ⟨0, Or.inl rfl⟩
  | m + 1 => by
    obtain ⟨j, h⟩ := decomp m
    have e : m + 1 + 3 = (m + 3) + 1 := by nring
    rw [e]
    cases h with
    | inl h => exact ⟨j, Or.inr (Or.inl (by rw [h]))⟩
    | inr h => cases h with
      | inl h => exact ⟨j, Or.inr (Or.inr (Or.inl (by rw [h])))⟩
      | inr h => cases h with
        | inl h => exact ⟨j, Or.inr (Or.inr (Or.inr (by rw [h])))⟩
        | inr h => exact ⟨j + 1, Or.inl (by rw [h]; nring)⟩

/-- **`S_{m+3}(q) ≥ q − q³/6`** for every `m`, `q ∈ [0, 2]`. -/
theorem S_ge {q : Q} (h0 : Q.Le 0 q) (h2 : Q.Le q 2) (m : Nat) : Q.Le (q - tm q 3) (tys sinC q (m + 3)) := by
  obtain ⟨j, h⟩ := decomp m
  have D := D_all h0 h2 j
  cases h with
  | inl h => rw [h]; exact D.1
  | inr h => cases h with
    | inl h => rw [h]; exact D.2.1
    | inr h => cases h with
      | inl h => rw [h]; exact D.2.2.1
      | inr h => rw [h]; exact D.2.2.2

end ParT

/-- **`sin q ≥ q − q³/6`** for rational `q ∈ [0, 2]`. -/
theorem R.sin_ge_cubic {q : Q} (h0 : Q.Le 0 q) (h2 : Q.Le q 2) : R.Le (R.ofQ (q - tm q 3)) (R.sin (R.ofQ q)) := fun n => by
  show Q.Le (q - tm q 3) (tys sinC q (deg (R.bound (R.ofQ q)) n) + (invSucc n + invSucc n))
  have h3 : 3 ≤ deg (R.bound (R.ofQ q)) n :=
    Nat.le_trans (show 3 ≤ 2 * R.bound (R.ofQ q) from Nat.le_trans (by decide : 3 ≤ 2 * 2)
      (Nat.mul_le_mul_left 2 (Nat.le_add_left 2 _))) (le_deg _ n)
  have w := TDLean.Factor.Pure.add_sub_of_le' h3
  generalize deg (R.bound (R.ofQ q)) n - 3 = m at w
  rw [← w, Nat.add_comm 3 m]
  exact Q.le_trans (ParT.S_ge h0 h2 m) (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

/-! ### The slope of `cos` on `[1, 2]` -/

theorem tm3_eqv (x : Q) : Q.Eqv (tm x 3) (x * x * x * Q.frac 1 5) := by
  show Q.Eqv (1 * x * invSucc 0 * x * invSucc 1 * x * invSucc 2) (x * x * x * Q.frac 1 5); pring

/-- `x − x³/6 ≥ 1/3` on `[1, 2]` (`u = x − 1`: `= (1/2 − u/6) + (u − u²)/2 + (u − u³)/6`). -/
theorem cubic_third {x : Q} (h1 : Q.Le 1 x) (h2 : Q.Le x 2) : Q.Le (Q.frac 1 2) (x - tm x 3) := by
  have hu0 : Q.Le 0 (x - 1) := Q.sub_nonneg_of_le h1
  have hu1 : Q.Le (x - 1) 1 := Q.le_of_le_of_eqv (Q.add_le_add h2 (Q.le_refl (-1))) (by decide)
  generalize hu : x - 1 = u at hu0 hu1
  have hx : Q.Eqv x (1 + u) := by rw [← hu]; pring
  have uu : Q.Le (u * u) u := Q.le_of_le_of_eqv (Q.mul_le_mul hu0 hu1 hu0 (Q.le_refl u)) (by pring)
  have uuu : Q.Le (u * u * u) u := Q.le_trans (Q.mul_le_mul (Q.mul_nonneg hu0 hu0) uu hu0 (Q.le_refl u)) uu
  have p1 : Q.Le 0 (Q.frac 1 1 + -(u * Q.frac 1 5)) :=
    Q.sub_nonneg_of_le (Q.le_trans (Q.mul_le_mul hu0 hu1 (by decide) (Q.le_refl (Q.frac 1 5)))
      (show Q.Le (1 * Q.frac 1 5) (Q.frac 1 1) by decide))
  have s := Q.add_nonneg (Q.add_nonneg p1 (Q.mul_nonneg (Q.sub_nonneg_of_le uu) (by decide : Q.Le 0 (Q.frac 1 1))))
    (Q.mul_nonneg (Q.sub_nonneg_of_le uuu) (by decide : Q.Le 0 (Q.frac 1 5)))
  refine Q.le_of_sub_nonneg (Q.le_of_le_of_eqv s ?_)
  refine Q.eqv_trans' ?_ (Q.add_respects (Q.add_respects (Q.eqv_symm' hx) (Q.neg_respects (Q.eqv_symm' (Q.eqv_trans' (tm3_eqv x)
    (Q.mul_respects (Q.mul_respects (Q.mul_respects hx hx) hx) (Q.eqv_refl' _)))))) (Q.eqv_refl' _))
  pring

/-- `y − y³/6 ≥ y/2` on `[0, 1]`. -/
theorem cubic_half {y : Q} (h0 : Q.Le 0 y) (h1 : Q.Le y 1) : Q.Le (y * Q.frac 1 1) (y - tm y 3) := by
  have yy : Q.Le (y * y) y := Q.le_of_le_of_eqv (Q.mul_le_mul h0 h1 h0 (Q.le_refl y)) (by pring)
  have yyy : Q.Le (y * y * y) y := Q.le_trans (Q.mul_le_mul (Q.mul_nonneg h0 h0) yy h0 (Q.le_refl y)) yy
  have s := Q.add_nonneg (Q.mul_nonneg (Q.sub_nonneg_of_le yyy) (by decide : Q.Le 0 (Q.frac 1 1)))
    (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg h0 h0) h0) (by decide : Q.Le 0 (Q.frac 1 2)))
  refine Q.le_of_sub_nonneg (Q.le_of_le_of_eqv s ?_)
  refine Q.eqv_trans' ?_ (Q.add_respects (Q.add_respects (Q.eqv_refl' _) (Q.neg_respects (Q.eqv_symm' (tm3_eqv y))))
    (Q.eqv_refl' _))
  pring

theorem R.sin_ge_third {x : Q} (h1 : Q.Le 1 x) (h2 : Q.Le x 2) : R.Le (R.ofQ (Q.frac 1 2)) (R.sin (R.ofQ x)) :=
  R.le_trans (R.ofQ_le (cubic_third h1 h2)) (R.sin_ge_cubic (Q.le_trans (by decide) h1) h2)

theorem R.sin_ge_half {y : Q} (h0 : Q.Le 0 y) (h1 : Q.Le y 1) : R.Le (R.ofQ (y * Q.frac 1 1)) (R.sin (R.ofQ y)) :=
  R.le_trans (R.ofQ_le (cubic_half h0 h1)) (R.sin_ge_cubic h0 (Q.le_trans h1 (by decide)))

/-- **The slope**: `cos p − cos(p + d) ≥ d/6` for rationals `1 ≤ p`, `0 ≤ d ≤ 1`, `p + d ≤ 2`
(`2 sin x sin y` with `x = p + d/2 ∈ [1, 2]`, `y = d/2`). -/
theorem R.cos_slope {p d : Q} (hp : Q.Le 1 p) (hd0 : Q.Le 0 d) (hd1 : Q.Le d 1) (hpd : Q.Le (p + d) 2) :
    R.Le (R.ofQ (d * Q.frac 1 5)) (R.cos (R.ofQ p) + -R.cos (R.ofQ (p + d))) := by
  have hy0 : Q.Le 0 (d * Q.frac 1 1) := Q.mul_nonneg hd0 (by decide)
  have hy1 : Q.Le (d * Q.frac 1 1) 1 := Q.le_trans (Q.mul_le_mul hd0 hd1 (by decide) (Q.le_refl (Q.frac 1 1)))
    (show Q.Le (1 * Q.frac 1 1) 1 by decide)
  have hx1 : Q.Le 1 (p + d * Q.frac 1 1) := Q.le_trans hp (Q.le_add_of_nonneg_right hy0)
  have hx2 : Q.Le (p + d * Q.frac 1 1) 2 := Q.le_trans (Q.add_le_add (Q.le_refl p)
    (Q.le_of_le_of_eqv (Q.mul_le_mul hd0 (Q.le_refl d) (by decide) (by decide : Q.Le (Q.frac 1 1) 1)) (by pring))) hpd
  generalize hxd : p + d * Q.frac 1 1 = x at hx1 hx2
  generalize hyd : d * Q.frac 1 1 = y at hy0 hy1
  have ep : R.Eqv (R.ofQ p) (R.ofQ x + -R.ofQ y) :=
    RE.eqv [] (e1 := .const p) (e2 := .add (.const x) (.neg (.const y))) fun _ => by
      show Q.Eqv p (x + -y); rw [← hxd, ← hyd]; pring
  have epd : R.Eqv (R.ofQ (p + d)) (R.ofQ x + R.ofQ y) :=
    RE.eqv [] (e1 := .const (p + d)) (e2 := .add (.const x) (.const y)) fun _ => by
      show Q.Eqv (p + d) (x + y); rw [← hxd, ← hyd]; pring
  have cs := R.cos_sub_cos (R.ofQ x) (R.ofQ y)
  have sx := R.sin_ge_third hx1 hx2
  have sy := R.sin_ge_half hy0 hy1
  have sx0 : R.Le (R.ofQ 0) (R.sin (R.ofQ x)) := R.le_trans (R.ofQ_le (by decide)) sx
  have m1 := R.mul_le_mul_left sx0 sy
  have m2 := R.mul_le_mul_ofQ (Q.mul_nonneg hy0 (by decide : Q.Le 0 (Q.frac 1 1))) sx
  have m3 : R.Le (R.ofQ (y * Q.frac 1 1 * Q.frac 1 2)) (R.sin (R.ofQ x) * R.sin (R.ofQ y)) :=
    R.le_trans (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_mulE _ _)) m2)
      (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) m1)
  have m4 := R.le_trans (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_mulE _ _)) (R.mul_le_mul_ofQ (by decide : Q.Le 0 2) m3))
    (R.le_of_eqv (R.eqv_symm cs))
  refine R.le_of_eqv_of_le (R.ofQ_eqv ?_) (R.le_of_le_of_eqv m4 (R.add_respects (R.cos_respects (R.eqv_symm ep))
    (R.neg_respects (R.cos_respects (R.eqv_symm epd)))))
  show Q.Eqv (d * Q.frac 1 5) (2 * (y * Q.frac 1 1 * Q.frac 1 2))
  rw [← hyd]; pring

end TDLean.PureReal
