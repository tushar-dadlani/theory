/-
  TDLean.PureReal.Enclose -- **D1: rational enclosures of `exp`, `cos`, `sin`, and `exp` monotone on the
  reals, with no axioms at all.**

  A certificate cannot evaluate a pure real in the kernel at high precision (the Taylor degree grows
  linearly with the precision index), so every check is a rational computation, made sound once:
  * **rational enclosures**: for `|q| ≤ M` and `K ≥ 2M`,
    `|exp q − T_K(q)| ≤ M^K/K!` (`R.exp_encl`) and `|ser c q − S_K(q)| ≤ M^K/K!` (`R.ser_encl`), so
    `cos q`, `sin q` lie within `M^K/K!` of their degree-`K` partial sums (`R.cos_encl`, `R.sin_encl`), and
    two-sided rational bounds (`R.le_of_encl`, `R.ge_of_encl`);
  * a real is within `1/(m+1)` of its `m`-th reading (`R.near_seq`);
  * **`exp z ≥ 1` for real `z ≥ 0`** (`R.exp_ge_one`): the rational readings `z_m + 2/(m+1) ≥ 0` have
    `exp ≥ 1`, and `exp` is Lipschitz near `z` (mean value inequality);
  * **`exp` is monotone on the reals** (`R.exp_le_exp`) and **strictly, with its witness**
    (`R.exp_lt_real`): rationals `x ≤ q₁ < q₂ ≤ y` from the witness of `x < y`, and the margin of
    `exp q₁ < exp q₂` (`R.exp_gap`).

  Guards: `TDLean/Audit/PureRealWave18.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.EulerStage

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Rational enclosures -/

theorem le_deg_self (M n : Nat) : n ≤ deg M n := by
  have h1 : 1 ≤ Abd M := Q.ceilQ_pos _
  have h2 : 2 * n + 1 + 1 ≤ Abd M * (2 * n + 1 + 1) :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ h1)
  show n ≤ 2 * M + Abd M * (2 * n + 1 + 1)
  exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left n (by decide : 0 < 2)) (Nat.le_trans (Nat.le_succ _)
    (Nat.le_succ _))) (Nat.le_trans h2 (Nat.le_add_left _ _))

/-- **`|ser c q − S_K(q)| ≤ M^K/K!`** for `|q| ≤ M`, `K ≥ 2M`. -/
theorem R.ser_encl {c : Nat → Q} (hc : CB c) {q : Q} {M K : Nat} (hq : Q.Le (Q.abs q) (qn M)) (hK : 2 * M ≤ K) :
    R.Le (R.abs (R.ser c hc (R.ofQ q) + -(R.ofQ (tys c q K)))) (R.ofQ (tm (qn M) K)) :=
  R.le_of_eventually _ _ (fun _ => K) fun j m hm => by
    show Q.Le (Q.abs (tys c q (deg (R.bound (R.ofQ q)) (2 * m + 1)) + -tys c q K)) (tm (qn M) K + invSucc j)
    have hL : K ≤ deg (R.bound (R.ofQ q)) (2 * m + 1) :=
      Nat.le_trans hm (Nat.le_trans (le_two_succ_of (Nat.le_refl m)) (le_deg_self _ _))
    exact Q.le_trans (tys_close hc hq hK hL) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg j))

/-- **`|exp q − T_K(q)| ≤ M^K/K!`** for `|q| ≤ M`, `K ≥ 2M`. -/
theorem R.exp_encl {q : Q} {M K : Nat} (hq : Q.Le (Q.abs q) (qn M)) (hK : 2 * M ≤ K) :
    R.Le (R.abs (R.exp (R.ofQ q) + -(R.ofQ (tay q K)))) (R.ofQ (tm (qn M) K)) :=
  R.le_of_eventually _ _ (fun _ => K) fun j m hm => by
    show Q.Le (Q.abs (tay q (deg (R.bound (R.ofQ q)) (2 * m + 1)) + -tay q K)) (tm (qn M) K + invSucc j)
    have hL : K ≤ deg (R.bound (R.ofQ q)) (2 * m + 1) :=
      Nat.le_trans hm (Nat.le_trans (le_two_succ_of (Nat.le_refl m)) (le_deg_self _ _))
    exact Q.le_trans (tay_close hq hK hL) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg j))

theorem R.cos_encl {q : Q} {M K : Nat} (hq : Q.Le (Q.abs q) (qn M)) (hK : 2 * M ≤ K) :
    R.Le (R.abs (R.cos (R.ofQ q) + -(R.ofQ (tys cosC q K)))) (R.ofQ (tm (qn M) K)) := R.ser_encl cosC_bd hq hK
theorem R.sin_encl {q : Q} {M K : Nat} (hq : Q.Le (Q.abs q) (qn M)) (hK : 2 * M ≤ K) :
    R.Le (R.abs (R.sin (R.ofQ q) + -(R.ofQ (tys sinC q K)))) (R.ofQ (tm (qn M) K)) := R.ser_encl sinC_bd hq hK

/-- From `|X − t| ≤ e`: `X ≤ t + e`. -/
theorem R.le_of_encl {X : R} {t e : Q} (h : R.Le (R.abs (X + -(R.ofQ t))) (R.ofQ e)) : R.Le X (R.ofQ (t + e)) :=
  R.le_trans (LogT.le_add_abs X (R.ofQ t)) (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) h)
    (RE.eqv [] (e1 := .add (.const t) (.const e)) (e2 := .const (t + e)) fun _ => show Q.Eqv (t + e) (t + e) by pring))

/-- From `|X − t| ≤ e`: `t − e ≤ X`. -/
theorem R.ge_of_encl {X : R} {t e : Q} (h : R.Le (R.abs (X + -(R.ofQ t))) (R.ofQ e)) : R.Le (R.ofQ (t - e)) X := by
  have a := R.le_trans (LogT.le_add_abs (R.ofQ t) X) (R.add_le_add (R.le_refl X) (R.le_of_eqv_of_le (LogT.abs_swap _ _) h))
  have b := R.add_le_add a (R.le_refl (R.ofQ (-e)))
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv b ?_)
  · exact RE.eqv [] (e1 := .const (t - e)) (e2 := .add (.const t) (.const (-e))) fun _ => show Q.Eqv (t - e) (t + -e) by pring
  · exact RE.eqv [X] (e1 := .add (.add (.var 0) (.const e)) (.const (-e))) (e2 := .var 0) fun v =>
      show Q.Eqv (v 0 + e + -e) (v 0) by pring

/-! ### `exp` monotone on the reals -/

/-- **A real is within `1/(m+1)` of its `m`-th reading.** -/
theorem R.near_seq (z : R) (m : Nat) : R.Le (R.abs (z + -(R.ofQ (z.seq m)))) (R.ofQ (invSucc m)) := fun n => by
  show Q.Le (Q.abs (z.seq (2 * n + 1) + -z.seq m)) (invSucc m + (invSucc n + invSucc n))
  refine Q.le_trans (z.reg (2 * n + 1) m) ?_
  refine Q.le_of_le_of_eqv (Q.add_le_add (Q.le_trans (Q.invSucc_anti (le_two_succ_of (Nat.le_refl n)))
    (Q.le_add_of_nonneg_left (Q.invSucc_nonneg n))) (Q.le_refl (invSucc m))) (by pring)

theorem R.exp_nonneg (x : R) : R.Le (R.ofQ 0) (R.exp x) :=
  R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) (R.le_of_posBound (R.expPosBound x))

/-- The shifted reading `z_m + 2/(m+1)` is within `3/(m+1)` of `z`. -/
theorem R.near_shift (z : R) (m : Nat) :
    R.Le (R.abs (R.ofQ (z.seq m + (invSucc m + invSucc m)) + -z)) (R.ofQ (qn 3 * invSucc m)) := by
  have ns := R.le_of_eqv_of_le (LogT.abs_swap _ _) (R.near_seq z m)
  have t : R.Le (R.abs (R.ofQ (z.seq m + (invSucc m + invSucc m)) + -z))
      (R.abs (R.ofQ (z.seq m) + -z) + R.ofQ (invSucc m + invSucc m)) :=
    RE.le [z] (e1 := .abs (.add (.const (z.seq m + (invSucc m + invSucc m))) (.neg (.var 0))))
      (e2 := .add (.abs (.add (.const (z.seq m)) (.neg (.var 0)))) (.const (invSucc m + invSucc m))) fun v => by
        show Q.Le (Q.abs ((z.seq m + (invSucc m + invSucc m)) + -v 0)) (Q.abs (z.seq m + -v 0) + (invSucc m + invSucc m))
        have e : Q.Eqv ((z.seq m + -v 0) + (invSucc m + invSucc m)) ((z.seq m + (invSucc m + invSucc m)) + -v 0) := by
          generalize z.seq m = a; generalize v 0 = b; pring
        exact Q.le_trans (Q.le_of_eqv_of_le (Q.abs_respects e) (Q.abs_add_le _ _)) (Q.add_le_add (Q.le_refl _)
          (Q.le_of_eqv (Q.abs_of_nonneg (Q.add_nonneg (Q.invSucc_nonneg m) (Q.invSucc_nonneg m)))))
  refine R.le_trans t (R.le_of_le_of_eqv (R.add_le_add ns (R.le_refl _)) ?_)
  exact RE.eqv [] (e1 := .add (.const (invSucc m)) (.const (invSucc m + invSucc m))) (e2 := .const (qn 3 * invSucc m))
    fun _ => show Q.Eqv (invSucc m + (invSucc m + invSucc m)) (qn 3 * invSucc m) by pring

theorem R.shift_bound (z : R) (m : Nat) :
    R.Le (R.abs (R.ofQ (z.seq m + (invSucc m + invSucc m)))) (R.ofQ (qn (R.bound z + 2))) :=
  R.abs_ofQ_le (Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eqv (Q.add_le_add (R.bound_spec z m)
    (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_of_nonneg (Q.add_nonneg (Q.invSucc_nonneg m) (Q.invSucc_nonneg m))))
      (Q.add_le_add (Q.invSucc_le_one m) (Q.invSucc_le_one m)))) (by pring)))

/-- **`exp z ≥ 1` for real `z ≥ 0`.** -/
theorem R.exp_ge_one {z : R} (hz : R.Le (R.ofQ 0) z) : R.Le (R.ofQ 1) (R.exp z) := by
  have hM : 1 ≤ R.bound z + 2 := Nat.le_trans (R.one_le_bound z) (Nat.le_add_right _ _)
  have hzM : R.Le (R.abs z) (R.ofQ (qn (R.bound z + 2))) := R.le_mq (R.abs_le_bound z) (Nat.le_add_right _ _)
  refine R.le_of_le_add_small (c := 3 * Cbd (R.bound z + 2 + 2)) fun m => ?_
  have hq0 : Q.Le 0 (z.seq m + (invSucc m + invSucc m)) := Q.le_of_le_of_eqv (hz m) (by pring)
  have e1 := R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right hq0)) (R.exp_ge_one_add hq0)
  have mv := R.mean_value_le (R.exp_hasDerivR (R.bound z + 2)) R.exp_respects
    (fun w hw => R.exp_bounded (R.bound z + 2) w hw) (Q.ofNat_nonneg _) hM hzM (R.shift_bound z m)
  have s := R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg (Cbd (R.bound z + 2 + 2))) (R.near_shift z m))
    (R.le_of_eqv (R.ofQ_mulE _ _))
  have up := R.le_trans (LogT.le_add_abs (R.exp (R.ofQ (z.seq m + (invSucc m + invSucc m)))) (R.exp z))
    (R.add_le_add (R.le_refl _) (R.le_trans mv s))
  refine R.le_trans e1 (R.le_of_le_of_eqv up (R.add_respects (R.eqv_refl _) (R.ofQ_eqv ?_)))
  show Q.Eqv (qn (Cbd (R.bound z + 2 + 2)) * (qn 3 * invSucc m)) (qn (3 * Cbd (R.bound z + 2 + 2)) * invSucc m)
  generalize Cbd (R.bound z + 2 + 2) = C
  pring

/-- **`exp` is monotone on the reals.** -/
theorem R.exp_le_exp {x y : R} (h : R.Le x y) : R.Le (R.exp x) (R.exp y) := by
  have d : R.Le (R.ofQ 0) (y + -x) := R.le_of_eqv_of_le (R.eqv_symm (R.add_neg x)) (R.add_le_add h (R.le_refl (-x)))
  have ey : R.Eqv (R.exp y) (R.exp x * R.exp (y + -x)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [x, y] (e1 := .var 1) (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
      fun _ => by pring)) (R.exp_add _ _)
  have m := R.mul_le_mul_left (R.exp_nonneg x) (R.exp_ge_one d)
  exact R.le_of_eqv_of_le (RE.eqv [R.exp x] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun _ => by pring)
    (R.le_of_le_of_eqv m (R.eqv_symm ey))

/-- **The margin of `exp p < exp q`** for rationals `p < q`. -/
theorem R.exp_gap {p q : Q} (h : Q.Lt p q) :
    R.Le (R.exp (R.ofQ p) + R.ofQ (invSucc (Z.natAbs ((q - p) * invSucc (R.expPosBound (R.ofQ p)).c).den)))
      (R.exp (R.ofQ q)) := by
  have hg : Q.Lt 0 (q - p) := Q.lt_of_le_of_lt (Q.le_of_eqv (show Q.Eqv 0 (p - p) by pring))
    (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le h (Q.le_refl (-p))) (Q.le_refl _))
  have hl := Q.invSucc_pos (R.expPosBound (R.ofQ p)).c
  have hgl := Q.mul_pos hg hl
  have hE := R.le_of_posBound (R.expPosBound (R.ofQ p))
  generalize (R.expPosBound (R.ofQ p)).c = c at hE hl hgl ⊢
  have hE0 : R.Le (R.ofQ 0) (R.exp (R.ofQ p)) := R.le_trans (R.ofQ_le (Q.invSucc_nonneg c)) hE
  have hF := R.exp_ge_one_add (Q.le_of_lt hg)
  have hq : R.Eqv (R.exp (R.ofQ q)) (R.exp (R.ofQ p) * R.exp (R.ofQ (q - p))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .const q) (e2 := .add (.const p) (.const (q - p))) fun _ =>
      show Q.Eqv q (p + (q - p)) by pring)) (R.exp_add _ _)
  have m1 := R.mul_le_mul_left hE0 hF
  have e1 : R.Eqv (R.exp (R.ofQ p) * R.ofQ (1 + (q - p))) (R.exp (R.ofQ p) + R.ofQ (q - p) * R.exp (R.ofQ p)) :=
    RE.eqv [R.exp (R.ofQ p)] (e1 := .mul (.var 0) (.const (1 + (q - p))))
      (e2 := .add (.var 0) (.mul (.const (q - p)) (.var 0))) fun v =>
        show Q.Eqv (v 0 * (1 + (q - p))) (v 0 + (q - p) * v 0) by pring
  have m2 := R.mul_le_mul_ofQ (Q.le_of_lt hg) hE
  have lo : R.Le (R.exp (R.ofQ p) + R.ofQ ((q - p) * invSucc c)) (R.exp (R.ofQ q)) :=
    R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv_of_le (R.add_respects (R.eqv_refl _) (R.eqv_symm (R.ofQ_mulE _ _)))
      (R.le_trans (R.add_le_add (R.le_refl _) m2) (R.le_of_eqv_of_le (R.eqv_symm e1) m1))) (R.le_refl _)) (R.eqv_symm hq)
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.invSucc_le_of_pos hgl))) lo

/-- **`exp` is strictly increasing on the reals, with its witness.** -/
def R.exp_lt_real {x y : R} (h : R.Lt x y) : R.Lt (R.exp x) (R.exp y) :=
  have hx : R.Le x (R.ofQ (x.seq h.n + invSucc h.n)) := R.le_of_encl (R.near_seq x h.n)
  have hy : R.Le (R.ofQ (y.seq h.n - invSucc h.n)) y := R.ge_of_encl (R.near_seq y h.n)
  have hlt : Q.Lt (x.seq h.n + invSucc h.n) (y.seq h.n - invSucc h.n) :=
    Q.lt_of_add_lt_add_right (w := invSucc h.n) (Q.lt_of_le_of_lt (Q.le_of_eqv (by pring))
      (Q.lt_of_lt_of_le h.witness (Q.le_of_eqv (by pring))))
  R.lt_of_add_le (R.le_trans (R.add_le_add (R.exp_le_exp hx) (R.le_refl _))
    (R.le_trans (R.exp_gap hlt) (R.exp_le_exp hy)))

end TDLean.PureReal
