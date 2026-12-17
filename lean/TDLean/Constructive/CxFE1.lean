/-
  TDLean.Constructive.CxFE1 -- **series on a half-line**: the positive part `u⁺ = (u + |u|)/2`,
  a product bound `RPB` that only asks for decay as `u⁺ → ∞` (so the sum is defined, locally
  uniformly continuous and decaying to the right), and the `θ`-terms evaluated at `u⁺`,
  `e^{vu⁺ − π(m+1)²e^{u⁺}}`, which satisfy it for every `v`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTheta3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- The positive part `u⁺ = (u + |u|)/2`. -/
abbrev R.rpos (u : R) : R := R.ofQ (invSucc 1) * (u + R.abs u)

theorem R.rpos_respects {u v : R} (h : R.Eqv u v) : R.Eqv (R.rpos u) (R.rpos v) :=
  R.mul_respects (R.eqv_refl _) (R.add_respects h (R.abs_respects h))

theorem R.rpos_nonneg (u : R) : R.Le (R.ofQ 0) (R.rpos u) :=
  R.ofQ_mul_nonneg (invSucc_nonneg 1) (R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .const 0)
    (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qringc)) (R.add_le_add (R.le_refl u)
      (R.le_of_le_of_eqv (R.le_abs_self' (-u)) (R.abs_neg_eqv u))))

theorem R.le_rpos (u : R) : R.Le u (R.rpos u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .var 0) (e2 := .mul (.const (invSucc 1))
    (.add (.var 0) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv invSucc
      simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)))
    (R.mul_le_mul_ofQ (invSucc_nonneg 1) (R.add_le_add (R.le_refl u) (R.le_abs_self' u)))

theorem R.rpos_of_nonneg {u : R} (hu : R.Le (R.ofQ 0) u) : R.Eqv (R.rpos u) u :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl u) (R.abs_of_nonneg hu)))
    (RE.eqv [u] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv invSucc
      simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring))

theorem R.rpos_abs (u : R) : R.Le (R.abs (R.rpos u)) (R.abs u) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.rpos_nonneg u)) (R.le_trans (R.mul_le_mul_ofQ
    (invSucc_nonneg 1) (R.add_le_add (R.le_abs_self' u) (R.le_refl _))) (R.le_of_eqv (RE.eqv [R.abs u]
      (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv invSucc
        simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring))))

theorem R.abs_abs_sub (x y : R) : R.Le (R.abs (R.abs x + -R.abs y)) (R.abs (x + -y)) :=
  RE.le [x, y] (e1 := .abs (.add (.abs (.var 0)) (.neg (.abs (.var 1)))))
    (e2 := .abs (.add (.var 0) (.neg (.var 1)))) fun _ => abs_abs_sub_le _ _

theorem R.rpos_lip (x y : R) : R.Le (R.abs (R.rpos x + -R.rpos y)) (R.abs (x + -y)) := by
  have e : R.Eqv (R.rpos x + -R.rpos y) (R.ofQ (invSucc 1) * ((x + -y) + (R.abs x + -R.abs y))) :=
    RE.eqv [x, y, R.abs x, R.abs y]
      (e1 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 2)))
        (.neg (.mul (.const (invSucc 1)) (.add (.var 1) (.var 3)))))
      (e2 := .mul (.const (invSucc 1)) (.add (.add (.var 0) (.neg (.var 1)))
        (.add (.var 2) (.neg (.var 3))))) fun v => by qringc
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of (invSucc_nonneg 1)
    (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))))) (R.le_trans
      (R.mul_le_mul_ofQ (invSucc_nonneg 1) (R.le_trans (R.abs_add_le _ _) (R.add_le_add
        (R.le_refl _) (R.abs_abs_sub x y)))) (R.le_of_eqv (RE.eqv [R.abs (x + -y)]
          (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by
            simp only [RE.ev]; generalize v 0 = z; unfold Q.Eqv invSucc
            simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)))))

namespace Cx

theorem locuc_rpos {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) :
    LocUC (fun u => f (R.rpos u)) ω := fun A k x y hx hy h =>
  hU A k _ _ (R.le_trans (R.rpos_abs x) hx) (R.le_trans (R.rpos_abs y) hy)
    (R.le_trans (R.rpos_lip x y) h)

/-- **The right product bound** `‖fₘ(u)‖ ≤ K (m+1)^{−1−1/(j+1)} (n+1)^{−2}` for `u⁺ ≥ n`. -/
def RPB (f : Nat → R → Cx) (K j : Nat) : Prop :=
  ∀ m n u, R.Le (R.ofQ (mq n)) (R.rpos u) →
    R.Le (norm (f m u)) ((R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) * r2 n)

theorem rpos_ge0 (u : R) : R.Le (R.ofQ (mq 0)) (R.rpos u) :=
  R.le_trans (R.ofQ_le (ofInt_nonneg 0)) (R.rpos_nonneg u)

theorem rpb_dbound {f : Nat → R → Cx} {K j : Nat} (hP : RPB f K j) (u : R) :
    DBound (fun m => f m u) K j := fun m =>
  R.le_trans (hP m 0 u (rpos_ge0 u))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) r2_zero) (RE.eqv
      [R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m] (e1 := .mul (.var 0) (.const 1))
      (e2 := .var 0) fun v => by qringc)))

/-- **The sum** `F(u) = Σₘ fₘ(u)`. -/
def tsumR (f : Nat → R → Cx) {K j : Nat} (hP : RPB f K j) (u : R) : Cx :=
  dLim (fun m => f m u) (rpb_dbound hP u)

theorem rpb_at {f : Nat → R → Cx} {K j : Nat} (hP : RPB f K j) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) (R.rpos u)) (m : Nat) :
    R.Le (norm (f m u)) ((R.ofQ (mq K) * r2 n) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) :=
  R.le_trans (hP m n u hu) (R.le_of_eqv (swap_alg _ _ _))

theorem tsumR_tail {f : Nat → R → Cx} {K j : Nat} (hP : RPB f K j) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) (R.rpos u)) (M : Nat) :
    R.Le (norm (tsumR f hP u + -dsum (fun m => f m u) M))
      ((R.ofQ (mq K) * r2 n) * (R.ofQ (mq (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) M)) :=
  dLim_tail_real (rpb_dbound hP u) (c_nonneg K n) (rpb_at hP hu) M

theorem rdecay_tsumR {f : Nat → R → Cx} {K j : Nat} (hP : RPB f K j) :
    RDecay (tsumR f hP) (K * (j + 2)) := fun n u hu =>
  R.le_trans (dLim_norm_real (rpb_dbound hP u) (c_nonneg K n)
    (rpb_at hP (R.le_trans hu (R.le_rpos u)))) (R.le_of_eqv
    (RE.eqv [r2 n] (e1 := .mul (.mul (.const (mq K)) (.var 0)) (.const (mq (j + 2))))
      (e2 := .mul (.const (mq (K * (j + 2)))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)))

/-- **The sum is locally uniformly continuous.** -/
theorem locuc_tsumR {f : Nat → R → Cx} {ω : Nat → Nat → Nat → Nat} {K j : Nat}
    (hU : ∀ m, LocUC (f m) (ω m)) (hP : RPB f K j) :
    LocUC (tsumR f hP) (fun A k => ωS ω (dμ K j (3 * k + 2)) A (3 * k + 2)) := by
  intro A k x y hx hy hxy
  have tx := R.le_trans (tsumR_tail hP (rpos_ge0 x) (dμ K j (3 * k + 2))) (tail0_small (Nat.le_refl _))
  have ty := R.le_trans (tsumR_tail hP (rpos_ge0 y) (dμ K j (3 * k + 2))) (tail0_small (Nat.le_refl _))
  have mid := locuc_dsum hU (dμ K j (3 * k + 2)) A (3 * k + 2) x y hx hy hxy
  refine R.le_of_eqv_of_le (norm_respects (three_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add tx (R.le_trans (norm_add_le _ _) (R.add_le_add mid
      (R.le_of_eqv_of_le (norm_neg _) ty)))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc (3 * k + 2))) (.add (.const (invSucc (3 * k + 2)))
      (.const (invSucc (3 * k + 2))))) (e2 := .const (invSucc k)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; first | iring | (push_cast; iring)

/-! ## The `θ`-terms at `u⁺` -/

/-- `e^{vu⁺ − π(m+1)²e^{u⁺}}`. -/
abbrev thTc (v : Cx) (m : Nat) (u : R) : Cx := thT v m (R.rpos u)

abbrev thKR (S : Nat) : Nat := 2 * (6 * fact (S + 4))

/-- **The right product bound for every `v`** with `‖v‖ ≤ S`. -/
theorem thTc_rpb {S : Nat} {v : Cx} (hS : R.Le (norm v) (R.ofQ (mq S))) : RPB (thTc v) (thKR S) 0 := by
  intro m n u hu
  have hA := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) m
  have hB := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  show R.Le (norm (thT v m (R.rpos u))) _
  generalize R.rpos u = t at hu ⊢
  have hre : R.Eqv (v * ofR t + -ofR (R.exp (R.Lm m) * R.exp t)).re
      (v.re * t + -(R.exp (R.Lm m) * R.exp t)) :=
    RE.eqv [v.re, v.im, t, R.exp (R.Lm m) * R.exp t]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by qringc
  have half : R.Le (R.exp (v.re * t + -(R.exp (R.Lm m) * R.exp t)))
      ((R.ofQ (mq (6 * fact (S + 4))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) * r2 n) := by
    refine prod_up hA hB (c := 6 * fact (S + 4)) ?_ (Nat.le_refl _)
    refine R.le_trans (thexp_right (re_le_S hS) hu) (R.le_trans (R.mul_le_mul_left'
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hB) (exp_neg_lin_le 0 m)) (R.le_of_eqv ?_))
    exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m, r2 n]
      (e1 := .mul (.mul (.const (mq (fact (S + 4)))) (.var 1))
        (.mul (.const (mq (6 * (0 + 1) * (0 + 1)))) (.var 0)))
      (e2 := .mul (.const (mq (6 * fact (S + 4)))) (.mul (.var 0) (.var 1))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize fact (S + 4) = F
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects hre)) half)) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m, r2 n]
    (e1 := .mul (.const (mq 2)) (.mul (.mul (.const (mq (6 * fact (S + 4)))) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.const (mq (thKR S))) (.var 0)) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold thKR
      generalize 6 * fact (S + 4) = F
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem thTc_locuc (v : Cx) (m : Nat) :
    LocUC (thTc v m) (fun A k => Lg (cxM v) (A + LmB m) * (cxM (exp (-(v * ofR (R.Lm m)))) * (k + 1)
      + 1)) :=
  locuc_rpos (thT_locuc v m)

/-- **`G_v(u) = e^{vu⁺} ψ(e^{u⁺})`**, the half-line Mellin integrand. -/
def Gv (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) (u : R) : Cx := tsumR (thTc v) (thTc_rpb hS) u

abbrev Gvω (v : Cx) (S : Nat) : Nat → Nat → Nat := fun A k =>
  ωS (fun m A k => Lg (cxM v) (A + LmB m) * (cxM (exp (-(v * ofR (R.Lm m)))) * (k + 1) + 1))
    (dμ (thKR S) 0 (3 * k + 2)) A (3 * k + 2)

theorem Gv_locuc (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) :
    LocUC (Gv v hS) (Gvω v S) :=
  locuc_tsumR (fun m => thTc_locuc v m) (thTc_rpb hS)

theorem Gv_rdecay (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) :
    RDecay (Gv v hS) (thKR S * (0 + 2)) :=
  rdecay_tsumR (thTc_rpb hS)

end Cx

end TDLean.Constructive
