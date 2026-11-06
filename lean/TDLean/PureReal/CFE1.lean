/-
  TDLean.PureReal.CFE1 -- **H74: series on a half-line, with no axioms at all** (the parts of `TDLean.Constructive.CxFE1`
  the RH chain uses): the positive part `u⁺ = (u + |u|)/2` (`R.rpos`, from `TDLean.PureReal.CBeta`), a product bound
  `C.RPB` that only asks for decay as `u⁺ → ∞` (so the sum `C.tsumR` is defined, locally uniformly continuous and decaying
  to the right), and the `θ`-terms evaluated at `u⁺`, `e^{vu⁺ − π(m+1)²e^{u⁺}}` (`C.thTc`), which satisfy it for every `v`:
  **`C.Gv`**, `C.Gv_locuc`, `C.Gv_rdecay`.

  Guards: `TDLean/Audit/PureRealWave114.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTheta3
import TDLean.PureReal.CBeta

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem R.rpos_respects {u v : R} (h : R.Eqv u v) : R.Eqv (R.rpos u) (R.rpos v) :=
  R.mul_respects (R.eqv_refl _) (R.add_respects h (R.abs_respects h))

theorem R.half_two (x : R) : R.Eqv (R.ofQ (invSucc 1) * (x + x)) x :=
  RE.eqv [x] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by
    show Q.Eqv (invSucc 1 * (v 0 + v 0)) (v 0)
    generalize v 0 = y; pring

theorem R.le_rpos (u : R) : R.Le u (R.rpos u) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (R.half_two u))) (R.mul_le_mul_ofQ (Q.invSucc_nonneg 1) (R.add_le_add (R.le_refl u) (R.le_abs_self' u)))

theorem R.rpos_abs (u : R) : R.Le (R.abs (R.rpos u)) (R.abs u) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg' (R.rpos_nonneg u)) (R.le_trans (R.mul_le_mul_ofQ (Q.invSucc_nonneg 1) (R.add_le_add (R.le_abs_self' u) (R.le_refl _)))
    (R.le_of_eqv (R.half_two _)))

theorem R.abs_abs_sub (x y : R) : R.Le (R.abs (R.abs x + -R.abs y)) (R.abs (x + -y)) :=
  RE.le [x, y] (e1 := .abs (.add (.abs (.var 0)) (.neg (.abs (.var 1))))) (e2 := .abs (.add (.var 0) (.neg (.var 1)))) fun v =>
    show Q.Le (Q.abs (Q.abs (v 0) + -Q.abs (v 1))) (Q.abs (v 0 + -v 1)) from Q.abs_abs_sub_le _ _

theorem R.rpos_lip (x y : R) : R.Le (R.abs (R.rpos x + -R.rpos y)) (R.abs (x + -y)) := by
  have e : R.Eqv (R.rpos x + -R.rpos y) (R.ofQ (invSucc 1) * ((x + -y) + (R.abs x + -R.abs y))) :=
    RE.eqv [x, y, R.abs x, R.abs y] (e1 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 2))) (.neg (.mul (.const (invSucc 1)) (.add (.var 1) (.var 3)))))
      (e2 := .mul (.const (invSucc 1)) (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3))))) fun v => by
        show Q.Eqv (invSucc 1 * (v 0 + v 2) + -(invSucc 1 * (v 1 + v 3))) (invSucc 1 * (v 0 + -v 1 + (v 2 + -v 3)))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_leT (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 1)))))
    (R.le_trans (R.mul_le_mul_ofQ (Q.invSucc_nonneg 1) (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.abs_abs_sub x y))))
      (R.le_of_eqv (R.half_two _))))

namespace C

theorem locuc_rpos {f : R → C} {ω : Nat → Nat → Nat} (hU : LocUC f ω) : LocUC (fun u => f (R.rpos u)) ω := fun A k x y hx hy h =>
  hU A k _ _ (R.le_trans (R.rpos_abs x) hx) (R.le_trans (R.rpos_abs y) hy) (R.le_trans (R.rpos_lip x y) h)

/-- **The right product bound** `n1 (fₘ(u)) ≤ K (m+1)^{−1−1/(j+1)} (n+1)^{−2}` for `u⁺ ≥ n`. -/
def RPB (f : Nat → R → C) (K j : Nat) : Prop :=
  ∀ m n u, R.Le (R.ofQ (qn n)) (R.rpos u) → R.Le (n1 (f m u)) ((R.ofQ (qn K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) * r2 n)

theorem rpos_ge0 (u : R) : R.Le (R.ofQ (qn 0)) (R.rpos u) := R.le_trans (R.ofQ_le (Q.ofNat_nonneg 0)) (R.rpos_nonneg u)

theorem rpb_dbound {f : Nat → R → C} {K j : Nat} (hP : RPB f K j) (u : R) : DBound (fun m => f m u) K j := fun m =>
  R.le_trans (hP m 0 u (rpos_ge0 u)) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) r2_zero) (R.mul_one_eqv _)))

/-- **The sum** `F(u) = Σₘ fₘ(u)`. -/
def tsumR (f : Nat → R → C) {K j : Nat} (hP : RPB f K j) (u : R) : C := dLim (fun m => f m u) (rpb_dbound hP u)

theorem rpb_at {f : Nat → R → C} {K j : Nat} (hP : RPB f K j) {n : Nat} {u : R} (hu : R.Le (R.ofQ (qn n)) (R.rpos u)) (m : Nat) :
    R.Le (n1 (f m u)) ((R.ofQ (qn K) * r2 n) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) :=
  R.le_trans (hP m n u hu) (R.le_of_eqv (swap_alg _ _ _))

theorem tsumR_tail {f : Nat → R → C} {K j : Nat} (hP : RPB f K j) {n : Nat} {u : R} (hu : R.Le (R.ofQ (qn n)) (R.rpos u)) (M : Nat) :
    R.Le (n1 (tsumR f hP u + -dsum (fun m => f m u) M)) ((R.ofQ (qn K) * r2 n) * (R.ofQ (qn (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) M)) :=
  dLim_tail_real (rpb_dbound hP u) (c_nonneg K n) (rpb_at hP hu) M

theorem rdecay_tsumR {f : Nat → R → C} {K j : Nat} (hP : RPB f K j) : RDecay (tsumR f hP) (K * (j + 2)) := fun n u hu =>
  R.le_trans (dLim_norm_real (rpb_dbound hP u) (c_nonneg K n) (rpb_at hP (R.le_trans hu (R.le_rpos u)))) (R.le_of_eqv (kj_c _ _ _))

/-- **The sum is locally uniformly continuous.** -/
theorem locuc_tsumR {f : Nat → R → C} {ω : Nat → Nat → Nat → Nat} {K j : Nat} (hU : ∀ m, LocUC (f m) (ω m)) (hP : RPB f K j) :
    LocUC (tsumR f hP) (fun A k => ωS ω (dμ K j (3 * k + 2)) A (3 * k + 2)) := by
  intro A k x y hx hy hxy
  have tx := R.le_trans (tsumR_tail hP (rpos_ge0 x) (dμ K j (3 * k + 2))) (tail0_small (Nat.le_refl _))
  have ty := R.le_trans (tsumR_tail hP (rpos_ge0 y) (dμ K j (3 * k + 2))) (tail0_small (Nat.le_refl _))
  have mid := locuc_dsum hU (dμ K j (3 * k + 2)) A (3 * k + 2) x y hx hy hxy
  exact R.le_of_eqv_of_le (n1_respects (three_alg _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add tx (R.le_trans (n1_add_le _ _) (R.add_le_add mid (R.le_of_eqv_of_le (n1_neg _) ty)))) (R.le_of_eqv (three_k k))))

/-! ### The `θ`-terms at `u⁺` -/

/-- `e^{vu⁺ − π(m+1)²e^{u⁺}}`. -/
abbrev thTc (v : C) (m : Nat) (u : R) : C := thT v m (R.rpos u)

abbrev thKR (S : Nat) : Nat := 2 * (6 * fact (S + 4))

/-- **The right product bound for every `v`** with `n1 v ≤ S`. -/
theorem thTc_rpb {S : Nat} {v : C} (hS : R.Le (n1 v) (R.ofQ (qn S))) : RPB (thTc v) (thKR S) 0 := by
  intro m n u hu
  have hA := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) m
  have hB := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  show R.Le (n1 (thT v m (R.rpos u))) _
  generalize R.rpos u = t at hu ⊢
  have hre : R.Eqv (v * ofR t + -ofR (R.exp (R.Lm m) * R.exp t)).re (v.re * t + -(R.exp (R.Lm m) * R.exp t)) := by
    show R.Eqv (v.re * t + -(v.im * R.ofQ 0) + -(R.exp (R.Lm m) * R.exp t)) _
    generalize R.exp (R.Lm m) * R.exp t = E; generalize v.re = a; generalize v.im = b
    exact RE.eqv [a, b, t, E] (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by
        show Q.Eqv (v 0 * v 2 + -(v 1 * 0) + -v 3) (v 0 * v 2 + -v 3)
        generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; generalize v 3 = w; pring
  have half : R.Le (R.exp (v.re * t + -(R.exp (R.Lm m) * R.exp t))) ((R.ofQ (qn (6 * fact (S + 4))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) * r2 n) := by
    refine prod_up hA hB (c := 6 * fact (S + 4)) ?_ (Nat.le_refl _)
    exact R.le_trans (thexp_right (re_le_S hS) hu) (R.le_trans (R.mul_le_mul_left (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hB) (exp_neg_lin_le 0 m))
      (R.le_of_eqv (tpbR_c _ _ _)))
  exact R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans (R.le_of_eqv (R.exp_respects hre)) half))
    (R.le_of_eqv (tpbF_c _ _ _)))

theorem thTc_locuc (v : C) (m : Nat) :
    LocUC (thTc v m) (fun A k => Lg (cxM v) (A + LmB m) * (cxM (cexp (-(v * ofR (R.Lm m)))) * (k + 1) + 1)) :=
  locuc_rpos (thT_locuc v m)

/-- **`G_v(u) = e^{vu⁺} ψ(e^{u⁺})`**, the half-line Mellin integrand. -/
def Gv (v : C) {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) (u : R) : C := tsumR (thTc v) (thTc_rpb hS) u

abbrev Gvω (v : C) (S : Nat) : Nat → Nat → Nat := fun A k =>
  ωS (fun m A k => Lg (cxM v) (A + LmB m) * (cxM (cexp (-(v * ofR (R.Lm m)))) * (k + 1) + 1)) (dμ (thKR S) 0 (3 * k + 2)) A (3 * k + 2)

theorem Gv_locuc (v : C) {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) : LocUC (Gv v hS) (Gvω v S) := locuc_tsumR (fun m => thTc_locuc v m) (thTc_rpb hS)

theorem Gv_rdecay (v : C) {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) : RDecay (Gv v hS) (thKR S * (0 + 2)) := rdecay_tsumR (thTc_rpb hS)

end C

end TDLean.PureReal
