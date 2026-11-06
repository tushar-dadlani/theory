/-
  TDLean.PureReal.CZetaDeriv -- **H41: the real partial sums of `exp`, the sharp `exp` remainder, and the tools for `ζ'`,
  with no axioms at all** (the parts of `TDLean.Constructive.CxZetaDeriv` the RH chain uses).

  * `R.esum x N = Σ_{k ≤ N} xᵏ/k!` lies below `exp x` for `x ≥ 0` (`R.esum_le_exp`, through `C.exp_eqv_expS`).
  * **The sharp `exp` remainder** `n1 (eʷ − 1 − w) ≤ (n1 w)² e^{n1 w}` for every `w` (`C.exp_rem_sharp`).
  * `log (n+1) ≤ (q+1) (n+1)^{1/(q+1)}` (`R.lnat_le_exp`); the terms `C.gterm s n = −log(n+1) (n+1)^{−s}` of `ζ'`;
    `Σ_{n ≤ N} (n+1)^{−1−δ} ≤ j + 2` for `δ = 1/(j+1)` (`C.rsum_rpow_le'`).

  Guards: `TDLean/Audit/PureRealWave81.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaCont

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Real powers and the real partial sums of `exp` -/

theorem R.pw_nonneg {x : R} (hx : R.Le (R.ofQ 0) x) : ∀ k, R.Le (R.ofQ 0) (R.pw x k)
  | 0 => R.ofQ_le (by decide)
  | k + 1 => R.mul_nonneg (R.pw_nonneg hx k) hx

/-- `Σ_{k ≤ N} xᵏ/k!`. -/
def R.esum (x : R) : Nat → R
  | 0 => R.ofQ (tm (qn 1) 0) * R.pw x 0
  | N + 1 => R.esum x N + R.ofQ (tm (qn 1) (N + 1)) * R.pw x (N + 1)

theorem R.eterm_nonneg {x : R} (hx : R.Le (R.ofQ 0) x) (k : Nat) : R.Le (R.ofQ 0) (R.ofQ (tm (qn 1) k) * R.pw x k) :=
  R.ofQ_mul_nonneg (tm_nonneg 1 k) (R.pw_nonneg hx k)

theorem R.le_add_nonneg {a b : R} (hb : R.Le (R.ofQ 0) b) : R.Le a (a + b) :=
  R.le_of_eqv_of_le (RE.eqv [a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
    show Q.Eqv (v 0) (v 0 + 0)
    generalize v 0 = u; pring) (R.add_le_add (R.le_refl a) hb)

theorem R.esum_mono {x : R} (hx : R.Le (R.ofQ 0) x) (N : Nat) : ∀ d, R.Le (R.esum x N) (R.esum x (N + d))
  | 0 => R.le_refl _
  | d + 1 => R.le_trans (R.esum_mono hx N d) (R.le_add_nonneg (R.eterm_nonneg hx _))

theorem R.esum_nonneg {x : R} (hx : R.Le (R.ofQ 0) x) : ∀ N, R.Le (R.ofQ 0) (R.esum x N)
  | 0 => R.eterm_nonneg hx 0
  | N + 1 => R.le_trans (R.esum_nonneg hx N) (R.le_add_nonneg (R.eterm_nonneg hx _))

/-- `x ≤ y`, `0 ≤ x` give `x² ≤ y²`. -/
theorem R.sq_le {x y : R} (hx : R.Le (R.ofQ 0) x) (hxy : R.Le x y) : R.Le (x * x) (y * y) :=
  C.R.mul_le_mul_both hx hxy hx hxy

/-- `Σ_{n ≤ N} f n` for real terms. -/
def R.rsum (f : Nat → R) : Nat → R
  | 0 => f 0
  | N + 1 => R.rsum f N + f (N + 1)

namespace C

def s1_algL : CE := (.add (.mul (.ofQ 1) (.ofQ 1)) (.mul (.ofQ 1) (.mul (.ofQ 1) (.var 0))))
def s1_algR : CE := (.add (.ofQ 1) (.var 0))

theorem s1_alg (w : C) : Eqv (((ofR (R.ofQ 1)) * (ofR (R.ofQ 1))) + ((ofR (R.ofQ 1)) * ((ofR (R.ofQ 1)) * w))) ((ofR (R.ofQ 1)) + w) := by
  have e : Eqv (s1_algL.toC [w]) (s1_algR.toC [w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def exp_lim_algL : CE := (.add (.var 0) (.neg (.add (.ofQ 1) (.var 2))))
def exp_lim_algR : CE := (.add (.neg (.add (.var 1) (.neg (.var 0)))) (.add (.var 1) (.neg (.add (.ofQ 1) (.var 2)))))

theorem exp_lim_alg (Ew S w : C) : Eqv (Ew + (-(((ofR (R.ofQ 1)) + w)))) ((-((S + (-Ew)))) + (S + (-(((ofR (R.ofQ 1)) + w))))) := by
  have e : Eqv (exp_lim_algL.toC [Ew, S, w]) (exp_lim_algR.toC [Ew, S, w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def neg_dist_algL : CE := (.neg (.mul (.add (.var 0) (.var 1)) (.var 2)))
def neg_dist_algR : CE := (.add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 1) (.var 2))))

theorem neg_dist_alg (s h A : C) : Eqv (-(((s + h) * A))) ((-((s * A))) + (-((h * A)))) := by
  have e : Eqv (neg_dist_algL.toC [s, h, A]) (neg_dist_algR.toC [s, h, A]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def term_id_algL : CE := (.add (.add (.mul (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.mul (.neg (.mul (.var 2) (.var 0))) (.var 3))))
def term_id_algR : CE := (.mul (.var 0) (.add (.var 1) (.neg (.add (.ofQ 1) (.neg (.mul (.var 3) (.var 2)))))))

theorem term_id_alg (E W A h : C) : Eqv (((E * W) + (-E)) + (-(((-((A * E))) * h)))) (E * (W + (-(((ofR (R.ofQ 1)) + (-((h * A)))))))) := by
  have e : Eqv (term_id_algL.toC [E, W, A, h]) (term_id_algR.toC [E, W, A, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def sum_id_algL : CE := (.add (.add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3)))) (.neg (.mul (.add (.var 4) (.var 5)) (.var 6))))
def sum_id_algR : CE := (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.mul (.var 4) (.var 6)))) (.add (.add (.var 1) (.neg (.var 3))) (.neg (.mul (.var 5) (.var 6)))))

theorem sum_id_alg (Z1 t1 Z0 t0 G g h : C) : Eqv (((Z1 + t1) + (-((Z0 + t0)))) + (-(((G + g) * h)))) (((Z1 + (-Z0)) + (-((G * h)))) + ((t1 + (-t0)) + (-((g * h))))) := by
  have e : Eqv (sum_id_algL.toC [Z1, t1, Z0, t0, G, g, h]) (sum_id_algR.toC [Z1, t1, Z0, t0, G, g, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem pow_ofR (x : R) : ∀ k, Eqv (pow (ofR x) k) (ofR (R.pw x k))
  | 0 => eqv_refl _
  | k + 1 => eqv_trans (mul_respects (pow_ofR x k) (eqv_refl _)) (ofR_mul _ _)

theorem psumN_ofR (x : R) : ∀ N, Eqv (psumN ecoef (ofR x) N) (ofR (R.esum x N))
  | 0 => eqv_trans (mul_respects (eqv_refl _) (pow_ofR x 0)) (ofR_mul _ _)
  | N + 1 => eqv_trans (add_respects (psumN_ofR x N) (eqv_trans (mul_respects (eqv_refl _) (pow_ofR x _)) (ofR_mul _ _)))
      (eqv_symm (ofR_add _ _))

end C

/-- **The real partial sums of `exp x` lie below `exp x`**, for `x ≥ 0`. -/
theorem R.esum_le_exp {x : R} (hx : R.Le (R.ofQ 0) x) (N : Nat) : R.Le (R.esum x N) (R.exp x) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := C.psum_spec C.ecoef_exp (C.ofR x) k (N + C.psumμ 1 (C.cxM (C.ofR x)) k) (Nat.le_add_left _ _)
  have hP := C.psumN_ofR x (N + C.psumμ 1 (C.cxM (C.ofR x)) k)
  have hE : C.Eqv (C.psum C.ecoef 1 C.ecoef_exp (C.ofR x)) (C.ofR (R.exp x)) :=
    C.eqv_trans (C.eqv_symm (C.exp_eqv_expS _)) (C.cexp_ofR x)
  have hm := R.esum_mono hx N (C.psumμ 1 (C.cxM (C.ofR x)) k)
  generalize C.psumN C.ecoef (C.ofR x) (N + C.psumμ 1 (C.cxM (C.ofR x)) k) = P at e hP
  generalize C.psum C.ecoef 1 C.ecoef_exp (C.ofR x) = E at e hE
  generalize R.esum x (N + C.psumμ 1 (C.cxM (C.ofR x)) k) = EM at hm hP
  have hre : R.Le (P.re + -E.re) (R.ofQ (invSucc k + invSucc k)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (C.re_le_n1 (P + -E)) e)
  have h2 : R.Le EM (R.exp x + R.ofQ (invSucc k + invSucc k)) :=
    R.le_of_eqv_of_le (R.eqv_symm hP.1) (R.le_of_eqv_of_le (RE.eqv [P.re, E.re]
      (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by
        show Q.Eqv (v 0) (v 1 + (v 0 + -v 1))
        generalize v 0 = a; generalize v 1 = b; pring)
      (R.add_le_add (R.le_of_eqv hE.1) hre))
  exact R.le_trans hm (R.le_of_le_of_eqv h2 (R.add_respects (R.eqv_refl _) (R.ofQ_eqv (by
    generalize invSucc k = i; pring))))

namespace C

/-! ### The sharp `exp` remainder -/

theorem n1_pow_le_pw (w : C) : ∀ k, R.Le (n1 (pow w k)) (R.pw (n1 w) k)
  | 0 => R.le_of_eqv n1_ofR_one
  | k + 1 => R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r (n1_pow_le_pw w k) (n1_nonneg w))

theorem n1_eterm_le (w : C) (k : Nat) : R.Le (n1 (ecoef k * pow w k)) (R.ofQ (tm (qn 1) k) * R.pw (n1 w) k) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r (R.le_of_eqv (R.eqv_trans (n1_ofR _)
    (R.abs_of_nonneg' (R.ofQ_le (tm_nonneg 1 k))))) (n1_nonneg _))
    (R.mul_le_mul_left (R.ofQ_le (tm_nonneg 1 k)) (n1_pow_le_pw w k)))

theorem psumN_one (w : C) : Eqv (psumN ecoef w 1) (ofR (R.ofQ 1) + w) := by
  have e1 : Eqv (ecoef 1) (ofR (R.ofQ 1)) := ofR_respects (R.ofQ_eqv (show Q.Eqv (1 * qn 1 * invSucc 0) 1 by decide))
  exact eqv_trans (add_respects (eqv_refl _) (mul_respects e1 (eqv_refl _))) (s1_alg w)

/-- `n1 (S_{N+2}(w) − 1 − w) ≤ (n1 w)² Σ_{k ≤ N} (n1 w)ᵏ/k!`. -/
theorem psumN_rem2 (w : C) : ∀ N,
    R.Le (n1 (psumN ecoef w (N + 2) + -(ofR (R.ofQ 1) + w))) (n1 w * n1 w * R.esum (n1 w) N)
  | 0 => by
    have hx := n1_nonneg w
    refine R.le_of_eqv_of_le (n1_respects (eqv_trans (psum_step_eqv _ _ _) (add_respects
      (eqv_trans (add_respects (psumN_one w) (eqv_refl _)) (sub_self_zero _)) (eqv_refl _))))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (n1_zero_eqv (eqv_refl _))) (n1_eterm_le w 2)) ?_))
    generalize n1 w = x at hx ⊢
    exact R.le_of_eqv_of_le (RE.eqv [x] (e1 := .add (.const 0) (.mul (.const (tm (qn 1) 2)) (.mul (.mul (.const 1) (.var 0)) (.var 0))))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.const (tm (qn 1) 2))) fun v => by
        show Q.Eqv (0 + tm (qn 1) 2 * (1 * v 0 * v 0)) (v 0 * v 0 * tm (qn 1) 2)
        generalize tm (qn 1) 2 = T; generalize v 0 = u; pring)
      (R.mul_le_mul_left (R.sq_nonneg x) (R.le_of_le_of_eqv (R.ofQ_le (Q.le_trans (tm_succ_le 1) (tm_succ_le 0)))
        (RE.eqv [] (e1 := .const (tm (qn 1) 0)) (e2 := .mul (.const (tm (qn 1) 0)) (.const 1)) fun _ => by
          show Q.Eqv (tm (qn 1) 0) (tm (qn 1) 0 * 1)
          generalize tm (qn 1) 0 = T; pring)))
  | N + 1 => by
    have hx := n1_nonneg w
    refine R.le_of_eqv_of_le (n1_respects (psum_step_eqv _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add (psumN_rem2 w N) (n1_eterm_le w (N + 1 + 2))) ?_))
    have hp := R.pw_nonneg hx (N + 1)
    show R.Le (_ + R.ofQ (tm (qn 1) (N + 1 + 2)) * (R.pw (n1 w) (N + 1) * n1 w * n1 w))
      (n1 w * n1 w * (R.esum (n1 w) N + R.ofQ (tm (qn 1) (N + 1)) * R.pw (n1 w) (N + 1)))
    generalize R.esum (n1 w) N = Es
    generalize R.pw (n1 w) (N + 1) = P at hp ⊢
    generalize n1 w = x at hx ⊢
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_right_r (R.ofQ_le (Q.le_trans
      (tm_succ_le _) (tm_succ_le (N + 1)))) (R.mul_nonneg (R.mul_nonneg hp hx) hx)))
      (R.le_of_eqv (RE.eqv [x, Es, P]
        (e1 := .add (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.const (tm (qn 1) (N + 1))) (.mul (.mul (.var 2) (.var 0)) (.var 0))))
        (e2 := .mul (.mul (.var 0) (.var 0)) (.add (.var 1) (.mul (.const (tm (qn 1) (N + 1))) (.var 2)))) fun v => by
          show Q.Eqv (v 0 * v 0 * v 1 + tm (qn 1) (N + 1) * (v 2 * v 0 * v 0)) (v 0 * v 0 * (v 1 + tm (qn 1) (N + 1) * v 2))
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize tm (qn 1) (N + 1) = t; pring))

/-- **The sharp `exp` remainder**: `n1 (eʷ − 1 − w) ≤ (n1 w)² e^{n1 w}`, for every `w`. -/
theorem exp_rem_sharp (w : C) : R.Le (n1 (cexp w + -(ofR (R.ofQ 1) + w))) (n1 w * n1 w * R.exp (n1 w)) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := psum_spec ecoef_exp w k (psumμ 1 (cxM w) k + 2) (Nat.le_add_right _ _)
  have hr := psumN_rem2 w (psumμ 1 (cxM w) k)
  have hle := R.esum_le_exp (n1_nonneg w) (psumμ 1 (cxM w) k)
  have hx2 := R.sq_nonneg (n1 w)
  have hE := exp_eqv_expS w
  unfold expS at hE
  generalize psumN ecoef w (psumμ 1 (cxM w) k + 2) = S at e hr
  generalize psum ecoef 1 ecoef_exp w = E at e hE
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects hE (eqv_refl _)) (exp_lim_alg E S w)))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) e)
      (R.le_trans hr (R.mul_le_mul_left hx2 hle))) ?_))
  exact R.le_of_eqv (RE.eqv [n1 w * n1 w * R.exp (n1 w)] (e1 := .add (.const (invSucc k + invSucc k)) (.var 0))
    (e2 := .add (.var 0) (.const (qn 2 * invSucc k))) fun v => by
      show Q.Eqv (invSucc k + invSucc k + v 0) (v 0 + qn 2 * invSucc k)
      generalize v 0 = u; generalize invSucc k = i; pring)

end C

/-! ### `log (n+1) ≤ (q+1) (n+1)^{1/(q+1)}` -/

theorem R.lnat_le_exp (q n : Nat) : R.Le (R.lnat n) (R.ofQ (qn (q + 1)) * R.exp (R.ofQ (invSucc q) * R.lnat n)) := by
  have ht := R.ofQ_mul_nonneg (Q.invSucc_nonneg q) (R.lnat_nonneg n)
  have h1 : R.Le (R.ofQ (invSucc q) * R.lnat n) (R.exp (R.ofQ (invSucc q) * R.lnat n)) :=
    R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.ofQ (invSucc q) * R.lnat n] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by
        show Q.Eqv (v 0) (0 + v 0)
        generalize v 0 = u; pring)
      (R.add_le_add (R.ofQ_le (by decide)) (R.le_refl _))) (R.one_add_le_exp ht)
  exact R.le_of_eqv_of_le (RE.eqv [R.lnat n] (e1 := .var 0) (e2 := .mul (.const (qn (q + 1))) (.mul (.const (invSucc q)) (.var 0)))
    fun v => by
      show Q.Eqv (v 0) (qn (q + 1) * (invSucc q * v 0))
      generalize v 0 = u; pring) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) h1)

namespace C

/-! ### The terms of `ζ'` -/

/-- The term `−log (n+1) (n+1)^{−s}` of `ζ'(s)`. -/
def gterm (s : C) (n : Nat) : C := -(ofR (R.lnat n) * npowN s n)

theorem gterm_respects {s s' : C} (h : Eqv s s') (n : Nat) : Eqv (gterm s n) (gterm s' n) :=
  neg_respects (mul_respects (eqv_refl _) (npowN_respects h n))

theorem n1_mul_ofR_le (h : C) {a : R} (ha : R.Le (R.ofQ 0) a) : R.Le (n1 (h * ofR a)) (n1 h * a) :=
  R.le_trans (n1_mul_le _ _) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' ha))))

/-- The constant `2 (8j+8)²`. -/
def zC0 (j : Nat) : Nat := 2 * (8 * j + 8) * (8 * j + 8)

/-- `Σ_{n ≤ N} (n+1)^{−1−δ} + (j+1)(N+1)^{−δ} ≤ j + 2` for `δ = 1/(j+1)`. -/
theorem rsum_rpow_le (j : Nat) : ∀ N,
    R.Le (R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) N + R.ofQ (qn (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) N)
      (R.ofQ (qn (j + 2)))
  | 0 => by
    have h0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc j)) :=
      R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by decide)
        (R.add_le_add (R.ofQ_le (by decide)) (R.ofQ_le (Q.invSucc_nonneg j)))
    exact R.le_trans (R.add_le_add (rpow_le_one _ h0 0)
      (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (rpow_le_one _ (R.ofQ_le (Q.invSucc_nonneg j)) 0)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.mul (.const (qn (j + 1))) (.const 1))) (e2 := .const (qn (j + 2))) fun _ =>
        show Q.Eqv (1 + qn (j + 1) * 1) (qn (j + 2)) by pring))
  | N + 1 => by
    refine R.le_trans ?_ (rsum_rpow_le j N)
    have t := R.rpow_tele' j N
    show R.Le ((R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) N + R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (N + 1)) +
      R.ofQ (qn (j + 1)) * R.rpowNeg (R.ofQ (invSucc j)) (N + 1)) _
    generalize R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) N = Sn
    generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (N + 1) = r at t
    generalize R.rpowNeg (R.ofQ (invSucc j)) N = Pn at t ⊢
    generalize R.rpowNeg (R.ofQ (invSucc j)) (N + 1) = Pn1 at t ⊢
    exact R.le_trans (R.add_le_add (R.add_le_add (R.le_refl Sn) t) (R.le_refl _)) (R.le_of_eqv
      (RE.eqv [Sn, Pn, Pn1] (e1 := .add (.add (.var 0) (.mul (.const (qn (j + 1))) (.add (.var 1) (.neg (.var 2)))))
        (.mul (.const (qn (j + 1))) (.var 2))) (e2 := .add (.var 0) (.mul (.const (qn (j + 1))) (.var 1))) fun v => by
          show Q.Eqv (v 0 + qn (j + 1) * (v 1 + -v 2) + qn (j + 1) * v 2) (v 0 + qn (j + 1) * v 1)
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring))

theorem rsum_rpow_le' (j N : Nat) : R.Le (R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) N) (R.ofQ (qn (j + 2))) :=
  R.le_trans (R.le_add_nonneg (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) (R.rpow_nonneg _ N))) (rsum_rpow_le j N)

end C

end TDLean.PureReal
