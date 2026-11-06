/-
  TDLean.PureReal.CTaylor -- **F2: the Taylor bound of the complex exponential, with no axioms at all.**

  For `w = a + ib` with `|a| + |b| ≤ ρ ≤ 1`, `e^w = e^a · rot b` (`C.cexp`) and `g_K(w) = Σ_{k ≤ K} wᵏ/k!`
  (`C.gsum`, from `C.tc w k = wᵏ/k!`):

    **`n1(e^w − g_K(w)) ≤ 72 · ρ · ρᴷ/K!`** (`C.cexp_taylor`).

  No integrals: the function `q(v) = g_K(v w) · e^{−v w}` of a real `v` (`C.gv`, `C.Ev`) has derivative
  `q′(v) = −w · vᴷ wᴷ/K! · e^{−v w}` (the sum telescopes), of size at most `6 ρ ρᴷ/K!` on `[−1, 1]`; one
  mean value inequality (F1) from `v = 0` to `v = 1` bounds `q(1) − 1`, and `e^w − g_K(w) = e^w (1 − q(1))`
  because `e^w e^{−w} = 1`. The factor lost against `(K+1)!` is harmless.

  Guards: `TDLean/Audit/PureRealWave29.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CDeriv

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `wᵏ/k!`. -/
def tc (w : C) : Nat → C
  | 0 => one
  | k + 1 => tc w k * w * ofR (R.ofQ (invSucc k))

/-- `Σ_{k ≤ K} wᵏ/k!`. -/
def gsum (w : C) : Nat → C
  | 0 => tc w 0
  | K + 1 => gsum w K + tc w (K + 1)

/-- `Σ_{k ≤ K} vᵏ wᵏ/k!`, for real `v`. -/
def gv (w : C) (v : R) : Nat → C
  | 0 => ofR (R.pw v 0) * tc w 0
  | K + 1 => gv w v K + ofR (R.pw v (K + 1)) * tc w (K + 1)

/-- Its derivative in `v`. -/
def gvD (w : C) (v : R) : Nat → C
  | 0 => zero
  | K + 1 => w * gv w v K

/-- **`e^w = e^{Re w} · rot(Im w)`.** -/
def cexp (w : C) : C := ofR (R.exp w.re) * rot w.im

/-- `e^{v w}` along the real line. -/
def Ev (w : C) (v : R) : C := ofR (R.exp (w.re * v)) * rot (w.im * v)

/-! ### Sizes -/

theorem n1_ofR (x : R) : R.Eqv (n1 (ofR x)) (R.abs x) :=
  RE.eqv [x] (e1 := .add (.abs (.var 0)) (.abs (.const 0))) (e2 := .abs (.var 0)) fun v =>
    Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (show Q.Eqv (Q.abs 0) 0 by decide))
      (show Q.Eqv (Q.abs (v 0) + 0) (Q.abs (v 0)) by generalize Q.abs (v 0) = a; pring)

theorem n1_ofQ_le {c : Q} (hc : Q.Le 0 c) : R.Le (n1 (ofR (R.ofQ c))) (R.ofQ c) :=
  R.le_of_eqv_of_le (n1_ofR _) (R.le_of_eqv (R.eqv_trans (R.abs_ofQ_eqv c) (R.ofQ_eqv (Q.abs_of_nonneg hc))))

theorem n1_neg (z : C) : R.Eqv (n1 (-z)) (n1 z) :=
  R.add_respects (R.abs_neg_eqv _) (R.abs_neg_eqv _)

theorem n1_one : R.Le (n1 one) (R.ofQ 1) :=
  RE.le [] (e1 := .add (.abs (.const 1)) (.abs (.const 0))) (e2 := .const 1) fun _ => show Q.Le (Q.abs 1 + Q.abs 0) 1 by decide

theorem Q.tm_le_one {ρ : Q} (h0 : Q.Le 0 ρ) (h1 : Q.Le ρ 1) : ∀ k, Q.Le (tm ρ k) 1
  | 0 => Q.le_refl _
  | k + 1 => Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (tm_nonneg_of h0 k) h0)
      (Q.mul_le_mul (tm_nonneg_of h0 k) (Q.tm_le_one h0 h1 k) h0 h1) (Q.invSucc_nonneg k) (Q.invSucc_le_one k))
      (by decide)

/-- **`n1(wᵏ/k!) ≤ ρᵏ/k!`.** -/
theorem n1_tc {w : C} {ρ : Q} (hw : R.Le (n1 w) (R.ofQ ρ)) : ∀ k, R.Le (n1 (tc w k)) (R.ofQ (tm ρ k))
  | 0 => n1_one
  | k + 1 => n1_mul_le_of (n1_mul_le_of (n1_tc hw k) hw) (n1_ofQ_le (Q.invSucc_nonneg k))

theorem one_le_qn1 : R.Le (R.ofQ 1) (R.ofQ (qn 1)) := R.ofQ_le (by decide)

/-- The parts of `wᵏ/k!` are at most `1` when `ρ ≤ 1`. -/
theorem tc_parts {w : C} {ρ : Q} (h0 : Q.Le 0 ρ) (h1 : Q.Le ρ 1) (hw : R.Le (n1 w) (R.ofQ ρ)) (k : Nat) :
    R.Le (R.abs (tc w k).re) (R.ofQ (qn 1)) ∧ R.Le (R.abs (tc w k).im) (R.ofQ (qn 1)) :=
  have h := R.le_trans (n1_tc hw k) (R.le_trans (R.ofQ_le (Q.tm_le_one h0 h1 k)) one_le_qn1)
  ⟨R.le_trans (re_le_n1 _) h, R.le_trans (im_le_n1 _) h⟩

theorem abs_mul1' {c x : R} {B : Nat} (hc : R.Le (R.abs c) (R.ofQ (qn 1))) (hx : R.Le (R.abs x) (R.ofQ (qn B))) :
    R.Le (R.abs (c * x)) (R.ofQ (qn B)) :=
  R.le_trans (R.abs_mul_qn hc hx) (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv (qn (1 * B)) (qn B) by pring)))

theorem R.pw_abs1 {v : R} (hv : R.Le (R.abs v) (R.ofQ (qn 1))) : ∀ k, R.Le (R.abs (R.pw v k)) (R.ofQ (qn 1))
  | 0 => R.abs_ofQ_le (show Q.Le (Q.abs 1) (qn 1) by decide)
  | k + 1 => R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ _)) (abs_mul1' hv (R.pw_abs1 hv k))

/-- `|e^y| ≤ 3` for `|y| ≤ 1`. -/
theorem exp_le3 {y : R} (hy : R.Le (R.abs y) (R.ofQ (qn 1))) : R.Le (R.abs (R.exp y)) (R.ofQ 3) := by
  have hy1 : R.Le y (R.ofQ 1) :=
    R.le_trans (RE.le [y] (e1 := .var 0) (e2 := .abs (.var 0)) fun v => Q.le_abs_self (v 0)) (R.le_trans hy (R.ofQ_le (by decide)))
  have up : R.Le (R.exp y) (R.ofQ 3) :=
    R.le_trans (R.exp_le_exp hy1) (R.le_trans (TC.exp_le_up (by decide)) (R.ofQ_le (by decide +kernel)))
  exact R.abs_le_of_two (R.le_trans (R.ofQ_le (by decide)) (R.exp_nonneg y)) up

theorem n1_rot_le (t : R) : R.Le (n1 (rot t)) (R.ofQ 2) :=
  R.le_of_le_of_eqv (R.add_le_add (R.abs_cos_le_one t) (R.abs_sin_le_one t))
    (RE.eqv [] (e1 := .add (.const 1) (.const 1)) (e2 := .const 2) fun _ => show Q.Eqv (1 + 1) 2 by decide)

/-- **`n1(e^{a} rot b) ≤ 6`** for `|a| ≤ 1`. -/
theorem n1_er_le {a b : R} (ha : R.Le (R.abs a) (R.ofQ (qn 1))) : R.Le (n1 (ofR (R.exp a) * rot b)) (R.ofQ (3 * 2)) :=
  n1_mul_le_of (R.le_of_eqv_of_le (n1_ofR _) (exp_le3 ha)) (n1_rot_le b)


/-! ### The polynomial `g_K(v w)` and its derivative -/

/-- The bound of a power `vᵏ⁺¹` and its derivative on `[−1, 1]` (and `vᵏ⁺¹` on `[−2, 2]`). -/
def bP (K : Nat) : Nat := (K + 2) * 2 ^ (K + 1)

def bT (K : Nat) : Nat := (bP K * bP K + bP K * bP K) + (bP K * bP K + bP K * bP K)

def bG : Nat → Nat
  | 0 => 1
  | K + 1 => bG K + bT K

theorem one_le_bP (K : Nat) : 1 ≤ bP K :=
  Nat.le_trans (nat_one_le_pow2 (K + 1)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- **`(vᵏ⁺¹ wᵏ⁺¹/(k+1)!)′ = (k+1) vᵏ · wᵏ⁺¹/(k+1)!`.** -/
theorem term_deriv {w : C} (hw : ∀ k, R.Le (R.abs (tc w k).re) (R.ofQ (qn 1)) ∧ R.Le (R.abs (tc w k).im) (R.ofQ (qn 1)))
    (K : Nat) :
    DerivB (fun v => ofR (R.pw v (K + 1)) * tc w (K + 1))
      (fun v => ofR (R.ofQ (qn (K + 1)) * R.pw v K) * tc w (K + 1) + ofR (R.pw v (K + 1)) * zero) 1 (bT K) := by
  obtain ⟨ω, d⟩ := R.pw_deriv K
  have hP : DerivB (fun v => ofR (R.pw v (K + 1))) (fun v => ofR (R.ofQ (qn (K + 1)) * R.pw v K)) 1 (bP K) :=
    DerivB.ofR d (fun x hx => R.le_mq (R.pw_abs hx (K + 1)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      (fun x hx => R.le_mq (R.abs_mul_qn (R.abs_ofQ_le (Q.le_of_eqv (Q.abs_of_nonneg (Q.ofNat_nonneg (K + 1)))))
        (R.pw_abs hx K)) (nat_pw_bound K))
      (fun e => R.pw_respects e _)
  have hT : DerivB (fun _ => tc w (K + 1)) (fun _ => zero) 1 (bP K) :=
    DerivB.const _ 1 (R.le_mq (hw _).1 (one_le_bP K)) (R.le_mq (hw _).2 (one_le_bP K))
  exact hP.mul hT

set_option maxHeartbeats 1000000 in
theorem alg_g0 (w P : C) : Eqv (ofR (R.ofQ 0) + ((ofR (R.ofQ (qn 1)) * ofR (R.ofQ 1)) * ((ofR (R.ofQ 1) * w) * ofR (R.ofQ (invSucc 0))) + P * ofR (R.ofQ 0)))
    (w * (ofR (R.ofQ 1) * ofR (R.ofQ 1))) :=
  CE.eqv [w, P]
      (e1 := .add (.ofQ 0) (.add (.mul (.mul (.ofQ (qn 1)) (.ofQ 1)) (.mul (.mul (.ofQ 1) (.var 0)) (.ofQ (invSucc 0))))
        (.mul (.var 1) (.ofQ 0))))
      (e2 := .mul (.var 0) (.mul (.ofQ 1) (.ofQ 1))) (fun _ => by cpart) (fun _ => by cpart)
set_option maxHeartbeats 1000000 in
theorem alg_g1 (w G P T P2 : C) (k : Nat) : Eqv (w * G + ((ofR (R.ofQ (qn (k + 1 + 1))) * P) * ((T * w) * ofR (R.ofQ (invSucc (k + 1)))) + P2 * ofR (R.ofQ 0)))
    (w * (G + P * T)) :=
  CE.eqv [w, G, P, T, P2]
      (e1 := .add (.mul (.var 0) (.var 1)) (.add (.mul (.mul (.ofQ (qn (k + 1 + 1))) (.var 2))
          (.mul (.mul (.var 3) (.var 0)) (.ofQ (invSucc (k + 1))))) (.mul (.var 4) (.ofQ 0))))
      (e2 := .mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3)))) (fun _ => by cpart) (fun _ => by cpart)
theorem gvD_step (w : C) (v : R) (K : Nat) :
    Eqv (gvD w v K + (ofR (R.ofQ (qn (K + 1)) * R.pw v K) * tc w (K + 1) + ofR (R.pw v (K + 1)) * zero)) (gvD w v (K + 1)) := by
  have e1 : Eqv (ofR (R.ofQ (qn (K + 1)) * R.pw v K)) (ofR (R.ofQ (qn (K + 1))) * ofR (R.pw v K)) := eqv_symm (ofR_mul _ _)
  refine eqv_trans (add_respects (eqv_refl _) (add_respects (mul_respects e1 (eqv_refl _)) (eqv_refl _))) ?_
  cases K with
  | zero => exact alg_g0 w _
  | succ k => exact alg_g1 w _ _ _ _ k

/-- **`(g_K(v w))′ = w g_{K−1}(v w)`** on `[−1, 1]`. -/
theorem gv_deriv {w : C} (hw : ∀ k, R.Le (R.abs (tc w k).re) (R.ofQ (qn 1)) ∧ R.Le (R.abs (tc w k).im) (R.ofQ (qn 1))) :
    ∀ K, DerivB (fun v => gv w v K) (fun v => gvD w v K) 1 (bG K)
  | 0 => DerivB.const (ofR (R.ofQ 1) * tc w 0) 1
      (RE.le [] (e1 := .abs (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0))))) (e2 := .const (qn 1))
        fun _ => show Q.Le (Q.abs (1 * 1 + -(0 * 0))) (qn 1) by decide)
      (RE.le [] (e1 := .abs (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1)))) (e2 := .const (qn 1))
        fun _ => show Q.Le (Q.abs (1 * 0 + 0 * 1)) (qn 1) by decide)
  | K + 1 => ((gv_deriv hw K).add (term_deriv hw K)).congr fun t => gvD_step w t K

/-! ### `e^{v w}` along the real line -/

/-- The bound of `e^{a v}`, `cos(b v)`, `sin(b v)` on `[−2, 2]`, `|a|, |b| ≤ 1`. -/
def bE : Nat := Cbd (2 + 2)

def bEv : Nat := (bE * bE + bE * bE) + (bE * bE + bE * bE)

theorem qn1_le_qn2 {x : R} (h : R.Le x (R.ofQ (qn 1))) : R.Le x (R.ofQ (qn 2)) := R.le_mq h (by decide)

theorem Ev_alg (a b E T : R) :
    Eqv (ofR (a * E) * rot T + ofR E * (⟨b * -R.sin T, b * R.cos T⟩ : C)) (⟨a, b⟩ * (ofR E * rot T)) :=
  ⟨RE.eqv [a, b, E, R.cos T, R.sin T]
    (e1 := .add (.add (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.neg (.mul (.const 0) (.var 4))))
      (.add (.mul (.var 2) (.mul (.var 1) (.neg (.var 4)))) (.neg (.mul (.const 0) (.mul (.var 1) (.var 3))))))
    (e2 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.var 4)))))
      (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.mul (.const 0) (.var 3)))))) fun v => by
      show Q.Eqv (v 0 * v 2 * v 3 + -(0 * v 4) + (v 2 * (v 1 * -v 4) + -(0 * (v 1 * v 3))))
        (v 0 * (v 2 * v 3 + -(0 * v 4)) + -(v 1 * (v 2 * v 4 + 0 * v 3)))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = e; generalize v 3 = c; generalize v 4 = d; pring,
   RE.eqv [a, b, E, R.cos T, R.sin T]
    (e1 := .add (.add (.mul (.mul (.var 0) (.var 2)) (.var 4)) (.mul (.const 0) (.var 3)))
      (.add (.mul (.var 2) (.mul (.var 1) (.var 3))) (.mul (.const 0) (.mul (.var 1) (.neg (.var 4))))))
    (e2 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.mul (.const 0) (.var 3))))
      (.mul (.var 1) (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.var 4)))))) fun v => by
      show Q.Eqv (v 0 * v 2 * v 4 + 0 * v 3 + (v 2 * (v 1 * v 3) + 0 * (v 1 * -v 4)))
        (v 0 * (v 2 * v 4 + 0 * v 3) + v 1 * (v 2 * v 3 + -(0 * v 4)))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = e; generalize v 3 = c; generalize v 4 = d; pring⟩

/-- **`(e^{v w})′ = w e^{v w}`** on `[−1, 1]`, for `|Re w|, |Im w| ≤ 1`. -/
theorem Ev_deriv {w : C} (ha : R.Le (R.abs w.re) (R.ofQ (qn 1))) (hb : R.Le (R.abs w.im) (R.ofQ (qn 1))) :
    DerivB (fun v => Ev w v) (fun v => w * Ev w v) 1 bEv := by
  have ha1 : R.Le (R.abs w.re) (R.ofQ 1) := R.le_trans ha (R.ofQ_le (by decide))
  have hb1 : R.Le (R.abs w.im) (R.ofQ 1) := R.le_trans hb (R.ofQ_le (by decide))
  have hX : DerivB (fun v => ofR (R.exp (w.re * v))) (fun v => ofR (w.re * R.exp (w.re * v))) 1 bE :=
    DerivB.ofR ((R.exp_hasDerivR 1).scale R.exp_respects ha1) (fun x hx => R.exp_bounded 2 _ (abs_mul1' ha hx))
      (fun x hx => abs_mul1' ha (R.exp_bounded 2 _ (qn1_le_qn2 (abs_mul1' ha hx))))
      (fun e => R.exp_respects (R.mul_respects (R.eqv_refl _) e))
  have hR : DerivB (fun v => rot (w.im * v)) (fun v => (⟨w.im * -R.sin (w.im * v), w.im * R.cos (w.im * v)⟩ : C)) 1 bE :=
    ⟨⟨_, (R.cos_hasDerivR 1).scale R.cos_respects hb1⟩, ⟨_, (R.sin_hasDerivR 1).scale R.sin_respects hb1⟩,
     fun x hx => ⟨R.cos_bounded 2 _ (abs_mul1' hb hx), R.sin_bounded 2 _ (abs_mul1' hb hx)⟩,
     fun x hx => ⟨abs_mul1' hb (R.abs_neg_le (R.sin_bounded 2 _ (qn1_le_qn2 (abs_mul1' hb hx)))),
       abs_mul1' hb (R.cos_bounded 2 _ (qn1_le_qn2 (abs_mul1' hb hx)))⟩,
     fun e => rot_respects (R.mul_respects (R.eqv_refl _) e)⟩
  exact (hX.mul hR).congr fun t => Ev_alg w.re w.im (R.exp (w.re * t)) (w.im * t)

/-! ### `q(v) = g_K(v w) e^{−v w}` and its derivative -/

/-- `q′(v) = −w · vᴷ wᴷ/K! · e^{−v w}`. -/
def qD (w : C) (v : R) (K : Nat) : C := (-(w * (ofR (R.pw v K) * tc w K))) * Ev (-w) v

def bQ (K : Nat) : Nat :=
  ((bG K + bEv) * (bG K + bEv) + (bG K + bEv) * (bG K + bEv)) + ((bG K + bEv) * (bG K + bEv) + (bG K + bEv) * (bG K + bEv))

set_option maxHeartbeats 1000000 in
theorem alg_q0 (w P E : C) : Eqv (ofR (R.ofQ 0) * E + (P * ofR (R.ofQ 1)) * ((-w) * E)) ((-(w * (P * ofR (R.ofQ 1)))) * E) :=
  CE.eqv [w, P, E] (e1 := .add (.mul (.ofQ 0) (.var 2)) (.mul (.mul (.var 1) (.ofQ 1)) (.mul (.neg (.var 0)) (.var 2))))
    (e2 := .mul (.neg (.mul (.var 0) (.mul (.var 1) (.ofQ 1)))) (.var 2)) (fun _ => by cpart) (fun _ => by cpart)

set_option maxHeartbeats 1000000 in
theorem alg_q1 (w G P T E : C) : Eqv ((w * G) * E + (G + P * T) * ((-w) * E)) ((-(w * (P * T))) * E) :=
  CE.eqv [w, G, P, T, E] (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 4))
      (.mul (.add (.var 1) (.mul (.var 2) (.var 3))) (.mul (.neg (.var 0)) (.var 4))))
    (e2 := .mul (.neg (.mul (.var 0) (.mul (.var 2) (.var 3)))) (.var 4)) (fun _ => by cpart) (fun _ => by cpart)

theorem qD_eqv (w : C) (v : R) (K : Nat) :
    Eqv (gvD w v K * Ev (-w) v + gv w v K * ((-w) * Ev (-w) v)) (qD w v K) := by
  cases K with
  | zero => exact alg_q0 w _ _
  | succ k => exact alg_q1 w _ _ _ _

theorem qn1_le_one : R.Le (R.ofQ (qn 1)) (R.ofQ 1) := R.ofQ_le (by decide)

theorem parts_le {w : C} {ρ : Q} (h1 : Q.Le ρ 1) (hw : R.Le (n1 w) (R.ofQ ρ)) :
    R.Le (R.abs w.re) (R.ofQ (qn 1)) ∧ R.Le (R.abs w.im) (R.ofQ (qn 1)) :=
  have h := R.le_trans hw (R.le_trans (R.ofQ_le h1) one_le_qn1)
  ⟨R.le_trans (re_le_n1 w) h, R.le_trans (im_le_n1 w) h⟩

attribute [irreducible] bEv bG

/-- **`q` is differentiable** on `[−1, 1]` with derivative `qD`. -/
theorem q_deriv {w : C} {ρ : Q} (h0 : Q.Le 0 ρ) (h1 : Q.Le ρ 1) (hw : R.Le (n1 w) (R.ofQ ρ)) (K : Nat) :
    DerivB (fun v => gv w v K * Ev (-w) v) (fun v => qD w v K) 1 (bQ K) :=
  (((gv_deriv (tc_parts h0 h1 hw) K).weaken (B' := bG K + bEv) (Nat.le_add_right _ _)).mul
    ((Ev_deriv (w := -w) (R.abs_neg_le (parts_le h1 hw).1) (R.abs_neg_le (parts_le h1 hw).2)).weaken
      (B' := bG K + bEv) (Nat.le_add_left _ _))).congr fun t => qD_eqv w t K

/-- **`n1(q′(v)) ≤ 6 ρ ρᴷ/K!`** on `[−1, 1]`. -/
theorem n1_qD {w : C} {ρ : Q} (h1 : Q.Le ρ 1) (hw : R.Le (n1 w) (R.ofQ ρ)) {v : R} (hv : R.Le (R.abs v) (R.ofQ (qn 1)))
    (K : Nat) : R.Le (n1 (qD w v K)) (R.ofQ ((ρ * (1 * tm ρ K)) * (3 * 2))) :=
  n1_mul_le_of (R.le_of_eqv_of_le (n1_neg _) (n1_mul_le_of hw (n1_mul_le_of
    (R.le_of_eqv_of_le (n1_ofR _) (R.le_trans (R.pw_abs1 hv K) qn1_le_one)) (n1_tc hw K))))
    (n1_er_le (abs_mul1' (R.abs_neg_le (parts_le h1 hw).1) hv))

/-! ### The two ends -/

theorem pw_zero (K : Nat) : R.Eqv (R.pw (R.ofQ 0) (K + 1)) (R.ofQ 0) :=
  RE.eqv [R.pw (R.ofQ 0) K] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v =>
    show Q.Eqv (v 0 * 0) 0 by generalize v 0 = a; pring

theorem pw_one : ∀ K : Nat, R.Eqv (R.pw (R.ofQ 1) K) (R.ofQ 1)
  | 0 => R.eqv_refl _
  | K + 1 => R.eqv_trans (R.mul_respects (pw_one K) (R.eqv_refl _))
      (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun _ => show Q.Eqv (1 * 1) 1 by decide)

theorem one_mul_one : Eqv (ofR (R.ofQ 1) * ofR (R.ofQ 1)) one :=
  CE.eqv [] (e1 := .mul (.ofQ 1) (.ofQ 1)) (e2 := .ofQ 1) (fun _ => by cpart) (fun _ => by cpart)

theorem one_mul' (T : C) : Eqv (ofR (R.ofQ 1) * T) T :=
  CE.eqv [T] (e1 := .mul (.ofQ 1) (.var 0)) (e2 := .var 0) (fun _ => by cpart) (fun _ => by cpart)

theorem zero_mul_add (A T : C) : Eqv (A + ofR (R.ofQ 0) * T) A :=
  CE.eqv [A, T] (e1 := .add (.var 0) (.mul (.ofQ 0) (.var 1))) (e2 := .var 0) (fun _ => by cpart) (fun _ => by cpart)

theorem gv_zero (w : C) : ∀ K, Eqv (gv w (R.ofQ 0) K) one
  | 0 => one_mul_one
  | K + 1 => eqv_trans (add_respects (gv_zero w K) (mul_respects (ofR_respects (pw_zero K)) (eqv_refl _)))
      (zero_mul_add _ _)

theorem gv_one (w : C) : ∀ K, Eqv (gv w (R.ofQ 1) K) (gsum w K)
  | 0 => one_mul_one
  | K + 1 => add_respects (gv_one w K) (eqv_trans (mul_respects (ofR_respects (pw_one (K + 1))) (eqv_refl _)) (one_mul' _))

theorem Ev_zero (w : C) : Eqv (Ev w (R.ofQ 0)) one :=
  have m0 : ∀ x : R, R.Eqv (x * R.ofQ 0) (R.ofQ 0) := fun x =>
    RE.eqv [x] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => show Q.Eqv (v 0 * 0) 0 by generalize v 0 = a; pring
  eqv_trans (mul_respects (ofR_respects (R.eqv_trans (R.exp_respects (m0 _)) R.exp_zero))
    (eqv_trans (rot_respects (m0 _)) rot_zero)) one_mul_one

theorem Ev_one (w : C) : Eqv (Ev w (R.ofQ 1)) (cexp w) :=
  have m1 : ∀ x : R, R.Eqv (x * R.ofQ 1) x := fun x =>
    RE.eqv [x] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => show Q.Eqv (v 0 * 1) (v 0) by generalize v 0 = a; pring
  mul_respects (ofR_respects (R.exp_respects (m1 _))) (rot_respects (m1 _))

set_option maxHeartbeats 1000000 in
theorem alg_four (A B X Y : C) : Eqv ((A * X) * (B * Y)) ((A * B) * (X * Y)) :=
  CE.eqv [A, B, X, Y] (e1 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun _ => by cpart) (fun _ => by cpart)

/-- **`e^w e^{−w} = 1`.** -/
theorem cexp_mul_neg (w : C) : Eqv (cexp w * cexp (-w)) one := by
  refine eqv_trans (alg_four _ _ _ _) ?_
  refine eqv_trans (mul_respects (ofR_mul _ _) (eqv_symm (C.rot_add _ _))) ?_
  refine eqv_trans (mul_respects (ofR_respects (R.exp_mul_exp_neg _)) (rot_respects (R.add_neg _))) ?_
  exact eqv_trans (mul_respects (eqv_refl _) rot_zero) one_mul_one

/-! ### The Taylor bound -/

set_option maxHeartbeats 1000000 in
theorem alg_fin (E G E' : C) : Eqv (E * (ofR (R.ofQ 1) + -(G * E'))) (E + -(G * (E * E'))) :=
  CE.eqv [E, G, E'] (e1 := .mul (.var 0) (.add (.ofQ 1) (.neg (.mul (.var 1) (.var 2)))))
    (e2 := .add (.var 0) (.neg (.mul (.var 1) (.mul (.var 0) (.var 2))))) (fun _ => by cpart) (fun _ => by cpart)

theorem mul_one' (G : C) : Eqv (G * one) G :=
  CE.eqv [G] (e1 := .mul (.var 0) (.ofQ 1)) (e2 := .var 0) (fun _ => by cpart) (fun _ => by cpart)

/-- **The Taylor bound of the complex exponential**: for `n1 w ≤ ρ ≤ 1`,
`n1(e^w − Σ_{k ≤ K} wᵏ/k!) ≤ 6 · 2 · 6 ρ ρᴷ/K!`. -/
theorem cexp_taylor {w : C} {ρ : Q} (h0 : Q.Le 0 ρ) (h1 : Q.Le ρ 1) (hw : R.Le (n1 w) (R.ofQ ρ)) (K : Nat) :
    R.Le (n1 (cexp w + -gsum w K)) (R.ofQ ((3 * 2) * ((ρ * (1 * tm ρ K)) * (3 * 2) + (ρ * (1 * tm ρ K)) * (3 * 2)))) := by
  have hβ : Q.Le 0 ((ρ * (1 * tm ρ K)) * (3 * 2)) :=
    Q.mul_nonneg (Q.mul_nonneg h0 (Q.mul_nonneg (by decide) (tm_nonneg_of h0 K))) (by decide)
  generalize hb : (ρ * (1 * tm ρ K)) * (3 * 2) = β at hβ
  have hG : ∀ z, R.Le (R.abs z) (R.ofQ (qn 1)) → R.Le (n1 (qD w z K)) (R.ofQ β) := fun z hz => hb ▸ n1_qD h1 hw hz K
  have h00 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (qn 1)) := R.abs_ofQ_le (by decide)
  have h11 : R.Le (R.abs (R.ofQ 1)) (R.ofQ (qn 1)) := R.abs_ofQ_le (by decide)
  have mv := (q_deriv h0 h1 hw K).mvt (Nat.le_refl 1) hβ hG h00 h11
  have hd : R.Le (R.ofQ β * R.abs (R.ofQ 1 + -R.ofQ 0)) (R.ofQ β) :=
    R.le_of_le_of_eqv (R.mul_le_mul_ofQ hβ (RE.le [] (e1 := .abs (.add (.const 1) (.neg (.const 0)))) (e2 := .const 1)
      fun _ => show Q.Le (Q.abs (1 + -0)) 1 by decide))
      (RE.eqv [] (e1 := .mul (.const β) (.const 1)) (e2 := .const β) fun _ => show Q.Eqv (β * 1) β by pring)
  have e1 : Eqv (gv w (R.ofQ 1) K * Ev (-w) (R.ofQ 1)) (gsum w K * cexp (-w)) := mul_respects (gv_one w K) (Ev_one (-w))
  have e0 : Eqv (gv w (R.ofQ 0) K * Ev (-w) (R.ofQ 0)) one := eqv_trans (mul_respects (gv_zero w K) (Ev_zero _)) one_mul_one
  generalize gv w (R.ofQ 1) K * Ev (-w) (R.ofQ 1) = q1 at mv e1
  generalize gv w (R.ofQ 0) K * Ev (-w) (R.ofQ 0) = q0 at mv e0
  have dre : R.Le (R.abs (R.ofQ 1 + -(gsum w K * cexp (-w)).re)) (R.ofQ β) :=
    R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_symm e0.1) (R.neg_respects (R.eqv_symm e1.1))))
      (R.le_of_eqv_of_le (LogT.abs_swap _ _) (R.le_trans mv.1 hd))
  have dim : R.Le (R.abs (R.ofQ 0 + -(gsum w K * cexp (-w)).im)) (R.ofQ β) :=
    R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_symm e0.2) (R.neg_respects (R.eqv_symm e1.2))))
      (R.le_of_eqv_of_le (LogT.abs_swap _ _) (R.le_trans mv.2 hd))
  have nD : R.Le (n1 (ofR (R.ofQ 1) + -(gsum w K * cexp (-w)))) (R.ofQ (β + β)) :=
    R.le_of_le_of_eqv (R.add_le_add dre dim) (RE.eqv [] (e1 := .add (.const β) (.const β)) (e2 := .const (β + β))
      fun _ => Q.eqv_refl' _)
  have fin : Eqv (cexp w + -gsum w K) (cexp w * (ofR (R.ofQ 1) + -(gsum w K * cexp (-w)))) :=
    eqv_symm (eqv_trans (alg_fin _ _ _) (add_respects (eqv_refl _) (neg_respects (eqv_trans
      (mul_respects (eqv_refl _) (cexp_mul_neg w)) (mul_one' _)))))
  exact R.le_of_eqv_of_le (n1_respects fin) (n1_mul_le_of (n1_er_le (parts_le h1 hw).1) nD)

end C

end TDLean.PureReal
