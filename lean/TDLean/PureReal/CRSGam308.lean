/-
  TDLean.PureReal.CRSGam308 -- **H259: the incomplete-gamma integrals along the ray, with no axioms at all** (the parts of `TDLean.Constructive.CxRSGam` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave306.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRSVert308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## Absorbing `e^{Sx}` into `e^{−κ eˣ}` -/

/-- **`e^{Sx − κeˣ} ≤ eB((S+1)²(2Kk+2)) e^{−x}`** for `x ≥ 0`, `κ = 1/(Kk+1)`. -/
theorem crsgam_re1 (v0 : Q) (Kk : Nat) :
    Q.Eqv ((invSucc (2 * Kk + 1)) * ((qn 2) * ((v0) + (-(1))))) (((invSucc Kk) * (v0)) + (-(invSucc Kk))) := by pring

theorem absorb_kappa (S Kk : Nat) {x : R} (hx : R.Le (R.ofQ 0) x) :
    R.Le (R.exp (R.ofQ (qn S) * x + -(R.ofQ (invSucc Kk) * R.exp x)))
      (R.ofQ (qn (eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)))) * R.exp (-x)) := by
  have hA := exp_absorb (S := S) (Kk := 2 * Kk + 1) hx
  have hκ : R.Le (R.ofQ 0) (R.ofQ (invSucc Kk)) := R.ofQ_le (Q.invSucc_nonneg _)
  -- `κ'·2(eˣ − 1) = κ eˣ − κ ≤ κ eˣ`, `κ' = 1/(2Kk+2)`
  have h2 : R.Le (R.ofQ (invSucc (2 * Kk + 1)) * (R.ofQ (qn 2) * (R.exp x + -R.ofQ 1)))
      (R.ofQ (invSucc Kk) * R.exp x) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp x]
      (e1 := .mul (.const (invSucc (2 * Kk + 1))) (.mul (.const (qn 2)) (.add (.var 0) (.neg (.const 1)))))
      (e2 := .add (.mul (.const (invSucc Kk)) (.var 0)) (.neg (.const (invSucc Kk)))) fun v => crsgam_re1 (v 0) Kk)) ?_
    show R.Le (R.ofQ (invSucc Kk) * R.exp x + -R.ofQ (invSucc Kk)) (R.ofQ (invSucc Kk) * R.exp x)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hκ)) (R.le_of_eqv ?_)
    exact RE.eqvQ [R.ofQ (invSucc Kk) * R.exp x] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      (by decide +kernel)
  have h1 : R.Le (R.ofQ (qn S) * x + -(R.ofQ (invSucc Kk) * R.exp x))
      (R.ofQ (qn S) * x + -(R.ofQ (invSucc (2 * Kk + 1)) * (R.ofQ (qn 2) * (R.exp x + -R.ofQ 1)))) :=
    R.add_le_add (R.le_refl _) (R.neg_le_neg h2)
  have h3 : R.Eqv (R.exp (R.ofQ (qn S) * x + -(R.ofQ (invSucc (2 * Kk + 1)) * (R.ofQ (qn 2) * (R.exp x + -R.ofQ 1)))))
      (R.exp (R.ofQ (qn S) * x) * decF (2 * Kk + 1) x) := R.exp_add _ _
  exact R.le_trans (R.exp_mono h1) (R.le_trans (R.le_of_eqv h3) hA)

/-! ## The ray integrand `e^{vx − λ eˣ}` -/

/-- `Re(v x − λ eˣ) = Re v · x − Re λ · eˣ`. -/
theorem eE_re (v lam : C) (x : R) :
    R.Eqv (eKf v (-lam) (ofR x)).re (v.re * x + -(lam.re * R.exp x)) := by
  have e := cexp_ofR x
  refine R.eqv_trans (RE.eqvQ [v.re, v.im, lam.re, lam.im, x, (cexp (ofR x)).re, (cexp (ofR x)).im]
    (e1 := .add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.const 0))))
      (.add (.mul (.neg (.var 2)) (.var 5)) (.neg (.mul (.neg (.var 3)) (.var 6)))))
    (e2 := .add (.mul (.var 0) (.var 4)) (.neg (.add (.mul (.var 2) (.var 5)) (.neg (.mul (.var 3) (.var 6))))))
    (by decide +kernel)) ?_
  refine R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_trans (R.add_respects
    (R.mul_respects (R.eqv_refl _) e.1) (R.neg_respects (R.mul_respects (R.eqv_refl _) e.2))) ?_))
  exact RE.eqvQ [lam.re, lam.im, R.exp x] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
    (e2 := .mul (.var 0) (.var 2)) (by decide +kernel)

/-- **`‖e^{vx − λeˣ}‖ ≤ 2 e^{Sx − κeˣ}`** for `‖v‖ ≤ S`, `Re λ ≥ κ`, `x ≥ 0`. -/
theorem eE_norm_le {v lam : C} {S Kk : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) {x : R} (hx : R.Le (R.ofQ 0) x) :
    R.Le (n1 (eE v (-lam) x))
      (R.ofQ (qn 2) * R.exp (R.ofQ (qn S) * x + -(R.ofQ (invSucc Kk) * R.exp x))) := by
  refine R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects (eE_re v lam x))) (R.exp_mono ?_)))
  exact R.add_le_add (R.mul_le_mul_right_r (re_le_S hS) hx)
    (R.neg_le_neg (R.mul_le_mul_right_r hlam (R.exp_nonneg _)))

/-- The right decay constant of the ray integrand. -/
abbrev KeE (S Kk : Nat) : Nat := 2 * eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)) * 6

/-- **Right decay**: `‖e^{vx − λeˣ}‖ ≤ KeE (n+1)^{−2}` for `x ≥ n`. -/
theorem crsgam_re2 (v0 : Q) (S Kk : Nat) :
    Q.Eqv ((qn 2) * ((qn (eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)))) * ((qn 6) * (v0)))) ((qn (KeE S Kk)) * (v0)) := by unfold KeE; generalize eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)) = E; pring

theorem eE_rdecay {v lam : C} {S Kk : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) : RDecay (eE v (-lam)) (KeE S Kk) := by
  intro n x hx
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hx
  refine R.le_trans (eE_norm_le hS hlam hx0) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (absorb_kappa S Kk hx0) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (R.le_trans (R.exp_mono (R.neg_le_neg hx)) (exp_neg_n_le n))))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (qn 2)) (.mul (.const (qn (eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)))))
      (.mul (.const (qn 6)) (.var 0))))
    (e2 := .mul (.const (qn (KeE S Kk))) (.var 0)) fun v => crsgam_re2 (v 0) S Kk

/-- `Re v · x ≤ x/(j+1)` for `x ≤ 0`, `Re v ≥ 1/(j+1)`. -/
theorem crsgam_re3 (v0 v1 : Q) (j : Nat) :
    Q.Eqv ((v0) * (v1)) (((invSucc j) * (v1)) + (-(((v0) + (-(invSucc j))) * (-(v1))))) := by pring

theorem re_mul_nonpos {v : C} {j : Nat} (hv : ZStrip j v) {x : R} (hx : R.Le x (R.ofQ 0)) :
    R.Le (v.re * x) (R.ofQ (invSucc j) * x) := by
  have hnx : R.Le (R.ofQ 0) (-x) :=
    R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 0) (e2 := .neg (.const 0)) (by decide +kernel)))
      (R.neg_le_neg hx)
  have hp := R.mul_nonneg (R.sub_nonneg hv) hnx
  refine R.le_trans (R.le_of_eqv (RE.eqv [v.re, x] (e1 := .mul (.var 0) (.var 1))
    (e2 := .add (.mul (.const (invSucc j)) (.var 1)) (.neg (.mul (.add (.var 0) (.neg (.const (invSucc j))))
      (.neg (.var 1))))) fun v => crsgam_re3 (v 0) (v 1) j)) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hp)) (R.le_of_eqv ?_)
  exact RE.eqvQ [R.ofQ (invSucc j) * x] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
    (by decide +kernel)

/-- **Left decay**: `‖e^{vx − λeˣ}‖ ≤ 12(j+1)² (n+1)^{−2}` for `x ≤ −n`, `Re v ≥ 1/(j+1)`, `Re λ ≥ 0`. -/
theorem crsgam_re4  (j n : Nat) :
    Q.Eqv (((invSucc j) * (-(qn n))) + (-(0))) (-(invSucc j * qn n)) := by pring

theorem crsgam_re5 (v0 : Q) (j : Nat) :
    Q.Eqv ((qn 2) * ((qn (6 * (j + 1) * (j + 1))) * (v0))) ((qn (2 * (6 * (j + 1) * (j + 1)))) * (v0)) := by pring

theorem eE_ldecay {v lam : C} {j : Nat} (hv : ZStrip j v) (hlam : R.Le (R.ofQ 0) lam.re) {n : Nat} {x : R}
    (hx : R.Le x (-R.ofQ (qn n))) :
    R.Le (n1 (eE v (-lam) x))
      (R.ofQ (qn (2 * (6 * (j + 1) * (j + 1)))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hn0 : R.Le (R.ofQ 0) (R.ofQ (qn n)) := R.ofQ_le (Q.ofNat_nonneg _)
  have hx0 : R.Le x (R.ofQ 0) :=
    R.le_trans hx (R.le_trans (R.neg_le_neg hn0) (R.le_of_eqv (RE.eqvQ [] (e1 := .neg (.const 0))
      (e2 := .const 0) (by decide +kernel))))
  -- the exponent is `≤ −n/(j+1)`
  have hE : R.Le (v.re * x + -(lam.re * R.exp x)) (-R.ofQ (invSucc j * qn n)) := by
    refine R.le_trans (R.add_le_add (re_mul_nonpos hv hx0)
      (R.neg_le_neg (R.mul_nonneg hlam (R.exp_nonneg _)))) ?_
    refine R.le_trans (R.add_le_add (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hx) (R.le_refl _))
      (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.mul (.const (invSucc j)) (.neg (.const (qn n)))) (.neg (.const 0)))
      (e2 := .neg (.const (invSucc j * qn n))) fun v => crsgam_re4 j n
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects (eE_re v lam x))) (R.le_trans (R.exp_mono hE)
      (exp_neg_lin_le j n)))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (qn 2)) (.mul (.const (qn (6 * (j + 1) * (j + 1)))) (.var 0)))
    (e2 := .mul (.const (qn (2 * (6 * (j + 1) * (j + 1))))) (.var 0)) fun v => crsgam_re5 (v 0) j

/-- The two-sided decay constant. -/
abbrev KeT (j S Kk : Nat) : Nat := KeE S Kk + 2 * (6 * (j + 1) * (j + 1))

/-- **Two-sided decay** of the ray integrand, `Re v ≥ 1/(j+1)`. -/
theorem crsgam_re6 (v0 : Q) (S Kk j : Nat) :
    Q.Eqv (((qn (KeE S Kk)) * (v0)) + ((qn (2 * (6 * (j + 1) * (j + 1)))) * (v0))) ((qn (KeT j S Kk)) * (v0)) := by unfold KeT; generalize KeE S Kk = E; pring

theorem eE_tdecay {v lam : C} {j S Kk : Nat} (hv : ZStrip j v) (hS : R.Le (n1 v) (R.ofQ (qn S)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) : TDecay (eE v (-lam)) (KeT j S Kk) := by
  intro n x hx
  have hr := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  have hlam0 : R.Le (R.ofQ 0) lam.re := R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) hlam
  have split : R.Le (R.ofQ (qn (KeE S Kk)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n +
      R.ofQ (qn (2 * (6 * (j + 1) * (j + 1)))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n)
      (R.ofQ (qn (KeT j S Kk)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .add (.mul (.const (qn (KeE S Kk))) (.var 0)) (.mul (.const (qn (2 * (6 * (j + 1) * (j + 1))))) (.var 0)))
      (e2 := .mul (.const (qn (KeT j S Kk))) (.var 0)) fun v => crsgam_re6 (v 0) S Kk j)
  have p1 := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg (KeE S Kk))) hr
  have p2 := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg (2 * (6 * (j + 1) * (j + 1))))) hr
  refine R.le_cases x (fun hneg => ?_) (fun hpos => ?_)
  · have hab := R.abs_of_nonpos' hneg
    have hxn : R.Le x (-R.ofQ (qn n)) := R.le_trans (R.le_of_eqv (RE.eqvQ [x]
      (e1 := .var 0) (e2 := .neg (.neg (.var 0))) (by decide +kernel)))
      (R.neg_le_neg (R.le_trans hx (R.le_of_eqv hab)))
    exact R.le_trans (eE_ldecay hv hlam0 hxn) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqvQ
      [R.ofQ (qn (2 * (6 * (j + 1) * (j + 1)))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) (by decide +kernel))) (R.add_le_add p1 (R.le_refl _))) split)
  · have hxn : R.Le (R.ofQ (qn n)) x := R.le_trans hx (R.le_of_eqv (R.abs_of_nonneg' hpos))
    exact R.le_trans (eE_rdecay hS hlam n x hxn) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqvQ
      [R.ofQ (qn (KeE S Kk)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) (by decide +kernel))) (R.add_le_add (R.le_refl _) p2)) split)

/-- **Local uniform continuity** of the ray integrand. -/
theorem eE_locuc (v lam : C) : LocUC (eE v (-lam)) (fun A k => ωEU v (-lam) (A + 1) k) := by
  intro A k x y hx hy hxy
  have h := eE_uci' v (-lam) (M := A + 1) (Nat.le_add_left 1 A)
  exact h k x y (R.le_trans hx (mq_cast_le (Nat.le_succ A))) (R.le_trans hy (mq_cast_le (Nat.le_succ A))) hxy

/-- The reflected integrand decays on the right. -/
theorem eE_neg_rdecay {v lam : C} {j Kk : Nat} (hv : ZStrip j v) (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) :
    RDecay (fun u => eE v (-lam) (-u)) (2 * (6 * (j + 1) * (j + 1))) := fun _ _ hu =>
  eE_ldecay hv (R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) hlam) (R.neg_le_neg hu)

/-! ## The two half-line integrals -/

/-- **The ray integral** `T_λ(v) = ∫_0^∞ e^{vx − λeˣ} dx`, `‖v‖ ≤ S`, `Re λ ≥ 1/(Kk+1)`. -/
def Tint (v lam : C) {S Kk : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) : C :=
  HInt (eE v (-lam)) (eE_locuc v lam) (eE_rdecay hS hlam)

/-- **The left integral** `L_λ(v) = ∫_{−∞}^0 e^{vx − λeˣ} dx = ∫_0^∞ e^{−vu − λe^{−u}} du`, `Re v ≥ 1/(j+1)`. -/
def Lneg (v lam : C) {j Kk : Nat} (hv : ZStrip j v) (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) : C :=
  HInt (fun u => eE v (-lam) (-u)) (locuc_neg (eE_locuc v lam)) (eE_neg_rdecay hv hlam)

/-- **`∫_ℝ e^{vx − λeˣ} dx = T_λ(v) + L_λ(v)`.** -/
theorem LInt_eE {v lam : C} {j S Kk : Nat} (hv : ZStrip j v) (hS : R.Le (n1 v) (R.ofQ (qn S)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) :
    Eqv (LInt (eE v (-lam)) (eE_locuc v lam) (eE_tdecay hv hS hlam)) (Tint v lam hS hlam + Lneg v lam hv hlam) :=
  add_respects (HInt_congr _ _ _ _ fun _ => eqv_refl _) (HInt_congr _ _ _ _ fun _ => eqv_refl _)

theorem Tint_resp {v v' lam lam' : C} (ev : Eqv v v') (elam : Eqv lam lam') {S S' Kk Kk' : Nat}
    (hS : R.Le (n1 v) (R.ofQ (qn S))) (hS' : R.Le (n1 v') (R.ofQ (qn S')))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) (hlam' : R.Le (R.ofQ (invSucc Kk')) lam'.re) :
    Eqv (Tint v lam hS hlam) (Tint v' lam' hS' hlam') :=
  HInt_congr _ _ _ _ fun _ => cexp_respects (add_respects (mul_respects ev (eqv_refl _))
    (mul_respects (neg_respects elam) (eqv_refl _)))

/-! ## The fundamental theorem on the half-line -/

theorem ftc_tel_alg (A B : C) : Eqv ((A + -B) + -(-B)) A :=
  CE.eqvQ [A, B] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.neg (.var 1)))) (e2 := .var 0)
    (by decide +kernel) (by decide +kernel)

/-- `(N+2)^{−2} ≤ 1/(k+1)` for `k ≤ N + 1`. -/
theorem rpow2_le_inv {k N : Nat} (h : k ≤ N + 1) :
    R.Le (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) (N + 1)) (R.ofQ (invSucc k)) := by
  have h1 : R.Le (R.ofQ 1) (R.ofQ 1 + R.ofQ (invSucc 0)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.invSucc_nonneg _)))
  refine R.le_trans (R.rpow_anti h1 (N + 1)) (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (Q.invSucc_anti h)))
  exact R.eqv_trans (R.exp_respects (R.neg_respects (one_mulR _))) (R.exp_neg_lnat (N + 1))

/-- **`∫_0^∞ G' = −G(0)`** for a decaying antiderivative `G` with `G' = g` on every `[−M−1, M+1]`. -/
theorem hint_ftc {G g : R → C} {ωG : Nat → Nat → Nat} (hG : ∀ M, HasDerivRM G g (M + 1) (ωG M))
    (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y)) {ω : Nat → Nat → Nat} (hU : LocUC g ω) {K : Nat}
    (hD : RDecay g K) {K' : Nat} (hDG : RDecay G K') : Eqv (HInt g hU hD) (-G (R.ofQ 0)) := by
  show Eqv (dLim (hpiece g hU) (hpiece_bound hU hD)) _
  refine dLim_eqv_of _ (Cn := K') (fun k => k) fun k N hN => ?_
  have e1 := hpiece_dsum hU N
  have e2 := intI_ftc (hU (N + 1)) (hG N) (fun e => hGe _ _ e) (Nat.le_add_left 1 N) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
  have e3 : Eqv (dsum (hpiece g hU) N + -(-G (R.ofQ 0))) (G (R.ofQ (qn (N + 1)))) :=
    eqv_trans (add_respects (eqv_trans e1 e2) (eqv_refl _)) (ftc_tel_alg _ _)
  have hb := hDG (N + 1) (R.ofQ (qn (N + 1))) (R.le_refl _)
  refine R.le_of_eqv_of_le (n1_respects e3) (R.le_trans hb (R.le_trans (R.mul_le_mul_left
    (R.ofQ_le (Q.ofNat_nonneg _)) (rpow2_le_inv (Nat.le_succ_of_le hN))) (R.le_of_eqv ?_)))
  exact R.eqv_symm (ofQ_mul2 _ _)

/-! ## Integration by parts: the asymptotic direction -/

theorem eE_shift_alg (v lam X E : C) :
    Eqv ((v + -ofR (R.ofQ 1)) * X + (-lam) * E + X) (v * X + (-lam) * E) :=
  CE.eqvQ [v, lam, X, E]
    (e1 := .add (.add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (by decide +kernel) (by decide +kernel)

/-- `e^{(v−1)x − λeˣ} · eˣ = e^{vx − λeˣ}`. -/
theorem eE_mul_exp (v lam : C) (x : R) :
    Eqv (eE (v + -ofR (R.ofQ 1)) (-lam) x * cexp (ofR x)) (eE v (-lam) x) :=
  eqv_trans (eqv_symm (cexp_add _ _)) (cexp_respects (eE_shift_alg v lam (ofR x) (cexp (ofR x))))

theorem eE_deriv_alg (F c a E : C) : Eqv (F * (c * ofR (R.ofQ 1) + a * E)) (c * F + a * (F * E)) :=
  CE.eqvQ [F, c, a, E]
    (e1 := .mul (.var 0) (.add (.mul (.var 1) (.ofQ 1)) (.mul (.var 2) (.var 3))))
    (e2 := .add (.mul (.var 1) (.var 0)) (.mul (.var 2) (.mul (.var 0) (.var 3)))) (by decide +kernel) (by decide +kernel)

/-- **The derivative of `F = e^{(v−1)x − λeˣ}`** is `(v−1) F − λ e^{vx − λeˣ}`. -/
theorem eEm_deriv (v lam : C) (M : Nat) :
    HasDerivRM (eE (v + -ofR (R.ofQ 1)) (-lam))
      (fun x => (v + -ofR (R.ofQ 1)) * eE (v + -ofR (R.ofQ 1)) (-lam) x + (-lam) * eE v (-lam) x) M
      (ωEE (v + -ofR (R.ofQ 1)) (-lam) M) :=
  hasDerivRM_congr (eE_hasDerivRM' (v + -ofR (R.ofQ 1)) (-lam) M) fun x =>
    eqv_trans (eE_deriv_alg _ _ _ _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eE_mul_exp v lam x)))

theorem eE_zero_alg (c a : C) : Eqv (c * ofR (R.ofQ 0) + a * ofR (R.ofQ 1)) a :=
  CE.eqvQ [c, a] (e1 := .add (.mul (.var 0) (.ofQ 0)) (.mul (.var 1) (.ofQ 1))) (e2 := .var 1)
    (by decide +kernel) (by decide +kernel)

/-- `e^{c·0 + a·e⁰} = e^a`. -/
theorem eE_at_zero (c a : C) : Eqv (eE c a (R.ofQ 0)) (cexp a) :=
  cexp_respects (eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) cexp_zero)) (eE_zero_alg c a))

theorem rec_alg (c lam A B E : C) (h : Eqv (c * A + (-lam) * B) (-E)) : Eqv (lam * B) (E + c * A) := by
  have e1 : Eqv (lam * B) (-(c * A + (-lam) * B) + c * A) :=
    CE.eqvQ [c, lam, A, B] (e1 := .mul (.var 1) (.var 3))
      (e2 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3)))) (.mul (.var 0) (.var 2)))
      (by decide +kernel) (by decide +kernel)
  have e2 : Eqv (-(-E) + c * A) (E + c * A) :=
    CE.eqvQ [c, A, E] (e1 := .add (.neg (.neg (.var 2))) (.mul (.var 0) (.var 1)))
      (e2 := .add (.var 2) (.mul (.var 0) (.var 1))) (by decide +kernel) (by decide +kernel)
  exact eqv_trans e1 (eqv_trans (add_respects (neg_respects h) (eqv_refl _)) e2)

/-- **`λ T_λ(v) = e^{−λ} + (v − 1) T_λ(v − 1)`.** -/
theorem Tint_rec {v lam : C} {S S1 Kk : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S)))
    (hS1 : R.Le (n1 (v + -ofR (R.ofQ 1))) (R.ofQ (qn S1))) (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) :
    Eqv (lam * Tint v lam hS hlam) (cexp (-lam) + (v + -ofR (R.ofQ 1)) * Tint (v + -ofR (R.ofQ 1)) lam hS1 hlam) := by
  have hU1 := locuc_cmul (v + -ofR (R.ofQ 1)) (eE_locuc (v + -ofR (R.ofQ 1)) lam)
  have hD1 := rdecay_cmul' (v + -ofR (R.ofQ 1)) (eE_rdecay hS1 hlam)
  have hU2 := locuc_cmul (-lam) (eE_locuc v lam)
  have hD2 := rdecay_cmul' (-lam) (eE_rdecay hS hlam)
  have hUg := locuc_add hU1 hU2
  have hDg := rdecay_add hD1 hD2
  have hF := hint_ftc (fun M => eEm_deriv v lam (M + 1)) (fun x y e => eE_resp _ _ x y e) hUg hDg (eE_rdecay hS1 hlam)
  have hsplit := HInt_add hU1 hD1 hU2 hD2 hUg hDg
  have hc1 := HInt_cmul (v + -ofR (R.ofQ 1)) (eE_locuc (v + -ofR (R.ofQ 1)) lam) (eE_rdecay hS1 hlam) hU1 hD1
  have hc2 := HInt_cmul (-lam) (eE_locuc v lam) (eE_rdecay hS hlam) hU2 hD2
  have h0 := eE_at_zero (v + -ofR (R.ofQ 1)) (-lam)
  refine rec_alg _ _ _ _ _ ?_
  exact eqv_trans (eqv_symm (eqv_trans hsplit (add_respects hc1 hc2))) (eqv_trans hF (neg_respects h0))

/-! ## Integration by parts: Kummer's direction -/

theorem negarg_alg (G : C) (h : R) : Eqv (-G * ofR h) (G * ofR (-h)) :=
  ⟨RE.eqvQ [G.re, G.im, h] (e1 := .add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.neg (.var 1)) (.const 0))))
      (e2 := .add (.mul (.var 0) (.neg (.var 2))) (.neg (.mul (.var 1) (.const 0)))) (by decide +kernel),
   RE.eqvQ [G.re, G.im, h] (e1 := .add (.mul (.neg (.var 0)) (.const 0)) (.mul (.neg (.var 1)) (.var 2)))
      (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.neg (.var 2)))) (by decide +kernel)⟩

/-- **The chain rule with `x ↦ −x`.** -/
theorem hasDerivRM_negarg {G g : R → C} {M : Nat} {ω : Nat → Nat} (h : HasDerivRM G g M ω)
    (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y)) :
    HasDerivRM (fun x => G (-x)) (fun x => -g (-x)) M ω := by
  intro k x hh hx hhM hs
  have e := h k (-x) (-hh) (R.le_of_eqv_of_le (R.abs_neg_eqv x) hx) (R.le_of_eqv_of_le (R.abs_neg_eqv hh) hhM)
    (R.le_of_eqv_of_le (R.abs_neg_eqv hh) hs)
  have en : R.Eqv (-(x + hh)) (-x + -hh) := RE.eqvQ [x, hh] (e1 := .neg (.add (.var 0) (.var 1)))
    (e2 := .add (.neg (.var 0)) (.neg (.var 1))) (by decide +kernel)
  refine R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (hGe _ _ en) (eqv_refl _))
    (neg_respects (negarg_alg _ _)))) (R.le_of_le_of_eqv e ?_)
  exact R.mul_respects (R.eqv_refl _) (R.abs_neg_eqv hh)

theorem eE_shift1_alg (v lam X E : C) :
    Eqv (v * X + (-lam) * E + X) ((v + ofR (R.ofQ 1)) * X + (-lam) * E) :=
  CE.eqvQ [v, lam, X, E]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.var 2))
    (e2 := .add (.mul (.add (.var 0) (.ofQ 1)) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (by decide +kernel) (by decide +kernel)

/-- `e^{vx − λeˣ} · eˣ = e^{(v+1)x − λeˣ}`. -/
theorem eE_mul_exp1 (v lam : C) (x : R) :
    Eqv (eE v (-lam) x * cexp (ofR x)) (eE (v + ofR (R.ofQ 1)) (-lam) x) :=
  eqv_trans (eqv_symm (cexp_add _ _)) (cexp_respects (eE_shift1_alg v lam (ofR x) (cexp (ofR x))))

theorem negderiv_alg (c F a P : C) : Eqv (-(c * F + a * P)) ((-c) * F + (-a) * P) :=
  CE.eqvQ [c, F, a, P] (e1 := .neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))
    (e2 := .add (.mul (.neg (.var 0)) (.var 1)) (.mul (.neg (.var 2)) (.var 3))) (by decide +kernel) (by decide +kernel)

/-- **The derivative of `u ↦ e^{−vu − λe^{−u}}`** is `−v e^{−vu − λe^{−u}} + λ e^{−(v+1)u − λe^{−u}}`. -/
theorem eEn_deriv (v lam : C) (M : Nat) :
    HasDerivRM (fun u => eE v (-lam) (-u))
      (fun u => (-v) * eE v (-lam) (-u) + (-(-lam)) * eE (v + ofR (R.ofQ 1)) (-lam) (-u)) M (ωEE v (-lam) M) :=
  hasDerivRM_congr (hasDerivRM_negarg (eE_hasDerivRM' v (-lam) M) fun x y e => eE_resp _ _ x y e) fun u =>
    eqv_trans (neg_respects (eqv_trans (eE_deriv_alg _ _ _ _)
      (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eE_mul_exp1 v lam (-u)))))) (negderiv_alg _ _ _ _)

theorem negzero_eqv : R.Eqv (-R.ofQ 0) (R.ofQ 0) :=
  RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel)

theorem recL_alg (v lam A B E : C) (h : Eqv ((-v) * A + (-(-lam)) * B) (-E)) : Eqv (v * A) (E + lam * B) := by
  have e1 : Eqv (v * A) (-((-v) * A + (-(-lam)) * B) + lam * B) :=
    CE.eqvQ [v, lam, A, B] (e1 := .mul (.var 0) (.var 2))
      (e2 := .add (.neg (.add (.mul (.neg (.var 0)) (.var 2)) (.mul (.neg (.neg (.var 1))) (.var 3)))) (.mul (.var 1) (.var 3)))
      (by decide +kernel) (by decide +kernel)
  have e2 : Eqv (-(-E) + lam * B) (E + lam * B) :=
    CE.eqvQ [lam, B, E] (e1 := .add (.neg (.neg (.var 2))) (.mul (.var 0) (.var 1)))
      (e2 := .add (.var 2) (.mul (.var 0) (.var 1))) (by decide +kernel) (by decide +kernel)
  exact eqv_trans e1 (eqv_trans (add_respects (neg_respects h) (eqv_refl _)) e2)

/-- **`v L_λ(v) = e^{−λ} + λ L_λ(v + 1)`.** -/
theorem Lneg_rec {v lam : C} {j Kk : Nat} (hv : ZStrip j v) (hv1 : ZStrip j (v + ofR (R.ofQ 1)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) :
    Eqv (v * Lneg v lam hv hlam) (cexp (-lam) + lam * Lneg (v + ofR (R.ofQ 1)) lam hv1 hlam) := by
  have hU1 := locuc_cmul (-v) (locuc_neg (eE_locuc v lam))
  have hD1 := rdecay_cmul' (-v) (eE_neg_rdecay hv hlam)
  have hU2 := locuc_cmul (-(-lam)) (locuc_neg (eE_locuc (v + ofR (R.ofQ 1)) lam))
  have hD2 := rdecay_cmul' (-(-lam)) (eE_neg_rdecay hv1 hlam)
  have hUg := locuc_add hU1 hU2
  have hDg := rdecay_add hD1 hD2
  have hF := hint_ftc (fun M => eEn_deriv v lam (M + 1))
    (fun x y e => eE_resp _ _ (-x) (-y) (R.neg_respects e)) hUg hDg (eE_neg_rdecay hv hlam)
  have hsplit := HInt_add hU1 hD1 hU2 hD2 hUg hDg
  have hc1 := HInt_cmul (-v) (locuc_neg (eE_locuc v lam)) (eE_neg_rdecay hv hlam) hU1 hD1
  have hc2 := HInt_cmul (-(-lam)) (locuc_neg (eE_locuc (v + ofR (R.ofQ 1)) lam)) (eE_neg_rdecay hv1 hlam) hU2 hD2
  have h0 : Eqv (eE v (-lam) (-R.ofQ 0)) (cexp (-lam)) :=
    eqv_trans (eE_resp _ _ _ _ negzero_eqv) (eE_at_zero v (-lam))
  refine recL_alg _ _ _ _ _ ?_
  exact eqv_trans (eqv_symm (eqv_trans hsplit (add_respects hc1 hc2))) (eqv_trans hF (neg_respects h0))

/-! ## Crude remainder bounds -/

/-- **`‖T_λ(v)‖ ≤ 48 e^{−Re λ}`** for `Re v ≤ −1`. -/
theorem crsgam_re7 (v0 : Q) :
    Q.Eqv (((qn 12) * (v0)) * (qn 4)) ((qn 48) * (v0)) := by pring

theorem crsgam_re8 (v0 v1 : Q) :
    Q.Eqv ((qn 2) * (((qn 6) * (v0)) * (v1))) (((qn 12) * (v1)) * (v0)) := by pring

theorem Tint_bd {v lam : C} {S Kk : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) (hv : R.Le v.re (-R.ofQ 1)) :
    R.Le (n1 (Tint v lam hS hlam)) (R.ofQ (qn 48) * R.exp (-lam.re)) := by
  have hlam0 : R.Le (R.ofQ 0) lam.re := R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) hlam
  have hc : R.Le (R.ofQ 0) (R.ofQ (qn 12) * R.exp (-lam.re)) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)
  refine R.le_trans (HInt_le _ _ hc fun n u hu => ?_) (R.le_of_eqv (RE.eqv [R.exp (-lam.re)]
    (e1 := .mul (.mul (.const (qn 12)) (.var 0)) (.const (qn 4))) (e2 := .mul (.const (qn 48)) (.var 0))
    fun v => crsgam_re7 (v 0)))
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu
  -- the exponent: `Re v · u − Re λ · eᵘ ≤ −u − Re λ`
  have hE : R.Le (v.re * u + -(lam.re * R.exp u)) (-u + -lam.re) := by
    refine R.add_le_add (R.le_trans (R.mul_le_mul_right_r hv hu0) (R.le_of_eqv (RE.eqvQ [u]
      (e1 := .mul (.neg (.const 1)) (.var 0)) (e2 := .neg (.var 0)) (by decide +kernel)))) (R.neg_le_neg ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqvQ [lam.re] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      (by decide +kernel))) (R.mul_le_mul_left hlam0 (exp_ge_one hu0))
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects (eE_re v lam u))) (R.le_trans (R.exp_mono hE)
      (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (R.mul_le_mul_right_r (R.le_trans (R.exp_mono (R.neg_le_neg hu))
        (exp_neg_n_le n)) (R.exp_nonneg _)))))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n, R.exp (-lam.re)]
    (e1 := .mul (.const (qn 2)) (.mul (.mul (.const (qn 6)) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.const (qn 12)) (.var 1)) (.var 0)) fun v => crsgam_re8 (v 0) (v 1)

/-- **`‖L_λ(v)‖ ≤ 48`** for `Re v ≥ 1`. -/
theorem crsgam_re9  :
    Q.Eqv ((qn 12) * (qn 4)) (qn 48) := by pring

theorem crsgam_re10 (v0 : Q) :
    Q.Eqv ((qn 2) * ((qn 6) * (v0))) ((qn 12) * (v0)) := by pring

theorem Lneg_bd {v lam : C} {j Kk : Nat} (hv : ZStrip j v) (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re)
    (hv1 : R.Le (R.ofQ 1) v.re) : R.Le (n1 (Lneg v lam hv hlam)) (R.ofQ (qn 48)) := by
  have hlam0 : R.Le (R.ofQ 0) lam.re := R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) hlam
  have hc : R.Le (R.ofQ 0) (R.ofQ (qn 12)) := R.ofQ_le (Q.ofNat_nonneg _)
  refine R.le_trans (HInt_le _ _ hc fun n u hu => ?_) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (qn 12)) (.const (qn 4))) (e2 := .const (qn 48)) fun v => crsgam_re9 ))
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu
  -- the exponent: `Re v · (−u) − Re λ · e^{−u} ≤ −u`
  have hE : R.Le (v.re * -u + -(lam.re * R.exp (-u))) (-u) := by
    have h1 : R.Le u (v.re * u) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm (one_mulR u))) (R.mul_le_mul_right_r hv1 hu0)
    refine R.le_trans (R.add_le_add (R.le_of_eqv (RE.eqvQ [v.re, u] (e1 := .mul (.var 0) (.neg (.var 1)))
      (e2 := .neg (.mul (.var 0) (.var 1))) (by decide +kernel))) (R.neg_le_neg (R.mul_nonneg hlam0 (R.exp_nonneg _)))) ?_
    refine R.le_trans (R.add_le_add (R.neg_le_neg h1) (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqvQ [u] (e1 := .add (.neg (.var 0)) (.neg (.const 0))) (e2 := .neg (.var 0)) (by decide +kernel)
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects (eE_re v lam (-u)))) (R.le_trans (R.exp_mono hE)
      (R.le_trans (R.exp_mono (R.neg_le_neg hu)) (exp_neg_n_le n))))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (qn 2)) (.mul (.const (qn 6)) (.var 0)))
    (e2 := .mul (.const (qn 12)) (.var 0)) fun v => crsgam_re10 (v 0)

end C

end TDLean.PureReal
