/-
  TDLean.Constructive.CxIBP -- **D1 (Selberg): oscillatory integrals by parts**.

  For the exponent `K(w) = c w + a eʷ` the function `E(x) = exp K(x)` has `E′ = E·(c + a eˣ)`
  along the reals (`Cx.eE_hasDerivRM`, chain rule + `HasDerivOn.line`).  With `c = −½`, `a = −z`,
  `E·eˣ = f := exp(½x − z eˣ) = e^{x/2}e^{−zeˣ}`, so `E′ = −½E − z f` and the FTC gives
  **`z ∫ₐᵇ f = −½∫ₐᵇ E − (E(b) − E(a))`** (`Cx.ibp_eq`).  For `Re z ≥ 0`, `0 ≤ a ≤ b`:
  `‖E‖ ≤ 2` there, hence **`‖z ∫ₐᵇ f‖ ≤ 4 + 2(b − a)`** (`Cx.ibp_bd`).
  Division by `z` without square roots: `|Im w|·‖I‖ ≤ 2‖wI‖` (`Cx.im_mul_le`, via `w̄(wI) = |w|²I`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxKern3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The exponent `c w + a eʷ`. -/
abbrev eKf (c a w : Cx) : Cx := c * w + a * exp w

/-- Its derivative `c·1 + a eʷ`. -/
abbrev eKdv (c a w : Cx) : Cx := c * ofR (R.ofQ 1) + a * exp w

/-- `E(x) = exp(c x + a eˣ)` along the reals. -/
abbrev eE (c a : Cx) (x : R) : Cx := exp (eKf c a (ofR x))

theorem eKf_resp (c a : Cx) {w w' : Cx} (e : Eqv w w') : Eqv (eKf c a w) (eKf c a w') :=
  add_respects (mul_respects (eqv_refl c) e) (mul_respects (eqv_refl a) (exp_respects e))

theorem eE_resp (c a : Cx) (x y : R) (e : R.Eqv x y) : Eqv (eE c a x) (eE c a y) :=
  exp_respects (eKf_resp c a (ofR_respects' e))

/-- Ball bound for the exponent. -/
abbrev eMF (c a : Cx) (M : Nat) : Nat := cxM c * M + cxM a * cxB M + 1

/-- Common bound for `exp` on the image and for `K′`. -/
abbrev eBd (c a : Cx) (M : Nat) : Nat := cxB (eMF c a M) + (cxM c + cxM a * cxB M)

theorem mq_add_mul (p q r s : Nat) :
    R.Eqv (R.ofQ (mq p) * R.ofQ (mq q) + R.ofQ (mq r) * R.ofQ (mq s)) (R.ofQ (mq (p * q + r * s))) :=
  RE.eqv [] (e1 := .add (.mul (.const (mq p)) (.const (mq q))) (.mul (.const (mq r)) (.const (mq s))))
    (e2 := .const (mq (p * q + r * s))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem eKf_bd (c a : Cx) {M : Nat} {w : Cx} (hw : R.Le (norm w) (R.ofQ (mq M))) :
    R.Le (norm (eKf c a w)) (R.ofQ (mq (eMF c a M))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.mul_le_mul_ofQ (ofInt_nonneg _) hw))
    (R.le_trans (norm_mul_le_of (norm_le_cxM a)) (R.mul_le_mul_ofQ (ofInt_nonneg _) (Cx.norm_exp_le hw))))
    (R.le_trans (R.le_of_eqv (mq_add_mul _ _ _ _)) (R.le_mq_up (R.le_refl _) (Nat.le_succ _))))

theorem eKd_bd (c a : Cx) {M : Nat} {w : Cx} (hw : R.Le (norm w) (R.ofQ (mq M))) :
    R.Le (norm (eKdv c a w)) (R.ofQ (mq (eBd c a M))) := by
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_of_eqv norm_ofR_one)))
    (R.le_trans (norm_mul_le_of (norm_le_cxM a)) (R.mul_le_mul_ofQ (ofInt_nonneg _) (Cx.norm_exp_le hw)))) ?_)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_mq_up (R.le_refl _) (Nat.le_add_left (cxM c + cxM a * cxB M) (cxB (eMF c a M))))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (cxM c))) (.const 1)) (.mul (.const (mq (cxM a))) (.const (mq (cxB M)))))
    (e2 := .const (mq (cxM c + cxM a * cxB M))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **`(exp(c x + a eˣ))′ = exp(c x + a eˣ)·(c + a eˣ)`** along `[−M, M]`. -/
theorem eE_hasDerivRM (c a : Cx) (M : Nat) :
    ∃ ω, HasDerivRM (eE c a) (fun x => eE c a x * eKdv c a (ofR x)) M ω := by
  have hK := HasDerivOn.add (HasDerivOn.const_mul c (norm_le_cxM c) (HasDerivOn.id M (fun _ => 0)))
    (HasDerivOn.const_mul a (norm_le_cxM a) (Cx.exp_hasDeriv M))
  have hC := HasDerivOn.comp (F := exp) (G := exp) (K := eKf c a) (GK := eKdv c a) (B := eBd c a M)
    (Cx.exp_hasDeriv (eMF c a M)) hK (fun h => exp_respects h) (fun z hz => eKf_bd c a hz)
    (fun y hy => R.le_mq_up (Cx.norm_exp_le hy) (Nat.le_add_right _ _)) (fun z hz => eKd_bd c a hz) (Nat.le_add_left 1 _)
  exact ⟨_, fun k x h hx hh hs => hC.line (fun e => exp_respects (eKf_resp c a e)) ofR_add norm_ofR k x h hx hh hs⟩

theorem nofR_le {x : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M))) : R.Le (norm (ofR x)) (R.ofQ (mq M)) :=
  R.le_of_eqv_of_le (norm_ofR x) hx

/-- `E` is uniformly continuous on `[−M, M]`. -/
theorem eE_uci (c a : Cx) {M : Nat} (hM : 1 ≤ M) : ∃ ω, UCI (eE c a) M ω := by
  obtain ⟨ω, hD⟩ := eE_hasDerivRM c a M
  exact ⟨_, uci_of_derivRM hM hD (Bg := cxB (eMF c a M) * eBd c a M) (fun x hx =>
    R.le_trans (norm_mul_le_of (Cx.norm_exp_le (eKf_bd c a (nofR_le hx))))
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (eKd_bd c a (nofR_le hx)))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (cxB (eMF c a M)))) (.const (mq (eBd c a M))))
          (e2 := .const (mq (cxB (eMF c a M) * eBd c a M))) fun _ => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))))
    (eE_resp c a)⟩

/-! ## The identity -/

/-- `−½`. -/
abbrev cmh : Cx := ofR (R.ofQ (-(invSucc 1)))

/-- `½`. -/
abbrev cph : Cx := ofR (R.ofQ (invSucc 1))

theorem eKd_alg (E c a X : Cx) : Eqv (E * (c * ofR (R.ofQ 1) + a * X)) (c * E + a * (E * X)) :=
  ⟨RE.eqv [E.re, E.im, c.re, c.im, a.re, a.im, X.re, X.im]
    (e1 := .add (.mul (.var 0) (.add (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0))))
        (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))
      (.neg (.mul (.var 1) (.add (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1)))
        (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
    (e2 := .add (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1))))
      (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))))
        (.neg (.mul (.var 5) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))))))
    fun _ => by qringc,
   RE.eqv [E.re, E.im, c.re, c.im, a.re, a.im, X.re, X.im]
    (e1 := .add (.mul (.var 0) (.add (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1)))
        (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))
      (.mul (.var 1) (.add (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0))))
        (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := .add (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))
      (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))))
        (.mul (.var 5) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))))))
    fun _ => by qringc⟩

theorem eKf_shift (a : Cx) (x : R) : Eqv (eKf cmh a (ofR x) + ofR x) (eKf cph a (ofR x)) :=
  ⟨RE.eqv [x, (a * exp (ofR x)).re] (e1 := .add (.add (.add (.mul (.const (-(invSucc 1))) (.var 0))
      (.neg (.mul (.const 0) (.const 0)))) (.var 1)) (.var 0))
    (e2 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (.var 1))
    fun _ => by simp only [RE.ev]; qeqA,
   RE.eqv [x, (a * exp (ofR x)).im] (e1 := .add (.add (.add (.mul (.const (-(invSucc 1))) (.const 0))
      (.mul (.const 0) (.var 0))) (.var 1)) (.const 0))
    (e2 := .add (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.var 0))) (.var 1))
    fun _ => by simp only [RE.ev]; qeqA⟩

/-- `E′ = −½E + a f` with `f = exp(½x + a eˣ)`. -/
theorem eE_deriv_eqv (a : Cx) (x : R) :
    Eqv (eE cmh a x * eKdv cmh a (ofR x)) (cmh * eE cmh a x + a * eE cph a x) :=
  eqv_trans (eKd_alg _ _ _ _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eKf_shift a x)))))

/-- **Integration by parts**: `z ∫ₐᵇ e^{x/2}e^{−zeˣ} = −½∫ₐᵇ E − (E(b) − E(a))`. -/
theorem ibp_eq (z : Cx) {M : Nat} (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    {ω0 ω1 : Nat → Nat} (h0 : UCI (eE cmh (-z)) M ω0) (h1 : UCI (eE cph (-z)) M ω1) :
    Eqv (z * intI (eE cph (-z)) h1 ha hb)
      (cmh * intI (eE cmh (-z)) h0 ha hb + -(eE cmh (-z) (R.ofQ b) + -eE cmh (-z) (R.ofQ a))) := by
  obtain ⟨ωD, hD⟩ := eE_hasDerivRM cmh (-z) M
  have u0 := uci_cmul cmh h0
  have u1 := uci_cmul (-z) h1
  have uS := uci_add u0 u1
  have uD : UCI (fun x => eE cmh (-z) x * eKdv cmh (-z) (ofR x)) M _ :=
    uci_congr uS (fun x => eqv_symm (eE_deriv_eqv (-z) x))
  have F := intI_ftc uD hD (eE_resp cmh (-z)) hM ha hb
  have L : Eqv (intI _ uD ha hb) (cmh * intI _ h0 ha hb + -z * intI _ h1 ha hb) :=
    eqv_trans (intI_congr uD uS ha hb ha hb (fun x => eE_deriv_eqv (-z) x))
      (eqv_trans (intI_add u0 u1 uS ha hb) (add_respects (intI_cmul cmh h0 u0 ha hb) (intI_cmul (-z) h1 u1 ha hb)))
  have e := eqv_trans (eqv_symm L) F
  generalize intI (eE cph (-z)) h1 ha hb = I1 at e ⊢
  generalize cmh * intI (eE cmh (-z)) h0 ha hb = J at e ⊢
  generalize eE cmh (-z) (R.ofQ b) + -eE cmh (-z) (R.ofQ a) = D at e ⊢
  -- `J + (−z) I₁ = D ⇒ z I₁ = J − D`
  refine eqv_trans ?_ (add_respects (eqv_refl J) (neg_respects e))
  exact ⟨RE.eqv [z.re, z.im, I1.re, I1.im, J.re]
      (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (e2 := .add (.var 4) (.neg (.add (.var 4) (.add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 3)))))))
      fun _ => by qring,
    RE.eqv [z.re, z.im, I1.re, I1.im, J.im]
      (e1 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (e2 := .add (.var 4) (.neg (.add (.var 4) (.add (.mul (.neg (.var 0)) (.var 3)) (.mul (.neg (.var 1)) (.var 2))))))
      fun _ => by qring⟩

/-! ## The bound -/

theorem eE_cmh_re (z : Cx) (x : R) :
    R.Eqv (eKf cmh (-z) (ofR x)).re (-(R.ofQ (invSucc 1) * x + z.re * R.exp x)) := by
  have e : Eqv (eKf cmh (-z) (ofR x)) (cmh * ofR x + -z * ofR (R.exp x)) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) (exp_ofR x))
  refine R.eqv_trans e.1 ?_
  exact RE.eqv [x, z.re, z.im, R.exp x]
    (e1 := .add (.add (.mul (.const (-(invSucc 1))) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
      (.add (.mul (.neg (.var 1)) (.var 3)) (.neg (.mul (.neg (.var 2)) (.const 0)))))
    (e2 := .neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.var 1) (.var 3)))) fun _ => by
      simp only [RE.ev]; qeqA

/-- `‖E(x)‖ ≤ 2` for `x ≥ 0`, `Re z ≥ 0`. -/
theorem eE_cmh_norm {z : Cx} (hz : R.Le (R.ofQ 0) z.re) {x : R} (hx : R.Le (R.ofQ 0) x) :
    R.Le (norm (eE cmh (-z) x)) (R.ofQ (mq 2)) := by
  have hP : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * x + z.re * R.exp x) :=
    R.add_nonneg' (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hx) (R.mul_nonneg hz (R.exp_nonneg x))
  have hre : R.Le (eKf cmh (-z) (ofR x)).re (R.ofQ 0) :=
    R.le_trans (R.le_of_eqv (eE_cmh_re z x)) (R.le_trans (R.neg_le_neg hP)
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | (unfold Q.Eqv mq ofInt; decide) | qeqA)))
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg 2)
    (R.le_trans (R.exp_mono hre) (R.le_of_eqv R.exp_zero))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun _ => by simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | (unfold Q.Eqv mq ofInt; decide) | qeqA

theorem norm_cmh : R.Le (norm cmh) (R.ofQ (invSucc 1)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.eqv_trans (rabs_ofQ _) (R.ofQ_eqv (by unfold Q.Eqv invSucc; decide))))

/-- **`‖z ∫ₐᵇ e^{x/2}e^{−zeˣ}‖ ≤ 4 + 2(b − a)`** for `Re z ≥ 0`, `0 ≤ a ≤ b`. -/
theorem ibp_bd {z : Cx} (hz : R.Le (R.ofQ 0) z.re) {M : Nat} (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (ha0 : Q.Le 0 a) (hab : Q.Le a b) {ω1 : Nat → Nat} (h1 : UCI (eE cph (-z)) M ω1) :
    R.Le (norm (z * intI (eE cph (-z)) h1 ha hb)) (R.ofQ (mq 4) + R.ofQ (mq 2) * R.ofQ (Q.abs (b - a))) := by
  obtain ⟨ω0, h0⟩ := eE_uci cmh (-z) hM
  have hpos : ∀ y, R.Le (R.ofQ a) y → R.Le (R.ofQ 0) y := fun y hy => R.le_trans (R.ofQ_le ha0) hy
  have hI := intI_bound_on h0 ha hb hab (mq_nn 2) (fun y hy _ => eE_cmh_norm hz (hpos y hy))
  have hEb := eE_cmh_norm hz (hpos _ (R.ofQ_le hab))
  have hEa := eE_cmh_norm hz (hpos _ (R.le_refl _))
  refine R.le_of_eqv_of_le (norm_respects (ibp_eq z hM ha hb h0 h1)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg norm_cmh (norm_nonneg _)))
      (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _)
        (R.le_of_eqv_of_le (norm_neg _) (R.le_refl _)))))) ?_))
  have hn := norm_nonneg (intI (eE cmh (-z)) h0 ha hb)
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hI) (R.add_le_add hEb hEa)) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (Q.abs (b - a))]
    (e1 := .add (.mul (.const (invSucc 1)) (.add (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 0))))
      (.add (.const (mq 2)) (.const (mq 2))))
    (e2 := .add (.const (mq 4)) (.mul (.const (mq 2)) (.var 0))) fun _ => by simp only [RE.ev]; qeqA

/-! ## Dividing by `z` -/

theorem conj_mul_alg (w I : Cx) : Eqv (conj w * (w * I)) (ofR (w.re * w.re + w.im * w.im) * I) :=
  ⟨RE.eqv [w.re, w.im, I.re, I.im]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (.neg (.mul (.neg (.var 1)) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))
    (e2 := .add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 2)) (.neg (.mul (.const 0) (.var 3))))
    fun _ => by qringc,
   RE.eqv [w.re, w.im, I.re, I.im]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
      (.mul (.neg (.var 1)) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))
    (e2 := .add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 3)) (.mul (.const 0) (.var 2)))
    fun _ => by qringc⟩

theorem rabs_sq_eqv (x : R) : R.Eqv (x * x) (R.abs x * R.abs x) :=
  R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg _))) (R.abs_mul_eqv _ _)

/-- `‖w‖·|Im w| ≤ 2|w|²`. -/
theorem norm_im_le (w : Cx) :
    R.Le (norm w * R.abs w.im) (R.ofQ (mq 2) * (w.re * w.re + w.im * w.im)) := by
  show R.Le ((R.abs w.re + R.abs w.im) * R.abs w.im) _
  refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
    (R.add_respects (R.eqv_symm (rabs_sq_eqv w.re)) (R.eqv_symm (rabs_sq_eqv w.im)))))
  generalize R.abs w.re = p; generalize R.abs w.im = q
  have hN : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * ((p + -q) * (p + -q)) + (p * p + R.ofQ (invSucc 1) * (p * p + q * q))) :=
    R.add_nonneg' (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.mul_self_nonneg _))
      (R.add_nonneg' (R.mul_self_nonneg p) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1))
        (R.add_nonneg' (R.mul_self_nonneg p) (R.mul_self_nonneg q))))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl ((p + q) * q)) hN) (R.le_of_eqv ?_))
  · exact RE.eqv [p, q] (e1 := .mul (.add (.var 0) (.var 1)) (.var 1))
      (e2 := .add (.mul (.add (.var 0) (.var 1)) (.var 1)) (.const 0)) fun _ => by simp only [RE.ev]; qeqA
  · exact RE.eqv [p, q]
      (e1 := .add (.mul (.add (.var 0) (.var 1)) (.var 1)) (.add (.mul (.const (invSucc 1))
        (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))))
        (.add (.mul (.var 0) (.var 0)) (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))))
      (e2 := .mul (.const (mq 2)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
      fun _ => by simp only [RE.ev]; qeqA

/-- **`|Im w|·‖I‖ ≤ 2‖w I‖`** (for `Im w` bounded below; no square roots). -/
theorem im_mul_le {w I : Cx} {c : Nat} (hw : R.Le (R.ofQ (invSucc c)) (w.im * w.im)) :
    R.Le (R.abs w.im * norm I) (R.ofQ (mq 2) * norm (w * I)) := by
  have hP0 : R.Le (R.ofQ 0) (w.re * w.re + w.im * w.im) := R.add_nonneg' (R.mul_self_nonneg _) (R.mul_self_nonneg _)
  have hPc : R.Le (R.ofQ (invSucc c)) (w.re * w.re + w.im * w.im) :=
    R.le_trans hw (R.le_trans (R.le_of_eqv (RE.eqv [w.im * w.im] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
      fun _ => by simp only [RE.ev]; qeqA)) (R.add_le_add (R.mul_self_nonneg w.re) (R.le_refl _)))
  have h1 : R.Le ((w.re * w.re + w.im * w.im) * norm I) (norm w * norm (w * I)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects (conj_mul_alg w I))
      (R.eqv_trans (norm_ofR_mul _ I) (R.mul_respects (R.abs_of_nonneg hP0) (R.eqv_refl _))))))
      (R.le_trans (norm_mul_le _ _) (R.le_of_eqv (R.mul_respects (norm_conj w) (R.eqv_refl _))))
  have h2 := norm_im_le w
  have ha := R.abs_nonneg w.im
  have hn := norm_nonneg (w * I)
  refine R.le_cancel hPc ?_
  generalize w.re * w.re + w.im * w.im = P at hP0 hPc h1 h2
  generalize norm (w * I) = Y at h1 hn ⊢
  generalize norm w = Nw at h1 h2
  generalize R.abs w.im = a at h2 ha ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [P, a, norm I] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun _ => by simp only [RE.ev]; qeqA))
    (R.le_trans (R.mul_le_mul_left' ha h1) (R.le_trans (R.le_of_eqv (RE.eqv [a, Nw, Y]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2))
      fun _ => by simp only [RE.ev]; qeqA)) (R.le_trans (R.mul_le_mul_nonneg h2 hn) (R.le_of_eqv ?_))))
  exact RE.eqv [P, Y] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.var 1))
    (e2 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1))) fun _ => by simp only [RE.ev]; qeqA

end Cx

end TDLean.Constructive
