/-
  TDLean.Constructive.CxJgMom -- **W1076: the moment recursion for one theta term** (move 15, P1).

  For `A ≥ 1` (real) and `c ∈ ℂ` put `μ_k(c) = ∫₀^∞ uᵏ e^{cu − Aeᵘ} du` (`Cx.jmu`, integrand `Cx.jmF`).
  The fundamental theorem of calculus on the half line, applied to `G(u) = u^{k+1} e^{cu − Aeᵘ}` (`G(0) = 0`, `G`
  decays), gives

      **`A·μ_{k+1}(c+1) = (k+1)·μ_k(c) + c·μ_{k+1}(c)`**   (`Cx.jm_rec`),

  with the product rule along the reals proved here (`Cx.jm_derRM_mul`) and `Cx.jm_ftc` (the half-line FTC with
  existential moduli). Three instances combine to (`Cx.jm_comb`, `c₀ = 1/4`, `c₁ = c₀ + 1`, `c₂ = c₁ + 1`)

      **`(j+2)(j+1)·μ_j(c₀) − μ_{j+2}(c₀)/16 = A·(A·μ_{j+2}(c₂)) − (3/2)·(A·μ_{j+2}(c₁))`**,

  whose right side is the integral of `u^{j+2} e^{u/4 − Aeᵘ}·Aeᵘ(Aeᵘ − 3/2)`, nonnegative when `A ≥ 2`.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgPos0
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The product rule along the reals -/

/-- **The product rule** for `HasDerivRM`: `(F₁ F₂)' = G₁ F₂ + F₁ G₂`. -/
theorem jm_derRM_mul {F1 G1 F2 G2 : R → Cx} {M B : Nat} {ω1 ω2 : Nat → Nat}
    (h1 : HasDerivRM F1 G1 M ω1) (h2 : HasDerivRM F2 G2 M ω2)
    (hF1 : ∀ x h, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs h) (R.ofQ (mq M)) →
      R.Le (norm (F1 (x + h))) (R.ofQ (mq B)))
    (hF2 : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (norm (F2 x)) (R.ofQ (mq B)))
    (hG1 : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (norm (G1 x)) (R.ofQ (mq B)))
    (hG2 : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (norm (G2 x)) (R.ofQ (mq B))) :
    HasDerivRM (fun x => F1 x * F2 x) (fun x => G1 x * F2 x + F1 x * G2 x) M
      (fun k => ω1 (B * (2 * (2 * k + 1) + 1 + 1)) + ω2 (B * (2 * (2 * k + 1) + 1 + 1)) +
        B * (B + 1) * (2 * k + 1 + 1)) := by
  intro k x h hx hh hs
  have D1 := h1 _ x h hx hh (R.small_mono hs (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_add_right _ _)))
  have D2 := h2 _ x h hx hh (R.small_mono hs (Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_add_right _ _)))
  have hw := R.small_mono hs (Nat.le_add_left (B * (B + 1) * (2 * k + 1 + 1)) _)
  have hn := R.abs_nonneg h
  have P1 := R.le_trans (norm_mul_le_of (hF1 x h hx hh)) (R.mul_le_mul_ofQ (ofInt_nonneg _) D2)
  have P2 := R.le_trans (norm_mul_le_of (hF2 x hx)) (R.mul_le_mul_ofQ (ofInt_nonneg _) D1)
  have Q1 := R.le_of_eqv_of_le (norm_respects (diff_eqv (F1 (x + h)) (F1 x) (G1 x) (ofR h)))
    (R.le_trans (norm_add_le _ _) (R.add_le_add D1 (R.le_trans (norm_mul_le_of (hG1 x hx))
      (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_of_eqv (norm_ofR h))))))
  have Q2 := R.le_of_eqv_of_le (norm_respects (mul_comm' _ (ofR h)))
    (R.le_trans (norm_mul_le_of (R.le_of_eqv_of_le (norm_ofR h) hw)) (R.mul_le_mul_ofQ (invSucc_nonneg _) Q1))
  have P3 := R.le_trans (norm_mul_le_of (hG2 x hx)) (R.mul_le_mul_ofQ (ofInt_nonneg _) Q2)
  refine R.le_of_eqv_of_le (norm_respects (prod_rem_eqv _ _ _ _ _ _ _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm_add_le _ _) (R.le_refl _))
      (R.le_trans (R.add_le_add (R.add_le_add P1 P2) P3) ?_)))
  generalize R.abs h = n at hn ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .add (.add (.mul (.const (mq B)) (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 +
        1)))) (.var 0)))
      (.mul (.const (mq B)) (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 + 1)))) (.var 0))))
      (.mul (.const (mq B)) (.mul (.const (invSucc (B * (B + 1) * (2 * k + 1 + 1))))
        (.add (.mul (.const (invSucc (B * (2 * (2 * k + 1) + 1 + 1)))) (.var 0))
          (.mul (.const (mq B)) (.var 0))))))
    (e2 := .mul (.const ((mq B * invSucc (B * (2 * (2 * k + 1) + 1 + 1)) +
        mq B * invSucc (B * (2 * (2 * k + 1) + 1 + 1))) +
      mq B * (invSucc (B * (B + 1) * (2 * k + 1 + 1)) *
        (invSucc (B * (2 * (2 * k + 1) + 1 + 1)) + mq B)))) (.var 0)) fun v => by qring))
    (R.mul_le_mul_nonneg (R.ofQ_le (prod_K_le B k)) hn)

/-! ## The half-line FTC with existential moduli -/

/-- **`∫_0^∞ G' = −G(0)`**, moduli given only as `∃`. -/
theorem jm_ftc {G g : R → Cx} (hG : ∀ M, ∃ ω, HasDerivRM G g (M + 1) ω)
    (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y)) {ω : Nat → Nat → Nat} (hU : LocUC g ω) {K : Nat}
    (hD : RDecay g K) {K' : Nat} (hDG : RDecay G K') : Eqv (HInt g hU hD) (-G (R.ofQ 0)) := by
  show Eqv (dLim (hpiece g hU) (hpiece_bound hU hD)) _
  refine dLim_eqv_of _ (C := K') (fun k => k) fun k N hN => ?_
  obtain ⟨ωN, hN'⟩ := hG N
  have e1 := hpiece_dsum hU N
  have e2 := intI_ftc (hU (N + 1)) hN' hGe (Nat.le_add_left 1 N) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))
  have e3 : Eqv (dsum (hpiece g hU) N + -(-G (R.ofQ 0))) (G (R.ofQ (mq (N + 1)))) :=
    eqv_trans (add_respects (eqv_trans e1 e2) (eqv_refl _)) (ftc_tel_alg _ _)
  have hb := hDG (N + 1) (R.ofQ (mq (N + 1))) (R.le_refl _)
  refine R.le_of_eqv_of_le (norm_respects e3) (R.le_trans hb (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (rpow2_le_inv (Nat.le_succ_of_le hN))) (R.le_of_eqv ?_)))
  exact R.eqv_symm (ofQ_mul2 _ _)

/-! ## The integrand `uᵏ e^{cu − Aeᵘ}` -/

/-- **`uᵏ e^{cu − Aeᵘ}`.** -/
def jmF (c : Cx) (A : R) (k : Nat) (u : R) : Cx := ofR (R.pw u k) * eE c (-(ofR A)) u

theorem jm_pw_resp (k : Nat) {x y : R} (e : R.Eqv x y) : R.Eqv (R.pw x k) (R.pw y k) := by
  induction k with
  | zero => exact R.eqv_refl _
  | succ k ih => exact R.mul_respects ih e

theorem jm_resp (c : Cx) (A : R) (k : Nat) (x y : R) (e : R.Eqv x y) : Eqv (jmF c A k x) (jmF c A k y) :=
  mul_respects (ofR_respects' (jm_pw_resp k e)) (eE_resp _ _ x y e)

/-- The modulus of `jmF`. -/
abbrev jmω (c : Cx) (A : R) (k : Nat) : Nat → Nat → Nat := fun A' j =>
  liPwω k A' (cxB (eMF c (-(ofR A)) A') * (2 * j + 1 + 1)) + ωEU c (-(ofR A)) (A' + 1) (A' ^ k * (2 * j + 1 + 1))

theorem jm_eE_bd (c : Cx) (A : R) {M : Nat} {u : R} (hu : R.Le (R.abs u) (R.ofQ (mq M))) :
    R.Le (norm (eE c (-(ofR A)) u)) (R.ofQ (mq (cxB (eMF c (-(ofR A)) M)))) :=
  Cx.norm_exp_le (eKf_bd c (-(ofR A)) (nofR_le hu))

theorem jm_locuc (c : Cx) (A : R) (k : Nat) : LocUC (jmF c A k) (jmω c A k) :=
  li_locuc_mul (B1 := fun A' => A' ^ k) (B2 := fun A' => cxB (eMF c (-(ofR A)) A')) (li_pw_locuc k)
    (eE_locuc c (ofR A)) (fun _ u hu => li_pw_bd k u hu) (fun _ u hu => jm_eE_bd c A hu)

/-- The decay constant of `jmF`. -/
abbrev jmK (c : Cx) (k : Nat) : Nat := fact k * (2 * eB ((cxM c + 1 + 1) * (cxM c + 1 + 1) * (2 * 0 + 1 + 1)) * 6)

/-- `e^u · e^{Su − eᵘ} = e^{(S+1)u − eᵘ}`. -/
theorem jm_exp_shift (S : Nat) (u : R) :
    R.Eqv (R.exp u * R.exp (R.ofQ (mq S) * u + -(R.ofQ (invSucc 0) * R.exp u)))
      (R.exp (R.ofQ (mq (S + 1)) * u + -(R.ofQ (invSucc 0) * R.exp u))) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [u, R.exp u]
    (e1 := .add (.var 0) (.add (.mul (.const (mq S)) (.var 0)) (.neg (.mul (.const (invSucc 0)) (.var 1)))))
    (e2 := .add (.mul (.const (mq (S + 1))) (.var 0)) (.neg (.mul (.const (invSucc 0)) (.var 1)))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
      unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
      push_cast; iring))

/-- **Decay**: `‖uᵏ e^{cu − Aeᵘ}‖ ≤ jmK (n+1)^{−2}` for `u ≥ n`, `A ≥ 1`. -/
theorem jm_rdecay (c : Cx) {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (k : Nat) :
    RDecay (jmF c A k) (jmK c k) := by
  intro n u hu
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hp : R.Le (norm (ofR (R.pw u k))) (R.ofQ (mq (fact k)) * R.exp u) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.pw_nonneg hu0 k))) (pw_le_fact_exp hu0 k)
  have he := eE_norm_le (v := c) (lam := ofR A) (S := cxM c) (Kk := 0) (norm_le_cxM c) hA hu0
  have hab := absorb_kappa (cxM c + 1) 0 hu0
  have hneg : R.Le (R.exp (-u)) (R.ofQ (mq 6) * r2 n) := R.le_trans (R.exp_mono (R.neg_le_neg hu)) (exp_neg_n_le n)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hp (norm_nonneg _))
    (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) he) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp u, R.exp (R.ofQ (mq (cxM c)) * u + -(R.ofQ (invSucc 0) * R.exp u))]
    (e1 := .mul (.mul (.const (mq (fact k))) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq (fact k) * mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrc)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)))
    (R.le_trans (R.le_of_eqv (jm_exp_shift _ u)) (R.le_trans hab (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      hneg)))) (R.le_of_eqv ?_)
  exact RE.eqv [r2 n]
    (e1 := .mul (.const (mq (fact k) * mq 2)) (.mul (.const (mq (eB ((cxM c + 1 + 1) * (cxM c + 1 + 1) * (2 * 0 + 1 + 1)))))
      (.mul (.const (mq 6)) (.var 0))))
    (e2 := .mul (.const (mq (jmK c k))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold jmK; generalize v 0 = a
      generalize eB ((cxM c + 1 + 1) * (cxM c + 1 + 1) * (2 * 0 + 1 + 1)) = E; generalize fact k = F
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **`μ_k(c) = ∫₀^∞ uᵏ e^{cu − Aeᵘ} du`** (`A ≥ 1`). -/
def jmu (c : Cx) {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (k : Nat) : Cx :=
  HInt (jmF c A k) (jm_locuc c A k) (jm_rdecay c hA k)

/-! ## The derivative of `u^{k+1} e^{cu − Aeᵘ}` -/

/-- The derivative `(k+1)uᵏE + c u^{k+1}E − A u^{k+1} e^{(c+1)u − Aeᵘ}`. -/
abbrev jmg (c : Cx) (A : R) (k : Nat) (u : R) : Cx :=
  ofR (R.ofQ (mq (k + 1))) * jmF c A k u + c * jmF c A (k + 1) u +
    (-(ofR A)) * jmF (c + ofR (R.ofQ 1)) A (k + 1) u

theorem jm_der_alg (K P Q1 E c a X E1 : Cx) (hE1 : Eqv (E * X) E1) :
    Eqv ((K * P) * E + Q1 * (E * (c * ofR (R.ofQ 1) + a * X))) (K * (P * E) + c * (Q1 * E) + a * (Q1 * E1)) := by
  refine eqv_trans ?_ (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) hE1)))
  exact CE.eqv [K, P, Q1, E, c, a, X]
    (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.var 2) (.mul (.var 3)
      (.add (.mul (.var 4) (.const 1)) (.mul (.var 5) (.var 6))))))
    (e2 := .add (.add (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 4) (.mul (.var 2) (.var 3))))
      (.mul (.var 5) (.mul (.var 2) (.mul (.var 3) (.var 6))))) (fun v => by cering) (fun v => by cering)

theorem jm_der (c : Cx) (A : R) (k M : Nat) : ∃ ω, HasDerivRM (jmF c A (k + 1)) (jmg c A k) M ω := by
  obtain ⟨ω1, h1⟩ := li_pw_der M k
  have d1 := li_derRM h1
  have d2 := eE_hasDerivRM' c (-(ofR A)) M
  have hm := jm_derRM_mul (B := (2 * M) ^ (k + 1) + cxB (eMF c (-(ofR A)) M) + (k + 1) * M ^ k +
      cxB (eMF c (-(ofR A)) M) * eBd c (-(ofR A)) M) d1 d2
    (fun x h hx hh => R.le_mq_up (li_pw_bd (k + 1) (x + h) (li_abs_add2 hx hh)) (by omega))
    (fun x hx => R.le_mq_up (jm_eE_bd c A hx) (by omega))
    (fun x hx => R.le_mq_up (R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_mul_eqv _ _)) (R.le_trans
      (rmul_le2 (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))) (li_abs_pw_le hx k)
        (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq (k + 1))) (.const (mq (M ^ k)))) (e2 := .const (mq ((k + 1) * M ^ k)))
          fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))))
      (by omega))
    (fun x hx => R.le_mq_up (R.le_trans (norm_mul_le_of (jm_eE_bd c A hx))
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (eKd_bd c (-(ofR A)) (nofR_le hx)))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (cxB (eMF c (-(ofR A)) M)))) (.const (mq (eBd c (-(ofR A)) M))))
          (e2 := .const (mq (cxB (eMF c (-(ofR A)) M) * eBd c (-(ofR A)) M))) fun _ => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))) (by omega))
  refine ⟨_, hasDerivRM_congr hm fun x => ?_⟩
  exact eqv_trans (add_respects (mul_respects (ofR_mul' _ _) (eqv_refl _)) (eqv_refl _))
    (jm_der_alg _ _ _ _ _ _ _ _ (eE_mul_exp1 c (ofR A) x))

/-! ## The recursion -/

theorem jm_at0 (c : Cx) (A : R) (k : Nat) : Eqv (jmF c A (k + 1) (R.ofQ 0)) (ofR (R.ofQ 0)) := by
  show Eqv (ofR (R.pw (R.ofQ 0) k * R.ofQ 0) * eE c (-(ofR A)) (R.ofQ 0)) _
  have e : Eqv (ofR (R.pw (R.ofQ 0) k * R.ofQ 0)) (ofR (R.ofQ 0)) :=
    ofR_respects' (RE.eqv [R.pw (R.ofQ 0) k] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qr2)
  exact eqv_trans (mul_respects e (eqv_refl _)) (CE.eqv [eE c (-(ofR A)) (R.ofQ 0)]
    (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) (fun v => by cering) (fun v => by cering))

theorem jm_rec_alg (K c A X Y Z : Cx) (h : Eqv (K * X + c * Y + (-A) * Z) (-ofR (R.ofQ 0))) :
    Eqv (A * Z) (K * X + c * Y) := by
  have e1 : Eqv (A * Z) (-(K * X + c * Y + (-A) * Z) + (K * X + c * Y)) :=
    CE.eqv [K, c, A, X, Y, Z] (e1 := .mul (.var 2) (.var 5))
      (e2 := .add (.neg (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.neg (.var 2)) (.var 5))))
        (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4)))) (fun v => by cering) (fun v => by cering)
  refine eqv_trans e1 (eqv_trans (add_respects (neg_respects h) (eqv_refl _)) ?_)
  exact CE.eqv [K * X + c * Y] (e1 := .add (.neg (.neg (.const 0))) (.var 0)) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering)

/-- **The moment recursion** `A·μ_{k+1}(c+1) = (k+1)·μ_k(c) + c·μ_{k+1}(c)`. -/
theorem jm_rec (c : Cx) {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (k : Nat) :
    Eqv (ofR A * jmu (c + ofR (R.ofQ 1)) hA (k + 1))
      (ofR (R.ofQ (mq (k + 1))) * jmu c hA k + c * jmu c hA (k + 1)) := by
  have hU1 := locuc_cmul (ofR (R.ofQ (mq (k + 1)))) (jm_locuc c A k)
  have hD1 := rdecay_cmul' (ofR (R.ofQ (mq (k + 1)))) (jm_rdecay c hA k)
  have hU2 := locuc_cmul c (jm_locuc c A (k + 1))
  have hD2 := rdecay_cmul' c (jm_rdecay c hA (k + 1))
  have hU3 := locuc_cmul (-(ofR A)) (jm_locuc (c + ofR (R.ofQ 1)) A (k + 1))
  have hD3 := rdecay_cmul' (-(ofR A)) (jm_rdecay (c + ofR (R.ofQ 1)) hA (k + 1))
  have hU12 := locuc_add hU1 hU2
  have hD12 := rdecay_add hD1 hD2
  have hUg := locuc_add hU12 hU3
  have hDg := rdecay_add hD12 hD3
  have hF := jm_ftc (fun M => jm_der c A k (M + 1)) (jm_resp c A (k + 1)) hUg hDg (jm_rdecay c hA (k + 1))
  have s1 := HInt_add hU12 hD12 hU3 hD3 hUg hDg
  have s2 := HInt_add hU1 hD1 hU2 hD2 hU12 hD12
  have c1 := HInt_cmul (ofR (R.ofQ (mq (k + 1)))) (jm_locuc c A k) (jm_rdecay c hA k) hU1 hD1
  have c2 := HInt_cmul c (jm_locuc c A (k + 1)) (jm_rdecay c hA (k + 1)) hU2 hD2
  have c3 := HInt_cmul (-(ofR A)) (jm_locuc (c + ofR (R.ofQ 1)) A (k + 1)) (jm_rdecay (c + ofR (R.ofQ 1)) hA (k + 1))
    hU3 hD3
  refine jm_rec_alg _ _ _ _ _ _ ?_
  refine eqv_trans (eqv_symm (eqv_trans s1 (add_respects (eqv_trans s2 (add_respects c1 c2)) c3)))
    (eqv_trans hF (neg_respects (jm_at0 c A k)))

end Cx

end TDLean.Constructive
