/-
  TDLean.Constructive.CxQShiftM -- **W1104: the moment kernel and the size of `Q(u)`**
  (move 16, option B, step 2, T2a of route T; Taylor centre `σ₁ = 3`).

  * `Cx.qmF c k u = uᵏ e^{−cu}` (the `A = 0` case of `qjF`), `Cx.qm_norm`, `Cx.qm_rdecay` (`Re c ≥ 2`);
  * `Cx.qmu c k = ∫₀^∞ uᵏ e^{−cu} du`, `Cx.qm_rec` (`c μ_{k+1} = (k+1) μ_k`, half-line FTC), `Cx.qm_zero`
    (`c μ_0 = 1`) and **`Cx.qm_closed`: `c^{k+1}·μ_k(c) = k!`**;
  * `Cx.qm_cos_le`: `‖cos(u z)‖ ≤ 2e^{|u|}` on `|Im z| ≤ 1`, **`Cx.qm_Q_le`: `‖Q(u)‖ ≤ 16 K_G e^{|u|}`**;
  * `Cx.qmQ k u = Q(u)·uᵏe^{−3u}` with local uniform continuity and decay (`Cx.qmQ_locuc`, `Cx.qmQ_rdecay`);
  * **`Cx.qm_cos_int`**: `∫₀^∞ cos(u z) uᵏ e^{−3u} du = ½(μ_k(3 − iz) + μ_k(3 + iz))` (`Cx.qmP`) for `|Im z| ≤ 1`.

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftC
import TDLean.Constructive.CxLiPoly
import TDLean.Constructive.CxEEmod
import TDLean.Constructive.CxRSGam
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Local copies from `CxJgMom` (W1076; its import chain clashes with `CxQShiftC`) -/


/-! ## The product rule along the reals -/

/-- **The product rule** for `HasDerivRM`: `(F₁ F₂)' = G₁ F₂ + F₁ G₂`. -/
theorem qj_derRM_mul {F1 G1 F2 G2 : R → Cx} {M B : Nat} {ω1 ω2 : Nat → Nat}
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
theorem qj_ftc {G g : R → Cx} (hG : ∀ M, ∃ ω, HasDerivRM G g (M + 1) ω)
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
def qjF (c : Cx) (A : R) (k : Nat) (u : R) : Cx := ofR (R.pw u k) * eE c (-(ofR A)) u

theorem qj_pw_resp (k : Nat) {x y : R} (e : R.Eqv x y) : R.Eqv (R.pw x k) (R.pw y k) := by
  induction k with
  | zero => exact R.eqv_refl _
  | succ k ih => exact R.mul_respects ih e

theorem qj_resp (c : Cx) (A : R) (k : Nat) (x y : R) (e : R.Eqv x y) : Eqv (qjF c A k x) (qjF c A k y) :=
  mul_respects (ofR_respects' (qj_pw_resp k e)) (eE_resp _ _ x y e)

/-- The modulus of `qjF`. -/
abbrev qjω (c : Cx) (A : R) (k : Nat) : Nat → Nat → Nat := fun A' j =>
  liPwω k A' (cxB (eMF c (-(ofR A)) A') * (2 * j + 1 + 1)) + ωEU c (-(ofR A)) (A' + 1) (A' ^ k * (2 * j + 1 + 1))

theorem qj_eE_bd (c : Cx) (A : R) {M : Nat} {u : R} (hu : R.Le (R.abs u) (R.ofQ (mq M))) :
    R.Le (norm (eE c (-(ofR A)) u)) (R.ofQ (mq (cxB (eMF c (-(ofR A)) M)))) :=
  Cx.norm_exp_le (eKf_bd c (-(ofR A)) (nofR_le hu))

theorem qj_locuc (c : Cx) (A : R) (k : Nat) : LocUC (qjF c A k) (qjω c A k) :=
  li_locuc_mul (B1 := fun A' => A' ^ k) (B2 := fun A' => cxB (eMF c (-(ofR A)) A')) (li_pw_locuc k)
    (eE_locuc c (ofR A)) (fun _ u hu => li_pw_bd k u hu) (fun _ u hu => qj_eE_bd c A hu)

abbrev qjg (c : Cx) (A : R) (k : Nat) (u : R) : Cx :=
  ofR (R.ofQ (mq (k + 1))) * qjF c A k u + c * qjF c A (k + 1) u +
    (-(ofR A)) * qjF (c + ofR (R.ofQ 1)) A (k + 1) u

theorem qj_der_alg (K P Q1 E c a X E1 : Cx) (hE1 : Eqv (E * X) E1) :
    Eqv ((K * P) * E + Q1 * (E * (c * ofR (R.ofQ 1) + a * X))) (K * (P * E) + c * (Q1 * E) + a * (Q1 * E1)) := by
  refine eqv_trans ?_ (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) hE1)))
  exact CE.eqv [K, P, Q1, E, c, a, X]
    (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.var 2) (.mul (.var 3)
      (.add (.mul (.var 4) (.const 1)) (.mul (.var 5) (.var 6))))))
    (e2 := .add (.add (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 4) (.mul (.var 2) (.var 3))))
      (.mul (.var 5) (.mul (.var 2) (.mul (.var 3) (.var 6))))) (fun v => by cering) (fun v => by cering)

theorem qj_der (c : Cx) (A : R) (k M : Nat) : ∃ ω, HasDerivRM (qjF c A (k + 1)) (qjg c A k) M ω := by
  obtain ⟨ω1, h1⟩ := li_pw_der M k
  have d1 := li_derRM h1
  have d2 := eE_hasDerivRM' c (-(ofR A)) M
  have hm := qj_derRM_mul (B := (2 * M) ^ (k + 1) + cxB (eMF c (-(ofR A)) M) + (k + 1) * M ^ k +
      cxB (eMF c (-(ofR A)) M) * eBd c (-(ofR A)) M) d1 d2
    (fun x h hx hh => R.le_mq_up (li_pw_bd (k + 1) (x + h) (li_abs_add2 hx hh)) (by omega))
    (fun x hx => R.le_mq_up (qj_eE_bd c A hx) (by omega))
    (fun x hx => R.le_mq_up (R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_mul_eqv _ _)) (R.le_trans
      (rmul_le2 (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))) (li_abs_pw_le hx k)
        (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq (k + 1))) (.const (mq (M ^ k)))) (e2 := .const (mq ((k + 1) * M ^ k)))
          fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))))
      (by omega))
    (fun x hx => R.le_mq_up (R.le_trans (norm_mul_le_of (qj_eE_bd c A hx))
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (eKd_bd c (-(ofR A)) (nofR_le hx)))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (cxB (eMF c (-(ofR A)) M)))) (.const (mq (eBd c (-(ofR A)) M))))
          (e2 := .const (mq (cxB (eMF c (-(ofR A)) M) * eBd c (-(ofR A)) M))) fun _ => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))) (by omega))
  refine ⟨_, hasDerivRM_congr hm fun x => ?_⟩
  exact eqv_trans (add_respects (mul_respects (ofR_mul' _ _) (eqv_refl _)) (eqv_refl _))
    (qj_der_alg _ _ _ _ _ _ _ _ (eE_mul_exp1 c (ofR A) x))

/-! ## The recursion -/

theorem qj_at0 (c : Cx) (A : R) (k : Nat) : Eqv (qjF c A (k + 1) (R.ofQ 0)) (ofR (R.ofQ 0)) := by
  show Eqv (ofR (R.pw (R.ofQ 0) k * R.ofQ 0) * eE c (-(ofR A)) (R.ofQ 0)) _
  have e : Eqv (ofR (R.pw (R.ofQ 0) k * R.ofQ 0)) (ofR (R.ofQ 0)) :=
    ofR_respects' (RE.eqv [R.pw (R.ofQ 0) k] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qr2)
  exact eqv_trans (mul_respects e (eqv_refl _)) (CE.eqv [eE c (-(ofR A)) (R.ofQ 0)]
    (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) (fun v => by cering) (fun v => by cering))

/-! ## The moment kernel `uᵏ e^{−cu}` -/

/-- **`uᵏ e^{−cu}`.** -/
abbrev qmF (c : Cx) (k : Nat) (u : R) : Cx := qjF (-c) (R.ofQ 0) k u

theorem qm_re (c : Cx) (u : R) : R.Eqv (eKf (-c) (-(ofR (R.ofQ 0))) (ofR u)).re (-(c.re * u)) :=
  RE.eqv [c.re, c.im, u, (exp (ofR u)).re, (exp (ofR u)).im]
    (e1 := .add (.add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.neg (.var 1)) (.const 0))))
      (.add (.mul (.neg (.const 0)) (.var 3)) (.neg (.mul (.neg (.const 0)) (.var 4)))))
    (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qrc

/-- `‖uᵏ e^{−cu}‖ ≤ 2·k!·e^{u − Re c·u}` for `u ≥ 0`. -/
theorem qm_norm (c : Cx) (k : Nat) {u : R} (hu0 : R.Le (R.ofQ 0) u) :
    R.Le (norm (qmF c k u)) (R.ofQ (mq (fact k) * mq 2) * R.exp (u + -(c.re * u))) := by
  have hp : R.Le (norm (ofR (R.pw u k))) (R.ofQ (mq (fact k)) * R.exp u) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.pw_nonneg hu0 k))) (pw_le_fact_exp hu0 k)
  have he : R.Le (norm (eE (-c) (-(ofR (R.ofQ 0))) u)) (R.ofQ (mq 2) * R.exp (-(c.re * u))) :=
    R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.exp_respects (qm_re c u))))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hp he (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.exp_nonneg _)) (norm_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp u, R.exp (-(c.re * u))]
    (e1 := .mul (.mul (.const (mq (fact k))) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq (fact k) * mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrc)) ?_
  exact R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)))
    (R.le_of_eqv (R.eqv_symm (R.exp_add _ _)))

theorem qm_expo {c : Cx} (hc : R.Le (R.ofQ 2) c.re) {n : Nat} {u : R} (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (u + -(c.re * u)) (-R.ofQ (mq n)) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have h2 : R.Le (R.ofQ 2 * u) (c.re * u) := R.mul_le_mul_nonneg hc hu0
  refine R.le_trans (R.add_le_add (R.le_refl u) (R.neg_le_neg h2)) (R.le_trans (R.le_of_eqv (RE.eqv [u]
    (e1 := .add (.var 0) (.neg (.mul (.const 2) (.var 0)))) (e2 := .neg (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl]; push_cast; iring)) (R.neg_le_neg hu))

/-- **Decay of `uᵏ e^{−cu}`** for `Re c ≥ 2`. -/
theorem qm_rdecay {c : Cx} (hc : R.Le (R.ofQ 2) c.re) (k : Nat) : RDecay (qmF c k) (12 * fact k) := by
  intro n u hu
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  refine R.le_trans (qm_norm c k hu0) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))) (R.le_trans (R.exp_mono (qm_expo hc hu))
      (exp_neg_n_le n))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 n] (e1 := .mul (.const (mq (fact k) * mq 2)) (.mul (.const (mq 6)) (.var 0)))
    (e2 := .mul (.const (mq (12 * fact k))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize fact k = F
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **`μ_k(c) = ∫₀^∞ uᵏ e^{−cu} du`** (`Re c ≥ 2`). -/
def qmu (c : Cx) (hc : R.Le (R.ofQ 2) c.re) (k : Nat) : Cx :=
  HInt (qmF c k) (qj_locuc (-c) (R.ofQ 0) k) (qm_rdecay hc k)

theorem qm_g (c : Cx) (k : Nat) (u : R) :
    Eqv (qjg (-c) (R.ofQ 0) k u) (ofR (R.ofQ (mq (k + 1))) * qmF c k u + (-c) * qmF c (k + 1) u) :=
  CE.eqv [ofR (R.ofQ (mq (k + 1))) * qmF c k u + (-c) * qmF c (k + 1) u,
      qjF (-c + ofR (R.ofQ 1)) (R.ofQ 0) (k + 1) u]
    (e1 := .add (.var 0) (.mul (.neg (.const 0)) (.var 1))) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem qm_rec_alg (A c B Z : Cx) (h : Eqv (A + (-c) * B) (-Z)) (hZ : Eqv Z (ofR (R.ofQ 0))) : Eqv (c * B) A := by
  have e : Eqv (c * B) (A + -(A + (-c) * B)) :=
    CE.eqv [A, c, B] (e1 := .mul (.var 1) (.var 2)) (e2 := .add (.var 0) (.neg (.add (.var 0) (.mul (.neg (.var 1)) (.var 2)))))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans e (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans h (neg_respects hZ)))) ?_)
  exact CE.eqv [A] (e1 := .add (.var 0) (.neg (.neg (.const 0)))) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-- **`c·μ_{k+1}(c) = (k+1)·μ_k(c)`.** -/
theorem qm_rec {c : Cx} (hc : R.Le (R.ofQ 2) c.re) (k : Nat) :
    Eqv (c * qmu c hc (k + 1)) (ofR (R.ofQ (mq (k + 1))) * qmu c hc k) := by
  have hU1 := locuc_cmul (ofR (R.ofQ (mq (k + 1)))) (qj_locuc (-c) (R.ofQ 0) k)
  have hD1 := rdecay_cmul' (ofR (R.ofQ (mq (k + 1)))) (qm_rdecay hc k)
  have hU2 := locuc_cmul (-c) (qj_locuc (-c) (R.ofQ 0) (k + 1))
  have hD2 := rdecay_cmul' (-c) (qm_rdecay hc (k + 1))
  have hUg := locuc_add hU1 hU2
  have hDg := rdecay_add hD1 hD2
  have hF := qj_ftc (G := qmF c (k + 1)) (fun M => by
      obtain ⟨ω, h⟩ := qj_der (-c) (R.ofQ 0) k (M + 1)
      exact ⟨ω, hasDerivRM_congr h (qm_g c k)⟩)
    (qj_resp (-c) (R.ofQ 0) (k + 1)) hUg hDg (qm_rdecay hc (k + 1))
  have s := HInt_add hU1 hD1 hU2 hD2 hUg hDg
  have c1 := HInt_cmul (ofR (R.ofQ (mq (k + 1)))) (qj_locuc (-c) (R.ofQ 0) k) (qm_rdecay hc k) hU1 hD1
  have c2 := HInt_cmul (-c) (qj_locuc (-c) (R.ofQ 0) (k + 1)) (qm_rdecay hc (k + 1)) hU2 hD2
  exact qm_rec_alg _ _ _ _ (eqv_trans (add_respects (eqv_symm c1) (eqv_symm c2)) (eqv_trans (eqv_symm s) hF))
    (qj_at0 (-c) (R.ofQ 0) k)

theorem qm_pt0 (c : Cx) (u : R) : Eqv (qmF c 0 u) (eL c u) := by
  show Eqv (ofR (R.ofQ 1) * exp (eKf (-c) (-(ofR (R.ofQ 0))) (ofR u))) (exp (-(c * ofR u)))
  refine eqv_trans (mul_respects (eqv_refl _) (exp_respects (CE.eqv [c, ofR u, exp (ofR u)]
    (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.mul (.neg (.const 0)) (.var 2))) (e2 := .neg (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)))) ?_
  exact CE.eqv [exp (-(c * ofR u))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem qm_hlf_le {c : Cx} (hc : R.Le (R.ofQ 2) c.re) : R.Le (R.ofQ (invSucc (2 * 0 + 1))) c.re :=
  R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) hc

/-- **`c·μ_0(c) = 1`.** -/
theorem qm_zero {c : Cx} (hc : R.Le (R.ofQ 2) c.re) : Eqv (c * qmu c hc 0) (ofR (R.ofQ 1)) := by
  have e := HInt_eL (qm_hlf_le hc) (norm_le_cxM c)
  have e2 : Eqv (qmu c hc 0) (HInt (eL c) (eL_locuc c) (eL_rdecay (qm_hlf_le hc) (norm_le_cxM c))) :=
    HInt_congr _ _ _ _ (qm_pt0 c)
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans e2 e)) (mul_inv c _)

/-- Natural powers. -/
def qmpw (c : Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 1)
  | k + 1 => qmpw c k * c

theorem qmpw_resp {a b : Cx} (h : Eqv a b) : ∀ k, Eqv (qmpw a k) (qmpw b k)
  | 0 => eqv_refl _
  | k + 1 => mul_respects (qmpw_resp h k) h

theorem qm_ofR_mul (a b : Nat) : Eqv (ofR (R.ofQ (mq a)) * ofR (R.ofQ (mq b))) (ofR (R.ofQ (mq (a * b)))) :=
  eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (RE.eqv [] (e1 := .mul (.const (mq a)) (.const (mq b)))
    (e2 := .const (mq (a * b))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))

theorem qm_step_alg (P c M : Cx) : Eqv ((P * c) * M) (P * (c * M)) :=
  CE.eqv [P, c, M] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem qm_swap_alg (P K M : Cx) : Eqv (P * (K * M)) (K * (P * M)) :=
  CE.eqv [P, K, M] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-- **`c^{k+1}·μ_k(c) = k!`.** -/
theorem qm_closed {c : Cx} (hc : R.Le (R.ofQ 2) c.re) :
    ∀ k, Eqv (qmpw c (k + 1) * qmu c hc k) (ofR (R.ofQ (mq (fact k))))
  | 0 => by
    show Eqv ((ofR (R.ofQ 1) * c) * qmu c hc 0) _
    refine eqv_trans (CE.eqv [c, qmu c hc 0] (e1 := .mul (.mul (.const 1) (.var 0)) (.var 1))
      (e2 := .mul (.var 0) (.var 1)) (fun v => by cering) (fun v => by cering)) (eqv_trans (qm_zero hc) ?_)
    exact ofR_respects' (RE.eqv [] (e1 := .const 1) (e2 := .const (mq (fact 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt fact; decide)
  | k + 1 => by
    show Eqv ((qmpw c (k + 1) * c) * qmu c hc (k + 1)) (ofR (R.ofQ (mq ((k + 1) * fact k))))
    refine eqv_trans (qm_step_alg _ _ _) (eqv_trans (mul_respects (eqv_refl _) (qm_rec hc k))
      (eqv_trans (qm_swap_alg _ _ _) (eqv_trans (mul_respects (eqv_refl _) (qm_closed hc k)) (qm_ofR_mul _ _))))

/-! ## The size of `cos(u z)` and of `Q(u)` -/

theorem qm_half_norm : R.Le (norm (ofR (R.ofQ (invSucc 1)))) (R.ofQ (invSucc 1)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (RE.eqv [] (e1 := .abs (.const (invSucc 1))) (e2 := .const (invSucc 1))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))

/-- **`‖cos(u z)‖ ≤ 2e^{|u|}`** on `|Im z| ≤ 1`. -/
theorem qm_cos_le (u : R) {z : Cx} (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) :
    R.Le (norm (qsCos u z)) (R.ofQ (mq 2) * R.exp (R.abs u)) := by
  have hb : R.Le (R.abs (u * z.im)) (R.abs u) :=
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) hy)
      (R.le_of_eqv (RE.eqv [R.abs u] (e1 := .mul (.var 0) (.const (mq 1))) (e2 := .var 0) fun v => by qrc)))
  have h1 : R.Le (cIm u * z).re (R.abs u) := R.le_trans (R.le_of_eqv (qs_re_pos u z)) (R.le_trans (R.neg_le_abs _) hb)
  have h2 : R.Le (-cIm u * z).re (R.abs u) := R.le_trans (R.le_of_eqv (qs_re_neg u z)) (R.le_trans (R.le_abs_self' _) hb)
  have e1 : R.Le (norm (paE (cIm u) z)) (R.ofQ (mq 2) * R.exp (R.abs u)) :=
    R.le_of_eqv_of_le (R.eqv_symm (norm_respects (paE_eqv _ _))) (R.le_trans (norm_exp_le2 _)
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.exp_mono h1)))
  have e2 : R.Le (norm (paE (-cIm u) z)) (R.ofQ (mq 2) * R.exp (R.abs u)) :=
    R.le_of_eqv_of_le (R.eqv_symm (norm_respects (paE_eqv _ _))) (R.le_trans (norm_exp_le2 _)
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.exp_mono h2)))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 qm_half_norm (R.le_trans (norm_add_le _ _)
    (R.add_le_add e1 e2)) (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (R.abs u)] (e1 := .mul (.const (invSucc 1)) (.add (.mul (.const (mq 2)) (.var 0))
    (.mul (.const (mq 2)) (.var 0)))) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem qm_edge_le {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (u : R) (n : Nat) (t : R)
    (ht : R.Le (R.ofQ (mq n)) (R.abs t)) :
    R.Le (norm (gedgeF (qAdm u) t)) ((R.ofQ (mq 2) * R.exp (R.abs u) * R.ofQ (mq K)) * r2 n) := by
  refine R.le_of_eqv_of_le (norm_respects (qs_edge_pt u t)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 (qm_cos_le u (qc_zim t)) (hG n t ht) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.exp_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [R.exp (R.abs u), r2 n] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq K)) (.var 1)))
    (e2 := .mul (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq K))) (.var 1)) fun v => by qrc

/-- **`‖Q(u)‖ ≤ 16 K_G e^{|u|}`.** -/
theorem qm_Q_le {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (u : R) :
    R.Le (norm (gWArith (qAdm u))) (R.ofQ (mq (16 * K)) * R.exp (R.abs u)) := by
  have hu := R.abs_le_bound u
  have hD := qc_dec hG hu
  have hU := (gedgeF_loc (qAdm u)).2
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.exp (R.abs u) * R.ofQ (mq K)) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.ofQ_le (ofInt_nonneg _))
  have h1 := HInt_le hU (rdecay_of hD) hc0 (fun n t ht => qm_edge_le hG u n t (R.le_trans ht (R.le_abs_self' t)))
  have h2 := HInt_le (locuc_neg hU) (rdecay_neg hD) hc0
    (fun n t ht => qm_edge_le hG u n (-t) (R.le_trans ht (R.le_trans (R.le_abs_self' t)
      (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv t))))))
  refine R.le_of_eqv_of_le (norm_respects (qcQ_eq hG hu)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv ?_)))
  exact RE.eqv [R.exp (R.abs u)] (e1 := .add (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq K))) (.const (mq 4)))
    (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq K))) (.const (mq 4))))
    (e2 := .mul (.const (mq (16 * K))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-! ## The `Q`-moment integrand `Q(u)·uᵏe^{−3u}` -/

/-- `3` as a complex number, `Re 3 ≥ 2`. -/
theorem qm_three : R.Le (R.ofQ 2) (ofR (R.ofQ 3)).re := R.ofQ_le (by unfold Q.Le; decide)

/-- **`Q(u)·uᵏ e^{−3u}`.** -/
abbrev qmQ (k : Nat) (u : R) : Cx := gWArith (qAdm u) * qmF (ofR (R.ofQ 3)) k u

/-- A bound of `‖uᵏe^{−3u}‖` on `[−A, A]`. -/
abbrev qmB3 (k A : Nat) : Nat := A ^ k * cxB (eMF (-ofR (R.ofQ 3)) (-(ofR (R.ofQ 0))) A)

theorem qm_F3_bd (k A : Nat) (u : R) (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    R.Le (norm (qmF (ofR (R.ofQ 3)) k u)) (R.ofQ (mq (qmB3 k A))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (li_pw_bd k u hu) (qj_eE_bd (-ofR (R.ofQ 3)) (R.ofQ 0) hu)
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (A ^ k))) (.const (mq (cxB (eMF (-ofR (R.ofQ 3)) (-(ofR (R.ofQ 0))) A)))))
      (e2 := .const (mq (qmB3 k A))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))

theorem qm_Q_bd {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (A : Nat) (u : R) (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    R.Le (norm (gWArith (qAdm u))) (R.ofQ (mq (16 * K * spEB A))) :=
  R.le_trans (qm_Q_le hG u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (sp_exp_le hu))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (16 * K))) (.const (mq (spEB A))))
      (e2 := .const (mq (16 * K * spEB A))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))

/-- The modulus of `qmQ k`. -/
abbrev qmQω (K k : Nat) : Nat → Nat → Nat := fun A j =>
  qcω K A (qmB3 k A * (2 * j + 1 + 1)) + qjω (-ofR (R.ofQ 3)) (R.ofQ 0) k A (16 * K * spEB A * (2 * j + 1 + 1))

theorem qmQ_locuc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k : Nat) : LocUC (qmQ k) (qmQω K k) :=
  li_locuc_mul (B1 := fun A => 16 * K * spEB A) (B2 := fun A => qmB3 k A) (qsQ_locuc' hG)
    (qj_locuc (-ofR (R.ofQ 3)) (R.ofQ 0) k) (fun A u hu => qm_Q_bd hG A u hu) (fun A u hu => qm_F3_bd k A u hu)

/-- **Decay of `Q(u)·uᵏ e^{−3u}`.** -/
theorem qmQ_rdecay {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k : Nat) : RDecay (qmQ k) (16 * K * (fact k * 2) * 6) := by
  intro n u hu
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hab : R.Eqv (R.abs u) u := R.abs_of_nonneg hu0
  have hX : R.Le (R.exp (R.abs u) * R.exp (u + -((ofR (R.ofQ 3)).re * u))) (R.ofQ (mq 6) * r2 n) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.le_trans (R.exp_mono ?_) (exp_neg_n_le n))
    refine R.le_trans (R.le_of_eqv (R.add_respects hab (R.eqv_refl _))) (R.le_trans ?_ (R.neg_le_neg hu))
    refine R.le_of_eqv (RE.eqv [u] (e1 := .add (.var 0) (.add (.var 0) (.neg (.mul (.const 3) (.var 0)))))
      (e2 := .neg (.var 0)) fun v => ?_)
    simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv
    simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (3 : Q).num = 3 from rfl,
      show (3 : Q).den = 1 from rfl]; push_cast; iring
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (qm_Q_le hG u) (qm_norm _ k hu0)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (norm_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.abs u), R.exp (u + -((ofR (R.ofQ 3)).re * u))]
    (e1 := .mul (.mul (.const (mq (16 * K))) (.var 0)) (.mul (.const (mq (fact k) * mq 2)) (.var 1)))
    (e2 := .mul (.const (mq (16 * K) * (mq (fact k) * mq 2))) (.mul (.var 0) (.var 1))) fun v => by qrc)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
    (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)))) hX) (R.le_of_eqv ?_)
  exact RE.eqv [r2 n] (e1 := .mul (.const (mq (16 * K) * (mq (fact k) * mq 2))) (.mul (.const (mq 6)) (.var 0)))
    (e2 := .mul (.const (mq (16 * K * (fact k * 2) * 6))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize fact k = F
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-! ## The cosine moment -/

/-- `3 − iz`. -/
abbrev qmA (z : Cx) : Cx := ofR (R.ofQ 3) + -(cI * z)

/-- `3 + iz`. -/
abbrev qmB (z : Cx) : Cx := ofR (R.ofQ 3) + cI * z

theorem qm_lo1 {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq 1))) : R.Le (R.ofQ 2) (R.ofQ 3 + y) := by
  have h : R.Le (-R.ofQ (mq 1)) y :=
    R.le_trans (R.neg_le_neg (R.le_trans (R.neg_le_abs y) hy)) (R.le_of_eqv (RE.eqv [y] (e1 := .neg (.neg (.var 0)))
      (e2 := .var 0) fun v => by qrc))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 2) (e2 := .add (.const 3) (.neg (.const (mq 1)))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)) (R.add_le_add (R.le_refl _) h)

theorem qm_lo1' {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq 1))) : R.Le (R.ofQ 2) (R.ofQ 3 + -y) :=
  qm_lo1 (R.le_of_eqv_of_le (R.abs_neg_eqv y) hy)

theorem qmA_re {z : Cx} (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) : R.Le (R.ofQ 2) (qmA z).re :=
  R.le_trans (qm_lo1 hy) (R.le_of_eqv (RE.eqv [z.re, z.im] (e1 := .add (.const 3) (.var 1))
    (e2 := .add (.const 3) (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1)))))) fun v => by qrc))

theorem qmB_re {z : Cx} (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) : R.Le (R.ofQ 2) (qmB z).re :=
  R.le_trans (qm_lo1' hy) (R.le_of_eqv (RE.eqv [z.re, z.im] (e1 := .add (.const 3) (.neg (.var 1)))
    (e2 := .add (.const 3) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))) fun v => by qrc))

/-- **`P(z) = ½(μ_k(3 − iz) + μ_k(3 + iz))`** `= ∫₀^∞ cos(uz) uᵏ e^{−3u} du`. -/
def qmP {z : Cx} (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) (k : Nat) : Cx :=
  ofR (R.ofQ (invSucc 1)) * (qmu (qmA z) (qmA_re hy) k + qmu (qmB z) (qmB_re hy) k)

theorem qm_expo_alg (u z E : Cx) :
    Eqv (cI * u * z + ((-ofR (R.ofQ 3)) * u + (-(ofR (R.ofQ 0))) * E))
      ((-(ofR (R.ofQ 3) + -(cI * z))) * u + (-(ofR (R.ofQ 0))) * E) :=
  CE.eqv [cI, u, z, E]
    (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.add (.mul (.neg (.const 3)) (.var 1)) (.mul (.neg (.const 0)) (.var 3))))
    (e2 := .add (.mul (.neg (.add (.const 3) (.neg (.mul (.var 0) (.var 2))))) (.var 1)) (.mul (.neg (.const 0)) (.var 3)))
    (fun v => by cering) (fun v => by cering)

theorem qm_expo_alg' (u z E : Cx) :
    Eqv (-(cI * u) * z + ((-ofR (R.ofQ 3)) * u + (-(ofR (R.ofQ 0))) * E))
      ((-(ofR (R.ofQ 3) + cI * z)) * u + (-(ofR (R.ofQ 0))) * E) :=
  CE.eqv [cI, u, z, E]
    (e1 := .add (.mul (.neg (.mul (.var 0) (.var 1))) (.var 2)) (.add (.mul (.neg (.const 3)) (.var 1)) (.mul (.neg (.const 0)) (.var 3))))
    (e2 := .add (.mul (.neg (.add (.const 3) (.mul (.var 0) (.var 2)))) (.var 1)) (.mul (.neg (.const 0)) (.var 3)))
    (fun v => by cering) (fun v => by cering)

theorem qm_cos_alg (h X Y P E A B : Cx) (hA : Eqv (X * E) A) (hB : Eqv (Y * E) B) :
    Eqv (h * (X + Y) * (P * E)) (h * (P * A + P * B)) := by
  refine eqv_trans (CE.eqv [h, X, Y, P, E] (e1 := .mul (.mul (.var 0) (.add (.var 1) (.var 2))) (.mul (.var 3) (.var 4)))
    (e2 := .mul (.var 0) (.add (.mul (.var 3) (.mul (.var 1) (.var 4))) (.mul (.var 3) (.mul (.var 2) (.var 4)))))
    (fun v => by cering) (fun v => by cering)) ?_
  exact mul_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) hA) (mul_respects (eqv_refl _) hB))

/-- **`cos(u z)·uᵏe^{−3u} = ½(uᵏe^{−(3−iz)u} + uᵏe^{−(3+iz)u})`.** -/
theorem qm_cos_pt (u : R) (z : Cx) (k : Nat) :
    Eqv (qsCos u z * qmF (ofR (R.ofQ 3)) k u) (ofR (R.ofQ (invSucc 1)) * (qmF (qmA z) k u + qmF (qmB z) k u)) := by
  have hA : Eqv (paE (cIm u) z * exp (eKf (-ofR (R.ofQ 3)) (-(ofR (R.ofQ 0))) (ofR u)))
      (exp (eKf (-qmA z) (-(ofR (R.ofQ 0))) (ofR u))) :=
    eqv_trans (mul_respects (eqv_symm (paE_eqv _ _)) (eqv_refl _)) (eqv_trans (eqv_symm (exp_add _ _))
      (exp_respects (qm_expo_alg _ _ _)))
  have hB : Eqv (paE (-cIm u) z * exp (eKf (-ofR (R.ofQ 3)) (-(ofR (R.ofQ 0))) (ofR u)))
      (exp (eKf (-qmB z) (-(ofR (R.ofQ 0))) (ofR u))) :=
    eqv_trans (mul_respects (eqv_symm (paE_eqv _ _)) (eqv_refl _)) (eqv_trans (eqv_symm (exp_add _ _))
      (exp_respects (qm_expo_alg' _ _ _)))
  exact qm_cos_alg _ _ _ _ _ _ _ hA hB

/-- The decay of `cos(u z)·uᵏe^{−3u}` (any `z` with `|Im z| ≤ 1`). -/
theorem qm_cos_rdecay {z : Cx} (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) (k : Nat) :
    RDecay (fun u => qsCos u z * qmF (ofR (R.ofQ 3)) k u) (cxM (ofR (R.ofQ (invSucc 1))) * (12 * fact k + 12 * fact k)) :=
  fun n u hu => R.le_of_eqv_of_le (norm_respects (qm_cos_pt u z k))
    (rdecay_cmul' (ofR (R.ofQ (invSucc 1))) (rdecay_add (qm_rdecay (qmA_re hy) k) (qm_rdecay (qmB_re hy) k)) n u hu)

/-- **`∫₀^∞ cos(u z)·uᵏ e^{−3u} du = P(z)`** for `|Im z| ≤ 1` (any continuity/decay data). -/
theorem qm_cos_int {z : Cx} (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) (k : Nat) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun u => qsCos u z * qmF (ofR (R.ofQ 3)) k u) ω)
    (hD : RDecay (fun u => qsCos u z * qmF (ofR (R.ofQ 3)) k u) K) :
    Eqv (HInt _ hU hD) (qmP hy k) := by
  have hUA := qj_locuc (-qmA z) (R.ofQ 0) k
  have hUB := qj_locuc (-qmB z) (R.ofQ 0) k
  have hDA := qm_rdecay (qmA_re hy) k
  have hDB := qm_rdecay (qmB_re hy) k
  have hUs := locuc_add hUA hUB
  have hDs := rdecay_add hDA hDB
  have hUc := locuc_cmul (ofR (R.ofQ (invSucc 1))) hUs
  have hDc := rdecay_cmul' (ofR (R.ofQ (invSucc 1))) hDs
  have e1 := HInt_congr hU hD hUc hDc (fun u => qm_cos_pt u z k)
  have e2 := HInt_cmul (ofR (R.ofQ (invSucc 1))) hUs hDs hUc hDc
  have e3 := HInt_add hUA hDA hUB hDB hUs hDs
  exact eqv_trans e1 (eqv_trans e2 (mul_respects (eqv_refl _) e3))

end Cx

end TDLean.Constructive
