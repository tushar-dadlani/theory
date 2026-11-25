/-
  TDLean.PureReal.CThetaArc308 -- **H256: the theta functional equation on the arc, with no axioms at all** (the parts of `TDLean.Constructive.CxThetaArc` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave303.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaCFE308
import TDLean.PureReal.CZPtGen308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

section Chain
variable {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) {Bb : Nat} (hbB : Q.Le b (qn Bb)) {m : Nat}
  (hm : Q.Le (qn 4 * rho m) 1)

/-- `DS ⊆ DB`. -/
theorem DS_DB {z0 : C} {m : Nat} {w : C} (h : DS z0 m w) : DB z0 m w :=
  R.le_trans h (R.ofQ_le (Q.mul_le_mul (Q.ofNat_nonneg 3) (mq_le_of (by decide)) (Q.invSucc_nonneg m) (Q.le_refl _)))

include hB hb hbB hm in
/-- **One disc**: if `Θ` vanishes at the points `i y₀ + d/(j+1)` (`j ≥ 4m+3`), it vanishes on
  `‖z − i y₀‖ ≤ 1/(4m+4)`. -/
theorem disc_zero {y0 : Q} (hy : Q.Le (Q.abs y0 + qn 4 * rho m) b) {d : C}
    (hd : ∀ (a : C) (n : Nat), R.Eqv (n1 (pow d n * a)) (n1 a)) (hd1 : R.Le (n1 d) (R.ofQ 1))
    (h0 : ∀ j, 4 * m + 3 ≤ j → Eqv (ThF b hB hb (segPt (ctrI y0) d j)) (ofR (R.ofQ 0)))
    {z : C} (hz : R.Le (n1 (z + -ctrI y0)) (R.ofQ (invSucc (4 * m + 3)))) : Eqv (ThF b hB hb z) (ofR (R.ofQ 0)) := by
  obtain ⟨ωD, hD⟩ := ThF_deriv hB hb hbB
  obtain ⟨ωU, hU⟩ := ThF_ucs hB hb hbB
  have hsub : ∀ w, DB (ctrI y0) m w → BoxS b w := fun w hw => DBi_box hm hy hw
  have hF := hasDerivOnD_mono hsub hD
  exact ident_disc (BS := BTh Kk) hF (ThF_respects b hB hb) (ThF'_respects b hB hb) (fun w hw => ThF_bd hB hb (hsub w hw))
    (fun w hw => ThF'_bd hB hb (hsub w hw))
    (fun k z w hz hw h => hU k z w (hsub z (DS_DB hz)) (hsub w (DS_DB hw)) h)
    (fun w hw => ThF_bd hB hb (hsub w (DS_DB hw))) hd hd1 h0 hz

/-- Shifting a strict inequality of rationals by a constant. -/
def ltQ_shift (c : Q) {a b : Q} (h : R.Lt (R.ofQ a) (R.ofQ b)) : R.Lt (R.ofQ (c + a)) (R.ofQ (c + b)) :=
  ⟨h.n, by
    have w : Q.Lt (a + (invSucc h.n + invSucc h.n)) b := h.witness
    show Q.Lt ((c + a) + (invSucc h.n + invSucc h.n)) (c + b)
    have e1 : Q.Eqv ((c + a) + (invSucc h.n + invSucc h.n)) ((a + (invSucc h.n + invSucc h.n)) + c) := by
      generalize invSucc h.n = s; pring
    have e2 : Q.Eqv (b + c) (c + b) := by pring
    exact Q.lt_of_le_of_lt (Q.le_of_eqv e1) (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le w (Q.le_refl c)) (Q.le_of_eqv e2))⟩

/-- The centre `i k r₀`. -/
abbrev yK (m k : Nat) : Q := qn k * invSucc (4 * m + 3)

theorem yK_nonneg (m k : Nat) : Q.Le 0 (yK m k) := Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)

theorem yK_mono {m k K : Nat} (h : k ≤ K) : Q.Le (yK m k) (yK m K) :=
  Q.mul_le_mul (Q.ofNat_nonneg _) (mq_le_of h) (Q.invSucc_nonneg _) (Q.le_refl _)

/-- The disc at `i k r₀` lies in the box when `k ≤ K` and `(K) r₀ + 4/(m+1) ≤ b`. -/
theorem yK_box {m k K : Nat} (hk : k ≤ K) {b : Q} (hK : Q.Le (yK m K + qn 4 * rho m) b) :
    Q.Le (Q.abs (yK m k) + qn 4 * rho m) b :=
  Q.le_trans (Q.add_le_add (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_of_nonneg (yK_nonneg m k))) (yK_mono hk)) (Q.le_refl _)) hK

/-! ## The directions `1` and `−i` -/

theorem norm_negcI_pow_mul (a : C) : ∀ n, R.Eqv (n1 (pow (-I) n * a)) (n1 a)
  | 0 => n1_respects (one_mul_eqv' a)
  | n + 1 => by
    have e : Eqv (pow (-I) (n + 1) * a) (pow (-I) n * (-I * a)) := mul_assoc3 _ _ _
    refine R.eqv_trans (n1_respects e) (R.eqv_trans (norm_negcI_pow_mul (-I * a) n) ?_)
    refine R.eqv_trans (n1_respects (⟨RE.eqvQ [a.re, a.im] (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1))))
      (e2 := .neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))) (by decide +kernel),
      RE.eqvQ [a.re, a.im] (e1 := .add (.mul (.neg (.const 0)) (.var 1)) (.mul (.neg (.const 1)) (.var 0)))
      (e2 := .neg (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))) (by decide +kernel)⟩ :
      Eqv (-I * a) (-(I * a)))) (R.eqv_trans (n1_neg _) (norm_abs_cI_mul a))

theorem norm_negcI_le : R.Le (n1 (-I)) (R.ofQ 1) := R.le_trans norm_mcI_le1 (R.ofQ_le (by decide))

/-- The point `i y₀ + 1/(j+1)` is the real point `(1/(j+1), 0)` when `y₀ = 0`. -/
theorem ctheta_re1a  (j : Nat) :
    Q.Eqv ((0) + (((1) * (invSucc j)) + (-((0) * (0))))) (invSucc j) := by pring

theorem ctheta_re2a  (j : Nat) :
    Q.Eqv ((0) + (((1) * (0)) + ((0) * (invSucc j)))) (0) := by pring

theorem segPt_real (j : Nat) : Eqv (segPt (ctrI 0) (ofR (R.ofQ 1)) j) ⟨R.ofQ (invSucc j), R.ofQ 0⟩ :=
  ⟨RE.eqv [] (e1 := .add (.const 0) (.add (.mul (.const 1) (.const (invSucc j))) (.neg (.mul (.const 0) (.const 0)))))
      (e2 := .const (invSucc j)) fun v => ctheta_re1a j,
   RE.eqv [] (e1 := .add (.const 0) (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const (invSucc j)))))
      (e2 := .const 0) fun v => ctheta_re2a j⟩

/-- The point `i y₀ − i/(j+1)` is `(0, y₀ − 1/(j+1))`. -/
theorem ctheta_re3  (j : Nat) :
    Q.Eqv ((0) + (((-(0)) * (invSucc j)) + (-((-(1)) * (0))))) (0) := by pring

theorem ctheta_re4 (y0 : Q) (j : Nat) :
    Q.Eqv ((y0) + (((-(0)) * (0)) + ((-(1)) * (invSucc j)))) (y0 + -invSucc j) := by pring

theorem segPt_down (y0 : Q) (j : Nat) : Eqv (segPt (ctrI y0) (-I) j) ⟨R.ofQ 0, R.ofQ (y0 + -invSucc j)⟩ :=
  ⟨RE.eqv [] (e1 := .add (.const 0) (.add (.mul (.neg (.const 0)) (.const (invSucc j))) (.neg (.mul (.neg (.const 1)) (.const 0)))))
      (e2 := .const 0) fun v => ctheta_re3 j,
   RE.eqv [] (e1 := .add (.const y0) (.add (.mul (.neg (.const 0)) (.const 0)) (.mul (.neg (.const 1)) (.const (invSucc j)))))
      (e2 := .const (y0 + -invSucc j)) fun v => ctheta_re4 y0 j⟩

/-- `‖(0, y) − i y₀‖ = |y − y₀|`. -/
theorem norm_vert (y : R) (y0 : Q) : R.Eqv (n1 ((⟨R.ofQ 0, y⟩ : C) + -ctrI y0)) (R.abs (y + -R.ofQ y0)) := by
  show R.Eqv (R.abs (R.ofQ 0 + -R.ofQ 0) + R.abs (y + -R.ofQ y0)) (R.abs (y + -R.ofQ y0))
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects (R.add_neg_self' _)) R.abs_zero_eqv) (R.eqv_refl _)) ?_
  exact RE.eqvQ [R.abs (y + -R.ofQ y0)] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (by decide +kernel)

include hB hb hbB hm in
/-- **The chain**: `Θ = 0` on every disc `‖z − i k r₀‖ ≤ r₀`, `k ≤ K`. -/
theorem chain_zero {K : Nat} (hK : Q.Le (yK m K + qn 4 * rho m) b) :
    ∀ k, k ≤ K → ∀ z, R.Le (n1 (z + -ctrI (yK m k))) (R.ofQ (invSucc (4 * m + 3))) →
      Eqv (ThF b hB hb z) (ofR (R.ofQ 0)) := by
  intro k
  induction k with
  | zero =>
    intro _ z hz
    refine disc_zero hB hb hbB hm (yK_box (Nat.zero_le K) hK) dir_one rs_norm_one_le (fun j hj => ?_) hz
    have e : Eqv (segPt (ctrI (yK m 0)) (ofR (R.ofQ 1)) j) ⟨R.ofQ (invSucc j), R.ofQ 0⟩ :=
      eqv_trans (add_respects (⟨R.eqv_refl _, R.ofQ_eqv (by pring)⟩ : Eqv (ctrI (yK m 0)) (ctrI 0)) (eqv_refl _)) (segPt_real j)
    refine eqv_trans (ThF_respects b hB hb e) (ThF_real hB hb ?_)
    exact R.le_of_eqv_of_le (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (Q.abs_of_nonneg (Q.invSucc_nonneg j)))) (R.ofQ_le (Q.invSucc_le_one j))
  | succ k ih =>
    intro hk z hz
    refine disc_zero hB hb hbB hm (yK_box hk hK) (fun a n => norm_negcI_pow_mul a n) norm_negcI_le (fun j hj => ?_) hz
    -- the point `i((k+1) r₀ − 1/(j+1))` lies in the disc at `i k r₀`
    have hj' : Q.Le (invSucc j) (invSucc (4 * m + 3)) := Q.invSucc_anti hj
    have hdist : R.Le (n1 ((⟨R.ofQ 0, R.ofQ (yK m (k + 1) + -invSucc j)⟩ : C) + -ctrI (yK m k))) (R.ofQ (invSucc (4 * m + 3))) := by
      refine R.le_of_eqv_of_le (norm_vert _ _) ?_
      have e : R.Eqv (R.ofQ (yK m (k + 1) + -invSucc j) + -R.ofQ (yK m k)) (R.ofQ (invSucc (4 * m + 3) + -invSucc j)) := by
        refine R.eqv_trans (R.add_respects (R.eqv_refl _) (negq' _)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_))
        unfold yK; generalize invSucc (4 * m + 3) = r; generalize invSucc j = q
        pring
      refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_of_eqv_of_le (R.abs_ofQ_eqv _) (R.ofQ_le ?_))
      have hnn : Q.Le 0 (invSucc (4 * m + 3) + -invSucc j) :=
        Q.le_of_eqv_of_le (by generalize invSucc (4 * m + 3) = r; pring : Q.Eqv (invSucc (4 * m + 3) + -invSucc (4 * m + 3)) 0)
          (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' hj'))
      have hle : Q.Le (invSucc (4 * m + 3) + -invSucc j) (invSucc (4 * m + 3)) :=
        Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.invSucc_nonneg j)))
          (by generalize invSucc (4 * m + 3) = r; pring)
      exact Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_of_nonneg hnn)) hle
    exact eqv_trans (ThF_respects b hB hb (segPt_down _ j)) (ih (Nat.le_of_succ_le hk) _ hdist)

/-! ## The cover -/

include hB hb hbB hm in
/-- **`Θ(iy) = 0` for `0 ≤ y ≤ (k+1) r₀`**, `k + 1 ≤ K`. -/
theorem cover_zero {K : Nat} (hK : Q.Le (yK m K + qn 4 * rho m) b) :
    ∀ k, k + 1 ≤ K → ∀ y : R, R.Le (R.ofQ 0) y → R.Le y (R.ofQ (yK m (k + 1))) →
      Eqv (ThF b hB hb ⟨R.ofQ 0, y⟩) (ofR (R.ofQ 0)) := by
  intro k
  induction k with
  | zero =>
    intro hk y hy0 hy1
    refine chain_zero hB hb hbB hm hK 0 (Nat.zero_le _) _ (R.le_of_eqv_of_le (norm_vert y _) ?_)
    have e : R.Eqv (R.abs (y + -R.ofQ (yK m 0))) y := by
      have e0 : R.Eqv (-R.ofQ (yK m 0)) (R.ofQ 0) :=
        R.eqv_trans (negq' _) (R.ofQ_eqv (by pring : Q.Eqv (-(qn 0 * invSucc (4 * m + 3))) 0))
      exact R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) e0) (R.add_zero0 _))) (R.abs_of_nonneg' hy0)
    exact R.le_of_eqv_of_le e (R.le_of_le_of_eqv hy1 (R.ofQ_eqv (by unfold yK; pring)))
  | succ k ih =>
    intro hk y hy0 hy1
    -- cotransitivity at `k r₀ + 1/(8m+8) < (k+1) r₀`
    have hlt := ltQ_shift (yK m k) (ltQ_margin (4 * m + 3))
    have eK : Q.Eqv (yK m k + invSucc (4 * m + 3)) (yK m (k + 1)) := by
      unfold yK; generalize invSucc (4 * m + 3) = r
      pring
    have hlt' : R.Lt (R.ofQ (yK m k + invSucc (2 * (4 * m + 3) + 1))) (R.ofQ (yK m k + invSucc (4 * m + 3))) := hlt
    rcases hlt'.cotrans y with hA | hB'
    · -- `y > k r₀` and `y ≤ (k+2) r₀`: the disc at `i(k+1) r₀`
      refine chain_zero hB hb hbB hm hK (k + 1) (Nat.le_of_succ_le hk) _ (R.le_of_eqv_of_le (norm_vert y _) ?_)
      have hyk : R.Le (R.ofQ (yK m k)) y :=
        R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right (Q.invSucc_nonneg _))) (R.le_of_lt hA)
      have qlo : Q.Eqv (yK m k + -yK m (k + 1)) (-invSucc (4 * m + 3)) := by
        unfold yK; generalize invSucc (4 * m + 3) = r
        pring
      have qhi : Q.Eqv (yK m (k + 2) + -yK m (k + 1)) (invSucc (4 * m + 3)) := by
        unfold yK; generalize invSucc (4 * m + 3) = r
        pring
      have hlo : R.Le (R.ofQ (-invSucc (4 * m + 3))) (y + -R.ofQ (yK m (k + 1))) :=
        R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq' _))
          (R.eqv_trans R.ofQ_add (R.ofQ_eqv qlo))))) (R.add_le_add hyk (R.le_refl _))
      have hhi : R.Le (y + -R.ofQ (yK m (k + 1))) (R.ofQ (invSucc (4 * m + 3))) :=
        R.le_trans (R.add_le_add hy1 (R.le_refl _)) (R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq' _))
          (R.eqv_trans R.ofQ_add (R.ofQ_eqv qhi))))
      exact R.abs_le_of_two hlo hhi
    · exact ih (Nat.le_of_succ_le hk) y hy0 (R.le_of_le_of_eqv (R.le_of_lt hB') (R.ofQ_eqv eK))


/-! ## The functional equation on the arc -/

include hB hb hbB hm in
/-- **The theta functional equation on the arc**: for `0 ≤ y ≤ φ` (with `φ ≤ (K+1) r₀` and
  `(K+1) r₀ + 4/(m+1) ≤ b`), `Θ(iy) = 0`. -/
theorem ThF_arc {K : Nat} (hK : Q.Le (yK m (K + 1) + qn 4 * rho m) b) {φ : Q} (hφK : Q.Le φ (yK m (K + 1)))
    {y : R} (hy0 : R.Le (R.ofQ 0) y) (hy1 : R.Le y (R.ofQ φ)) : Eqv (ThF b hB hb ⟨R.ofQ 0, y⟩) (ofR (R.ofQ 0)) :=
  cover_zero hB hb hbB hm hK K (Nat.le_refl _) y hy0 (R.le_trans hy1 (R.ofQ_le hφK))

/-- Unfolding `Θ(z) = 0` on the box: **`Ψ(−z) = e^{z/2} Ψ(z) + (e^{z/2} − 1)/2`**. -/
theorem theta_fe_of_ThF {z : C} (hz : BoxS b z) (h0 : Eqv (ThF b hB hb z) (ofR (R.ofQ 0))) :
    Eqv (Psi Kk (-z) (hB _ (BoxS_neg hz))) (cexp (hf * z) * Psi Kk z (hB _ hz) + hf * (cexp (hf * z) + -ofR (R.ofQ 1))) := by
  have ec := clTh_on hz
  have e1 : Eqv (Psi Kk (-clTh b z) (negclTh_DK hB hb z)) (Psi Kk (-z) (hB _ (BoxS_neg hz))) := Psi_respects (neg_respects ec) _ _
  have e2 : Eqv (cexp (hf * clTh b z) * Psi Kk (clTh b z) (clTh_DK hB hb z)) (cexp (hf * z) * Psi Kk z (hB _ hz)) :=
    mul_respects (cexp_respects (mul_respects (eqv_refl _) ec)) (Psi_respects ec _ _)
  have e3 : Eqv (hf * (cexp (hf * clTh b z) + -ofR (R.ofQ 1))) (hf * (cexp (hf * z) + -ofR (R.ofQ 1))) :=
    mul_respects (eqv_refl _) (add_respects (cexp_respects (mul_respects (eqv_refl _) ec)) (eqv_refl _))
  have h := eqv_trans (eqv_symm (add_respects (add_respects e1 (neg_respects e2)) (neg_respects e3))) h0
  -- `A − B − C = 0 ⇒ A = B + C`
  generalize Psi Kk (-z) (hB _ (BoxS_neg hz)) = A at h ⊢
  generalize cexp (hf * z) * Psi Kk z (hB _ hz) = B at h ⊢
  generalize hf * (cexp (hf * z) + -ofR (R.ofQ 1)) = C at h ⊢
  have e : Eqv A ((A + -B + -C) + (B + C)) :=
    ⟨RE.eqvQ [A.re, B.re, C.re] (e1 := .var 0) (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.add (.var 1) (.var 2)))
        (by decide +kernel),
     RE.eqvQ [A.im, B.im, C.im] (e1 := .var 0) (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.add (.var 1) (.var 2)))
        (by decide +kernel)⟩
  exact eqv_trans e (eqv_trans (add_respects h (eqv_refl _)) (zero_add' _))

/-- The point `(0, y)` lies in the box for `0 ≤ y ≤ φ ≤ b`. -/
theorem box_vert {b φ : Q} (hφb : Q.Le φ b) {y : R} (hy0 : R.Le (R.ofQ 0) y) (hy1 : R.Le y (R.ofQ φ)) :
    BoxS b ⟨R.ofQ 0, y⟩ :=
  ⟨R.le_of_eqv_of_le R.abs_zero_eqv (R.ofQ_le (by decide)), R.le_of_eqv_of_le (R.abs_of_nonneg' hy0) (R.le_trans hy1 (R.ofQ_le hφb))⟩

include hB hb hbB hm in
/-- **`ψ(e^{−iy}) = e^{iy/2} ψ(e^{iy}) + (e^{iy/2} − 1)/2` for `0 ≤ y ≤ φ`.** -/
theorem theta_fe_arc {K : Nat} (hK : Q.Le (yK m (K + 1) + qn 4 * rho m) b) {φ : Q} (hφK : Q.Le φ (yK m (K + 1)))
    {y : R} (hy0 : R.Le (R.ofQ 0) y) (hy1 : R.Le y (R.ofQ φ)) (hz : BoxS b ⟨R.ofQ 0, y⟩) :
    Eqv (Psi Kk (-(⟨R.ofQ 0, y⟩ : C)) (hB _ (BoxS_neg hz)))
      (cexp (hf * (⟨R.ofQ 0, y⟩ : C)) * Psi Kk (⟨R.ofQ 0, y⟩ : C) (hB _ hz) + hf * (cexp (hf * (⟨R.ofQ 0, y⟩ : C)) + -ofR (R.ofQ 1))) :=
  theta_fe_of_ThF hB hb hz (ThF_arc hB hb hbB hm hK hφK hy0 hy1)

end Chain

end C

end TDLean.PureReal
