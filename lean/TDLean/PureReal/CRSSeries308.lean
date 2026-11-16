/-
  TDLean.PureReal.CRSSeries308 -- **H261: the ray integral is the series of incomplete-gamma integrals, with no axioms at all** (the parts of `TDLean.Constructive.CxRSSeries` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave308.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRSGamRot308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## The ray terms -/

/-- `iφ`. -/
abbrev cYφ (φ : Q) : C := ⟨R.ofQ 0, R.ofQ φ⟩

/-- `λₙ = π(n+1)² e^{iφ} = e^{Lₙ + iφ}`. -/
abbrev lamRS (n : Nat) (φ : Q) : C := cexp (⟨R.Lm n, R.ofQ φ⟩ : C)

theorem lamRS_re_ge {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) :
    R.Le (R.ofQ (invSucc Kk)) (lamRS n φ).re :=
  lam_re_ge hc hφ (R.Lm_nonneg n)

theorem pt_split (u : R) (φ : Q) : Eqv (⟨u, R.ofQ φ⟩ : C) (ofR u + cYφ φ) :=
  ⟨RE.eqvQ [u] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) (by decide +kernel),
   RE.eqvQ [R.ofQ φ] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) (by decide +kernel)⟩

theorem lam_comm_alg (A B C : C) : Eqv (A * (B * C)) (B * (A * C)) :=
  CE.eqvQ [A, B, C] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (by decide +kernel) (by decide +kernel)

/-- `λ'ₙ e^{u+iφ} = eᵘ λₙ`. -/
theorem lamRS_term (n : Nat) (φ : Q) (u : R) :
    Eqv (ofR (lamN n) * cexp (⟨u, R.ofQ φ⟩ : C)) (cexp (ofR u) * lamRS n φ) := by
  have e1 : Eqv (ofR (lamN n)) (cexp (ofR (R.Lm n))) := eqv_symm (cexp_ofR _)
  have e2 : Eqv (cexp (⟨u, R.ofQ φ⟩ : C)) (cexp (ofR u) * cexp (cYφ φ)) :=
    eqv_trans (cexp_respects (pt_split u φ)) (cexp_add _ _)
  have e3 : Eqv (cexp (ofR (R.Lm n)) * cexp (cYφ φ)) (lamRS n φ) :=
    eqv_trans (eqv_symm (cexp_add _ _)) (cexp_respects (eqv_symm (pt_split _ φ)))
  exact eqv_trans (mul_respects e1 e2) (eqv_trans (lam_comm_alg _ _ _) (mul_respects (eqv_refl _) e3))

theorem negmul_alg2 (A B : C) : Eqv ((-A) * B) (-(A * B)) :=
  CE.eqvQ [A, B] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1)))
    (by decide +kernel) (by decide +kernel)

/-- **The ray term**: `e^{v(u+iφ)} e^{−λ'ₙ e^{u+iφ}} = e^{ivφ} e^{vu − λₙ eᵘ}`. -/
theorem ray_term (v : C) (n : Nat) (φ : Q) (u : R) :
    Eqv (cexp (v * (⟨u, R.ofQ φ⟩ : C)) * tmC n (⟨u, R.ofQ φ⟩ : C)) (cexp (v * cYφ φ) * eE v (-lamRS n φ) u) := by
  have eL : Eqv ((-(ofR (lamN n))) * cexp (⟨u, R.ofQ φ⟩ : C)) (-(cexp (ofR u) * lamRS n φ)) :=
    eqv_trans (negmul_alg2 _ _) (neg_respects (lamRS_term n φ u))
  refine eqv_trans (eqv_symm (cexp_add _ _)) (eqv_trans (cexp_respects (eqv_trans (add_respects
    (mul_respects (eqv_refl _) (pt_split u φ)) eL) (hg_top_alg v (lamRS n φ) (ofR u) (cYφ φ) (cexp (ofR u)))))
    (cexp_add _ _))

/-- The bound of the ray terms. -/
abbrev KTr (S Kk Bb : Nat) : Nat := 2 * eB (S * Bb) * (Kk + 1) * eB ((S + 1) * (S + 1) * (Kk + 1)) * 6

/-- `‖e^{v(u+iφ)}‖ ≤ 2 e^{Su} eB(S Bb)` for `u ≥ 0`. -/
theorem exp_ray_bd {v : C} {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {φ : Q} (hφ : Q.Le 0 φ) {Bb : Nat}
    (hbB : Q.Le φ (qn Bb)) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (n1 (cexp (v * (⟨u, R.ofQ φ⟩ : C)))) (R.ofQ (qn 2) * (R.exp (R.ofQ (qn S) * u) * R.ofQ (qn (eB (S * Bb))))) := by
  have hS0 : R.Le (R.ofQ 0) (R.ofQ (qn S)) := R.ofQ_le (Q.ofNat_nonneg _)
  refine R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) ?_)
  refine R.le_trans (R.exp_mono (re_wu_le hS hu (R.ofQ_le hφ) (R.le_refl _))) (R.le_trans (R.le_of_eqv (R.exp_add _ _)) ?_)
  refine R.mul_le_mul_left (R.exp_nonneg _) (R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_left hS0 (R.ofQ_le hbB))
    (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))) ?_)
  exact R.le_of_eqv_of_le (R.exp_respects (R.ofQ_eqv (show Q.Eqv (qn S * qn Bb) (qn (S * Bb)) by pring)))
    (exp_le_eB (S * Bb))

/-- `e^{Su} e^{−2κ(eᵘ−1)} (Kk+1) ≤ (Kk+1) eB(A) · 6 (m+1)^{−2}` for `u ≥ m`. -/
theorem crsser_re1 (v0 v1 : Q) (Kk : Nat) :
    Q.Eqv ((v0) * ((v1) * (qn (Kk + 1)))) ((qn (Kk + 1)) * ((v0) * (v1))) := by pring

theorem crsser_re2 (v0 : Q) (Kk S : Nat) :
    Q.Eqv ((qn (Kk + 1)) * ((qn (eB ((S + 1) * (S + 1) * (Kk + 1)))) * ((qn 6) * (v0)))) ((qn ((Kk + 1) * eB ((S + 1) * (S + 1) * (Kk + 1)) * 6)) * (v0)) := by generalize eB ((S + 1) * (S + 1) * (Kk + 1)) = E0; pring

theorem absorb_ray {S Kk : Nat} {m : Nat} {u : R} (hu : R.Le (R.ofQ (qn m)) u) :
    R.Le (R.exp (R.ofQ (qn S) * u) * (decF Kk u * R.ofQ (qn (Kk + 1))))
      (R.ofQ (qn ((Kk + 1) * eB ((S + 1) * (S + 1) * (Kk + 1)) * 6)) * r2 m) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu
  have hA := exp_absorb (S := S) (Kk := Kk) hu0
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (qn S) * u), decF Kk u]
    (e1 := .mul (.var 0) (.mul (.var 1) (.const (qn (Kk + 1))))) (e2 := .mul (.const (qn (Kk + 1))) (.mul (.var 0) (.var 1)))
    fun v => crsser_re1 (v 0) (v 1) Kk)) ?_
  show R.Le (R.ofQ (qn (Kk + 1)) * (R.exp (R.ofQ (qn S) * u) * decF Kk u)) _
  refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans hA (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.exp_mono (R.neg_le_neg hu)) (exp_neg_n_le m))))) (R.le_of_eqv ?_)
  exact RE.eqv [r2 m] (e1 := .mul (.const (qn (Kk + 1))) (.mul (.const (qn (eB ((S + 1) * (S + 1) * (Kk + 1))))) (.mul (.const (qn 6)) (.var 0))))
    (e2 := .mul (.const (qn ((Kk + 1) * eB ((S + 1) * (S + 1) * (Kk + 1)) * 6))) (.var 0)) fun v => crsser_re2 (v 0) Kk S

/-- **The ray terms**: `‖e^{v(u+iφ)} tₙ(u+iφ)‖ ≤ KTr (n+1)^{−2} (m+1)^{−2}` for `u ≥ m`. -/
theorem crsser_re3 (v0 v1 v2 : Q) (S Bb Kk : Nat) :
    Q.Eqv (((qn 2) * ((v0) * (qn (eB (S * Bb))))) * (((v1) * (qn (Kk + 1))) * (v2))) ((qn (2 * eB (S * Bb))) * ((v2) * ((v0) * ((v1) * (qn (Kk + 1)))))) := by generalize eB (S * Bb) = E0; pring

theorem crsser_re4 (v0 v1 : Q) (S Bb Kk : Nat) :
    Q.Eqv ((qn (2 * eB (S * Bb))) * ((v0) * ((qn ((Kk + 1) * eB ((S + 1) * (S + 1) * (Kk + 1)) * 6)) * (v1)))) ((qn (KTr S Kk Bb)) * ((v0) * (v1))) := by unfold KTr; generalize eB (S * Bb) = E0; generalize eB ((S + 1) * (S + 1) * (Kk + 1)) = E1; pring

theorem ray_term_bd {v : C} {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Le 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) (n : Nat) {m : Nat} {u : R} (hu : R.Le (R.ofQ (qn m)) u) :
    R.Le (n1 (cexp (v * (⟨u, R.ofQ φ⟩ : C)) * tmC n (⟨u, R.ofQ φ⟩ : C))) (R.ofQ (qn (KTr S Kk Bb)) * (r2 n * r2 m)) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu
  have hE := exp_ray_bd hS hφ hbB hu0
  have hP := tmC_strip hc hu0 (R.le_refl _) (R.ofQ_le hφ) (R.le_refl _) n (u := (⟨u, R.ofQ φ⟩ : C))
  have hE0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (qn S) * u) * R.ofQ (qn (eB (S * Bb)))) :=
    R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (Q.ofNat_nonneg _))
  have hP0 : R.Le (R.ofQ 0) ((decF Kk u * R.ofQ (qn (Kk + 1))) * r2 n) :=
    R.mul_nonneg (R.mul_nonneg (decF_nonneg _ _) (R.ofQ_le (Q.ofNat_nonneg _))) (R.rpow_nonneg _ _)
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hE hP (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hE0) (n1_nonneg _)) ?_)
  have hab := absorb_ray (S := S) (Kk := Kk) hu
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (qn S) * u), decF Kk u, r2 n]
    (e1 := .mul (.mul (.const (qn 2)) (.mul (.var 0) (.const (qn (eB (S * Bb)))))) (.mul (.mul (.var 1) (.const (qn (Kk + 1)))) (.var 2)))
    (e2 := .mul (.const (qn (2 * eB (S * Bb)))) (.mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.const (qn (Kk + 1)))))))
    fun v => crsser_re3 (v 0) (v 1) (v 2) S Bb Kk)) ?_
  show R.Le (R.ofQ (qn (2 * eB (S * Bb))) * (r2 n * (R.exp (R.ofQ (qn S) * u) * (decF Kk u * R.ofQ (qn (Kk + 1)))))) _
  refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.mul_le_mul_left (R.rpow_nonneg _ _) hab)) (R.le_of_eqv ?_)
  exact RE.eqv [r2 n, r2 m] (e1 := .mul (.const (qn (2 * eB (S * Bb)))) (.mul (.var 0) (.mul (.const (qn ((Kk + 1) * eB ((S + 1) * (S + 1) * (Kk + 1)) * 6))) (.var 1))))
    (e2 := .mul (.const (qn (KTr S Kk Bb))) (.mul (.var 0) (.var 1))) fun v => crsser_re4 (v 0) (v 1) S Bb Kk

/-- `‖e^{−ivφ}‖ ≤ 2 eB(S Bb)`. -/
theorem exp_negY_bd {v : C} {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {φ : Q} (hφ : Q.Le 0 φ) {Bb : Nat}
    (hbB : Q.Le φ (qn Bb)) : R.Le (n1 (cexp (-(v * cYφ φ)))) (R.ofQ (qn (2 * eB (S * Bb)))) := by
  have hS0 : R.Le (R.ofQ 0) (R.ofQ (qn S)) := R.ofQ_le (Q.ofNat_nonneg _)
  have hre : R.Le (-(v * cYφ φ)).re (R.ofQ (qn S) * R.ofQ φ) := by
    show R.Le (-(v.re * R.ofQ 0 + -(v.im * R.ofQ φ))) _
    refine R.le_trans (R.le_of_eqv (RE.eqvQ [v.re, v.im, R.ofQ φ] (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.var 2)))))
      (e2 := .mul (.var 1) (.var 2)) (by decide +kernel))) ?_
    exact rmul_le2 (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_im_le v) hS)) (R.le_refl _) hS0 (R.ofQ_le hφ)
  have h1 : R.Le (R.exp (-(v * cYφ φ)).re) (R.ofQ (qn (eB (S * Bb)))) := by
    refine R.le_trans (R.exp_mono hre) (R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_left hS0 (R.ofQ_le hbB))
      (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))) ?_)
    exact R.le_of_eqv_of_le (R.exp_respects (R.ofQ_eqv (show Q.Eqv (qn S * qn Bb) (qn (S * Bb)) by pring)))
      (exp_le_eB (S * Bb))
  have e2 : R.Eqv (R.ofQ (qn 2) * R.ofQ (qn (eB (S * Bb)))) (R.ofQ (qn (2 * eB (S * Bb)))) :=
    R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by
      generalize eB (S * Bb) = E; pring))
  exact R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) h1) (R.le_of_eqv e2))

/-- The bound of the incomplete-gamma integrands on the ray, with the decay in `n` and in `u`. -/
abbrev KTe (S Kk Bb : Nat) : Nat := 2 * eB (S * Bb) * KTr S Kk Bb

/-- **`‖e^{vu − λₙ eᵘ}‖ ≤ KTe (n+1)^{−2} (m+1)^{−2}`** for `u ≥ m`. -/
theorem crsser_re5 (v0 : Q) (S Bb Kk : Nat) :
    Q.Eqv ((qn (2 * eB (S * Bb))) * ((qn (KTr S Kk Bb)) * (v0))) ((qn (KTe S Kk Bb)) * (v0)) := by unfold KTe KTr; generalize eB (S * Bb) = E0; generalize eB ((S + 1) * (S + 1) * (Kk + 1)) = E1; pring

theorem eE_lam_bd {v : C} {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Le 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) (n : Nat) {m : Nat} {u : R} (hu : R.Le (R.ofQ (qn m)) u) :
    R.Le (n1 (eE v (-lamRS n φ) u)) (R.ofQ (qn (KTe S Kk Bb)) * (r2 n * r2 m)) := by
  have e : Eqv (eE v (-lamRS n φ) u) (cexp (-(v * cYφ φ)) * (cexp (v * (⟨u, R.ofQ φ⟩ : C)) * tmC n (⟨u, R.ofQ φ⟩ : C))) :=
    eqv_trans (eqv_symm (expneg_cancel _ _)) (mul_respects (eqv_refl _) (eqv_symm (ray_term v n φ u)))
  refine R.le_of_eqv_of_le (n1_respects e) (R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (exp_negY_bd hS hφ hbB)
    (ray_term_bd hS hc hφ hbB n hu) (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [r2 n * r2 m] (e1 := .mul (.const (qn (2 * eB (S * Bb)))) (.mul (.const (qn (KTr S Kk Bb))) (.var 0)))
    (e2 := .mul (.const (qn (KTe S Kk Bb))) (.var 0)) fun v => crsser_re5 (v 0) S Bb Kk

/-! ## The series of ray integrals -/

/-- **The ray integrals are summable**: `‖T_{λₙ}(v)‖ ≤ 4 KTe (n+1)^{−2}`. -/
theorem crsser_re6 (v0 v1 : Q) (S Kk Bb : Nat) :
    Q.Eqv ((qn (KTe S Kk Bb)) * ((v0) * (v1))) (((qn (KTe S Kk Bb)) * (v0)) * (v1)) := by unfold KTe KTr; generalize eB (S * Bb) = E0; generalize eB ((S + 1) * (S + 1) * (Kk + 1)) = E1; pring

theorem crsser_re7 (v0 : Q) (S Kk Bb : Nat) :
    Q.Eqv (((qn (KTe S Kk Bb)) * (v0)) * (qn 4)) ((qn (KTe S Kk Bb * 4)) * (v0)) := by unfold KTe KTr; generalize eB (S * Bb) = E0; generalize eB ((S + 1) * (S + 1) * (Kk + 1)) = E1; pring

theorem Tser_dbound {v : C} {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) :
    DBound (fun n => Tint v (lamRS n φ) hS (lamRS_re_ge hc hφ n)) (KTe S Kk Bb * 4) 0 := by
  intro n
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (qn (KTe S Kk Bb)) * r2 n) := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_nonneg _ _)
  unfold Tint
  refine R.le_trans (HInt_le _ _ hc0 fun m u hu => R.le_trans (eE_lam_bd hS hc (Q.le_of_lt hφ) hbB n hu) (R.le_of_eqv
    (RE.eqv [r2 n, r2 m] (e1 := .mul (.const (qn (KTe S Kk Bb))) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.const (qn (KTe S Kk Bb))) (.var 0)) (.var 1)) fun v => crsser_re6 (v 0) (v 1) S Kk Bb))) (R.le_of_eqv ?_)
  exact RE.eqv [r2 n] (e1 := .mul (.mul (.const (qn (KTe S Kk Bb))) (.var 0)) (.const (qn 4)))
    (e2 := .mul (.const (qn (KTe S Kk Bb * 4))) (.var 0)) fun v => crsser_re7 (v 0) S Kk Bb

/-- **The series** `S(v) = Σₙ T_{λₙ}(v)`. -/
def Tser (v : C) {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) : C :=
  dLim (fun n => Tint v (lamRS n φ) hS (lamRS_re_ge hc hφ n)) (Tser_dbound hS hc hφ hbB)

/-- On the ray, `H(u + iφ) = e^{v(u+iφ)} Ψ(u + iφ)`, `u ≥ 0`. -/
theorem gth_on {v : C} {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {u : R} (hu : R.Le (R.ofQ 0) u)
    (hb : DBound (fun n => tmC n (⟨u, R.ofQ φ⟩ : C)) (Kk + 1) 0) :
    Eqv (gth v φ hc (Q.le_of_lt hφ) u) (cexp (v * (⟨u, R.ofQ φ⟩ : C)) * dLim (fun n => tmC n (⟨u, R.ofQ φ⟩ : C)) hb) := by
  have ec : Eqv (clS φ (⟨u, R.ofQ φ⟩ : C)) (⟨u, R.ofQ φ⟩ : C) :=
    ⟨R.rpos_of_nonneg hu, R.clampQ_eqv (R.ofQ_le (Q.le_of_lt hφ)) (R.le_refl _)⟩
  exact mul_respects (cexp_respects (mul_respects (eqv_refl _) ec))
    (dLim_congr _ _ fun n => cexp_respects (mul_respects (eqv_refl _) (cexp_respects ec)))

theorem rpow1_eqv (N : Nat) : R.Eqv (R.rpowNeg (R.ofQ (invSucc 0)) N) (R.ofQ (invSucc N)) :=
  R.eqv_trans (R.exp_respects (R.neg_respects (RE.eqvQ [R.lnat N] (e1 := .mul (.const (invSucc 0)) (.var 0)) (e2 := .var 0)
    (by decide +kernel)))) (R.exp_neg_lnat N)

/-- **The tail of the ray integrand**: `‖Σ_{n ≤ N} e^{v(u+iφ)} tₙ − H(u+iφ)‖ ≤ KTr (N+1)^{−1} (m+1)^{−2}` for `u ≥ m`. -/
theorem crsser_re8 (v0 v1 v2 : Q) (S Bb Kk : Nat) :
    Q.Eqv (((qn 2) * ((v0) * (qn (eB (S * Bb))))) * (((v1) * (qn (Kk + 1))) * (v2))) ((qn (2 * eB (S * Bb))) * ((v2) * ((v0) * ((v1) * (qn (Kk + 1)))))) := by generalize eB (S * Bb) = E0; pring

theorem crsser_re9 (v0 v1 : Q) (S Bb Kk : Nat) :
    Q.Eqv ((qn (2 * eB (S * Bb))) * ((v0) * ((qn ((Kk + 1) * eB ((S + 1) * (S + 1) * (Kk + 1)) * 6)) * (v1)))) (((qn (KTr S Kk Bb)) * (v0)) * (v1)) := by unfold KTr; generalize eB (S * Bb) = E0; generalize eB ((S + 1) * (S + 1) * (Kk + 1)) = E1; pring

theorem ray_tail_bd {v : C} {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) (N : Nat) {m : Nat} {u : R} (hu : R.Le (R.ofQ (qn m)) u) :
    R.Le (n1 (dsum (fun n => cexp (v * cYφ φ) * eE v (-lamRS n φ) u) N + -gth v φ hc (Q.le_of_lt hφ) u))
      ((R.ofQ (qn (KTr S Kk Bb)) * R.ofQ (invSucc N)) * r2 m) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu
  have hb : DBound (fun n => tmC n (⟨u, R.ofQ φ⟩ : C)) (Kk + 1) 0 :=
    tmC_dbound (D := DK Kk) (Kk := Kk) (fun _ h => h) (strip_DK hc hu0 (R.ofQ_le (Q.le_of_lt hφ)) (R.le_refl _))
  have hg := gth_on (v := v) hc hφ hu0 hb
  -- the partial sum
  have e1 : Eqv (dsum (fun n => cexp (v * cYφ φ) * eE v (-lamRS n φ) u) N)
      (cexp (v * (⟨u, R.ofQ φ⟩ : C)) * dsum (fun n => tmC n (⟨u, R.ofQ φ⟩ : C)) N) :=
    eqv_trans (dsum_respects (fun n => eqv_symm (ray_term v n φ u)) N) (dsum_cmul _ _ N)
  have e2 : Eqv (dsum (fun n => cexp (v * cYφ φ) * eE v (-lamRS n φ) u) N + -gth v φ hc (Q.le_of_lt hφ) u)
      (-(cexp (v * (⟨u, R.ofQ φ⟩ : C)) * (dLim (fun n => tmC n (⟨u, R.ofQ φ⟩ : C)) hb +
        -dsum (fun n => tmC n (⟨u, R.ofQ φ⟩ : C)) N))) :=
    eqv_trans (add_respects e1 (neg_respects hg)) (CE.eqvQ [cexp (v * (⟨u, R.ofQ φ⟩ : C)),
      dsum (fun n => tmC n (⟨u, R.ofQ φ⟩ : C)) N, dLim (fun n => tmC n (⟨u, R.ofQ φ⟩ : C)) hb]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .neg (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))) (by decide +kernel) (by decide +kernel))
  -- the tail of `Ψ`
  have hc0 : R.Le (R.ofQ 0) (decF Kk u * R.ofQ (qn (Kk + 1))) :=
    R.mul_nonneg (decF_nonneg _ _) (R.ofQ_le (Q.ofNat_nonneg _))
  have ht := dLim_tail_real hb hc0 (fun n => tmC_strip hc hu0 (R.le_refl _) (R.ofQ_le (Q.le_of_lt hφ)) (R.le_refl _) n
    (u := (⟨u, R.ofQ φ⟩ : C))) N
  have ht' : R.Le (n1 (dLim (fun n => tmC n (⟨u, R.ofQ φ⟩ : C)) hb + -dsum (fun n => tmC n (⟨u, R.ofQ φ⟩ : C)) N))
      ((decF Kk u * R.ofQ (qn (Kk + 1))) * R.ofQ (invSucc N)) :=
    R.le_trans ht (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (rpow1_eqv N))
      (one_mulR _))))
  have hE := exp_ray_bd hS (Q.le_of_lt hφ) hbB hu0
  have hE0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (qn S) * u) * R.ofQ (qn (eB (S * Bb)))) :=
    R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (Q.ofNat_nonneg _))
  have hab := absorb_ray (S := S) (Kk := Kk) hu
  refine R.le_of_eqv_of_le (R.eqv_trans (n1_respects e2) (n1_neg _)) (R.le_trans (n1_mul_le _ _)
    (R.le_trans (rmul_le2 hE ht' (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hE0) (n1_nonneg _)) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (qn S) * u), decF Kk u, R.ofQ (invSucc N)]
    (e1 := .mul (.mul (.const (qn 2)) (.mul (.var 0) (.const (qn (eB (S * Bb)))))) (.mul (.mul (.var 1) (.const (qn (Kk + 1)))) (.var 2)))
    (e2 := .mul (.const (qn (2 * eB (S * Bb)))) (.mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.const (qn (Kk + 1)))))))
    fun v => crsser_re8 (v 0) (v 1) (v 2) S Bb Kk)) ?_
  show R.Le (R.ofQ (qn (2 * eB (S * Bb))) * (R.ofQ (invSucc N) * (R.exp (R.ofQ (qn S) * u) * (decF Kk u * R.ofQ (qn (Kk + 1)))))) _
  refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hab))
    (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (invSucc N), r2 m]
    (e1 := .mul (.const (qn (2 * eB (S * Bb)))) (.mul (.var 0) (.mul (.const (qn ((Kk + 1) * eB ((S + 1) * (S + 1) * (Kk + 1)) * 6))) (.var 1))))
    (e2 := .mul (.mul (.const (qn (KTr S Kk Bb))) (.var 0)) (.var 1)) fun v => crsser_re9 (v 0) (v 1) S Bb Kk

/-- **`J(v) = e^{ivφ} Σₙ T_{λₙ}(v)`**: the ray integral is the series of the incomplete-gamma integrals. -/
theorem Jrot_series {v : C} {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) :
    Eqv (Jrot v hS hc hφ hbB) (cexp (v * cYφ φ) * Tser v hS hc hφ hbB) := by
  have hT := Tser_dbound hS hc hφ hbB
  refine eqv_trans ?_ (dLim_cmul (cexp (v * cYφ φ)) hT (DBound_cmul _ hT))
  refine eqv_symm (dLim_eqv_of _ (Cn := KTr S Kk Bb * 4) (fun k => k) fun k N hN => ?_)
  -- the partial sums are half-line integrals of the truncated series
  have hUn : ∀ n, LocUC (fun u => cexp (v * cYφ φ) * eE v (-lamRS n φ) u) _ :=
    fun n => locuc_cmul (cexp (v * cYφ φ)) (eE_locuc v (lamRS n φ))
  have hDn : ∀ n, RDecay (fun u => cexp (v * cYφ φ) * eE v (-lamRS n φ) u) (cxM (cexp (v * cYφ φ)) * KeE S Kk) :=
    fun n => rdecay_cmul' (cexp (v * cYφ φ)) (eE_rdecay hS (lamRS_re_ge hc hφ n))
  have e1 : Eqv (dsum (fun n => cexp (v * cYφ φ) * Tint v (lamRS n φ) hS (lamRS_re_ge hc hφ n)) N)
      (HInt (fun u => dsum (fun n => cexp (v * cYφ φ) * eE v (-lamRS n φ) u) N) (locuc_dsum hUn N) (rdecay_dsum hDn N)) :=
    eqv_symm (eqv_trans (HInt_dsum hUn hDn N) (dsum_respects (fun n => HInt_cmul _ (eE_locuc v (lamRS n φ))
      (eE_rdecay hS (lamRS_re_ge hc hφ n)) (hUn n) (hDn n)) N))
  have hcN : R.Le (R.ofQ 0) (R.ofQ (qn (KTr S Kk Bb)) * R.ofQ (invSucc N)) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.invSucc_nonneg _))
  have hd := HInt_diff_le (locuc_dsum hUn N) (rdecay_dsum hDn N) (gth_locuc hS hc hφ hbB) (gth_rdecay hS hc hφ hbB) hcN
    fun m u hu => ray_tail_bd hS hc hφ hbB N hu
  refine R.le_of_eqv_of_le (n1_respects (add_respects e1 (eqv_refl _))) (R.le_trans hd ?_)
  refine R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.invSucc_anti hN)))
    (R.ofQ_le (Q.ofNat_nonneg _))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.mul (.const (qn (KTr S Kk Bb))) (.const (invSucc k))) (.const (qn 4)))
    (e2 := .const (qn (KTr S Kk Bb * 4) * invSucc k)) fun vv => by show Q.Eqv (((qn (KTr S Kk Bb)) * (invSucc k)) * (qn 4)) (qn (KTr S Kk Bb * 4) * invSucc k); generalize KTr S Kk Bb = K; pring

/-! ## `Ξ` as a series of incomplete-gamma integrals -/

/-- **`Ξ(t) = 2w(w−½)(e^{iwφ} S + conj(e^{iwφ} S)) + w e^{i(w−½)φ} − (w−½) e^{iwφ}`**, `w = ¼ + it/2`,
  `S = Σₙ T_{λₙ}(w)`: the Riemann–Siegel form of `Ξ` as a series of incomplete-gamma integrals. -/
theorem Xi_rs_series {φ b : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (hB : BoxLow b Kk) (hb : Q.Le 0 b)
    {Bb : Nat} (hbB : Q.Le b (qn Bb)) {m : Nat} (hm : Q.Le (qn 4 * rho m) 1) {K : Nat}
    (hK : Q.Le (yK m (K + 1) + qn 4 * rho m) b) (hφK : Q.Le φ (yK m (K + 1))) (hφb : Q.Le φ b)
    (t : R) (hφB : Q.Le φ (qn Bb)) :
    Eqv (Xi (wLine t))
      ((ofR (R.ofQ 2) * (wLine t * (wLine t + -hf))) *
        (cexp (wLine t * cYφ φ) * Tser (wLine t) (n1_le_cxM _) hc hφ hφB +
          conj (cexp (wLine t * cYφ φ) * Tser (wLine t) (n1_le_cxM _) hc hφ hφB)) +
       (wLine t * cexp ((wLine t + -hf) * (⟨R.ofQ 0, R.ofQ φ⟩ : C)) +
        -((wLine t + -hf) * cexp (wLine t * (⟨R.ofQ 0, R.ofQ φ⟩ : C))))) := by
  have hJ := Jrot_series (n1_le_cxM (wLine t)) hc hφ hφB
  exact eqv_trans (Xi_line_rot2 hc hφ hB hb hbB hm hK hφK hφb t hφB)
    (add_respects (mul_respects (eqv_refl _) (add_respects hJ (conj_resp2 hJ))) (eqv_refl _))

end C

end TDLean.PureReal
