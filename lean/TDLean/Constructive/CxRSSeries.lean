/-
  TDLean.Constructive.CxRSSeries -- **the ray integral is the series of incomplete-gamma integrals**
  (W588, Riemann–Siegel RS4b).

  The ray integrand of W585 is `e^{v(x+iφ)} Ψ(x + iφ) = Σₙ e^{v(x+iφ)} e^{−λ'ₙ e^{x+iφ}}` with
  `λ'ₙ = π(n+1)²`; each term is `e^{ivφ} e^{vx − λₙ eˣ}` with `λₙ = π(n+1)² e^{iφ} = e^{Lₙ + iφ}`
  (`Cx.lamRS`, `Cx.ray_term`). The terms are bounded by `KTr (n+1)^{−2} (m+1)^{−2}` for `x ≥ m` on the ray
  (`Cx.ray_term_bd`, from `tmC_strip` and `exp_absorb`), so the ray integrals `T_{λₙ}(v)` are a summable
  sequence (`Cx.Tser_dbound`) and **`J(v) = e^{ivφ} Σₙ T_{λₙ}(v)`** (`Cx.Jrot_series`: the partial sums
  are the half-line integrals of the truncated series, `HInt_dsum`, and the tail of `Ψ` is bounded on the
  ray with the decay in `x`, `dLim_tail_real` and `HInt_diff_le`). Hence, on the critical line,
  **`Ξ(t) = 2w(w−½)(e^{iwφ} S + conj(e^{iwφ} S)) + w e^{i(w−½)φ} − (w−½) e^{iwφ}`**, `S = Σₙ T_{λₙ}(w)`
  (`Cx.Xi_rs_series`): the Riemann–Siegel form of `Ξ` as a series of incomplete-gamma integrals, to be
  evaluated by the recursions of `CxRSGam`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRSGamRot
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The ray terms -/

/-- `iφ`. -/
abbrev cYφ (φ : Q) : Cx := ⟨R.ofQ 0, R.ofQ φ⟩

/-- `λₙ = π(n+1)² e^{iφ} = e^{Lₙ + iφ}`. -/
abbrev lamRS (n : Nat) (φ : Q) : Cx := exp (⟨R.Lm n, R.ofQ φ⟩ : Cx)

theorem lamRS_re_ge {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) :
    R.Le (R.ofQ (invSucc Kk)) (lamRS n φ).re :=
  lam_re_ge hc hφ (R.Lm_nonneg n)

theorem pt_split (u : R) (φ : Q) : Eqv (⟨u, R.ofQ φ⟩ : Cx) (ofR u + cYφ φ) :=
  ⟨RE.eqv [u] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc,
   RE.eqv [R.ofQ φ] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc⟩

theorem lam_comm_alg (A B C : Cx) : Eqv (A * (B * C)) (B * (A * C)) :=
  CE.eqv [A, B, C] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-- `λ'ₙ e^{u+iφ} = eᵘ λₙ`. -/
theorem lamRS_term (n : Nat) (φ : Q) (u : R) :
    Eqv (ofR (lamN n) * exp (⟨u, R.ofQ φ⟩ : Cx)) (exp (ofR u) * lamRS n φ) := by
  have e1 : Eqv (ofR (lamN n)) (exp (ofR (R.Lm n))) := eqv_symm (exp_ofR _)
  have e2 : Eqv (exp (⟨u, R.ofQ φ⟩ : Cx)) (exp (ofR u) * exp (cYφ φ)) :=
    eqv_trans (exp_respects (pt_split u φ)) (exp_add _ _)
  have e3 : Eqv (exp (ofR (R.Lm n)) * exp (cYφ φ)) (lamRS n φ) :=
    eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eqv_symm (pt_split _ φ)))
  exact eqv_trans (mul_respects e1 e2) (eqv_trans (lam_comm_alg _ _ _) (mul_respects (eqv_refl _) e3))

theorem negmul_alg2 (A B : Cx) : Eqv ((-A) * B) (-(A * B)) :=
  CE.eqv [A, B] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-- **The ray term**: `e^{v(u+iφ)} e^{−λ'ₙ e^{u+iφ}} = e^{ivφ} e^{vu − λₙ eᵘ}`. -/
theorem ray_term (v : Cx) (n : Nat) (φ : Q) (u : R) :
    Eqv (exp (v * (⟨u, R.ofQ φ⟩ : Cx)) * tmC n (⟨u, R.ofQ φ⟩ : Cx)) (exp (v * cYφ φ) * eE v (-lamRS n φ) u) := by
  have eL : Eqv ((-(ofR (lamN n))) * exp (⟨u, R.ofQ φ⟩ : Cx)) (-(exp (ofR u) * lamRS n φ)) :=
    eqv_trans (negmul_alg2 _ _) (neg_respects (lamRS_term n φ u))
  refine eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects (eqv_trans (add_respects
    (mul_respects (eqv_refl _) (pt_split u φ)) eL) (hg_top_alg v (lamRS n φ) (ofR u) (cYφ φ) (exp (ofR u)))))
    (exp_add _ _))

/-- The bound of the ray terms. -/
abbrev KTr (S Kk Bb : Nat) : Nat := 2 * eB (S * Bb) * (Kk + 1) * eB ((S + 1) * (S + 1) * (Kk + 1)) * 6

/-- `‖e^{v(u+iφ)}‖ ≤ 2 e^{Su} eB(S Bb)` for `u ≥ 0`. -/
theorem exp_ray_bd {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {φ : Q} (hφ : Q.Le 0 φ) {Bb : Nat}
    (hbB : Q.Le φ (mq Bb)) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (exp (v * (⟨u, R.ofQ φ⟩ : Cx)))) (R.ofQ (mq 2) * (R.exp (R.ofQ (mq S) * u) * R.ofQ (mq (eB (S * Bb))))) := by
  have hS0 : R.Le (R.ofQ 0) (R.ofQ (mq S)) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ?_)
  refine R.le_trans (R.exp_mono (re_wu_le hS hu (R.ofQ_le hφ) (R.le_refl _))) (R.le_trans (R.le_of_eqv (R.exp_add _ _)) ?_)
  refine R.mul_le_mul_left' (R.exp_nonneg _) (R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_left' hS0 (R.ofQ_le hbB))
    (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))) ?_)
  exact R.le_of_eqv_of_le (R.exp_respects (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))
    (exp_le_eB (S * Bb))

/-- `e^{Su} e^{−2κ(eᵘ−1)} (Kk+1) ≤ (Kk+1) eB(A) · 6 (m+1)^{−2}` for `u ≥ m`. -/
theorem absorb_ray {S Kk : Nat} {m : Nat} {u : R} (hu : R.Le (R.ofQ (mq m)) u) :
    R.Le (R.exp (R.ofQ (mq S) * u) * (decF Kk u * R.ofQ (mq (Kk + 1))))
      (R.ofQ (mq ((Kk + 1) * eB ((S + 1) * (S + 1) * (Kk + 1)) * 6)) * r2 m) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hA := exp_absorb (S := S) (Kk := Kk) hu0
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (mq S) * u), decF Kk u]
    (e1 := .mul (.var 0) (.mul (.var 1) (.const (mq (Kk + 1))))) (e2 := .mul (.const (mq (Kk + 1))) (.mul (.var 0) (.var 1)))
    fun v => by qring)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans hA (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono (R.neg_le_neg hu)) (exp_neg_n_le m))))) (R.le_of_eqv ?_)
  exact RE.eqv [r2 m] (e1 := .mul (.const (mq (Kk + 1))) (.mul (.const (mq (eB ((S + 1) * (S + 1) * (Kk + 1))))) (.mul (.const (mq 6)) (.var 0))))
    (e2 := .mul (.const (mq ((Kk + 1) * eB ((S + 1) * (S + 1) * (Kk + 1)) * 6))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize eB ((S + 1) * (S + 1) * (Kk + 1)) = E
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **The ray terms**: `‖e^{v(u+iφ)} tₙ(u+iφ)‖ ≤ KTr (n+1)^{−2} (m+1)^{−2}` for `u ≥ m`. -/
theorem ray_term_bd {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Le 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) (n : Nat) {m : Nat} {u : R} (hu : R.Le (R.ofQ (mq m)) u) :
    R.Le (norm (exp (v * (⟨u, R.ofQ φ⟩ : Cx)) * tmC n (⟨u, R.ofQ φ⟩ : Cx))) (R.ofQ (mq (KTr S Kk Bb)) * (r2 n * r2 m)) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hE := exp_ray_bd hS hφ hbB hu0
  have hP := tmC_strip hc hu0 (R.le_refl _) (R.ofQ_le hφ) (R.le_refl _) n (u := (⟨u, R.ofQ φ⟩ : Cx))
  have hE0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (mq S) * u) * R.ofQ (mq (eB (S * Bb)))) :=
    R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (ofInt_nonneg _))
  have hP0 : R.Le (R.ofQ 0) ((decF Kk u * R.ofQ (mq (Kk + 1))) * r2 n) :=
    R.mul_nonneg (R.mul_nonneg (decF_nonneg _ _) (R.ofQ_le (ofInt_nonneg _))) (R.rpow_nonneg _ _)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hE hP (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hE0) (norm_nonneg _)) ?_)
  have hab := absorb_ray (S := S) (Kk := Kk) hu
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (mq S) * u), decF Kk u, r2 n]
    (e1 := .mul (.mul (.const (mq 2)) (.mul (.var 0) (.const (mq (eB (S * Bb)))))) (.mul (.mul (.var 1) (.const (mq (Kk + 1)))) (.var 2)))
    (e2 := .mul (.const (mq (2 * eB (S * Bb)))) (.mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.const (mq (Kk + 1)))))))
    fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize eB (S * Bb) = E
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.rpow_nonneg _ _) hab)) (R.le_of_eqv ?_)
  exact RE.eqv [r2 n, r2 m] (e1 := .mul (.const (mq (2 * eB (S * Bb)))) (.mul (.var 0) (.mul (.const (mq ((Kk + 1) * eB ((S + 1) * (S + 1) * (Kk + 1)) * 6))) (.var 1))))
    (e2 := .mul (.const (mq (KTr S Kk Bb))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold KTr; generalize v 0 = a; generalize v 1 = b; generalize eB (S * Bb) = E1
      generalize eB ((S + 1) * (S + 1) * (Kk + 1)) = E2
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- `‖e^{−ivφ}‖ ≤ 2 eB(S Bb)`. -/
theorem exp_negY_bd {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {φ : Q} (hφ : Q.Le 0 φ) {Bb : Nat}
    (hbB : Q.Le φ (mq Bb)) : R.Le (norm (exp (-(v * cYφ φ)))) (R.ofQ (mq (2 * eB (S * Bb)))) := by
  have hS0 : R.Le (R.ofQ 0) (R.ofQ (mq S)) := R.ofQ_le (ofInt_nonneg _)
  have hre : R.Le (-(v * cYφ φ)).re (R.ofQ (mq S) * R.ofQ φ) := by
    show R.Le (-(v.re * R.ofQ 0 + -(v.im * R.ofQ φ))) _
    refine R.le_trans (R.le_of_eqv (RE.eqv [v.re, v.im, R.ofQ φ] (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.var 2)))))
      (e2 := .mul (.var 1) (.var 2)) fun v => by qringc)) ?_
    exact rmul_le2 (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_im_le v) hS)) (R.le_refl _) hS0 (R.ofQ_le hφ)
  have h1 : R.Le (R.exp (-(v * cYφ φ)).re) (R.ofQ (mq (eB (S * Bb)))) := by
    refine R.le_trans (R.exp_mono hre) (R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_left' hS0 (R.ofQ_le hbB))
      (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))) ?_)
    exact R.le_of_eqv_of_le (R.exp_respects (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))
      (exp_le_eB (S * Bb))
  have e2 : R.Eqv (R.ofQ (mq 2) * R.ofQ (mq (eB (S * Bb)))) (R.ofQ (mq (2 * eB (S * Bb)))) :=
    R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by
      generalize eB (S * Bb) = E; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring))
  exact R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h1) (R.le_of_eqv e2))

/-- The bound of the incomplete-gamma integrands on the ray, with the decay in `n` and in `u`. -/
abbrev KTe (S Kk Bb : Nat) : Nat := 2 * eB (S * Bb) * KTr S Kk Bb

/-- **`‖e^{vu − λₙ eᵘ}‖ ≤ KTe (n+1)^{−2} (m+1)^{−2}`** for `u ≥ m`. -/
theorem eE_lam_bd {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Le 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) (n : Nat) {m : Nat} {u : R} (hu : R.Le (R.ofQ (mq m)) u) :
    R.Le (norm (eE v (-lamRS n φ) u)) (R.ofQ (mq (KTe S Kk Bb)) * (r2 n * r2 m)) := by
  have e : Eqv (eE v (-lamRS n φ) u) (exp (-(v * cYφ φ)) * (exp (v * (⟨u, R.ofQ φ⟩ : Cx)) * tmC n (⟨u, R.ofQ φ⟩ : Cx))) :=
    eqv_trans (eqv_symm (expneg_cancel _ _)) (mul_respects (eqv_refl _) (eqv_symm (ray_term v n φ u)))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (exp_negY_bd hS hφ hbB)
    (ray_term_bd hS hc hφ hbB n hu) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [r2 n * r2 m] (e1 := .mul (.const (mq (2 * eB (S * Bb)))) (.mul (.const (mq (KTr S Kk Bb))) (.var 0)))
    (e2 := .mul (.const (mq (KTe S Kk Bb))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold KTe; generalize v 0 = a; generalize eB (S * Bb) = E1; generalize KTr S Kk Bb = E2
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-! ## The series of ray integrals -/

/-- **The ray integrals are summable**: `‖T_{λₙ}(v)‖ ≤ 4 KTe (n+1)^{−2}`. -/
theorem Tser_dbound {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) :
    DBound (fun n => Tint v (lamRS n φ) hS (lamRS_re_ge hc hφ n)) (KTe S Kk Bb * 4) 0 := by
  intro n
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (mq (KTe S Kk Bb)) * r2 n) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)
  unfold Tint
  refine R.le_trans (HInt_le _ _ hc0 fun m u hu => R.le_trans (eE_lam_bd hS hc (Q.le_of_lt hφ) hbB n hu) (R.le_of_eqv
    (RE.eqv [r2 n, r2 m] (e1 := .mul (.const (mq (KTe S Kk Bb))) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.const (mq (KTe S Kk Bb))) (.var 0)) (.var 1)) fun v => by qring))) (R.le_of_eqv ?_)
  exact RE.eqv [r2 n] (e1 := .mul (.mul (.const (mq (KTe S Kk Bb))) (.var 0)) (.const (mq 4)))
    (e2 := .mul (.const (mq (KTe S Kk Bb * 4))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize KTe S Kk Bb = E
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **The series** `S(v) = Σₙ T_{λₙ}(v)`. -/
def Tser (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) : Cx :=
  dLim (fun n => Tint v (lamRS n φ) hS (lamRS_re_ge hc hφ n)) (Tser_dbound hS hc hφ hbB)

/-- On the ray, `H(u + iφ) = e^{v(u+iφ)} Ψ(u + iφ)`, `u ≥ 0`. -/
theorem gth_on {v : Cx} {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {u : R} (hu : R.Le (R.ofQ 0) u)
    (hb : DBound (fun n => tmC n (⟨u, R.ofQ φ⟩ : Cx)) (Kk + 1) 0) :
    Eqv (gth v φ hc (Q.le_of_lt hφ) u) (exp (v * (⟨u, R.ofQ φ⟩ : Cx)) * dLim (fun n => tmC n (⟨u, R.ofQ φ⟩ : Cx)) hb) := by
  have ec : Eqv (clS φ (⟨u, R.ofQ φ⟩ : Cx)) (⟨u, R.ofQ φ⟩ : Cx) :=
    ⟨R.rpos_of_nonneg hu, R.clampQ_eqv (R.ofQ_le (Q.le_of_lt hφ)) (R.le_refl _)⟩
  exact mul_respects (exp_respects (mul_respects (eqv_refl _) ec))
    (dLim_congr _ _ fun n => exp_respects (mul_respects (eqv_refl _) (exp_respects ec)))

theorem rpow1_eqv (N : Nat) : R.Eqv (R.rpowNeg (R.ofQ (invSucc 0)) N) (R.ofQ (invSucc N)) :=
  R.eqv_trans (R.exp_respects (R.neg_respects (RE.eqv [R.lnat N] (e1 := .mul (.const (invSucc 0)) (.var 0)) (e2 := .var 0)
    fun v => by simp only [RE.ev]; qeq))) (R.exp_neg_lnat N)

/-- **The tail of the ray integrand**: `‖Σ_{n ≤ N} e^{v(u+iφ)} tₙ − H(u+iφ)‖ ≤ KTr (N+1)^{−1} (m+1)^{−2}` for `u ≥ m`. -/
theorem ray_tail_bd {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) (N : Nat) {m : Nat} {u : R} (hu : R.Le (R.ofQ (mq m)) u) :
    R.Le (norm (dsum (fun n => exp (v * cYφ φ) * eE v (-lamRS n φ) u) N + -gth v φ hc (Q.le_of_lt hφ) u))
      ((R.ofQ (mq (KTr S Kk Bb)) * R.ofQ (invSucc N)) * r2 m) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hb : DBound (fun n => tmC n (⟨u, R.ofQ φ⟩ : Cx)) (Kk + 1) 0 :=
    tmC_dbound (D := DK Kk) (Kk := Kk) (fun _ h => h) (strip_DK hc hu0 (R.ofQ_le (Q.le_of_lt hφ)) (R.le_refl _))
  have hg := gth_on (v := v) hc hφ hu0 hb
  -- the partial sum
  have e1 : Eqv (dsum (fun n => exp (v * cYφ φ) * eE v (-lamRS n φ) u) N)
      (exp (v * (⟨u, R.ofQ φ⟩ : Cx)) * dsum (fun n => tmC n (⟨u, R.ofQ φ⟩ : Cx)) N) :=
    eqv_trans (dsum_respects (fun n => eqv_symm (ray_term v n φ u)) N) (dsum_cmul _ _ N)
  have e2 : Eqv (dsum (fun n => exp (v * cYφ φ) * eE v (-lamRS n φ) u) N + -gth v φ hc (Q.le_of_lt hφ) u)
      (-(exp (v * (⟨u, R.ofQ φ⟩ : Cx)) * (dLim (fun n => tmC n (⟨u, R.ofQ φ⟩ : Cx)) hb +
        -dsum (fun n => tmC n (⟨u, R.ofQ φ⟩ : Cx)) N))) :=
    eqv_trans (add_respects e1 (neg_respects hg)) (CE.eqv [exp (v * (⟨u, R.ofQ φ⟩ : Cx)),
      dsum (fun n => tmC n (⟨u, R.ofQ φ⟩ : Cx)) N, dLim (fun n => tmC n (⟨u, R.ofQ φ⟩ : Cx)) hb]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .neg (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))) (fun v => by cering) (fun v => by cering))
  -- the tail of `Ψ`
  have hc0 : R.Le (R.ofQ 0) (decF Kk u * R.ofQ (mq (Kk + 1))) :=
    R.mul_nonneg (decF_nonneg _ _) (R.ofQ_le (ofInt_nonneg _))
  have ht := dLim_tail_real hb hc0 (fun n => tmC_strip hc hu0 (R.le_refl _) (R.ofQ_le (Q.le_of_lt hφ)) (R.le_refl _) n
    (u := (⟨u, R.ofQ φ⟩ : Cx))) N
  have ht' : R.Le (norm (dLim (fun n => tmC n (⟨u, R.ofQ φ⟩ : Cx)) hb + -dsum (fun n => tmC n (⟨u, R.ofQ φ⟩ : Cx)) N))
      ((decF Kk u * R.ofQ (mq (Kk + 1))) * R.ofQ (invSucc N)) :=
    R.le_trans ht (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (rpow1_eqv N))
      (one_mulR _))))
  have hE := exp_ray_bd hS (Q.le_of_lt hφ) hbB hu0
  have hE0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (mq S) * u) * R.ofQ (mq (eB (S * Bb)))) :=
    R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (ofInt_nonneg _))
  have hab := absorb_ray (S := S) (Kk := Kk) hu
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects e2) (norm_neg _)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 hE ht' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hE0) (norm_nonneg _)) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (mq S) * u), decF Kk u, R.ofQ (invSucc N)]
    (e1 := .mul (.mul (.const (mq 2)) (.mul (.var 0) (.const (mq (eB (S * Bb)))))) (.mul (.mul (.var 1) (.const (mq (Kk + 1)))) (.var 2)))
    (e2 := .mul (.const (mq (2 * eB (S * Bb)))) (.mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.const (mq (Kk + 1)))))))
    fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize eB (S * Bb) = E
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hab))
    (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (invSucc N), r2 m]
    (e1 := .mul (.const (mq (2 * eB (S * Bb)))) (.mul (.var 0) (.mul (.const (mq ((Kk + 1) * eB ((S + 1) * (S + 1) * (Kk + 1)) * 6))) (.var 1))))
    (e2 := .mul (.mul (.const (mq (KTr S Kk Bb))) (.var 0)) (.var 1)) fun v => by
      simp only [RE.ev]; unfold KTr; generalize v 0 = a; generalize v 1 = b; generalize eB (S * Bb) = E1
      generalize eB ((S + 1) * (S + 1) * (Kk + 1)) = E2
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **`J(v) = e^{ivφ} Σₙ T_{λₙ}(v)`**: the ray integral is the series of the incomplete-gamma integrals. -/
theorem Jrot_series {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) :
    Eqv (Jrot v hS hc hφ hbB) (exp (v * cYφ φ) * Tser v hS hc hφ hbB) := by
  have hT := Tser_dbound hS hc hφ hbB
  refine eqv_trans ?_ (dLim_cmul (exp (v * cYφ φ)) hT (DBound_cmul _ hT))
  refine eqv_symm (dLim_eqv_of _ (C := KTr S Kk Bb * 4) (fun k => k) fun k N hN => ?_)
  -- the partial sums are half-line integrals of the truncated series
  have hUn : ∀ n, LocUC (fun u => exp (v * cYφ φ) * eE v (-lamRS n φ) u) _ :=
    fun n => locuc_cmul (exp (v * cYφ φ)) (eE_locuc v (lamRS n φ))
  have hDn : ∀ n, RDecay (fun u => exp (v * cYφ φ) * eE v (-lamRS n φ) u) (cxM (exp (v * cYφ φ)) * KeE S Kk) :=
    fun n => rdecay_cmul' (exp (v * cYφ φ)) (eE_rdecay hS (lamRS_re_ge hc hφ n))
  have e1 : Eqv (dsum (fun n => exp (v * cYφ φ) * Tint v (lamRS n φ) hS (lamRS_re_ge hc hφ n)) N)
      (HInt (fun u => dsum (fun n => exp (v * cYφ φ) * eE v (-lamRS n φ) u) N) (locuc_dsum hUn N) (rdecay_dsum hDn N)) :=
    eqv_symm (eqv_trans (HInt_dsum hUn hDn N) (dsum_respects (fun n => HInt_cmul _ (eE_locuc v (lamRS n φ))
      (eE_rdecay hS (lamRS_re_ge hc hφ n)) (hUn n) (hDn n)) N))
  have hcN : R.Le (R.ofQ 0) (R.ofQ (mq (KTr S Kk Bb)) * R.ofQ (invSucc N)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _))
  have hd := HInt_diff_le (locuc_dsum hUn N) (rdecay_dsum hDn N) (gth_locuc hS hc hφ hbB) (gth_rdecay hS hc hφ hbB) hcN
    fun m u hu => ray_tail_bd hS hc hφ hbB N hu
  refine R.le_of_eqv_of_le (norm_respects (add_respects e1 (eqv_refl _))) (R.le_trans hd ?_)
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_anti hN)))
    (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq (KTr S Kk Bb))) (.const (invSucc k))) (.const (mq 4)))
    (e2 := .const (ofInt ((KTr S Kk Bb * 4 : Nat) : Int) * invSucc k)) fun v => by
      simp only [RE.ev]; generalize KTr S Kk Bb = E; unfold Q.Eqv mq ofInt invSucc
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-! ## `Ξ` as a series of incomplete-gamma integrals -/

/-- **`Ξ(t) = 2w(w−½)(e^{iwφ} S + conj(e^{iwφ} S)) + w e^{i(w−½)φ} − (w−½) e^{iwφ}`**, `w = ¼ + it/2`,
  `S = Σₙ T_{λₙ}(w)`: the Riemann–Siegel form of `Ξ` as a series of incomplete-gamma integrals. -/
theorem Xi_rs_series {φ b : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (hB : BoxLow b Kk) (hb : Q.Le 0 b)
    {Bb : Nat} (hbB : Q.Le b (mq Bb)) {m : Nat} (hm : Q.Le (mq 4 * rho m) 1) {K : Nat}
    (hK : Q.Le (yK m (K + 1) + mq 4 * rho m) b) (hφK : Q.Le φ (yK m (K + 1))) (hφb : Q.Le φ b)
    (t : R) (hφB : Q.Le φ (mq Bb)) :
    Eqv (Xi (wLine t))
      ((ofR (R.ofQ 2) * (wLine t * (wLine t + -hf))) *
        (exp (wLine t * cYφ φ) * Tser (wLine t) (norm_le_cxM _) hc hφ hφB +
          conj (exp (wLine t * cYφ φ) * Tser (wLine t) (norm_le_cxM _) hc hφ hφB)) +
       (wLine t * exp ((wLine t + -hf) * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx)) +
        -((wLine t + -hf) * exp (wLine t * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx))))) := by
  have hJ := Jrot_series (norm_le_cxM (wLine t)) hc hφ hφB
  exact eqv_trans (Xi_line_rot2 hc hφ hB hb hbB hm hK hφK hφb t hφB)
    (add_respects (mul_respects (eqv_refl _) (add_respects hJ (conj_resp2 hJ))) (eqv_refl _))

end Cx

end TDLean.Constructive
