/-
  TDLean.Millennium.BSDCube11Cert -- **`x³ + y³ = 11`: the self-dual functional equation of
  `y² + y = x³ − 817` in its own coefficients `aₙ`, and the certificate `Re Λ₁₁(1) ≥ 4`** (choice-free).

  * `thetaFE_A11`, `LamA11_feq`: with `c_θ = 2aₙ` (`thetaG_cube`, `L_WX_cont`), the theta transformation of
    `BSDCube2FE4` (`p ≡ 2 (mod 9)`) at `p = 11` holds for `aₙ = CF.aN (WXc (−817))` itself;
    `Λ₁₁ = LamPE sc11 1 aₙ` is entire, `Λ₁₁(2 − w) = Λ₁₁(w)`, and `Λ₁₁(w) = e^{−w(lB − ℓ)} Γ(w) Σ aₙ n^{−w}`
    on a right half-plane, `32 e^{2ℓ} = 1089` (conductor `9 · 11²`).
  * `LamA11_one_re`: `Re Λ₁₁(1) ≥ 4`, from `Λ₁₁(1) = 2 Σ aₙ ιₙ e^{−λₙ}` (`IvCP_one_PZE`), rational bounds
    `5.83 ≤ e^ℓ ≤ 5.84`, `λ₁ ∈ [0.189, 0.191]`, the head `a₁, …, a₃₁` (`decide +kernel` on the theta table)
    and the geometric tail `|aₙ| ≤ 4n`, `e^{−λₙ} ≤ (83/100)ⁿ`;
  * **`LamA11_one_apart`**: `Λ₁₁(1)` is apart from `0`.

  Generic lemmas (`thetaFE_two`, `negT`, `powC`, …) come from `BSDCube5Cert`.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCube5Cert
import TDLean.Millennium.BSDCube2FE4

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. `x³ + y³ = 11`: the table `aₙ` of `y² + y = x³ − 817` -/

theorem isPrime11C : IsPrime 11 := ⟨by decide, fun d hd => by
  have h := Nat.le_of_dvd (by decide) hd
  interval_cases d <;> first | (left; rfl) | (right; rfl) | exact absurd hd (by decide)⟩

theorem p9_11 : 11 % 9 = 2 := rfl

/-- `aₙ(y² + y = x³ − 817)`. -/
abbrev a11 : ℕ → ℤ := CF.aN (SX.WXc (-817))

/-- `c_θ = 2aₙ` for `p = 11`. -/
theorem th11_eq (m : ℕ) : thetaG (chiI 11) (m + 1) = 2 * a11 (m + 1) := by
  have h := (SXT.L_WX_cont (-817)).1 m
  rw [show (4 * (-817) + 1 : ℤ) = Ec 11 by decide, thetaG_cube isPrime11C (by decide) (by decide)] at h
  exact h

theorem a11_bd : CBd a11 4 := fun m => by
  have h := tI_bdK isPrime11C p9_11 (by decide) m
  rw [th11_eq, Int.natAbs_mul] at h
  have : (2 : ℤ).natAbs = 2 := rfl
  rw [this] at h
  omega

/-- **The self-dual theta transformation of `y² + y = x³ − 817`** (`x³ + y³ = 11`), in `aₙ`. -/
theorem thetaFE_A11 : ThetaFEPE (scK 11 (p_ge5K isPrime11C p9_11 (by decide))) 1 a11 a11_bd :=
  thetaFE_two th11_eq (tI_bdK isPrime11C p9_11 (by decide)) a11_bd (thetaFE_CK isPrime11C p9_11 (by decide))

/-- The scale of `x³ + y³ = 11`. -/
abbrev sc11 : ScaleE := scK 11 (p_ge5K isPrime11C p9_11 (by decide))

/-- **`Λ₁₁(w) = (√1089/2π)^w Γ(w) L(x³ + y³ = 11, w)`**, continued. -/
def LamA11 (w : Cx) : Cx := LamPE sc11 1 a11 a11_bd w

theorem LamA11_feq :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamA11 w)) ∧
    (∀ w : Cx, Eqv (LamA11 (MCx.two + -w)) (ofZ 1 * LamA11 w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamA11 w) ((exp (-(w * ofR (lB + -sc11.ℓ))) * Gam 1 S w (zstripB hσ) hS) * LB a11 a11_bd hσ) :=
  LamP_continuationE _ _ _ _ rfl thetaFE_A11

/-! ## 2. Rational bounds for the scale -/

/-- `E = e^ℓ`, `32 E² = 1089`. -/
theorem E11_sq : R.Eqv (R.ofQ (mq 32) * (R.exp (ellK 11) * R.exp (ellK 11))) (R.ofQ (mq 1089)) := by
  have h := scK_N (p := 11) (p_ge5K isPrime11C p9_11 (by decide))
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))) h

def qEh11 : Q := ⟨584, 100, by decide⟩
def qEl11 : Q := ⟨583, 100, by decide⟩
def qFh11 : Q := ⟨1715, 10000, by decide⟩
def qFl11 : Q := ⟨171, 1000, by decide⟩

theorem E11_le : R.Le (R.exp (ellK 11)) (R.ofQ qEh11) := by
  refine R.le_of_sq_le_q (by decide) (R.exp_nonneg _) ?_
  have h := E11_sq
  generalize R.exp (ellK 11) * R.exp (ellK 11) = X at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (invSucc 31)) (.mul (.const (mq 32)) (.var 0)))
    fun v => by qringP)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) h)) ?_
  refine R.le_trans (R.le_of_eqv (ofQ_mulC _ _)) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _))))
  unfold qEh11 Q.Le mq ofInt invSucc; decide

theorem F11_ge : R.Le (R.ofQ qFl11) (R.exp (-ellK 11)) :=
  exp_neg_lo E11_le (by unfold qFl11 qEh11 Q.Le; decide) (by unfold qFl11 Q.Le; decide)

theorem F11_sq : R.Eqv (R.ofQ (mq 1089) * (R.exp (-ellK 11) * R.exp (-ellK 11))) (R.ofQ (mq 32)) := by
  have h := E11_sq
  have hi := exp_inv (ellK 11)
  generalize R.exp (ellK 11) = E at h hi ⊢
  generalize R.exp (-ellK 11) = F at hi ⊢
  refine R.eqv_trans (R.mul_respects (R.eqv_symm h) (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [E, F] (e1 := .mul (.mul (.const (mq 32)) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.const (mq 32)) (.mul (.mul (.var 1) (.var 0)) (.mul (.var 1) (.var 0)))) fun v => by qringP) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hi hi)) ?_
  exact RE.eqv [] (e1 := .mul (.const (mq 32)) (.mul (.const 1) (.const 1))) (e2 := .const (mq 32)) fun v => by qrCube

theorem F11_le : R.Le (R.exp (-ellK 11)) (R.ofQ qFh11) := by
  refine R.le_of_sq_le_q (by decide) (R.exp_nonneg _) ?_
  have h := F11_sq
  generalize R.exp (-ellK 11) * R.exp (-ellK 11) = X at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const ⟨1, 1089, by decide⟩) (.mul (.const (mq 1089)) (.var 0)))
    fun v => by qringP)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) h)) ?_
  refine R.le_trans (R.le_of_eqv (ofQ_mulC _ _)) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _))))
  unfold qFh11 Q.Le mq ofInt; decide

theorem E11_ge : R.Le (R.ofQ qEl11) (R.exp (ellK 11)) :=
  R.le_of_le_of_eqv (exp_neg_lo F11_le (by unfold qFh11 qEl11 Q.Le; decide) (by unfold qEl11 Q.Le; decide))
    (R.exp_respects (RE.eqv [ellK 11] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qringP))

/-! ## 3. The weights `ιₘ = e^{ℓ − Lb m}` and `e^{−λₘ}` -/

theorem X11_eq (m : ℕ) : R.Eqv (R.exp (ellK 11 + -Lb m)) (R.exp (ellK 11) * (R.exp (-lB) * R.ofQ (invSucc m))) :=
  R.eqv_trans (R.exp_respects (RE.eqv [ellK 11, lB, R.lnat m] (e1 := .add (.var 0) (.neg (.add (.var 1) (.var 2))))
    (e2 := .add (.var 0) (.add (.neg (.var 1)) (.neg (.var 2)))) fun v => by qringP))
    (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat m)))))

theorem X11_le (m : ℕ) : R.Le (R.exp (ellK 11 + -Lb m)) (R.ofQ (qEh11 * iq17 * invSucc m)) :=
  R.le_trans (R.le_of_eqv (X11_eq m)) (R.le_trans (rmul_le2 E11_le (R.mul_le_mul_nonneg iota0_le
    (R.ofQ_le (invSucc_nonneg m))) (R.ofQ_le (by unfold qEh11 Q.Le; decide))
    (R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (invSucc_nonneg m)))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const qEh11) (.mul (.const iq17) (.const (invSucc m)))) (e2 := .const (qEh11 * iq17 * invSucc m))
      fun _ => by qrCube)))

theorem X11_ge (m : ℕ) : R.Le (R.ofQ (qEl11 * ilo17 * invSucc m)) (R.exp (ellK 11 + -Lb m)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qEl11 * ilo17 * invSucc m))
      (e2 := .mul (.const qEl11) (.mul (.const ilo17) (.const (invSucc m))))
      fun _ => by qrCube))
    (R.le_trans (rmul_le2 E11_ge (R.mul_le_mul_nonneg iota0_ge (R.ofQ_le (invSucc_nonneg m)))
      (R.exp_nonneg _) (R.mul_nonneg (R.ofQ_le (by unfold ilo17 Q.Le; decide)) (R.ofQ_le (invSucc_nonneg m))))
      (R.le_of_eqv (R.eqv_symm (X11_eq m))))

def lamL11 : Q := ⟨189, 1000, by decide⟩
def lamH11 : Q := ⟨191, 1000, by decide⟩
def r83 : Q := ⟨83, 100, by decide⟩
def q45 : Q := ⟨4, 5, by decide⟩

/-- `λₘ = e^{Lb m} e^{0 − ℓ}`. -/
abbrev Z11 (m : ℕ) : R := R.exp (Lb m) * R.exp (R.ofQ 0 + -ellK 11)

theorem Z11_eq (m : ℕ) : R.Eqv (Z11 m) (R.exp lB * R.ofQ (mq (m + 1)) * R.exp (-ellK 11)) :=
  R.mul_respects (expLb m) (R.exp_respects (RE.eqv [ellK 11] (e1 := .add (.const 0) (.neg (.var 0)))
    (e2 := .neg (.var 0)) fun v => by qringP))

theorem Z11_ge (m : ℕ) : R.Le (R.ofQ (mq (m + 1)) * R.ofQ lamL11) (Z11 m) := by
  refine R.le_trans ?_ (R.le_trans (rmul_le2 (R.mul_le_mul_nonneg beta_ge17 (R.ofQ_le (ofInt_nonneg _))) F11_ge
    (R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le (by unfold qFl11 Q.Le; decide)))
    (R.le_of_eqv (R.eqv_symm (Z11_eq m))))
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (show Q.Le lamL11 (blo17 * qFl11) by
    unfold lamL11 blo17 qFl11 Q.Le; decide))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.const (blo17 * qFl11)))
    (e2 := .mul (.mul (.const blo17) (.const (mq (m + 1)))) (.const qFl11))
    fun _ => by qrCube

theorem Z11_le0 : R.Le (Z11 0) (R.ofQ lamH11) := by
  refine R.le_trans (R.le_of_eqv (Z11_eq 0)) (R.le_trans (rmul_le2 (R.mul_le_mul_nonneg expLB_le' (R.ofQ_le (ofInt_nonneg _)))
    F11_le (R.mul_nonneg (R.ofQ_le (by unfold qbU Q.Le; decide)) (R.ofQ_le (ofInt_nonneg _))) (R.exp_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const qbU) (.const (mq (0 + 1)))) (.const qFh11))
    (e2 := .const (qbU * mq (0 + 1) * qFh11)) fun _ => Q.eqv_refl _)) (R.ofQ_le ?_)
  unfold qbU qFh11 lamH11 Q.Le mq ofInt; decide

/-- `e^{−k λ_lo}`. -/
abbrev G11 (k : ℕ) : R := R.exp (-(R.ofQ (mq k) * R.ofQ lamL11))

set_option maxRecDepth 10000 in
theorem G11_one : R.Le (G11 1) (R.ofQ r83) :=
  R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [R.ofQ lamL11] (e1 := .neg (.mul (.const (mq 1)) (.var 0)))
    (e2 := .neg (.var 0)) fun v => by qringP)))
    (exp_neg_hi (R.exp_ofQ_ge lamL11 (K := 12) (by decide)) (by unfold r83 lamL11; decide +kernel) (by unfold r83 Q.Le; decide))

theorem G11_succ (k : ℕ) : R.Eqv (G11 (k + 1)) (G11 k * G11 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ lamL11] (e1 := .neg (.mul (.const (mq (k + 1))) (.var 0)))
    (e2 := .add (.neg (.mul (.const (mq k)) (.var 0))) (.neg (.mul (.const (mq 1)) (.var 0)))) fun v => by qringP))
    (R.exp_add _ _)

theorem G11_le : ∀ k, R.Le (G11 k) (R.ofQ (powC r83 k))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ lamL11]
      (e1 := .neg (.mul (.const (mq 0)) (.var 0))) (e2 := .const 0) fun v => by qringP)) R.exp_zero)
  | k + 1 => R.le_trans (R.le_of_eqv (G11_succ k)) (R.le_trans (rmul_le2 (G11_le k) G11_one
      (R.ofQ_le (powC_nonneg (by unfold r83 Q.Le; decide) k)) (R.exp_nonneg _)) (R.le_of_eqv (ofQ_mulC _ _)))

theorem Y11_le (m : ℕ) : R.Le (R.exp (-Z11 m)) (R.ofQ (powC r83 (m + 1))) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (Z11_ge m))) (G11_le (m + 1))

set_option maxRecDepth 10000 in
theorem Y11_ge0 : R.Le (R.ofQ q45) (R.exp (-Z11 0)) :=
  R.le_trans (exp_neg_lo (R.le_trans (R.exp_ofQ_le lamH11 (K := 12) (by decide))
      (R.ofQ_le (show Q.Le _ ⟨11, 9, by decide⟩ by unfold lamH11; decide +kernel)))
    (by unfold q45 Q.Le; decide) (by unfold q45 Q.Le; decide))
    (R.exp_mono (R.neg_le_neg Z11_le0))

/-! ## 4. The terms of `Λ₁₁(1)/2 = Σ aₙ ιₙ e^{−λₙ}` -/

/-- The `m`-th term of `I(1) = P(ℓ, 0)`. -/
abbrev f11 (m : ℕ) : Cx := wPZ41 sc11.ℓ m * qB a11 (R.ofQ 0 + -sc11.ℓ) m

/-- `ι₀ = e^ℓ e^{−lB}`. -/
abbrev X0C11 : R := R.exp (ellK 11) * R.exp (-lB)

/-- `aₘ₊₁ / (m+1)`. -/
abbrev Aq11 (m : ℕ) : Q := ofInt (a11 (m + 1)) * invSucc m

theorem f11_re (m : ℕ) : R.Eqv (f11 m).re (X0C11 * (R.ofQ (Aq11 m) * R.exp (-Z11 m))) := by
  have e : Cx.Eqv (exp (-ofR (Z11 m))) (ofR (R.exp (-Z11 m))) :=
    eqv_trans (exp_respects (neg_ofR_eqv _)) (exp_ofR _)
  have h : R.Eqv (f11 m).re (ofR (R.exp (ellK 11 + -Lb m)) * (ofR (R.ofQ (ofInt (a11 (m + 1)))) * ofR (R.exp (-Z11 m)))).re :=
    (mul_respects (eqv_refl (wPZ41 sc11.ℓ m)) (mul_respects (eqv_refl (ofZ (a11 (m + 1)))) e)).1
  refine R.eqv_trans h (R.eqv_trans (reProd _ _ _) ?_)
  refine R.eqv_trans (R.mul_respects (X11_eq m) (R.eqv_refl _)) ?_
  exact RE.eqv [R.exp (ellK 11), R.exp (-lB), R.exp (-Z11 m)]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.const (invSucc m)))) (.mul (.const (ofInt (a11 (m + 1)))) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (ofInt (a11 (m + 1)) * invSucc m)) (.var 2))) fun v => by qringP

theorem X0_le11 : R.Le X0C11 (R.ofQ (qEh11 * iq17)) :=
  R.le_trans (rmul_le2 E11_le iota0_le (R.ofQ_le (by unfold qEh11 Q.Le; decide)) (R.exp_nonneg _)) (R.le_of_eqv (ofQ_mulC _ _))

theorem X0_ge11 : R.Le (R.ofQ (qEl11 * ilo17)) X0C11 :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _)))
    (rmul_le2 E11_ge iota0_ge (R.exp_nonneg _) (R.ofQ_le (by unfold ilo17 Q.Le; decide)))

theorem X0_nn11 : R.Le (R.ofQ 0) X0C11 := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)

/-- **Tail bound**: `Re fₘ ≥ −4 ι⁺ (83/100)^{m+1}` from `|aₘ₊₁| ≤ 4(m+1)`. -/
theorem f11_tail (m : ℕ) :
    R.Le (R.ofQ (-4 * (qEh11 * iq17) * powC r83 (m + 1))) (f11 m).re := by
  have hb := a11_bd m
  have hA : Q.Le (-4) (Aq11 m) := by
    unfold Q.Le
    show -((4 : ℕ) : ℤ) * (((1 * (m + 1) : ℕ)) : ℤ) ≤ a11 (m + 1) * 1 * ((1 : ℕ) : ℤ)
    omega
  have hY0 : R.Le (R.ofQ 0) (R.exp (-Z11 m)) := R.exp_nonneg _
  refine R.le_trans (negT (by decide) X0_nn11 X0_le11 hY0 (Y11_le m)) (R.le_trans (R.mul_le_mul_left' X0_nn11
    (R.mul_le_mul_nonneg (R.ofQ_le hA) hY0)) (R.le_of_eqv (R.eqv_symm (f11_re m))))

/-! ## 5. The head: `a₁, …, a₃₁` and the partial sum -/

/-- `a₁, …, a₃₁` of `y² + y = x³ − 817`. -/
def tblA11 : List ℤ := [1, 0, 0, -2, 0, 0, 5, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, -7, 0, 0, 0, 0, 0, -5, 0, 0, -10, 0, 0, 11]

set_option maxRecDepth 100000 in
theorem tbl_theta11 : ∀ m, m < 31 → thetaG (chiI 11) (m + 1) = 2 * tblA11.getD m 0 := by decide +kernel

theorem a11_tbl {m : ℕ} (hm : m < 31) : a11 (m + 1) = tblA11.getD m 0 := by
  have h1 := tbl_theta11 m hm
  have h2 := th11_eq m
  omega

/-- The lower bound of the `m`-th term. -/
def lowQ11 (m : ℕ) : Q :=
  if m = 0 then qEl11 * ilo17 * (ofInt 1 * invSucc 0 * q45)
  else if 0 ≤ tblA11.getD m 0 then 0
  else ofInt (tblA11.getD m 0) * invSucc m * (qEh11 * iq17) * powC r83 (m + 1)

theorem f11_head {m : ℕ} (hm : m < 31) : R.Le (R.ofQ (lowQ11 m)) (f11 m).re := by
  have e := f11_re m
  unfold Aq11 at e
  rw [a11_tbl hm] at e
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  have hY0 : R.Le (R.ofQ 0) (R.exp (-Z11 m)) := R.exp_nonneg _
  unfold lowQ11
  split
  · subst m
    have hk : Q.Le 0 (ofInt (tblA11.getD 0 0) * invSucc 0) := by decide
    refine R.le_trans (R.le_of_eqv ?_) (rmul_le2 X0_ge11 (R.mul_le_mul_left' (R.ofQ_le hk) Y11_ge0)
      X0_nn11 (R.mul_nonneg (R.ofQ_le hk) (R.ofQ_le (by unfold q45 Q.Le; decide))))
    exact RE.eqv [] (e1 := .const (qEl11 * ilo17 * (ofInt 1 * invSucc 0 * q45)))
      (e2 := .mul (.const (qEl11 * ilo17)) (.mul (.const (ofInt 1 * invSucc 0)) (.const q45)))
      fun _ => by qrCube
  · split
    · rename_i h
      refine R.mul_nonneg X0_nn11 (R.mul_nonneg (R.ofQ_le ?_) hY0)
      unfold Q.Le
      change ((0 : ℕ) : ℤ) * (((1 * (m + 1) : ℕ)) : ℤ) ≤ tblA11.getD m 0 * 1 * ((1 : ℕ) : ℤ)
      omega
    · rename_i h
      refine negT ?_ X0_nn11 X0_le11 hY0 (Y11_le m)
      unfold Q.Le
      change tblA11.getD m 0 * 1 * ((1 : ℕ) : ℤ) ≤ ((0 : ℕ) : ℤ) * (((1 * (m + 1) : ℕ)) : ℤ)
      omega

/-- Partial sums of the lower bounds. -/
def lowSum11 : ℕ → Q
  | 0 => lowQ11 0
  | N + 1 => lowSum11 N + lowQ11 (N + 1)

theorem head_sum11 : ∀ N, N < 31 → R.Le (R.ofQ (lowSum11 N)) (dsum f11 N).re
  | 0, _ => f11_head (by decide)
  | N + 1, h => R.le_trans (R.le_of_eqv (ofQ_addC _ _))
      (R.add_le_add (head_sum11 N (by omega)) (f11_head h))

def T11 : Q := ⟨2, 1, by decide⟩
def D11 : Q := ⟨332, 17, by decide⟩ * (qEh11 * iq17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
-- the kernel check of the 31-term rational partial sum
theorem head_val11 : Q.Le (T11 + D11 * powC r83 31) (lowSum11 30) := by
  unfold Q.Le; decide +kernel

theorem hDr11 : R.Eqv (R.ofQ D11 * R.ofQ r83) (R.ofQ D11 + R.ofQ (-4 * (qEh11 * iq17)) * R.ofQ r83) :=
  R.eqv_trans (ofQ_mulC D11 r83) (R.eqv_trans (R.ofQ_eqv (q := D11 + -4 * (qEh11 * iq17) * r83) (by unfold Q.Eqv; decide +kernel))
    (R.eqv_trans (ofQ_addC D11 (-4 * (qEh11 * iq17) * r83))
      (R.add_respects (R.eqv_refl (R.ofQ D11)) (R.eqv_symm (ofQ_mulC (-4 * (qEh11 * iq17)) r83)))))

theorem step_eqv11 (P : Q) : R.Eqv (R.ofQ T11 + R.ofQ D11 * R.ofQ (P * r83))
    ((R.ofQ T11 + R.ofQ D11 * R.ofQ P) + R.ofQ (-4 * (qEh11 * iq17) * (P * r83))) :=
  R.eqv_trans (R.add_respects (R.eqv_refl (R.ofQ T11)) (R.mul_respects (R.eqv_refl (R.ofQ D11)) (R.eqv_symm (ofQ_mulC P r83))))
    (R.eqv_trans (step_gen (t := R.ofQ T11) (x := R.ofQ P) hDr11)
      (R.add_respects (R.eqv_refl (R.ofQ T11 + R.ofQ D11 * R.ofQ P)) (R.eqv_trans
        (R.mul_respects (R.eqv_refl (R.ofQ (-4 * (qEh11 * iq17)))) (R.eqv_symm (ofQ_mulC P r83)))
        (R.eqv_symm (ofQ_mulC (-4 * (qEh11 * iq17)) (P * r83))))))

theorem tail_inv11 (N : ℕ) (hN : 30 ≤ N) :
    R.Le (R.ofQ T11 + R.ofQ D11 * R.ofQ (powC r83 (N + 1))) (dsum f11 N).re := by
  induction N, hN using Nat.le_induction with
  | base =>
    have e : R.Eqv (R.ofQ (T11 + D11 * powC r83 31)) (R.ofQ T11 + R.ofQ D11 * R.ofQ (powC r83 31)) :=
      R.eqv_trans (ofQ_addC T11 (D11 * powC r83 31)) (R.add_respects (R.eqv_refl _) (ofQ_mulC D11 (powC r83 31)))
    exact R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.ofQ_le head_val11) (head_sum11 30 (by decide)))
  | succ N _ ih =>
    have ht : R.Le (R.ofQ (-4 * (qEh11 * iq17) * (powC r83 (N + 1) * r83))) (f11 (N + 1)).re := f11_tail (N + 1)
    have hs : R.Le ((R.ofQ T11 + R.ofQ D11 * R.ofQ (powC r83 (N + 1))) + R.ofQ (-4 * (qEh11 * iq17) * (powC r83 (N + 1) * r83)))
        (dsum f11 (N + 1)).re := R.add_le_add ih ht
    exact R.le_trans (R.le_of_eqv (step_eqv11 (powC r83 (N + 1)))) hs

/-! ## 6. `Λ₁₁(1) ≥ 4` -/

theorem hinv11 : R.Le (R.ofQ (invSucc 5)) (R.exp (-sc11.ℓ)) :=
  R.le_trans (R.ofQ_le (by unfold qFl11 Q.Le invSucc; decide)) F11_ge

theorem I11_ge : R.Le (R.ofQ T11) (IvCPE sc11 a11 a11_bd oneB).re := by
  refine R.le_trans ?_ (R.le_of_eqv (eqv_symm (IvCP_one_PZE sc11 hinv11 a11 a11_bd)).1)
  unfold PZ41
  exact dLim_re_ge _ 30 fun N hN => R.le_trans (le_add_nnE (R.mul_nonneg (R.ofQ_le (by unfold D11 qEh11 iq17 Q.Le; decide))
    (R.ofQ_le (powC_nonneg (by unfold r83 Q.Le; decide) _)))) (tail_inv11 N hN)

/-- **`Re Λ₁₁(1) ≥ 4`**: the central value of `x³ + y³ = 11` is positive. -/
theorem LamA11_one_re : R.Le (R.ofQ (T11 + T11)) (LamA11 oneB).re := by
  have e : Cx.Eqv (LamA11 oneB) (IvCPE sc11 a11 a11_bd oneB + ofZ 1 * IvCPE sc11 a11 a11_bd oneB) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) (IvCP_respectsE sc11 a11 a11_bd two_one_B))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e.1))
  have h := I11_ge
  generalize IvCPE sc11 a11 a11_bd oneB = I at h ⊢
  refine R.le_trans (R.le_of_eqv (ofQ_addC _ _)) (R.le_trans (R.add_le_add h h) (R.le_of_eqv ?_))
  exact RE.eqv [I.re, I.im] (e1 := .add (.var 0) (.var 0))
    (e2 := .add (.var 0) (.add (.mul (.const (ofInt 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) fun v => by qringP

/-- **`Λ₁₁(1)` is apart from `0`.** -/
def LamA11_one_apart : Apart0 (LamA11 oneB) :=
  apart_of_re (d := 0) (R.le_trans (R.ofQ_le (by unfold T11 Q.Le invSucc; decide)) LamA11_one_re)

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.isPrime11C' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.isPrime11C

/-- info: 'TDLean.Millennium.BSD.SX.CS.thetaFE_A5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.thetaFE_A5

/-- info: 'TDLean.Millennium.BSD.SX.CS.LamA5_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.LamA5_feq

/-- info: 'TDLean.Millennium.BSD.SX.CS.E5_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.E5_le

/-- info: 'TDLean.Millennium.BSD.SX.CS.E5_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.E5_ge

/-- info: 'TDLean.Millennium.BSD.SX.CS.F5_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.F5_le

/-- info: 'TDLean.Millennium.BSD.SX.CS.F5_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.F5_ge

/-- info: 'TDLean.Millennium.BSD.SX.CS.Y5_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.Y5_le

/-- info: 'TDLean.Millennium.BSD.SX.CS.Y5_ge0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.Y5_ge0

/-- info: 'TDLean.Millennium.BSD.SX.CS.f5_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.f5_tail

/-- info: 'TDLean.Millennium.BSD.SX.CS.f5_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.f5_head

/-- info: 'TDLean.Millennium.BSD.SX.CS.head_val' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.head_val

/-- info: 'TDLean.Millennium.BSD.SX.CS.tail_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.tail_inv

/-- info: 'TDLean.Millennium.BSD.SX.CS.I5_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.I5_ge

/-- info: 'TDLean.Millennium.BSD.SX.CS.LamA5_one_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.LamA5_one_re

/-- info: 'TDLean.Millennium.BSD.SX.CS.LamA5_one_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.LamA5_one_apart
