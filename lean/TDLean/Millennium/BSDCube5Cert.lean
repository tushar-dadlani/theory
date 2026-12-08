/-
  TDLean.Millennium.BSDCube5Cert -- **`x³ + y³ = 5`: the self-dual functional equation of
  `y² + y = x³ − 169` in its own coefficients `aₙ`, and the certificate `Re Λ₅(1) ≥ 3`** (choice-free).

  * `thetaFE_A5`, `LamA5_feq`: with `c_θ = 2aₙ` (`thetaG_cube`, `L_WX_cont`), the theta transformation of
    `BSDCubeFE4` at `p = 5` holds for `aₙ = CF.aN (WXc (−169))` itself; `Λ₅ = LamPE sc5 1 aₙ` is entire,
    `Λ₅(2 − w) = Λ₅(w)`, and `Λ₅(w) = e^{−w(lB − ℓ)} Γ(w) Σ aₙ n^{−w}` on a right half-plane,
    `32 e^{2ℓ} = 675`.
  * `LamA5_one_re`: `Re Λ₅(1) ≥ 3`, from `Λ₅(1) = 2 Σ aₙ ιₙ e^{−λₙ}` (`IvCP_one_PZE`), rational bounds
    `4.5 ≤ e^ℓ ≤ 4.6`, `λ₁ ∈ [0.24, 0.245]`, the head `a₁, …, a₃₁` (`decide +kernel` on the theta table)
    and the geometric tail `|aₙ| ≤ 4n`, `e^{−λₙ} ≤ (4/5)ⁿ`;
  * **`LamA5_one_apart`**: `Λ₅(1)` is apart from `0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeFE4
import TDLean.Millennium.BSDeZeroCx2
import TDLean.Millennium.BSD17LTwoCx5

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. `x³ + y³ = 5`: the table `aₙ` of `y² + y = x³ − 169` -/

theorem isPrime5C : IsPrime 5 := ⟨by decide, fun d hd => by
  have h := Nat.le_of_dvd (by decide) hd
  interval_cases d <;> first | (left; rfl) | (right; rfl) | exact absurd hd (by decide)⟩

theorem p9_5 : 5 % 9 = 5 := rfl

/-- `aₙ(y² + y = x³ − 169)`. -/
abbrev a5 : ℕ → ℤ := CF.aN (SX.WXc (-169))

/-- `c_θ = 2aₙ` for `p = 5`. -/
theorem th5_eq (m : ℕ) : thetaG (chiI 5) (m + 1) = 2 * a5 (m + 1) := by
  have h := (SXT.L_WX_cont (-169)).1 m
  rw [show (4 * (-169) + 1 : ℤ) = Ec 5 by decide, thetaG_cube isPrime5C (by decide) (by decide)] at h
  exact h

theorem a5_bd : CBd a5 4 := fun m => by
  have h := tI_bd isPrime5C p9_5 m
  rw [th5_eq, Int.natAbs_mul] at h
  have : (2 : ℤ).natAbs = 2 := rfl
  rw [this] at h
  omega

theorem Phi_twoC {c a : ℕ → ℤ} (h : ∀ m, c (m + 1) = 2 * a (m + 1)) {B B' : ℕ} (hc : CBd c B) (ha : CBd a B')
    (u : R) : Eqv (MCx.Phi c hc u) (ofZ 2 * MCx.Phi a ha u) := by
  unfold MCx.Phi
  refine eqv_trans (dLim_congr _ (DBound_cmul (ofZ 2) (qB_dbound ha u)) fun m => ?_) (dLim_cmul _ _ _)
  show Cx.Eqv (ofZ (c (m + 1)) * _) (ofZ 2 * (ofZ (a (m + 1)) * _))
  rw [h m]
  exact eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (Cx.mul_assoc _ _ _)

/-- A theta transformation for `c = 2a` is one for `a`. -/
theorem thetaFE_two {sc : ScaleE} {ε : ℤ} {c a : ℕ → ℤ} (h : ∀ m, c (m + 1) = 2 * a (m + 1)) {B B' : ℕ}
    (hc : CBd c B) (ha : CBd a B') (F : ThetaFEPE sc ε c hc) : ThetaFEPE sc ε a ha := fun v => by
  have h1 := Phi_twoC h hc ha (-v + -sc.ℓ)
  have h2 := Phi_twoC h hc ha (v + -sc.ℓ)
  refine QG.cancel2 (eqv_trans (eqv_symm h1) (eqv_trans (F v) ?_))
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) h2)) ?_
  exact CE.eqv [ofZ ε, exp (ofR (R.ofQ (mq 2) * v)), MCx.Phi a ha (v + -sc.ℓ)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.const (ofInt 2)) (.var 2))))
    (e2 := .mul (.const (ofInt 2)) (.mul (.var 0) (.mul (.var 1) (.var 2)))) (fun w => by cering2) (fun w => by cering2)

/-- **The self-dual theta transformation of `y² + y = x³ − 169`** (`x³ + y³ = 5`), in `aₙ`. -/
theorem thetaFE_A5 : ThetaFEPE (scC 5 (p_ge5C isPrime5C p9_5)) 1 a5 a5_bd :=
  thetaFE_two th5_eq (tI_bd isPrime5C p9_5) a5_bd (thetaFE_C isPrime5C p9_5)

/-- The scale of `x³ + y³ = 5`. -/
abbrev sc5 : ScaleE := scC 5 (p_ge5C isPrime5C p9_5)

/-- **`Λ₅(w) = (√675/2π)^w Γ(w) L(x³ + y³ = 5, w)`**, continued. -/
def LamA5 (w : Cx) : Cx := LamPE sc5 1 a5 a5_bd w

theorem LamA5_feq :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamA5 w)) ∧
    (∀ w : Cx, Eqv (LamA5 (MCx.two + -w)) (ofZ 1 * LamA5 w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamA5 w) ((exp (-(w * ofR (lB + -sc5.ℓ))) * Gam 1 S w (zstripB hσ) hS) * LB a5 a5_bd hσ) :=
  LamP_continuationE _ _ _ _ rfl thetaFE_A5

/-! ## 2. Rational bounds for the scale -/

theorem ofQ_mulC (a b : Q) : R.Eqv (R.ofQ a * R.ofQ b) (R.ofQ (a * b)) :=
  RE.eqv [] (e1 := .mul (.const a) (.const b)) (e2 := .const (a * b)) fun _ => Q.eqv_refl _

/-- `E = e^ℓ`, `32 E² = 675`. -/
theorem E5_sq : R.Eqv (R.ofQ (mq 32) * (R.exp (ellC 5) * R.exp (ellC 5))) (R.ofQ (mq 675)) := by
  have h := scC_N (p := 5) (p_ge5C isPrime5C p9_5)
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))) h

def qEh : Q := ⟨46, 10, by decide⟩
def qEl : Q := ⟨45, 10, by decide⟩
def qFh : Q := ⟨22, 100, by decide⟩
def qFl : Q := ⟨217, 1000, by decide⟩

theorem E5_le : R.Le (R.exp (ellC 5)) (R.ofQ qEh) := by
  refine R.le_of_sq_le_q (by decide) (R.exp_nonneg _) ?_
  have h := E5_sq
  generalize R.exp (ellC 5) * R.exp (ellC 5) = X at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (invSucc 31)) (.mul (.const (mq 32)) (.var 0)))
    fun v => by qringP)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) h)) ?_
  refine R.le_trans (R.le_of_eqv (ofQ_mulC _ _)) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _))))
  unfold qEh Q.Le mq ofInt invSucc; decide

theorem F5_ge : R.Le (R.ofQ qFl) (R.exp (-ellC 5)) :=
  exp_neg_lo E5_le (by unfold qFl qEh Q.Le; decide) (by unfold qFl Q.Le; decide)

theorem F5_sq : R.Eqv (R.ofQ (mq 675) * (R.exp (-ellC 5) * R.exp (-ellC 5))) (R.ofQ (mq 32)) := by
  have h := E5_sq
  have hi := exp_inv (ellC 5)
  generalize R.exp (ellC 5) = E at h hi ⊢
  generalize R.exp (-ellC 5) = F at hi ⊢
  refine R.eqv_trans (R.mul_respects (R.eqv_symm h) (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [E, F] (e1 := .mul (.mul (.const (mq 32)) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.const (mq 32)) (.mul (.mul (.var 1) (.var 0)) (.mul (.var 1) (.var 0)))) fun v => by qringP) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hi hi)) ?_
  exact RE.eqv [] (e1 := .mul (.const (mq 32)) (.mul (.const 1) (.const 1))) (e2 := .const (mq 32)) fun v => by qrCube

theorem F5_le : R.Le (R.exp (-ellC 5)) (R.ofQ qFh) := by
  refine R.le_of_sq_le_q (by decide) (R.exp_nonneg _) ?_
  have h := F5_sq
  generalize R.exp (-ellC 5) * R.exp (-ellC 5) = X at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const ⟨1, 675, by decide⟩) (.mul (.const (mq 675)) (.var 0)))
    fun v => by qringP)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) h)) ?_
  refine R.le_trans (R.le_of_eqv (ofQ_mulC _ _)) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _))))
  unfold qFh Q.Le mq ofInt; decide

theorem E5_ge : R.Le (R.ofQ qEl) (R.exp (ellC 5)) :=
  R.le_of_le_of_eqv (exp_neg_lo F5_le (by unfold qFh qEl Q.Le; decide) (by unfold qEl Q.Le; decide))
    (R.exp_respects (RE.eqv [ellC 5] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qringP))

/-! ## 3. The weights `ιₘ = e^{ℓ − Lb m}` and `e^{−λₘ}` -/

theorem X5_eq (m : ℕ) : R.Eqv (R.exp (ellC 5 + -Lb m)) (R.exp (ellC 5) * (R.exp (-lB) * R.ofQ (invSucc m))) :=
  R.eqv_trans (R.exp_respects (RE.eqv [ellC 5, lB, R.lnat m] (e1 := .add (.var 0) (.neg (.add (.var 1) (.var 2))))
    (e2 := .add (.var 0) (.add (.neg (.var 1)) (.neg (.var 2)))) fun v => by qringP))
    (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat m)))))

theorem X5_le (m : ℕ) : R.Le (R.exp (ellC 5 + -Lb m)) (R.ofQ (qEh * iq17 * invSucc m)) :=
  R.le_trans (R.le_of_eqv (X5_eq m)) (R.le_trans (rmul_le2 E5_le (R.mul_le_mul_nonneg iota0_le
    (R.ofQ_le (invSucc_nonneg m))) (R.ofQ_le (by unfold qEh Q.Le; decide))
    (R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (invSucc_nonneg m)))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const qEh) (.mul (.const iq17) (.const (invSucc m)))) (e2 := .const (qEh * iq17 * invSucc m))
      fun _ => by qrCube)))

theorem X5_ge (m : ℕ) : R.Le (R.ofQ (qEl * ilo17 * invSucc m)) (R.exp (ellC 5 + -Lb m)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qEl * ilo17 * invSucc m))
      (e2 := .mul (.const qEl) (.mul (.const ilo17) (.const (invSucc m))))
      fun _ => by qrCube))
    (R.le_trans (rmul_le2 E5_ge (R.mul_le_mul_nonneg iota0_ge (R.ofQ_le (invSucc_nonneg m)))
      (R.exp_nonneg _) (R.mul_nonneg (R.ofQ_le (by unfold ilo17 Q.Le; decide)) (R.ofQ_le (invSucc_nonneg m))))
      (R.le_of_eqv (R.eqv_symm (X5_eq m))))

def lamL5 : Q := ⟨24, 100, by decide⟩
def lamH5 : Q := ⟨245, 1000, by decide⟩
def r45 : Q := ⟨4, 5, by decide⟩
def q34 : Q := ⟨3, 4, by decide⟩

/-- `λₘ = e^{Lb m} e^{0 − ℓ}`. -/
abbrev Z5 (m : ℕ) : R := R.exp (Lb m) * R.exp (R.ofQ 0 + -ellC 5)

theorem Z5_eq (m : ℕ) : R.Eqv (Z5 m) (R.exp lB * R.ofQ (mq (m + 1)) * R.exp (-ellC 5)) :=
  R.mul_respects (expLb m) (R.exp_respects (RE.eqv [ellC 5] (e1 := .add (.const 0) (.neg (.var 0)))
    (e2 := .neg (.var 0)) fun v => by qringP))

theorem Z5_ge (m : ℕ) : R.Le (R.ofQ (mq (m + 1)) * R.ofQ lamL5) (Z5 m) := by
  refine R.le_trans ?_ (R.le_trans (rmul_le2 (R.mul_le_mul_nonneg beta_ge17 (R.ofQ_le (ofInt_nonneg _))) F5_ge
    (R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le (by unfold qFl Q.Le; decide)))
    (R.le_of_eqv (R.eqv_symm (Z5_eq m))))
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (show Q.Le lamL5 (blo17 * qFl) by
    unfold lamL5 blo17 qFl Q.Le; decide))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.const (blo17 * qFl)))
    (e2 := .mul (.mul (.const blo17) (.const (mq (m + 1)))) (.const qFl))
    fun _ => by qrCube

theorem Z5_le0 : R.Le (Z5 0) (R.ofQ lamH5) := by
  refine R.le_trans (R.le_of_eqv (Z5_eq 0)) (R.le_trans (rmul_le2 (R.mul_le_mul_nonneg expLB_le' (R.ofQ_le (ofInt_nonneg _)))
    F5_le (R.mul_nonneg (R.ofQ_le (by unfold qbU Q.Le; decide)) (R.ofQ_le (ofInt_nonneg _))) (R.exp_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const qbU) (.const (mq (0 + 1)))) (.const qFh))
    (e2 := .const (qbU * mq (0 + 1) * qFh)) fun _ => Q.eqv_refl _)) (R.ofQ_le ?_)
  unfold qbU qFh lamH5 Q.Le mq ofInt; decide

/-- `r^k`. -/
def powC (r : Q) : ℕ → Q
  | 0 => 1
  | k + 1 => powC r k * r

theorem powC_nonneg {r : Q} (hr : Q.Le 0 r) : ∀ k, Q.Le 0 (powC r k)
  | 0 => by unfold powC Q.Le; decide
  | k + 1 => Q.mul_nonneg (powC_nonneg hr k) hr

/-- `e^{−k λ_lo}`. -/
abbrev G5 (k : ℕ) : R := R.exp (-(R.ofQ (mq k) * R.ofQ lamL5))

set_option maxRecDepth 10000 in
theorem G5_one : R.Le (G5 1) (R.ofQ r45) :=
  R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [R.ofQ lamL5] (e1 := .neg (.mul (.const (mq 1)) (.var 0)))
    (e2 := .neg (.var 0)) fun v => by qringP)))
    (exp_neg_hi (R.exp_ofQ_ge lamL5 (K := 12) (by decide)) (by unfold r45 lamL5; decide +kernel) (by unfold r45 Q.Le; decide))

theorem G5_succ (k : ℕ) : R.Eqv (G5 (k + 1)) (G5 k * G5 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ lamL5] (e1 := .neg (.mul (.const (mq (k + 1))) (.var 0)))
    (e2 := .add (.neg (.mul (.const (mq k)) (.var 0))) (.neg (.mul (.const (mq 1)) (.var 0)))) fun v => by qringP))
    (R.exp_add _ _)

theorem G5_le : ∀ k, R.Le (G5 k) (R.ofQ (powC r45 k))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ lamL5]
      (e1 := .neg (.mul (.const (mq 0)) (.var 0))) (e2 := .const 0) fun v => by qringP)) R.exp_zero)
  | k + 1 => R.le_trans (R.le_of_eqv (G5_succ k)) (R.le_trans (rmul_le2 (G5_le k) G5_one
      (R.ofQ_le (powC_nonneg (by unfold r45 Q.Le; decide) k)) (R.exp_nonneg _)) (R.le_of_eqv (ofQ_mulC _ _)))

theorem Y5_le (m : ℕ) : R.Le (R.exp (-Z5 m)) (R.ofQ (powC r45 (m + 1))) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (Z5_ge m))) (G5_le (m + 1))

set_option maxRecDepth 10000 in
theorem Y5_ge0 : R.Le (R.ofQ q34) (R.exp (-Z5 0)) :=
  R.le_trans (exp_neg_lo (R.le_trans (R.exp_ofQ_le lamH5 (K := 12) (by decide))
      (R.ofQ_le (show Q.Le _ ⟨4, 3, by decide⟩ by unfold lamH5; decide +kernel)))
    (by unfold q34 Q.Le; decide) (by unfold q34 Q.Le; decide))
    (R.exp_mono (R.neg_le_neg Z5_le0))

/-! ## 4. The terms of `Λ₅(1)/2 = Σ aₙ ιₙ e^{−λₙ}` -/

/-- The `m`-th term of `I(1) = P(ℓ, 0)`. -/
abbrev f5 (m : ℕ) : Cx := wPZ41 sc5.ℓ m * qB a5 (R.ofQ 0 + -sc5.ℓ) m

/-- `ι₀ = e^ℓ e^{−lB}`. -/
abbrev X0C : R := R.exp (ellC 5) * R.exp (-lB)

/-- `aₘ₊₁ / (m+1)`. -/
abbrev Aq (m : ℕ) : Q := ofInt (a5 (m + 1)) * invSucc m

theorem reProd (X A Y : R) : R.Eqv (ofR X * (ofR A * ofR Y)).re (X * (A * Y)) :=
  RE.eqv [X, A, Y]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.const 0)))))
      (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 2))))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qringP

theorem f5_re (m : ℕ) : R.Eqv (f5 m).re (X0C * (R.ofQ (Aq m) * R.exp (-Z5 m))) := by
  have e : Cx.Eqv (exp (-ofR (Z5 m))) (ofR (R.exp (-Z5 m))) :=
    eqv_trans (exp_respects (neg_ofR_eqv _)) (exp_ofR _)
  have h : R.Eqv (f5 m).re (ofR (R.exp (ellC 5 + -Lb m)) * (ofR (R.ofQ (ofInt (a5 (m + 1)))) * ofR (R.exp (-Z5 m)))).re :=
    (mul_respects (eqv_refl (wPZ41 sc5.ℓ m)) (mul_respects (eqv_refl (ofZ (a5 (m + 1)))) e)).1
  refine R.eqv_trans h (R.eqv_trans (reProd _ _ _) ?_)
  refine R.eqv_trans (R.mul_respects (X5_eq m) (R.eqv_refl _)) ?_
  exact RE.eqv [R.exp (ellC 5), R.exp (-lB), R.exp (-Z5 m)]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.const (invSucc m)))) (.mul (.const (ofInt (a5 (m + 1)))) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (ofInt (a5 (m + 1)) * invSucc m)) (.var 2))) fun v => by qringP

theorem X0_le : R.Le X0C (R.ofQ (qEh * iq17)) :=
  R.le_trans (rmul_le2 E5_le iota0_le (R.ofQ_le (by unfold qEh Q.Le; decide)) (R.exp_nonneg _)) (R.le_of_eqv (ofQ_mulC _ _))

theorem X0_ge : R.Le (R.ofQ (qEl * ilo17)) X0C :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _)))
    (rmul_le2 E5_ge iota0_ge (R.exp_nonneg _) (R.ofQ_le (by unfold ilo17 Q.Le; decide)))

theorem X0_nn : R.Le (R.ofQ 0) X0C := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)

theorem negT {X Y : R} {A Xh P : Q} (hA : Q.Le A 0) (hX0 : R.Le (R.ofQ 0) X) (hX : R.Le X (R.ofQ Xh))
    (hY0 : R.Le (R.ofQ 0) Y) (hY : R.Le Y (R.ofQ P)) : R.Le (R.ofQ (A * Xh * P)) (X * (R.ofQ A * Y)) := by
  have hA' : Q.Le 0 (-A) := by
    unfold Q.Le at hA ⊢
    show ((0 : ℕ) : ℤ) * ((A.den : ℕ) : ℤ) ≤ -A.num * ((1 : ℕ) : ℤ)
    change A.num * ((1 : ℕ) : ℤ) ≤ ((0 : ℕ) : ℤ) * ((A.den : ℕ) : ℤ) at hA
    omega
  have h1 := R.mul_le_mul_left' (R.ofQ_le hA') hY
  have h2 := rmul_le2 hX h1 (R.le_trans hX0 hX) (R.mul_nonneg (R.ofQ_le hA') hY0)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const (A * Xh * P)) (e2 := .neg (.mul (.const Xh) (.mul (.const (-A)) (.const P))))
      fun v => by qrCube
  · exact RE.eqv [X, Y] (e1 := .neg (.mul (.var 0) (.mul (.const (-A)) (.var 1))))
      (e2 := .mul (.var 0) (.mul (.const A) (.var 1))) fun v => by qringP

/-- **Tail bound**: `Re fₘ ≥ −4 ι⁺ (4/5)^{m+1}` from `|aₘ₊₁| ≤ 4(m+1)`. -/
theorem f5_tail (m : ℕ) :
    R.Le (R.ofQ (-4 * (qEh * iq17) * powC r45 (m + 1))) (f5 m).re := by
  have hb := a5_bd m
  have hA : Q.Le (-4) (Aq m) := by
    unfold Q.Le
    show -((4 : ℕ) : ℤ) * (((1 * (m + 1) : ℕ)) : ℤ) ≤ a5 (m + 1) * 1 * ((1 : ℕ) : ℤ)
    omega
  have hY0 : R.Le (R.ofQ 0) (R.exp (-Z5 m)) := R.exp_nonneg _
  refine R.le_trans (negT (by decide) X0_nn X0_le hY0 (Y5_le m)) (R.le_trans (R.mul_le_mul_left' X0_nn
    (R.mul_le_mul_nonneg (R.ofQ_le hA) hY0)) (R.le_of_eqv (R.eqv_symm (f5_re m))))

/-! ## 5. The head: `a₁, …, a₃₁` and the partial sum -/

/-- `a₁, …, a₃₁` of `y² + y = x³ − 169`. -/
def tblA : List ℤ := [1, 0, 0, -2, 0, 0, -4, 0, 0, 0, 0, 0, 5, 0, 0, 4, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 11]

set_option maxRecDepth 100000 in
theorem tbl_theta : ∀ m, m < 31 → thetaG (chiI 5) (m + 1) = 2 * tblA.getD m 0 := by decide +kernel

theorem a5_tbl {m : ℕ} (hm : m < 31) : a5 (m + 1) = tblA.getD m 0 := by
  have h1 := tbl_theta m hm
  have h2 := th5_eq m
  omega

/-- The lower bound of the `m`-th term. -/
def lowQ (m : ℕ) : Q :=
  if m = 0 then qEl * ilo17 * (ofInt 1 * invSucc 0 * q34)
  else if 0 ≤ tblA.getD m 0 then 0
  else ofInt (tblA.getD m 0) * invSucc m * (qEh * iq17) * powC r45 (m + 1)

theorem f5_head {m : ℕ} (hm : m < 31) : R.Le (R.ofQ (lowQ m)) (f5 m).re := by
  have e := f5_re m
  unfold Aq at e
  rw [a5_tbl hm] at e
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  have hY0 : R.Le (R.ofQ 0) (R.exp (-Z5 m)) := R.exp_nonneg _
  unfold lowQ
  split
  · subst m
    have hk : Q.Le 0 (ofInt (tblA.getD 0 0) * invSucc 0) := by decide
    refine R.le_trans (R.le_of_eqv ?_) (rmul_le2 X0_ge (R.mul_le_mul_left' (R.ofQ_le hk) Y5_ge0)
      X0_nn (R.mul_nonneg (R.ofQ_le hk) (R.ofQ_le (by unfold q34 Q.Le; decide))))
    exact RE.eqv [] (e1 := .const (qEl * ilo17 * (ofInt 1 * invSucc 0 * q34)))
      (e2 := .mul (.const (qEl * ilo17)) (.mul (.const (ofInt 1 * invSucc 0)) (.const q34)))
      fun _ => by qrCube
  · split
    · rename_i h
      refine R.mul_nonneg X0_nn (R.mul_nonneg (R.ofQ_le ?_) hY0)
      unfold Q.Le
      change ((0 : ℕ) : ℤ) * (((1 * (m + 1) : ℕ)) : ℤ) ≤ tblA.getD m 0 * 1 * ((1 : ℕ) : ℤ)
      omega
    · rename_i h
      refine negT ?_ X0_nn X0_le hY0 (Y5_le m)
      unfold Q.Le
      change tblA.getD m 0 * 1 * ((1 : ℕ) : ℤ) ≤ ((0 : ℕ) : ℤ) * (((1 * (m + 1) : ℕ)) : ℤ)
      omega

/-- Partial sums of the lower bounds. -/
def lowSum : ℕ → Q
  | 0 => lowQ 0
  | N + 1 => lowSum N + lowQ (N + 1)

theorem ofQ_addC (a b : Q) : R.Eqv (R.ofQ (a + b)) (R.ofQ a + R.ofQ b) :=
  RE.eqv [] (e1 := .const (a + b)) (e2 := .add (.const a) (.const b)) fun _ => Q.eqv_refl _

theorem head_sum : ∀ N, N < 31 → R.Le (R.ofQ (lowSum N)) (dsum f5 N).re
  | 0, _ => f5_head (by decide)
  | N + 1, h => R.le_trans (R.le_of_eqv (ofQ_addC _ _))
      (R.add_le_add (head_sum N (by omega)) (f5_head h))

def T5 : Q := ⟨3, 2, by decide⟩
def D5 : Q := 16 * (qEh * iq17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
-- the kernel check of the 31-term rational partial sum
theorem head_val : Q.Le (T5 + D5 * powC r45 31) (lowSum 30) := by
  unfold Q.Le; decide +kernel

theorem step_gen {t d x r c : R} (hDr : R.Eqv (d * r) (d + c * r)) :
    R.Eqv (t + d * (x * r)) ((t + d * x) + c * (x * r)) := by
  refine R.eqv_trans (RE.eqv [t, d, x, r] (e1 := .add (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .add (.var 0) (.mul (.var 2) (.mul (.var 1) (.var 3)))) fun v => by qringP) ?_
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) hDr)) ?_
  exact RE.eqv [t, d, x, r, c] (e1 := .add (.var 0) (.mul (.var 2) (.add (.var 1) (.mul (.var 4) (.var 3)))))
    (e2 := .add (.add (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 4) (.mul (.var 2) (.var 3)))) fun v => by qringP

theorem hDr5 : R.Eqv (R.ofQ D5 * R.ofQ r45) (R.ofQ D5 + R.ofQ (-4 * (qEh * iq17)) * R.ofQ r45) :=
  R.eqv_trans (ofQ_mulC D5 r45) (R.eqv_trans (R.ofQ_eqv (q := D5 + -4 * (qEh * iq17) * r45) (by unfold Q.Eqv; decide +kernel))
    (R.eqv_trans (ofQ_addC D5 (-4 * (qEh * iq17) * r45))
      (R.add_respects (R.eqv_refl (R.ofQ D5)) (R.eqv_symm (ofQ_mulC (-4 * (qEh * iq17)) r45)))))

theorem step_eqv (P : Q) : R.Eqv (R.ofQ T5 + R.ofQ D5 * R.ofQ (P * r45))
    ((R.ofQ T5 + R.ofQ D5 * R.ofQ P) + R.ofQ (-4 * (qEh * iq17) * (P * r45))) :=
  R.eqv_trans (R.add_respects (R.eqv_refl (R.ofQ T5)) (R.mul_respects (R.eqv_refl (R.ofQ D5)) (R.eqv_symm (ofQ_mulC P r45))))
    (R.eqv_trans (step_gen (t := R.ofQ T5) (x := R.ofQ P) hDr5)
      (R.add_respects (R.eqv_refl (R.ofQ T5 + R.ofQ D5 * R.ofQ P)) (R.eqv_trans
        (R.mul_respects (R.eqv_refl (R.ofQ (-4 * (qEh * iq17)))) (R.eqv_symm (ofQ_mulC P r45)))
        (R.eqv_symm (ofQ_mulC (-4 * (qEh * iq17)) (P * r45))))))

theorem tail_inv (N : ℕ) (hN : 30 ≤ N) :
    R.Le (R.ofQ T5 + R.ofQ D5 * R.ofQ (powC r45 (N + 1))) (dsum f5 N).re := by
  induction N, hN using Nat.le_induction with
  | base =>
    have e : R.Eqv (R.ofQ (T5 + D5 * powC r45 31)) (R.ofQ T5 + R.ofQ D5 * R.ofQ (powC r45 31)) :=
      R.eqv_trans (ofQ_addC T5 (D5 * powC r45 31)) (R.add_respects (R.eqv_refl _) (ofQ_mulC D5 (powC r45 31)))
    exact R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.ofQ_le head_val) (head_sum 30 (by decide)))
  | succ N _ ih =>
    have ht : R.Le (R.ofQ (-4 * (qEh * iq17) * (powC r45 (N + 1) * r45))) (f5 (N + 1)).re := f5_tail (N + 1)
    have hs : R.Le ((R.ofQ T5 + R.ofQ D5 * R.ofQ (powC r45 (N + 1))) + R.ofQ (-4 * (qEh * iq17) * (powC r45 (N + 1) * r45)))
        (dsum f5 (N + 1)).re := R.add_le_add ih ht
    exact R.le_trans (R.le_of_eqv (step_eqv (powC r45 (N + 1)))) hs

/-! ## 6. `Λ₅(1) ≥ 3` -/

theorem hinv5 : R.Le (R.ofQ (invSucc 4)) (R.exp (-sc5.ℓ)) :=
  R.le_trans (R.ofQ_le (by unfold qFl Q.Le invSucc; decide)) F5_ge

theorem I5_ge : R.Le (R.ofQ T5) (IvCPE sc5 a5 a5_bd oneB).re := by
  refine R.le_trans ?_ (R.le_of_eqv (eqv_symm (IvCP_one_PZE sc5 hinv5 a5 a5_bd)).1)
  unfold PZ41
  exact dLim_re_ge _ 30 fun N hN => R.le_trans (le_add_nnE (R.mul_nonneg (R.ofQ_le (by unfold D5 qEh iq17 Q.Le; decide))
    (R.ofQ_le (powC_nonneg (by unfold r45 Q.Le; decide) _)))) (tail_inv N hN)

/-- **`Re Λ₅(1) ≥ 3`**: the central value of `x³ + y³ = 5` is positive. -/
theorem LamA5_one_re : R.Le (R.ofQ (T5 + T5)) (LamA5 oneB).re := by
  have e : Cx.Eqv (LamA5 oneB) (IvCPE sc5 a5 a5_bd oneB + ofZ 1 * IvCPE sc5 a5 a5_bd oneB) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) (IvCP_respectsE sc5 a5 a5_bd two_one_B))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e.1))
  have h := I5_ge
  generalize IvCPE sc5 a5 a5_bd oneB = I at h ⊢
  refine R.le_trans (R.le_of_eqv (ofQ_addC _ _)) (R.le_trans (R.add_le_add h h) (R.le_of_eqv ?_))
  exact RE.eqv [I.re, I.im] (e1 := .add (.var 0) (.var 0))
    (e2 := .add (.var 0) (.add (.mul (.const (ofInt 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) fun v => by qringP

/-- **`Λ₅(1)` is apart from `0`.** -/
def LamA5_one_apart : Apart0 (LamA5 oneB) :=
  apart_of_re (d := 0) (R.le_trans (R.ofQ_le (by unfold T5 Q.Le invSucc; decide)) LamA5_one_re)

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.isPrime5C' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.isPrime5C

/-- info: 'TDLean.Millennium.BSD.SX.CS.thetaFE_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.thetaFE_two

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
