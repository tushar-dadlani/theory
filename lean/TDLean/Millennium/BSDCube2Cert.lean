/-
  TDLean.Millennium.BSDCube2Cert -- **a generic certificate `Re Λ_p(1) > 0` for `x³ + y³ = p`,
  `p ≡ 2 (mod 9)` prime, `p ≠ 2`** (choice-free).

  The `p ≡ 5 (mod 9)` certificate of `BSDCubeCert` ported to the `κ = 1 + 2ω` scale `scK` of `BSDCube2FE4`
  (`32 e^{2ℓ} = 9p²`, conductor `9p²`). The certificate data is the same record `CCert p`; the head table is
  checked by the same `ThOK` (the theta table of `chiI p` on a small `(mod 3)` box).

  * the term bounds are proved once for an **arbitrary scale** `sc : ScaleE`, from four rational
    enclosures of `e^{±ℓ}` (`SBndK2 sc C`): `Lam_one_reK2 : Re LamPE sc 1 aₙ (1) ≥ 2T`;
  * `CCert.Valid2`: the decidable conditions for `scK` (`9p²` in place of `27p²`), and `sbnd_scK`: they give
    `SBndK2 (scK p) C`;
  * **`cube2_cert_apart`**: for `p ≡ 2 (mod 9)` prime, `p ≠ 2`, `4k + 1 = −27p²`, a valid `CCert p` and its
    theta table give `Λ_p(1) = LamPE (scK p) 1 aₙ(y² + y = x³ + k) (1)` apart from `0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeCert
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

/-! ## 1. The conditions for the scale `scK` (`32 e^{2ℓ} = 9p²`) -/

/-- `1/(9p²)`. -/
def qNiK2 (p : ℕ) (h5 : 5 ≤ p) : Q := ⟨1, 9 * (p * p), Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))⟩

/-- The decidable conditions of a certificate at the scale `scK` (conductor `9p²`). -/
structure CCert.Valid2 {p : ℕ} (h5 : 5 ≤ p) (C : CCert p) : Prop where
  hEh0 : 0 < C.qEh.num
  hEhnn : Q.Le 0 C.qEh
  hEh : Q.Le (invSucc 31 * mq (9 * (p * p))) (C.qEh * C.qEh)
  hFl : Q.Le (C.qFl * C.qEh) 1
  hFl0 : Q.Le 0 C.qFl
  hFh0 : 0 < C.qFh.num
  hFhnn : Q.Le 0 C.qFh
  hFh : Q.Le (qNiK2 p h5 * mq 32) (C.qFh * C.qFh)
  hEl : Q.Le (C.qEl * C.qFh) 1
  hEl0 : Q.Le 0 C.qEl
  hlamL : Q.Le C.lamL (blo17 * C.qFl)
  hlamH : Q.Le (qbU * C.qFh) C.lamH
  hKL : 2 * R.bound (R.ofQ C.lamL) ≤ C.KL
  hrH : Q.Le 1 (C.rH * (tay C.lamL C.KL + -(tm (mq (R.bound (R.ofQ C.lamL))) C.KL)))
  hrH0 : Q.Le 0 C.rH
  hKH : 2 * R.bound (R.ofQ C.lamH) ≤ C.KH
  hrL : Q.Le (C.rL * (tay C.lamH C.KH + tm (mq (R.bound (R.ofQ C.lamH))) C.KH)) 1
  hrL0 : Q.Le 0 C.rL
  hD0 : Q.Le 0 C.D
  hDr : Q.Eqv (C.D * C.rH) (C.D + -4 * (C.qEh * iq17) * C.rH)
  hlw : ∀ m, m < C.N0 + 1 → Q.Le (lwQ C m) (lowG C (C.tbl.getD m 0) m)
  hhead : Q.Le (C.T + C.D * powC C.rH (C.N0 + 1)) ⟨sumUpTo C.lw (C.N0 + 1), C.ld + 1, Nat.succ_pos _⟩
  hinv : Q.Le (invSucc C.Ki) C.qFl
  hT : Q.Le (invSucc C.dd) (C.T + C.T)

/-- Rational enclosures of `e^{±ℓ}` for a scale `sc`. -/
structure SBndK2 (sc : ScaleE) {p : ℕ} (C : CCert p) : Prop where
  Ele : R.Le (R.exp sc.ℓ) (R.ofQ C.qEh)
  Fge : R.Le (R.ofQ C.qFl) (R.exp (-sc.ℓ))
  Fle : R.Le (R.exp (-sc.ℓ)) (R.ofQ C.qFh)
  Ege : R.Le (R.ofQ C.qEl) (R.exp sc.ℓ)

section Scale

variable {p : ℕ}

theorem E_sqK2 (h5 : 5 ≤ p) :
    R.Eqv (R.ofQ (mq 32) * (R.exp (scK p h5).ℓ * R.exp (scK p h5).ℓ)) (R.ofQ (mq (9 * (p * p)))) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))) (scK_N h5)

theorem E_leK2 (h5 : 5 ≤ p) {qEh : Q} (h0 : 0 < qEh.num) (hq : Q.Le (invSucc 31 * mq (9 * (p * p))) (qEh * qEh)) :
    R.Le (R.exp (scK p h5).ℓ) (R.ofQ qEh) := by
  refine R.le_of_sq_le_q h0 (R.exp_nonneg _) ?_
  have h := E_sqK2 h5
  generalize R.exp (scK p h5).ℓ * R.exp (scK p h5).ℓ = X at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (invSucc 31)) (.mul (.const (mq 32)) (.var 0)))
    fun v => by qringP)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) h)) ?_
  exact R.le_trans (R.le_of_eqv (ofQ_mulC _ _)) (R.le_trans (R.ofQ_le hq) (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _))))

theorem F_sqK2 (h5 : 5 ≤ p) :
    R.Eqv (R.ofQ (mq (9 * (p * p))) * (R.exp (-(scK p h5).ℓ) * R.exp (-(scK p h5).ℓ))) (R.ofQ (mq 32)) := by
  have h := E_sqK2 h5
  have hi := exp_inv (scK p h5).ℓ
  generalize R.exp (scK p h5).ℓ = E at h hi ⊢
  generalize R.exp (-(scK p h5).ℓ) = F at hi ⊢
  refine R.eqv_trans (R.mul_respects (R.eqv_symm h) (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [E, F] (e1 := .mul (.mul (.const (mq 32)) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.const (mq 32)) (.mul (.mul (.var 1) (.var 0)) (.mul (.var 1) (.var 0)))) fun v => by qringP) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hi hi)) ?_
  exact RE.eqv [] (e1 := .mul (.const (mq 32)) (.mul (.const 1) (.const 1))) (e2 := .const (mq 32)) fun v => by qrCube

theorem F_leK2 (h5 : 5 ≤ p) {qFh : Q} (h0 : 0 < qFh.num) (hq : Q.Le (qNiK2 p h5 * mq 32) (qFh * qFh)) :
    R.Le (R.exp (-(scK p h5).ℓ)) (R.ofQ qFh) := by
  refine R.le_of_sq_le_q h0 (R.exp_nonneg _) ?_
  have h := F_sqK2 h5
  generalize R.exp (-(scK p h5).ℓ) * R.exp (-(scK p h5).ℓ) = X at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.const (qNiK2 p h5)) (.mul (.const (mq (9 * (p * p)))) (.var 0)))
    fun v => by unfold qNiK2; qringP)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) h)) ?_
  exact R.le_trans (R.le_of_eqv (ofQ_mulC _ _)) (R.le_trans (R.ofQ_le hq) (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _))))

/-- **The enclosures for `scK`** from the decidable conditions. -/
theorem sbnd_scK {h5 : 5 ≤ p} {C : CCert p} (V : C.Valid2 h5) : SBndK2 (scK p h5) C := by
  have hE := E_leK2 h5 V.hEh0 V.hEh
  have hF := F_leK2 h5 V.hFh0 V.hFh
  exact ⟨hE, exp_neg_lo hE V.hFl V.hFl0, hF, R.le_of_le_of_eqv (exp_neg_lo hF V.hEl V.hEl0)
    (R.exp_respects (RE.eqv [(scK p h5).ℓ] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qringP))⟩

end Scale

/-! ## 2. The certificate at an arbitrary scale -/

section Cert

variable {p : ℕ} {h5 : 5 ≤ p} {C : CCert p} (V : C.Valid2 h5) {sc : ScaleE} (S : SBndK2 sc C)

theorem X_eqK2 (sc : ScaleE) (m : ℕ) : R.Eqv (R.exp (sc.ℓ + -Lb m)) (R.exp sc.ℓ * (R.exp (-lB) * R.ofQ (invSucc m))) :=
  R.eqv_trans (R.exp_respects (RE.eqv [sc.ℓ, lB, R.lnat m] (e1 := .add (.var 0) (.neg (.add (.var 1) (.var 2))))
    (e2 := .add (.var 0) (.add (.neg (.var 1)) (.neg (.var 2)))) fun v => by qringP))
    (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat m)))))

/-- `λₘ = e^{Lb m} e^{0 − ℓ}`. -/
abbrev ZK2 (sc : ScaleE) (m : ℕ) : R := R.exp (Lb m) * R.exp (R.ofQ 0 + -sc.ℓ)

theorem Z_eqK2 (sc : ScaleE) (m : ℕ) : R.Eqv (ZK2 sc m) (R.exp lB * R.ofQ (mq (m + 1)) * R.exp (-sc.ℓ)) :=
  R.mul_respects (expLb m) (R.exp_respects (RE.eqv [sc.ℓ] (e1 := .add (.const 0) (.neg (.var 0)))
    (e2 := .neg (.var 0)) fun v => by qringP))

include V S in
theorem Z_geK2 (m : ℕ) : R.Le (R.ofQ (mq (m + 1)) * R.ofQ C.lamL) (ZK2 sc m) := by
  refine R.le_trans ?_ (R.le_trans (rmul_le2 (R.mul_le_mul_nonneg beta_ge17 (R.ofQ_le (ofInt_nonneg _))) S.Fge
    (R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le V.hFl0))
    (R.le_of_eqv (R.eqv_symm (Z_eqK2 sc m))))
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le V.hlamL)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.const (blo17 * C.qFl)))
    (e2 := .mul (.mul (.const blo17) (.const (mq (m + 1)))) (.const C.qFl))
    fun _ => by qrCube

include V S in
theorem Z_leK2 (m : ℕ) : R.Le (ZK2 sc m) (R.ofQ (mq (m + 1)) * R.ofQ C.lamH) := by
  refine R.le_trans (R.le_of_eqv (Z_eqK2 sc m)) (R.le_trans (rmul_le2 (R.mul_le_mul_nonneg expLB_le' (R.ofQ_le (ofInt_nonneg _)))
    S.Fle (R.mul_nonneg (R.ofQ_le (by unfold qbU Q.Le; decide)) (R.ofQ_le (ofInt_nonneg _))) (R.exp_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le V.hlamH))
  exact RE.eqv [] (e1 := .mul (.mul (.const qbU) (.const (mq (m + 1)))) (.const C.qFh))
    (e2 := .mul (.const (mq (m + 1))) (.const (qbU * C.qFh))) fun _ => by qrCube

include V in
theorem GH_oneK2 : R.Le (GHC C 1) (R.ofQ C.rH) :=
  R.le_trans (R.le_of_eqv (exp_mul_oneC _)) (exp_neg_hi (R.exp_ofQ_ge C.lamL V.hKL) V.hrH V.hrH0)

include V in
theorem GL_oneK2 : R.Le (R.ofQ C.rL) (GLC C 1) :=
  R.le_trans (exp_neg_lo (R.exp_ofQ_le C.lamH V.hKH) V.hrL V.hrL0) (R.le_of_eqv (R.eqv_symm (exp_mul_oneC _)))

include V in
theorem GH_leK2 : ∀ k, R.Le (GHC C k) (R.ofQ (powC C.rH k))
  | 0 => R.le_of_eqv (exp_mul_zeroC _)
  | k + 1 => R.le_trans (R.le_of_eqv (exp_mul_succC k _)) (R.le_trans (rmul_le2 (GH_leK2 k) (GH_oneK2 V)
      (R.ofQ_le (powC_nonneg V.hrH0 k)) (R.exp_nonneg _)) (R.le_of_eqv (ofQ_mulC _ _)))

include V in
theorem GL_geK2 : ∀ k, R.Le (R.ofQ (powC C.rL k)) (GLC C k)
  | 0 => R.le_of_eqv (R.eqv_symm (exp_mul_zeroC _))
  | k + 1 => R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _))) (R.le_trans (rmul_le2 (GL_geK2 k) (GL_oneK2 V)
      (R.exp_nonneg _) (R.ofQ_le V.hrL0)) (R.le_of_eqv (R.eqv_symm (exp_mul_succC k _))))

include V S in
theorem Y_leK2 (m : ℕ) : R.Le (R.exp (-ZK2 sc m)) (R.ofQ (powC C.rH (m + 1))) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (Z_geK2 V S m))) (GH_leK2 V (m + 1))

include V S in
theorem Y_geK2 (m : ℕ) : R.Le (R.ofQ (powC C.rL (m + 1))) (R.exp (-ZK2 sc m)) :=
  R.le_trans (GL_geK2 V (m + 1)) (R.exp_mono (R.neg_le_neg (Z_leK2 V S m)))

/-- `ι₀ = e^ℓ e^{−lB}`. -/
abbrev X0K2 (sc : ScaleE) : R := R.exp sc.ℓ * R.exp (-lB)

include V S in
theorem X0_leK2 : R.Le (X0K2 sc) (R.ofQ (C.qEh * iq17)) :=
  R.le_trans (rmul_le2 S.Ele iota0_le (R.ofQ_le V.hEhnn) (R.exp_nonneg _)) (R.le_of_eqv (ofQ_mulC _ _))

include S in
theorem X0_geK2 : R.Le (R.ofQ (C.qEl * ilo17)) (X0K2 sc) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulC _ _)))
    (rmul_le2 S.Ege iota0_ge (R.exp_nonneg _) (R.ofQ_le (by unfold ilo17 Q.Le; decide)))

theorem X0_nnK2 (sc : ScaleE) : R.Le (R.ofQ 0) (X0K2 sc) := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)

/-- The `m`-th term of `I(1) = P(ℓ, 0)`. -/
abbrev fK2 (sc : ScaleE) (a : ℕ → ℤ) (m : ℕ) : Cx := wPZ41 sc.ℓ m * qB a (R.ofQ 0 + -sc.ℓ) m

theorem f_reK2 (sc : ScaleE) (a : ℕ → ℤ) (m : ℕ) :
    R.Eqv (fK2 sc a m).re (X0K2 sc * (R.ofQ (ofInt (a (m + 1)) * invSucc m) * R.exp (-ZK2 sc m))) := by
  have e : Cx.Eqv (exp (-ofR (ZK2 sc m))) (ofR (R.exp (-ZK2 sc m))) :=
    eqv_trans (exp_respects (neg_ofR_eqv _)) (exp_ofR _)
  have h : R.Eqv (fK2 sc a m).re (ofR (R.exp (sc.ℓ + -Lb m)) * (ofR (R.ofQ (ofInt (a (m + 1)))) * ofR (R.exp (-ZK2 sc m)))).re :=
    (mul_respects (eqv_refl (wPZ41 sc.ℓ m)) (mul_respects (eqv_refl (ofZ (a (m + 1)))) e)).1
  refine R.eqv_trans h (R.eqv_trans (reProd _ _ _) ?_)
  refine R.eqv_trans (R.mul_respects (X_eqK2 sc m) (R.eqv_refl _)) ?_
  exact RE.eqv [R.exp sc.ℓ, R.exp (-lB), R.exp (-ZK2 sc m)]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.const (invSucc m)))) (.mul (.const (ofInt (a (m + 1)))) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (ofInt (a (m + 1)) * invSucc m)) (.var 2))) fun v => by qringP

include V S in
/-- **Tail bound**: `Re fₘ ≥ −4 ι⁺ rH^{m+1}` from `|aₘ₊₁| ≤ 4(m+1)`. -/
theorem f_tailK2 {a : ℕ → ℤ} (hb : CBd a 4) (m : ℕ) :
    R.Le (R.ofQ (-4 * (C.qEh * iq17) * powC C.rH (m + 1))) (fK2 sc a m).re := by
  have hbm := hb m
  have hA : Q.Le (-4) (ofInt (a (m + 1)) * invSucc m) := by
    unfold Q.Le
    show -((4 : ℕ) : ℤ) * (((1 * (m + 1) : ℕ)) : ℤ) ≤ a (m + 1) * 1 * ((1 : ℕ) : ℤ)
    omega
  have hY0 : R.Le (R.ofQ 0) (R.exp (-ZK2 sc m)) := R.exp_nonneg _
  refine R.le_trans (negT (by decide) (X0_nnK2 sc) (X0_leK2 V S) hY0 (Y_leK2 V S m)) (R.le_trans (R.mul_le_mul_left' (X0_nnK2 sc)
    (R.mul_le_mul_nonneg (R.ofQ_le hA) hY0)) (R.le_of_eqv (R.eqv_symm (f_reK2 sc a m))))

include V S in
theorem f_headK2 {a : ℕ → ℤ} (m : ℕ) {t : ℤ} (ht : a (m + 1) = t) :
    R.Le (R.ofQ (lowG C t m)) (fK2 sc a m).re := by
  have e := f_reK2 sc a m
  rw [ht] at e
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  have hY0 : R.Le (R.ofQ 0) (R.exp (-ZK2 sc m)) := R.exp_nonneg _
  unfold lowG
  split
  · rename_i h
    have hk : Q.Le 0 (ofInt t * invSucc m) := by
      unfold Q.Le
      change ((0 : ℕ) : ℤ) * (((1 * (m + 1) : ℕ)) : ℤ) ≤ t * 1 * ((1 : ℕ) : ℤ)
      omega
    refine R.le_trans (R.le_of_eqv ?_) (rmul_le2 (X0_geK2 S) (R.mul_le_mul_left' (R.ofQ_le hk) (Y_geK2 V S m))
      (X0_nnK2 sc) (R.mul_nonneg (R.ofQ_le hk) (R.ofQ_le (powC_nonneg V.hrL0 _))))
    exact RE.eqv [] (e1 := .const (ofInt t * invSucc m * (C.qEl * ilo17) * powC C.rL (m + 1)))
      (e2 := .mul (.const (C.qEl * ilo17)) (.mul (.const (ofInt t * invSucc m)) (.const (powC C.rL (m + 1)))))
      fun _ => by qrCube
  · rename_i h
    refine negT ?_ (X0_nnK2 sc) (X0_leK2 V S) hY0 (Y_leK2 V S m)
    unfold Q.Le
    change t * 1 * ((1 : ℕ) : ℤ) ≤ ((0 : ℕ) : ℤ) * (((1 * (m + 1) : ℕ)) : ℤ)
    omega

include V S in
theorem head_sumK2 {a : ℕ → ℤ} (ha : ∀ m, m < C.N0 + 1 → a (m + 1) = C.tbl.getD m 0) :
    ∀ N, N < C.N0 + 1 → R.Le (R.ofQ (lwSum C N)) (dsum (fK2 sc a) N).re
  | 0, h => R.le_trans (R.ofQ_le (V.hlw 0 h)) (f_headK2 V S 0 (ha 0 h))
  | N + 1, h => R.le_trans (R.le_of_eqv (ofQ_addC _ _))
      (R.add_le_add (head_sumK2 ha N (by omega)) (R.le_trans (R.ofQ_le (V.hlw (N + 1) h)) (f_headK2 V S (N + 1) (ha (N + 1) h))))

include V in
theorem hDrK2 : R.Eqv (R.ofQ C.D * R.ofQ C.rH) (R.ofQ C.D + R.ofQ (-4 * (C.qEh * iq17)) * R.ofQ C.rH) :=
  R.eqv_trans (ofQ_mulC C.D C.rH) (R.eqv_trans (R.ofQ_eqv V.hDr)
    (R.eqv_trans (ofQ_addC C.D (-4 * (C.qEh * iq17) * C.rH))
      (R.add_respects (R.eqv_refl (R.ofQ C.D)) (R.eqv_symm (ofQ_mulC (-4 * (C.qEh * iq17)) C.rH)))))

include V in
theorem step_eqvK2 (P : Q) : R.Eqv (R.ofQ C.T + R.ofQ C.D * R.ofQ (P * C.rH))
    ((R.ofQ C.T + R.ofQ C.D * R.ofQ P) + R.ofQ (-4 * (C.qEh * iq17) * (P * C.rH))) :=
  R.eqv_trans (R.add_respects (R.eqv_refl (R.ofQ C.T)) (R.mul_respects (R.eqv_refl (R.ofQ C.D)) (R.eqv_symm (ofQ_mulC P C.rH))))
    (R.eqv_trans (step_gen (t := R.ofQ C.T) (x := R.ofQ P) (hDrK2 V))
      (R.add_respects (R.eqv_refl (R.ofQ C.T + R.ofQ C.D * R.ofQ P)) (R.eqv_trans
        (R.mul_respects (R.eqv_refl (R.ofQ (-4 * (C.qEh * iq17)))) (R.eqv_symm (ofQ_mulC P C.rH)))
        (R.eqv_symm (ofQ_mulC (-4 * (C.qEh * iq17)) (P * C.rH))))))

include V S in
theorem tail_invK2 {a : ℕ → ℤ} (hb : CBd a 4) (ha : ∀ m, m < C.N0 + 1 → a (m + 1) = C.tbl.getD m 0)
    (N : ℕ) (hN : C.N0 ≤ N) :
    R.Le (R.ofQ C.T + R.ofQ C.D * R.ofQ (powC C.rH (N + 1))) (dsum (fK2 sc a) N).re := by
  induction N, hN using Nat.le_induction with
  | base =>
    have e : R.Eqv (R.ofQ (C.T + C.D * powC C.rH (C.N0 + 1))) (R.ofQ C.T + R.ofQ C.D * R.ofQ (powC C.rH (C.N0 + 1))) :=
      R.eqv_trans (ofQ_addC C.T (C.D * powC C.rH (C.N0 + 1))) (R.add_respects (R.eqv_refl _) (ofQ_mulC C.D (powC C.rH (C.N0 + 1))))
    exact R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.ofQ_le (Q.le_of_le_of_eqv V.hhead (Q.eqv_symm (by have h := lwSum_eqv C C.N0; rw [lwNum_eq] at h; exact h)))) (head_sumK2 V S ha C.N0 (Nat.lt_succ_self _)))
  | succ N _ ih =>
    have ht : R.Le (R.ofQ (-4 * (C.qEh * iq17) * (powC C.rH (N + 1) * C.rH))) (fK2 sc a (N + 1)).re := f_tailK2 V S hb (N + 1)
    have hs : R.Le ((R.ofQ C.T + R.ofQ C.D * R.ofQ (powC C.rH (N + 1))) + R.ofQ (-4 * (C.qEh * iq17) * (powC C.rH (N + 1) * C.rH)))
        (dsum (fK2 sc a) (N + 1)).re := R.add_le_add ih ht
    exact R.le_trans (R.le_of_eqv (step_eqvK2 V (powC C.rH (N + 1)))) hs

include V S in
theorem I_geK2 {a : ℕ → ℤ} (hb : CBd a 4) (ha : ∀ m, m < C.N0 + 1 → a (m + 1) = C.tbl.getD m 0) :
    R.Le (R.ofQ C.T) (IvCPE sc a hb oneB).re := by
  have hinv : R.Le (R.ofQ (invSucc C.Ki)) (R.exp (-sc.ℓ)) := R.le_trans (R.ofQ_le V.hinv) S.Fge
  refine R.le_trans ?_ (R.le_of_eqv (eqv_symm (IvCP_one_PZE sc hinv a hb)).1)
  unfold PZ41
  exact dLim_re_ge _ C.N0 fun N hN => R.le_trans (le_add_nnE (R.mul_nonneg (R.ofQ_le V.hD0)
    (R.ofQ_le (powC_nonneg V.hrH0 _)))) (tail_invK2 V S hb ha N hN)

include V S in
/-- **`Re Λ(1) ≥ 2T`** at any scale with the enclosures `S`. -/
theorem Lam_one_reK2 {a : ℕ → ℤ} (hb : CBd a 4) (ha : ∀ m, m < C.N0 + 1 → a (m + 1) = C.tbl.getD m 0) :
    R.Le (R.ofQ (C.T + C.T)) (LamPE sc 1 a hb oneB).re := by
  have e : Cx.Eqv (LamPE sc 1 a hb oneB) (IvCPE sc a hb oneB + ofZ 1 * IvCPE sc a hb oneB) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) (IvCP_respectsE sc a hb two_one_B))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e.1))
  have h := I_geK2 V S hb ha
  generalize IvCPE sc a hb oneB = I at h ⊢
  refine R.le_trans (R.le_of_eqv (ofQ_addC _ _)) (R.le_trans (R.add_le_add h h) (R.le_of_eqv ?_))
  exact RE.eqv [I.re, I.im] (e1 := .add (.var 0) (.var 0))
    (e2 := .add (.var 0) (.add (.mul (.const (ofInt 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) fun v => by qringP

end Cert

/-! ## 3. The certificate for `x³ + y³ = p`, `p ≡ 2 (mod 9)` -/

section Cube

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hp hp9 hp2 hk

theorem th_kK2 (m : ℕ) : thetaG (chiI p) (m + 1) = 2 * CF.aN (SX.WXc k) (m + 1) := by
  have h := (SXT.L_WX_cont k).1 m
  rw [hk, thetaG_cube hp (by omega) (by omega)] at h
  exact h

theorem a_kK2_bd : CBd (CF.aN (SX.WXc k)) 4 := fun m => by
  have h := tI_bdK hp hp9 hp2 m
  rw [th_kK2 hp hp9 hp2 hk, Int.natAbs_mul] at h
  have : (2 : ℤ).natAbs = 2 := rfl
  rw [this] at h
  omega

/-- **The certificate**, `p ≡ 2 (mod 9)`: from a valid `CCert p` (at the scale `scK`, conductor `9p²`)
and its theta table, `Λ_p(1)` is apart from `0`. -/
def cube2_cert_apart (C : CCert p) (V : C.Valid2 (p_ge5K hp hp9 hp2))
    (htb : ∀ m, m < C.N0 + 1 → ThOK p C.tbl m) :
    Apart0 (LamPE (scK p (p_ge5K hp hp9 hp2)) 1 (CF.aN (SX.WXc k)) (a_kK2_bd hp hp9 hp2 hk) oneB) :=
  apart_of_re (d := C.dd) (R.le_trans (R.ofQ_le V.hT) (Lam_one_reK2 V (sbnd_scK V) (a_kK2_bd hp hp9 hp2 hk) fun m hm => by
    have h1 := (htb m hm).theta
    have h2 := th_kK2 hp hp9 hp2 hk m
    omega))

end Cube

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.sbnd_scK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.sbnd_scK

/-- info: 'TDLean.Millennium.BSD.SX.CS.tail_invK2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.tail_invK2

/-- info: 'TDLean.Millennium.BSD.SX.CS.Lam_one_reK2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.Lam_one_reK2

/-- info: 'TDLean.Millennium.BSD.SX.CS.a_kK2_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.a_kK2_bd

/-- info: 'TDLean.Millennium.BSD.SX.CS.cube2_cert_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.cube2_cert_apart
