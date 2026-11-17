/-
  TDLean.PureReal.CPdil308 -- **H361: rescaled polynomial models and the pointwise holomorphic lower bound, with no
  axioms at all** (the parts of `TDLean.Constructive.CxPdil` and `CxHoloPt` that the Hurwitz chain uses): the
  rescaling `p(x) ↦ p(x/ρ)` of a model (`C.presc`, with its leading coefficient, length and evaluation), the
  rescaled model of a function on a disc (`C.resc_model`), and **`C.holo_pt`**: off the near roots of the model,
  `‖κ p(x)‖ ≥ 2e` under the numeric budget.

  Guards: `TDLean/Audit/PureRealWave461.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CHurwitz308
import TDLean.PureReal.CBudget308
import TDLean.PureReal.CMisc308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## From `CxPdil` -/

theorem pow_ofQ' (q : Q) : ∀ n, Eqv (pow (ofR (R.ofQ q)) n) (ofR (R.pw (R.ofQ q) n))
  | 0 => eqv_refl _
  | n + 1 => eqv_trans (mul_respects (pow_ofQ' q n) (eqv_refl _)) (eqv_symm (ofR_mul' _ _))

/-- **The rescaled monic model** `(R₀+1)ᴺ q(v/(R₀+1))`. -/
def presc (R0 N : Nat) (q : List C) : List C :=
  pscale (ofR (R.ofQ (qn ((R0 + 1) ^ N)))) (pdil (ofR (R.ofQ (invSucc R0))) q)

theorem presc_length (R0 N : Nat) (q : List C) : (presc R0 N q).length = q.length := by
  unfold presc; rw [pscale_length, pdil_length]

theorem mq_inv_pow (R0 N : Nat) : Q.Eqv (qn ((R0 + 1) ^ N) * invSucc ((R0 + 1) ^ N - 1)) 1 := by
  have h := ru_sub1 _ (bu_pow_pos R0 N)
  generalize (R0 + 1) ^ N = P at h ⊢
  generalize P - 1 = pp at h ⊢
  subst h; pring

theorem presc_lead (R0 N : Nat) {q : List C} (hl : Eqv (pcoef q N) (ofR (R.ofQ 1))) :
    Eqv (pcoef (presc R0 N q) N) (ofR (R.ofQ 1)) := by
  unfold presc
  refine eqv_trans (pcoef_pscale _ _ N) (eqv_trans (mul_respects (eqv_refl _) (pcoef_pdil _ q N)) ?_)
  have hp : Eqv (pow (ofR (R.ofQ (invSucc R0))) N) (ofR (R.ofQ (invSucc ((R0 + 1) ^ N - 1)))) :=
    eqv_trans (pow_ofQ' _ N) (show Eqv (ofR (R.pw (R.ofQ (invSucc R0)) N)) (ofR (R.ofQ (invSucc ((R0 + 1) ^ N - 1)))) from
      ⟨inv_pow R0 N, R.eqv_refl _⟩)
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects hp hl)) ?_
  have key : R.Eqv (R.ofQ (qn ((R0 + 1) ^ N)) * R.ofQ (invSucc ((R0 + 1) ^ N - 1))) (R.ofQ 1) :=
    R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (mq_inv_pow R0 N))
  exact eqv_trans (mul_respects (eqv_refl _) (mul_one_eqv _)) (eqv_trans (eqv_symm (ofR_mul' _ _))
    (show Eqv (ofR (R.ofQ (qn ((R0 + 1) ^ N)) * R.ofQ (invSucc ((R0 + 1) ^ N - 1)))) (ofR (R.ofQ 1)) from ⟨key, R.eqv_refl _⟩))

/-- The rescaled scale `κ̃ = 1/((K+1)(R₀+1)ᴺ)`, as `1/(Kκ+1)`. -/
abbrev kres (K R0 N : Nat) : Nat := (K + 1) * (R0 + 1) ^ N - 1

theorem kres_eqv (K R0 N : Nat) : Q.Eqv (invSucc (kres K R0 N) * qn ((R0 + 1) ^ N)) (invSucc K) := by
  have h1 := ru_sub1 _ (bu_pow_pos R0 N)
  unfold kres
  generalize (R0 + 1) ^ N = P at h1 ⊢
  generalize P - 1 = pp at h1 ⊢
  subst h1
  have h2 : (K + 1) * (pp + 1) - 1 + 1 = (K + 1) * (pp + 1) := ru_sub1 _ (Nat.mul_le_mul (Nat.le_add_left 1 K) (Nat.le_add_left 1 pp))
  generalize (K + 1) * (pp + 1) - 1 = r at h2 ⊢
  have er : r = K * pp + K + pp := Nat.succ.inj (h2.trans (by nring))
  subst er; pring

theorem presc_eval (K R0 N : Nat) (q : List C) (v : C) :
    Eqv (ofR (R.ofQ (invSucc (kres K R0 N))) * peval (presc R0 N q) v)
      (ofR (R.ofQ (invSucc K)) * peval q (ofR (R.ofQ (invSucc R0)) * v)) := by
  unfold presc
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (peval_pscale _ _ v) (mul_respects (eqv_refl _) (peval_pdil _ q v)))) ?_
  refine eqv_trans (bc_assoc _ _ _) (mul_respects ?_ (eqv_refl _))
  exact eqv_trans (eqv_symm (ofR_mul' _ _)) ⟨R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (kres_eqv K R0 N)), R.eqv_refl _⟩

theorem resc_len (m K N : Nat) (a : Nat → C) : (presc (16 * m + 15) N (mpoly a K N)).length = N + 1 := by
  rw [presc_length, mpoly_length]

theorem resc_lead (m K N : Nat) (a : Nat → C) : Eqv (pcoef (presc (16 * m + 15) N (mpoly a K N)) N) (ofR (R.ofQ 1)) :=
  presc_lead _ N (mpoly_lead a K N)

theorem zr_sub (z0 w : C) : Eqv (z0 + w + -z0) w :=
  ⟨RE.eqvQ [z0.re, w.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) (by decide +kernel),
   RE.eqvQ [z0.im, w.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) (by decide +kernel)⟩

theorem resc_norm (m : Nat) {v : C} (hv : R.Le (n1 v) (R.ofQ (qn 4))) :
    R.Le (n1 (ofR (R.ofQ (invSucc (16 * m + 15))) * v)) (R.ofQ (invSucc (4 * m + 3))) :=
  R.le_trans (R.le_of_eqv (norm_ofR_mulE _ _)) (R.le_trans (R.le_of_eqv (R.mul_respects
    (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg _))) (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_left
      (R.ofQ_le (Q.invSucc_nonneg _)) hv) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by pring))))))

/-- **The rescaled model**: `‖F(z₀ + rv) − κ̃ q̃(v)‖ ≤ 2c_R + η(4m+4)^{−N}` on `‖v‖ ≤ 4`, `r = 1/(16m+16)`. -/
theorem resc_model {m : Nat} {z0 : C} {F F' : C → C} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
    (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS))) (K N : Nat) {v : C}
    (hv : R.Le (n1 v) (R.ofQ (qn 4))) :
    R.Le (n1 (F (z0 + ofR (R.ofQ (invSucc (16 * m + 15))) * v) +
        -(ofR (R.ofQ (invSucc (kres K (16 * m + 15) N))) * peval (presc (16 * m + 15) N (mpoly (tcoef hFuc hFB) K N)) v)))
      (R.ofQ (cR m BS N + cR m BS N) + R.ofQ (invSucc K * Q.qpw (invSucc (4 * m + 3)) N)) := by
  have e := zr_sub z0 (ofR (R.ofQ (invSucc (16 * m + 15))) * v)
  have hz4 : R.Le (n1 (z0 + ofR (R.ofQ (invSucc (16 * m + 15))) * v + -z0)) (R.ofQ (invSucc (4 * m + 3))) :=
    R.le_trans (R.le_of_eqv (n1_respects e)) (resc_norm m hv)
  have pa := poly_approx2 hz4 hF hFe hF'e hBF hBF' hFuc hFB K N
  refine R.le_trans (R.le_of_eqv (n1_respects (add_respects (eqv_refl _) (neg_respects ?_)))) pa
  exact eqv_trans (presc_eval K (16 * m + 15) N _ v) (mul_respects (eqv_refl _) (peval_respects_arg _ (eqv_symm e)))


/-! ## From `CxHoloPt` -/

/-- **The Jensen count inequality** for a sample bound `(K_η+1)X` (generic in `X`). -/
theorem zpd_holopt_re1  (B Kη X : Nat) :
    Q.Eqv ((qn (3 ^ (B + 1))) * ((qn (4 ^ (B + 1))) * (qn ((Kη + 1) * X * ((Kη + 1) * X))))) (qn (3 ^ (B + 1) * 4 ^ (B + 1) * ((Kη + 1) * X * ((Kη + 1) * X)))) := by pring

theorem pd_sub1_eq {a b : Nat} (h : a = b + 1) : a - 1 = b := by subst h; rfl

theorem pd_mul_pow (a b : Nat) : ∀ n, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    show (a * b) ^ n * (a * b) = a ^ n * a * (b ^ n * b)
    rw [pd_mul_pow a b n]; generalize a ^ n = A; generalize b ^ n = B'; nring

theorem zpd_holopt_re2  (B Kη z : Nat) :
    Q.Eqv (qn (16 ^ (B + 1) * ((Kη + 1) * (Kη + 1))) * invSucc (8 * (2 * z + 2) * (2 * z + 2) - 1)) ((qn (16 ^ (B + 1))) * (m0c z Kη)) := by
  rw [pd_sub1_eq (show 8 * (2 * z + 2) * (2 * z + 2) = (32 * (z * z) + 64 * z + 31) + 1 by nring)]
  unfold m0c; generalize 16 ^ (B + 1) = S; pring

def hB_okG (z : Nat) {Kη B X : Nat}
    (hBn : 8 * (2 * z + 2) * (2 * z + 2) * (X * X) * 3 ^ (B + 1) + 1 ≤ 4 ^ (B + 1)) :
    R.Lt (R.pw (R.ofQ ρc * R.ofQ ρc) (B + 1) * (R.pw (R.ofQ (qn 2) * R.ofQ (qn 2)) (B + 1) *
      R.ofQ (qn ((Kη + 1) * X * ((Kη + 1) * X)))))
      (R.pw (R.ofQ (qn 2) * R.ofQ (qn 2) * (R.ofQ (qn 2) * R.ofQ (qn 2))) (B + 1) * R.ofQ (m0c z Kη)) := by
  have hM : 1 ≤ 8 * (2 * z + 2) * (2 * z + 2) := by
    exact Nat.le_trans (by decide : 1 ≤ 8 * 1 * 1) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) (Nat.le_add_left 1 _)) (Nat.le_add_left 1 _))
  have hp : R.Le (R.pw (R.ofQ ρc * R.ofQ ρc) (B + 1) * (R.pw (R.ofQ (qn 2) * R.ofQ (qn 2)) (B + 1) *
      R.ofQ (qn ((Kη + 1) * X * ((Kη + 1) * X)))))
      (R.ofQ (qn (3 ^ (B + 1) * 4 ^ (B + 1) * ((Kη + 1) * X * ((Kη + 1) * X))))) := by
    have a1 := R.le_of_le_of_eqv (R.pw_mono (R.mul_self_nonneg _) rho_sq_le (B + 1)) (R.eqv_symm (mq_pow 3 (B + 1)))
    have a2 : R.Eqv (R.pw (R.ofQ (qn 2) * R.ofQ (qn 2)) (B + 1)) (R.ofQ (qn (4 ^ (B + 1)))) :=
      R.eqv_trans (R.pw_respects mq22 _) (R.eqv_symm (mq_pow 4 (B + 1)))
    have hz0 : R.Le (R.ofQ 0) (R.ofQ (qn ((Kη + 1) * X * ((Kη + 1) * X)))) := R.ofQ_le (Q.ofNat_nonneg _)
    refine R.le_trans (rmul_le2 a1 (R.le_of_eqv (R.mul_respects a2 (R.eqv_refl _))) (R.ofQ_le (Q.ofNat_nonneg _))
      (R.mul_nonneg (R.pw_nonneg (R.mul_self_nonneg _) _) hz0)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (qn (3 ^ (B + 1)))) (.mul (.const (qn (4 ^ (B + 1)))) (.const (qn ((Kη + 1) * X * ((Kη + 1) * X))))))
      (e2 := .const (qn (3 ^ (B + 1) * 4 ^ (B + 1) * ((Kη + 1) * X * ((Kη + 1) * X))))) fun v => zpd_holopt_re1 B Kη X
  have hN : 8 * (2 * z + 2) * (2 * z + 2) * (3 ^ (B + 1) * 4 ^ (B + 1) * ((Kη + 1) * X * ((Kη + 1) * X))) + 1 ≤
      16 ^ (B + 1) * ((Kη + 1) * (Kη + 1)) := by
    have h1 : 1 ≤ 4 ^ (B + 1) * ((Kη + 1) * (Kη + 1)) :=
      Nat.le_trans (by decide : 1 ≤ 1 * (1 * 1)) (Nat.mul_le_mul (bu_powb_pos (by decide) _)
        (Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)))
    have h2 := Nat.mul_le_mul_right (4 ^ (B + 1) * ((Kη + 1) * (Kη + 1))) hBn
    have e16 : (16 : Nat) ^ (B + 1) = 4 ^ (B + 1) * 4 ^ (B + 1) := pd_mul_pow 4 4 (B + 1)
    rw [e16]
    generalize 3 ^ (B + 1) = T at h2 ⊢
    generalize 4 ^ (B + 1) = F at h1 h2 ⊢
    have e1 : (8 * (2 * z + 2) * (2 * z + 2) * (X * X) * T + 1) * (F * ((Kη + 1) * (Kη + 1))) =
        8 * (2 * z + 2) * (2 * z + 2) * (T * F * ((Kη + 1) * X * ((Kη + 1) * X))) + F * ((Kη + 1) * (Kη + 1)) := by nring
    rw [e1] at h2
    exact Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le_trans h2 (Nat.le_of_eq (by nring)))
  refine R.lt_of_le_q hp (frac_add_le hM hN) (R.le_of_eqv ?_)
  refine R.eqv_trans ?_ (R.eqv_symm (R.mul_respects (R.eqv_trans (R.pw_respects (R.mul_respects mq22 mq22) _)
    (R.eqv_trans (R.pw_respects (lq_mul_eqv 4 4) _) (R.eqv_symm (mq_pow 16 (B + 1))))) (R.eqv_refl _)))
  exact RE.eqv [] (e1 := .const (qn (16 ^ (B + 1) * ((Kη + 1) * (Kη + 1))) * invSucc (8 * (2 * z + 2) * (2 * z + 2) - 1)))
    (e2 := .mul (.const (qn (16 ^ (B + 1)))) (.const (m0c z Kη))) fun v => zpd_holopt_re2 B Kη z

/-- **The `λ` inequality** (generic sample bound) from `16G²X²·1200^B·4^m ≤ 49^B·4^{L₀}` (with `λ₀ = L₀`). -/
theorem zpd_holopt_re3  (B m Kη X : Nat) :
    Q.Eqv ((qn 2) * ((qn (3 ^ B)) * ((qn (2 ^ m * 2 ^ m)) * (qn ((Kη + 1) * X * ((Kη + 1) * X)))))) (qn (2 * (3 ^ B * (2 ^ m * 2 ^ m * ((Kη + 1) * X * ((Kη + 1) * X)))))) := by pring

theorem pd_lam_q {P F L z Kη : Nat} (hP : 1 ≤ P) :
    Q.Eqv (qn (F * ((Kη + 1) * (Kη + 1)) * L) * invSucc (P * (8 * (2 * z + 2) * (2 * z + 2)) - 1))
      (qn F * invSucc (P - 1) * m0c z Kη * qn L) := by
  have h := ru_sub1 P hP
  generalize P - 1 = pp at h ⊢
  subst h
  rw [pd_sub1_eq (show (pp + 1) * (8 * (2 * z + 2) * (2 * z + 2)) =
    (pp * (32 * (z * z) + 64 * z + 32) + (32 * (z * z) + 64 * z + 31)) + 1 by nring)]
  unfold m0c; pring

theorem hlam_okG (z : Nat) {Kη B m X L0 : Nat}
    (hN : 16 * ((2 * z + 2) * (2 * z + 2)) * (X * X) * 1200 ^ B * 4 ^ m ≤ 49 ^ B * 4 ^ L0) :
    R.Le (R.ofQ (qn 2) * (R.pw (R.ofQ ρc * R.ofQ ρc) B * (R.ofQ (qn (2 ^ m)) * R.ofQ (qn (2 ^ m)) * R.ofQ (qn ((Kη + 1) * X * ((Kη + 1) * X))))))
      (R.ofQ (TDLean.PureReal.qpw ((qn 2 + -ρc) * (qn 2 + -ρc)) B * m0c z Kη) * (R.exp (R.ofQ (qn L0)) * R.exp (R.ofQ (qn L0)))) := by
  -- the left side as one integer
  have a1 := R.le_of_le_of_eqv (R.pw_mono (R.mul_self_nonneg _) rho_sq_le B) (R.eqv_symm (mq_pow 3 B))
  have a2 : R.Le (R.ofQ (qn (2 ^ m)) * R.ofQ (qn (2 ^ m)) * R.ofQ (qn ((Kη + 1) * X * ((Kη + 1) * X))))
      (R.ofQ (qn (2 ^ m * 2 ^ m)) * R.ofQ (qn ((Kη + 1) * X * ((Kη + 1) * X)))) :=
    R.le_trans (R.le_of_eqv (R.mul_respects (lq_mul_eqv _ _) (R.eqv_refl _)))
      (R.le_refl _)
  have hz0 : R.Le (R.ofQ 0) (R.ofQ (qn (2 ^ m)) * R.ofQ (qn (2 ^ m)) * R.ofQ (qn ((Kη + 1) * X * ((Kη + 1) * X)))) :=
    R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (Q.ofNat_nonneg _))
  have hL : R.Le (R.ofQ (qn 2) * (R.pw (R.ofQ ρc * R.ofQ ρc) B * (R.ofQ (qn (2 ^ m)) * R.ofQ (qn (2 ^ m)) * R.ofQ (qn ((Kη + 1) * X * ((Kη + 1) * X))))))
      (R.ofQ (qn (2 * (3 ^ B * (2 ^ m * 2 ^ m * ((Kη + 1) * X * ((Kη + 1) * X))))))) :=
    R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (rmul_le2 a1 a2 (R.ofQ_le (Q.ofNat_nonneg _)) hz0))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn 2)) (.mul (.const (qn (3 ^ B))) (.mul (.const (qn (2 ^ m * 2 ^ m)))
        (.const (qn ((Kη + 1) * X * ((Kη + 1) * X)))))))
        (e2 := .const (qn (2 * (3 ^ B * (2 ^ m * 2 ^ m * ((Kη + 1) * X * ((Kη + 1) * X))))))) fun v => zpd_holopt_re3 B m Kη X))
  -- the exponential factor
  have hexp : R.Le (R.ofQ (qn (2 ^ L0 * 2 ^ L0))) (R.exp (R.ofQ (qn L0)) * R.exp (R.ofQ (qn L0))) :=
    R.le_of_eqv_of_le (R.eqv_symm (lq_mul_eqv _ _)) (rmul_le2 (exp_ge_two_pow L0) (exp_ge_two_pow L0)
      (R.exp_nonneg _) (R.ofQ_le (Q.ofNat_nonneg _)))
  -- the right side's rational factor
  have hqm : R.Eqv (R.ofQ (TDLean.PureReal.qpw ((qn 2 + -ρc) * (qn 2 + -ρc)) B * m0c z Kη))
      (R.ofQ (qn (49 ^ B)) * R.ofQ (invSucc ((399 + 1) ^ B - 1)) * R.ofQ (m0c z Kη)) :=
    R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (qpw_gap B) (R.eqv_refl _))
  have hnn : R.Le (R.ofQ 0) (R.ofQ (TDLean.PureReal.qpw ((qn 2 + -ρc) * (qn 2 + -ρc)) B * m0c z Kη)) :=
    R.le_of_le_of_eqv (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.invSucc_nonneg _)))
      (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)))) (R.eqv_symm hqm)
  have h4 : 1 ≤ (399 + 1) ^ B := bu_pow_pos 399 B
  have hG : 1 ≤ 8 * (2 * z + 2) * (2 * z + 2) :=
    Nat.le_trans (by decide : 1 ≤ 8 * 1 * 1) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) (Nat.le_add_left 1 _)) (Nat.le_add_left 1 _))
  have hM : 1 ≤ (399 + 1) ^ B * (8 * (2 * z + 2) * (2 * z + 2)) := Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul h4 hG)
  have hNat : (399 + 1) ^ B * (8 * (2 * z + 2) * (2 * z + 2)) * (2 * (3 ^ B * (2 ^ m * 2 ^ m * ((Kη + 1) * X * ((Kη + 1) * X))))) ≤
      49 ^ B * ((Kη + 1) * (Kη + 1)) * (2 ^ L0 * 2 ^ L0) := by
    have h2 := Nat.mul_le_mul_right ((Kη + 1) * (Kη + 1)) hN
    have e1 : (1200 : Nat) ^ B = 3 ^ B * (399 + 1) ^ B := pd_mul_pow 3 (399 + 1) B
    have e2 : (4 : Nat) ^ m = 2 ^ m * 2 ^ m := pd_mul_pow 2 2 m
    have e3 : (4 : Nat) ^ L0 = 2 ^ L0 * 2 ^ L0 := pd_mul_pow 2 2 L0
    rw [e1, e2, e3] at h2
    generalize 3 ^ B = T at h2 ⊢
    generalize (399 + 1) ^ B = P at h2 ⊢
    generalize 2 ^ m = M2 at h2 ⊢
    generalize 2 ^ L0 = L2 at h2 ⊢
    generalize 49 ^ B = F at h2 ⊢
    exact Nat.le_trans (Nat.le_of_eq (by nring)) (Nat.le_trans h2 (Nat.le_of_eq (by nring)))
  refine R.le_trans hL (R.le_trans (frac_le2 hM hNat) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left hnn hexp)))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm hqm) (R.eqv_refl _))
  refine RE.eqv [] (e1 := .const (qn (49 ^ B * ((Kη + 1) * (Kη + 1)) * (2 ^ L0 * 2 ^ L0)) * invSucc ((399 + 1) ^ B * (8 * (2 * z + 2) * (2 * z + 2)) - 1)))
    (e2 := .mul (.mul (.mul (.const (qn (49 ^ B))) (.const (invSucc ((399 + 1) ^ B - 1)))) (.const (m0c z Kη))) (.const (qn (2 ^ L0 * 2 ^ L0)))) fun v => ?_
  dsimp only [RE.ev]
  exact pd_lam_q (bu_pow_pos 399 B)


/-- **A function with a monic model, bounded below off the model's near roots.** -/
theorem zpd_holopt_re4  (X : Nat) :
    Q.Eqv ((qn X) + (1)) (qn (X + 1)) := by pring

theorem zpd_holopt_re5  (Kη X : Nat) :
    Q.Eqv (((qn (Kη + 1)) * (qn (X + 1))) * ((qn (Kη + 1)) * (qn (X + 1)))) (qn ((Kη + 1) * (X + 1) * ((Kη + 1) * (X + 1)))) := by pring

theorem zpd_holopt_re6  (F : Nat) :
    Q.Eqv ((1) * (invSucc F)) (invSucc F) := by pring

theorem pd_ge_of_sq_ge_q {y : R} {q : Q} (hq : Z.Lt 0 q.num) (hy : R.Le (R.ofQ 0) y)
    (h : R.Le (R.ofQ q * R.ofQ q) (y * y)) : R.Le (R.ofQ q) y :=
  R.le_of_le_imp fun hyq => by
    have h1 : R.Le (R.ofQ q * R.ofQ q) (R.ofQ q * y) :=
      R.le_trans h (R.le_trans (R.mul_le_mul_left hy hyq) (R.le_of_eqv (R.mul_comm _ _)))
    have h2 := R.mul_le_mul_left (R.ofQ_le (qinv_nonneg hq)) h1
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const q) (e2 := .mul (.const (Q.inv q hq)) (.mul (.const q) (.const q)))
      fun _ => qinv_cancel hq q) (R.le_of_le_of_eqv h2 (RE.eqv [y] (e1 := .mul (.const (Q.inv q hq)) (.mul (.const q) (.var 0)))
        (e2 := .var 0) fun v => Q.eqv_symm' (qinv_cancel hq (v 0))))

theorem holo_pt {Gv : C → C} {p : List C} {n : Nat} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) {Kη z X Ee B m K w L0 F : Nat}
    (htay : ∀ v, R.Le (n1 v) (R.ofQ (qn 4)) →
      R.Le (n1 (Gv v + -(ofR (R.ofQ (invSucc Kη)) * peval p v))) (R.ofQ (invSucc Ee)))
    (hX : ∀ v, R.Le (n1 v) (R.ofQ (qn 4)) → R.Le (n1 (Gv v)) (R.ofQ (qn X)))
    (hg0 : R.Le (R.ofQ (invSucc z)) (n1 (Gv (ofR (R.ofQ 0)))))
    (hE : 2 * (2 * z + 2) ≤ Ee + 1)
    (hBn : 8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1)) * 3 ^ (B + 1) + 1 ≤ 4 ^ (B + 1))
    (hM : n + 1 ≤ 2 ^ m) (hKw : K + 1 = 7 * w) (hw : 3 * (n * (4 * eB (9 + 1))) ≤ 2 ^ w) (hK : 2 * K < 2 ^ m)
    (hlamN : 16 * ((2 * z + 2) * (2 * z + 2)) * ((X + 1) * (X + 1)) * 1200 ^ B * 4 ^ m ≤ 49 ^ B * 4 ^ L0)
    (hdomN : 4 * 3 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) * (((F + 1)) ^ B * ((F + 1)) ^ B) * 32 *
      (E1 ^ (40 * (L0 + 2)) * E1 ^ (40 * (L0 + 2))) ≤ (Ee + 1) * (Ee + 1)) :
    ((pfactor n p hlen hlead).1.filter (nearB 15 τc)).length ≤ B ∧
    ∀ x : C, R.Le (n1 x) (R.ofQ q910 * R.ofQ 1) → R.Le (R.ofQ (qn 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      (∀ a, a ∈ (pfactor n p hlen hlead).1.filter (nearB 15 τc) →
        R.Le (R.ofQ (invSucc F) * R.ofQ (invSucc F)) (normSq (x + -a))) →
      R.Le (R.ofQ (qn 2 * invSucc Ee)) (n1 (ofR (R.ofQ (invSucc Kη)) * peval p x)) := by
  -- the samples
  have hMb : ∀ jj, jj < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ (qn 2)) * pow (ωm m) jj)))
      (R.ofQ (qn ((Kη + 1) * (X + 1) * ((Kη + 1) * (X + 1))))) := fun jj _ => by
    have hu := norm_ωpt_le m (R.ofQ_le (Q.ofNat_nonneg 2)) jj
    have hu4 : R.Le (n1 (ofR (R.ofQ (qn 2)) * pow (ωm m) jj)) (R.ofQ (qn 4)) := R.le_trans hu (R.le_of_eqv mq22)
    have h1 := le_add_sub (show R.Le (n1 (Gv _ + -(ofR (R.ofQ (invSucc Kη)) * peval p _))) _ from htay _ hu4)
    have h2 : R.Le (n1 (ofR (R.ofQ (invSucc Kη)) * peval p (ofR (R.ofQ (qn 2)) * pow (ωm m) jj))) (R.ofQ (qn (X + 1))) :=
      R.le_trans h1 (R.le_trans (R.add_le_add (hX _ hu4) (R.ofQ_le (Q.invSucc_le_one _))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (qn X)) (.const 1)) (e2 := .const (qn (X + 1))) fun v => zpd_holopt_re4 X)))
    exact R.le_trans (eta_up h2) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (qn (Kη + 1))) (.const (qn (X + 1))))
      (.mul (.const (qn (Kη + 1))) (.const (qn (X + 1))))) (e2 := .const (qn ((Kη + 1) * (X + 1) * ((Kη + 1) * (X + 1)))))
      fun v => zpd_holopt_re5 Kη X))
  -- the centre
  have hu0 : R.Le (n1 (ofR (R.ofQ 0))) (R.ofQ (qn 4)) :=
    R.le_of_eqv_of_le (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.le_refl _))) (R.ofQ_le (Q.ofNat_nonneg _))
  have hge := hge_ok z hE
  have hm0 : R.Le (R.ofQ (m0c z Kη)) (normSq (peval p (ofR (R.ofQ 0)))) := by
    have hc : R.Le (R.ofQ (invSucc (2 * z + 1))) (n1 (Gv (ofR (R.ofQ 0)))) :=
      R.le_trans (R.ofQ_le (Q.invSucc_anti (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left z z) (Nat.le_of_eq (Nat.two_mul z).symm))))) hg0
    have h1 := R.le_trans (R.add_le_add hc (R.le_refl _)) (sub_le_norm (R.le_of_eqv_of_le (nsub_comm _ _) (htay _ hu0)))
    exact R.le_trans (hm0r_ok z (Kη := Kη) hE) (eta_low (R.sub_nonneg hge) h1)
  have pt := poly_pt (m := m) (K := K) (nθ := 9) (mq_ := 9) (k := 0) (N := 15) (B := B) (τ := τc) (R1 := qn 2) (ρn := ρc)
    (Rs := 1) (q := q910) (θ := q910) (c := cfc) (m0 := m0c z Kη) (lam0 := R.ofQ (qn L0)) (δ := R.ofQ (invSucc F))
    hlen hlead hM (by decide) (by decide)
    (R.ofQ_le (by decide))
    (by decide)
    (R.ofQ_le (by decide))
    (cle (a := 1) (b := ρc * ρc) (fun _ => rfl) (fun _ => rfl) (by decide))
    (cle (a := τc + invSucc 15) (b := ρc * ρc) (fun _ => rfl) (fun _ => rfl) (by decide))
    (cle (a := cfc) (b := τc + -invSucc 15) (fun _ => rfl) (fun _ => rfl) (by decide))
    (by decide)
    (cle (a := 1 * 1) (b := qn 2 * qn 2) (fun _ => rfl) (fun _ => rfl) (by decide))
    (by decide) (by decide)
    (R.ofQ_le (by decide))
    (m0c_pos _ _)
    (R.ofQ_le (Q.ofNat_nonneg _)) hMb hm0
    (hB_okG z hBn)
    (by decide)
    (cle (a := q910 + invSucc 9) (b := 1) (fun _ => rfl) (fun _ => rfl) (by decide))
    (heps_ok hKw hw)
    hK
    (by decide)
    (cle (a := q910 + invSucc 9) (b := 1) (fun _ => rfl) (fun _ => rfl) (by decide))
    (cle (a := qn 2 * (1 * 1)) (b := q910 * q910 * cfc) (fun _ => rfl) (fun _ => rfl) (by decide))
    (R.ofQ_le (Q.ofNat_nonneg _))
    (hlam_okG z hlamN)
    (R.ofQ_le (Q.invSucc_nonneg _))
    (R.le_trans (R.mul_le_mul_right_r (R.ofQ_le (Q.invSucc_le_one _)) (R.ofQ_le (Q.invSucc_nonneg _)))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc F))) (e2 := .const (invSucc F))
        fun v => zpd_holopt_re6 F)) (R.ofQ_le (Q.invSucc_le_one _))))
  refine ⟨pt.1, fun x hx hxs hδ => ?_⟩
  have hl := pt.2 x hx hxs hδ
  have hdom := hdom_okF F z (Kη := Kη) (B := B) (Ee := Ee) (L0 := L0) hdomN
  have hρq : R.Eqv (R.pw (R.ofQ ρc * R.ofQ ρc) B) (R.ofQ (TDLean.PureReal.qpw (ρc * ρc) B)) :=
    R.eqv_trans (R.pw_respects (R.ofQ_mulE _ _) B) (pw_ofQc _ _)
  have hη0 : R.Le (R.ofQ 0) (R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη)) := R.mul_self_nonneg _
  have hpw : R.Eqv (R.pw (R.ofQ (invSucc ((F + 1) - 1))) B * R.pw (R.ofQ (invSucc ((F + 1) - 1))) B)
      (R.pw (R.ofQ (invSucc F) * R.ofQ (invSucc F)) B) := R.eqv_symm (R.pw_mul _ _ B)
  have h2e : R.Le (R.ofQ (TDLean.PureReal.qpw (ρc * ρc) B) * (R.ofQ (qn 2 * invSucc Ee) * R.ofQ (qn 2 * invSucc Ee)))
      (R.ofQ (TDLean.PureReal.qpw (ρc * ρc) B) * normSq (ofR (R.ofQ (invSucc Kη)) * peval p x)) := by
    refine R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans hdom (R.le_trans ?_ (R.le_trans
      (R.mul_le_mul_left hη0 hl) (R.le_of_eqv ?_))))
    · exact R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects hpw (R.eqv_refl _)))
    · refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hρq (R.eqv_refl _))) (R.eqv_trans ?_
        (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ns_eta _ _))))
      exact RE.eqv [R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη), normSq (peval p x)]
        (e1 := .mul (.var 0) (.mul (.const (TDLean.PureReal.qpw (ρc * ρc) B)) (.var 1)))
        (e2 := .mul (.const (TDLean.PureReal.qpw (ρc * ρc) B)) (.mul (.var 0) (.var 1))) fun vv => by show Q.Eqv ((vv 0) * ((TDLean.PureReal.qpw (ρc * ρc) B) * (vv 1))) ((TDLean.PureReal.qpw (ρc * ρc) B) * ((vv 0) * (vv 1))); generalize vv 0 = v0; generalize vv 1 = v1; pring
  have hpos : Z.Lt 0 (qn 2 * invSucc Ee).num := qmul_pos (by decide) (show Z.Lt 0 1 by decide)
  have hρp : Z.Lt 0 (ρc * ρc).num := by decide
  exact pd_ge_of_sq_ge_q hpos (n1_nonneg _) (R.le_trans (cancel_qmul (qpw_posN hρp B) h2e) (normSq_le_norm_sq _))


end C

end TDLean.PureReal
