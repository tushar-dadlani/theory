/-
  TDLean.Constructive.CxPdil -- **rescaling a monic model to the unit geometry**.

  `Cx.pdil c p` has `p_c(v) = p(cv)` (`Cx.peval_pdil`) and `j`-th coefficient `cʲ aⱼ` (`Cx.pcoef_pdil`).  For a
  monic `q` of degree `N` and `r = 1/(R₀+1)`, **`q̃ = (R₀+1)ᴺ q(r ·)` is monic** (`Cx.presc`, `Cx.presc_lead`), and
  `κ̃ q̃(v) = η q(rv)` for `κ̃ = 1/((K+1)(R₀+1)ᴺ)`, `η = 1/(K+1)` (`Cx.presc_eval`).  So a model `F(z) ≈ η q(z − z₀)` on
  `‖z − z₀‖ ≤ 4r` becomes `F(z₀ + rv) ≈ κ̃ q̃(v)` on `‖v‖ ≤ 4`, the disc on which the lower bound of `Cx.poly_pt` is set
  up (**`Cx.resc_model`**, from `Cx.poly_approx2`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPolyPt
import TDLean.Constructive.CxZetaArg
import TDLean.Constructive.CxBudgetTools
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `v ↦ p(cv)`. -/
def pdil (c : Cx) : List Cx → List Cx
  | [] => []
  | a :: p => a :: pscale c (pdil c p)

theorem pdil_length (c : Cx) : ∀ p : List Cx, (pdil c p).length = p.length
  | [] => rfl
  | a :: p => by simp only [pdil, List.length_cons, pscale_length, pdil_length c p]

theorem dil_alg (a x c P : Cx) : Eqv (a + x * (c * P)) (a + (c * x) * P) :=
  ⟨RE.eqv [a.re, a.im, x.re, x.im, c.re, c.im, P.re, P.im]
    (e1 := .add (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))
      (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
    (e2 := .add (.var 0) (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))) (.var 6))
      (.neg (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))) (.var 7))))) fun v => by qringc,
   RE.eqv [a.re, a.im, x.re, x.im, c.re, c.im, P.re, P.im]
    (e1 := .add (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))
      (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := .add (.var 1) (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))) (.var 7))
      (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))) (.var 6)))) fun v => by qringc⟩

theorem pw_alg (c P A : Cx) : Eqv (c * (P * A)) ((P * c) * A) :=
  ⟨RE.eqv [c.re, c.im, P.re, P.im, A.re, A.im]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
      (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
    (e2 := .add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) (.var 4))
      (.neg (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.var 5)))) fun v => by qringc,
   RE.eqv [c.re, c.im, P.re, P.im, A.re, A.im]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
      (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
    (e2 := .add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) (.var 5))
      (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.var 4))) fun v => by qringc⟩

theorem peval_pdil (c : Cx) : ∀ (p : List Cx) (x : Cx), Eqv (peval (pdil c p) x) (peval p (c * x))
  | [], _ => eqv_refl _
  | a :: p, x => eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (eqv_trans (peval_pscale c _ x) (mul_respects (eqv_refl _) (peval_pdil c p x))))) (dil_alg a x c _)

theorem pcoef_pdil (c : Cx) : ∀ (p : List Cx) (j : Nat), Eqv (pcoef (pdil c p) j) (pow c j * pcoef p j)
  | [], _ => eqv_symm (mul_zero_eqv _)
  | a :: p, 0 => eqv_symm (one_mul_eqv _)
  | a :: p, j + 1 => eqv_trans (pcoef_pscale c _ j) (eqv_trans (mul_respects (eqv_refl _) (pcoef_pdil c p j))
      (pw_alg _ _ _))

theorem pow_ofQ' (q : Q) : ∀ n, Eqv (pow (ofR (R.ofQ q)) n) (ofR (R.pw (R.ofQ q) n))
  | 0 => eqv_refl _
  | n + 1 => eqv_trans (mul_respects (pow_ofQ' q n) (eqv_refl _)) (eqv_symm (ofR_mul' _ _))

/-- **The rescaled monic model** `(R₀+1)ᴺ q(v/(R₀+1))`. -/
def presc (R0 N : Nat) (q : List Cx) : List Cx :=
  pscale (ofR (R.ofQ (mq ((R0 + 1) ^ N)))) (pdil (ofR (R.ofQ (invSucc R0))) q)

theorem presc_length (R0 N : Nat) (q : List Cx) : (presc R0 N q).length = q.length := by
  unfold presc; rw [pscale_length, pdil_length]

theorem mq_inv_pow (R0 N : Nat) : Q.Eqv (mq ((R0 + 1) ^ N) * invSucc ((R0 + 1) ^ N - 1)) 1 := by
  have h : 1 ≤ (R0 + 1) ^ N := Nat.pow_pos (Nat.succ_pos _)
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  rw [Nat.sub_add_cancel h]; push_cast; iring

theorem presc_lead (R0 N : Nat) {q : List Cx} (hl : Eqv (pcoef q N) (ofR (R.ofQ 1))) :
    Eqv (pcoef (presc R0 N q) N) (ofR (R.ofQ 1)) := by
  unfold presc
  refine eqv_trans (pcoef_pscale _ _ N) (eqv_trans (mul_respects (eqv_refl _) (pcoef_pdil _ q N)) ?_)
  have hp : Eqv (pow (ofR (R.ofQ (invSucc R0))) N) (ofR (R.ofQ (invSucc ((R0 + 1) ^ N - 1)))) :=
    eqv_trans (pow_ofQ' _ N) (show Eqv (ofR (R.pw (R.ofQ (invSucc R0)) N)) (ofR (R.ofQ (invSucc ((R0 + 1) ^ N - 1)))) from
      ⟨inv_pow R0 N, R.eqv_refl _⟩)
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects hp hl)) ?_
  have key : R.Eqv (R.ofQ (mq ((R0 + 1) ^ N)) * R.ofQ (invSucc ((R0 + 1) ^ N - 1))) (R.ofQ 1) :=
    R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (mq_inv_pow R0 N))
  exact eqv_trans (mul_respects (eqv_refl _) (mul_one_eqv _)) (eqv_trans (eqv_symm (ofR_mul' _ _))
    (show Eqv (ofR (R.ofQ (mq ((R0 + 1) ^ N)) * R.ofQ (invSucc ((R0 + 1) ^ N - 1)))) (ofR (R.ofQ 1)) from ⟨key, R.eqv_refl _⟩))

/-- The rescaled scale `κ̃ = 1/((K+1)(R₀+1)ᴺ)`, as `1/(Kκ+1)`. -/
abbrev kres (K R0 N : Nat) : Nat := (K + 1) * (R0 + 1) ^ N - 1

theorem kres_eqv (K R0 N : Nat) : Q.Eqv (invSucc (kres K R0 N) * mq ((R0 + 1) ^ N)) (invSucc K) := by
  have h : 1 ≤ (K + 1) * (R0 + 1) ^ N := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
  unfold Q.Eqv mq ofInt invSucc kres; simp only [mul_num, mul_den]
  rw [Nat.sub_add_cancel h]; push_cast; iring

theorem presc_eval (K R0 N : Nat) (q : List Cx) (v : Cx) :
    Eqv (ofR (R.ofQ (invSucc (kres K R0 N))) * peval (presc R0 N q) v)
      (ofR (R.ofQ (invSucc K)) * peval q (ofR (R.ofQ (invSucc R0)) * v)) := by
  unfold presc
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (peval_pscale _ _ v) (mul_respects (eqv_refl _) (peval_pdil _ q v)))) ?_
  refine eqv_trans (bc_assoc _ _ _) (mul_respects ?_ (eqv_refl _))
  exact eqv_trans (eqv_symm (ofR_mul' _ _)) ⟨R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (kres_eqv K R0 N)), R.eqv_refl _⟩

theorem resc_len (m K N : Nat) (a : Nat → Cx) : (presc (16 * m + 15) N (mpoly a K N)).length = N + 1 := by
  rw [presc_length, mpoly_length]

theorem resc_lead (m K N : Nat) (a : Nat → Cx) : Eqv (pcoef (presc (16 * m + 15) N (mpoly a K N)) N) (ofR (R.ofQ 1)) :=
  presc_lead _ N (mpoly_lead a K N)

theorem zr_sub (z0 w : Cx) : Eqv (z0 + w + -z0) w :=
  ⟨RE.eqv [z0.re, w.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qring,
   RE.eqv [z0.im, w.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qring⟩

theorem resc_norm (m : Nat) {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq 4))) :
    R.Le (norm (ofR (R.ofQ (invSucc (16 * m + 15))) * v)) (R.ofQ (invSucc (4 * m + 3))) :=
  R.le_trans (R.le_of_eqv (norm_ofR_mulE _ _)) (R.le_trans (R.le_of_eqv (R.mul_respects
    (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))) (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_left'
      (R.ofQ_le (invSucc_nonneg _)) hv) (R.le_of_eqv (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by
        unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))))))

/-- **The rescaled model**: `‖F(z₀ + rv) − κ̃ q̃(v)‖ ≤ 2c_R + η(4m+4)^{−N}` on `‖v‖ ≤ 4`, `r = 1/(16m+16)`. -/
theorem resc_model {m : Nat} {z0 : Cx} {F F' : Cx → Cx} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS))) (K N : Nat) {v : Cx}
    (hv : R.Le (norm v) (R.ofQ (mq 4))) :
    R.Le (norm (F (z0 + ofR (R.ofQ (invSucc (16 * m + 15))) * v) +
        -(ofR (R.ofQ (invSucc (kres K (16 * m + 15) N))) * peval (presc (16 * m + 15) N (mpoly (tcoef hFuc hFB) K N)) v)))
      (R.ofQ (cR m BS N + cR m BS N) + R.ofQ (invSucc K * Q.qpw (invSucc (4 * m + 3)) N)) := by
  have e := zr_sub z0 (ofR (R.ofQ (invSucc (16 * m + 15))) * v)
  have hz4 : R.Le (norm (z0 + ofR (R.ofQ (invSucc (16 * m + 15))) * v + -z0)) (R.ofQ (invSucc (4 * m + 3))) :=
    R.le_trans (R.le_of_eqv (norm_respects e)) (resc_norm m hv)
  have pa := poly_approx2 hz4 hF hFe hF'e hBF hBF' hFuc hFB K N
  refine R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (neg_respects ?_)))) pa
  exact eqv_trans (presc_eval K (16 * m + 15) N _ v) (mul_respects (eqv_refl _) (peval_respects_arg _ (eqv_symm e)))

end Cx

end TDLean.Constructive
