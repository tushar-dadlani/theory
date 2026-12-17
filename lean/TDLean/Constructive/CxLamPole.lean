/-
  TDLean.Constructive.CxLamPole -- **W287b: `−ζ′/ζ` near the pole**.

  At the real point `σ = 1 + δ`, `δ = 1/(m+1)`: **`Re(−ζ′/ζ)(σ) ≤ 1/δ + 2(B + B′)`** (`Cx.lam_pole`), with
  `B, B′` the bounds of `η = ζ − 1/(s−1)` and `η′` near `1` (`Cx.etaB`, `Cx.etaDB`), once `2B ≤ 1/δ`.
  With `L = −ζ′/ζ` and `X = L − 1/δ`: `X ζ = −η′ − η/δ` (from `L ζ = −ζ′`, `ζ = 1/δ + η`,
  `ζ′ = −1/δ² + η′`), and `X ζ = X/δ + X η`, so `‖X‖/δ ≤ B′ + B/δ + B‖X‖`, hence `‖X‖ ≤ 2(B + B′)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLam341
import TDLean.Constructive.CxZetaDerivAgree
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The real point `1 + 1/(m+1)`. -/
abbrev sP (m : Nat) : Cx := ⟨R.ofQ 1 + R.ofQ (invSucc m), R.ofQ 0⟩

theorem sP_half (m : Nat) : ZHalf m (sP m) := R.le_refl _

theorem sP_strip (m : Nat) : ZStrip 0 (sP m) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .add (.const 1) (.const 0))
    fun _ => show Q.Eqv (invSucc 0) (1 + 0) by decide))
    (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg m)))

theorem sP_re (m : Nat) : R.Eqv (sP m).re (R.ofQ (1 + invSucc m)) :=
  RE.eqv [] (e1 := .add (.const 1) (.const (invSucc m))) (e2 := .const (1 + invSucc m)) fun v => by qr34

theorem sP_norm (m : Nat) : R.Le (norm (sP m)) (R.ofQ (mq 2)) := by
  have h0 : Q.Le 0 (1 + invSucc m) := Q.add_nonneg (by decide) (invSucc_nonneg m)
  have h2 : Q.Le (1 + invSucc m) 2 := by
    unfold Q.Le invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
      show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; omega
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (sP_re m)) (R.abs_of_nonneg (R.ofQ_le h0))))
    (R.le_of_eqv (R.abs_of_nonneg (R.le_refl (R.ofQ 0))))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (1 + invSucc m)) (.const 0)) (e2 := .const (1 + invSucc m)) fun v => by qr34))
      (R.ofQ_le (Q.le_trans h2 (by decide))))

theorem sP_sub (m : Nat) : Eqv (sP m + -ofR (R.ofQ 1)) (ofR (R.ofQ (invSucc m))) :=
  ⟨RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc m))) (.neg (.const 1))) (e2 := .const (invSucc m))
    fun v => by qr34, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0)
    fun _ => show Q.Eqv (0 + -0) 0 by decide⟩

theorem sP_pdom (m : Nat) : PDom m (sP m) :=
  R.le_of_le_of_eqv (R.le_of_eqv (R.eqv_symm (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg m)))))
    (R.eqv_symm (R.eqv_trans (norm_respects (sP_sub m)) (norm_ofR _)))

/-- `1/δ` as a complex number. -/
abbrev cPole (m : Nat) : Cx := ofR (R.ofQ (mq (m + 1)))

theorem sP_inv (m : Nat) : Eqv ((sP m + -ofR (R.ofQ 1)) * cPole m) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (sP_sub m) (eqv_refl _))
    ⟨RE.eqv [] (e1 := .add (.mul (.const (invSucc m)) (.const (mq (m + 1)))) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .const 1) fun v => by qr34,
     RE.eqv [] (e1 := .add (.mul (.const (invSucc m)) (.const 0)) (.mul (.const 0) (.const (mq (m + 1)))))
      (e2 := .const 0) fun v => by qr34⟩

theorem xzP_alg (L c Z : Cx) : Eqv ((L + -c) * Z) (L * Z + -(c * Z)) :=
  ⟨RE.eqv [(L).re, (L).im, (c).re, (c).im, (Z).re, (Z).im]
      (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))))
      (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      fun v => by qr34,
    RE.eqv [(L).re, (L).im, (c).re, (c).im, (Z).re, (Z).im]
      (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))))
      (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      fun v => by qr34⟩

theorem finP_alg (c e d : Cx) : Eqv (-(-(c * c) + d) + -(c * (c + e))) (-d + -(c * e)) :=
  ⟨RE.eqv [(c).re, (c).im, (e).re, (e).im, (d).re, (d).im]
      (e1 := (.add (.neg (.add (.neg (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.var 4))) (.neg (.add (.mul (.var 0) (.add (.var 0) (.var 2))) (.neg (.mul (.var 1) (.add (.var 1) (.var 3))))))))
      (e2 := (.add (.neg (.var 4)) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))))
      fun v => by qr34,
    RE.eqv [(c).re, (c).im, (e).re, (e).im, (d).re, (d).im]
      (e1 := (.add (.neg (.add (.neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.var 5))) (.neg (.add (.mul (.var 0) (.add (.var 1) (.var 3))) (.mul (.var 1) (.add (.var 0) (.var 2)))))))
      (e2 := (.add (.neg (.var 5)) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))
      fun v => by qr34⟩

theorem xce_alg (X c e : Cx) : Eqv (X * (c + e)) (X * c + X * e) :=
  ⟨RE.eqv [(X).re, (X).im, (c).re, (c).im, (e).re, (e).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3) (.var 5))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      fun v => by qr34,
    RE.eqv [(X).re, (X).im, (c).re, (c).im, (e).re, (e).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4)))))
      (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      fun v => by qr34⟩

theorem lowerP_alg (c X : Cx) : Eqv c ((c + X) + -X) :=
  ⟨RE.eqv [(c).re, (c).im, (X).re, (X).im]
      (e1 := (.var 0))
      (e2 := (.add (.add (.var 0) (.var 2)) (.neg (.var 2))))
      fun v => by qr34,
    RE.eqv [(c).re, (c).im, (X).re, (X).im]
      (e1 := (.var 1))
      (e2 := (.add (.add (.var 1) (.var 3)) (.neg (.var 3))))
      fun v => by qr34⟩

theorem cm_alg (X c : Cx) : Eqv (X * c) (c * X) :=
  ⟨RE.eqv [(X).re, (X).im, (c).re, (c).im]
      (e1 := (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (e2 := (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))))
      fun v => by qr34,
    RE.eqv [(X).re, (X).im, (c).re, (c).im]
      (e1 := (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
      (e2 := (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))
      fun v => by qr34⟩

theorem normP (m : Nat) (z : Cx) : R.Eqv (norm (cPole m * z)) (R.ofQ (mq (m + 1)) * norm z) :=
  R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _))

theorem qhalfB {m B : Nat} (h : 2 * B ≤ m + 1) : Q.Le (mq B) (mq (m + 1) * invSucc 1) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

theorem qfinB (m B B' : Nat) : Q.Le (mq 2 * invSucc m * (mq B' + mq (m + 1) * mq B)) (mq (2 * (B + B'))) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast
  have e : (2 : Int) * ((B : Int) + B') * (1 * ((m : Int) + 1) * 1) =
      2 * ((B' : Int) * 1 + ((m : Int) + 1) * B * 1) * 1 + 2 * (B' : Int) * m := by iring
  rw [e]; exact Int.le_add_of_nonneg_right (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
    (Int.natCast_nonneg _))

/-- **`Re(−ζ′/ζ)(1 + δ) ≤ 1/δ + 2(B + B′)`**, `δ = 1/(m+1)`, once `2B ≤ m + 1`. -/
theorem lam_pole {m : Nat} (hm : 2 * etaB 0 2 ≤ m + 1) :
    R.Le (Lam m (sP m) (sP_half m)).re (R.ofQ (mq (m + 1) + mq (2 * (etaB 0 2 + etaDB 0 2)))) := by
  have hs0 := sP_strip m
  have hS := sP_norm m
  have hPD := sP_pdom m
  have hC : CDom 0 2 m (sP m) := ⟨⟨hs0, hS⟩, hPD⟩
  have a : Apart (sP m) (ofR (R.ofQ 1)) := ⟨m, hPD⟩
  have hP : Eqv (inv (sP m + -ofR (R.ofQ 1)) a) (cPole m) := inv_unique (mul_inv _ a) (sP_inv m)
  have hpi : Eqv (pinv m (sP m) hPD) (cPole m) := inv_unique (mul_inv _ ⟨m, hPD⟩) (sP_inv m)
  have eZ : Eqv (zeta m (sP m) (sP_half m)) (cPole m + eta 0 2 (sP m) hs0 hS) :=
    eqv_trans (zeta_eqv_zetaC (sP_half m) hs0 hS a) (add_respects hP (eqv_refl _))
  have eD : Eqv (zetaD m (sP m) (sP_half m)) (-(cPole m * cPole m) + etaD 0 2 (sP m) hs0 hS) :=
    eqv_trans (zetaD_eq_zetaCD (sP_half m) hC) (add_respects (neg_respects (mul_respects hpi hpi)) (eqv_refl _))
  -- `X ζ = −η′ − c η`
  have eXZ : Eqv ((Lam m (sP m) (sP_half m) + -cPole m) * zeta m (sP m) (sP_half m))
      (-etaD 0 2 (sP m) hs0 hS + -(cPole m * eta 0 2 (sP m) hs0 hS)) :=
    eqv_trans (xzP_alg _ _ _) (eqv_trans (add_respects (eqv_trans (Lam_zeta (sP_half m)) (neg_respects eD))
      (neg_respects (mul_respects (eqv_refl _) eZ))) (finP_alg _ _ _))
  have hB := eta_norm_le hs0 hS
  have hB' := etaD_norm_le hs0 hS
  generalize Lam m (sP m) (sP_half m) = L at eXZ ⊢
  generalize eta 0 2 (sP m) hs0 hS = e at eXZ eZ hB
  generalize etaD 0 2 (sP m) hs0 hS = d at eXZ hB'
  generalize zeta m (sP m) (sP_half m) = Z at eXZ eZ
  have hXZ : R.Le (norm ((L + -cPole m) * Z)) (R.ofQ (mq (etaDB 0 2) + mq (m + 1) * mq (etaB 0 2))) :=
    R.le_of_eqv_of_le (norm_respects eXZ) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_of_eqv_of_le (norm_neg _) hB') (R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (normP m e))
        (R.mul_le_mul_ofQ (ofInt_nonneg _) hB))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (mq (etaDB 0 2))) (.mul (.const (mq (m + 1))) (.const (mq (etaB 0 2)))))
          (e2 := .const (mq (etaDB 0 2) + mq (m + 1) * mq (etaB 0 2))) fun _ => Q.eqv_refl _))))
  -- `‖X‖/δ ≤ ‖X ζ‖ + ‖X η‖`
  have hXc : R.Le (R.ofQ (mq (m + 1)) * norm (L + -cPole m))
      (R.ofQ (mq (etaDB 0 2) + mq (m + 1) * mq (etaB 0 2)) + norm (L + -cPole m) * R.ofQ (mq (etaB 0 2))) := by
    have t := R.le_of_eqv_of_le (norm_respects (lowerP_alg ((L + -cPole m) * cPole m) ((L + -cPole m) * e)))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _))))
    refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_respects (cm_alg _ _)) (normP m _))) (R.le_trans t
      (R.add_le_add (R.le_of_eqv_of_le (norm_respects (eqv_trans (eqv_symm (xce_alg _ _ _))
        (mul_respects (eqv_refl _) (eqv_symm eZ)))) hXZ) (R.le_trans (norm_mul_le _ _)
          (R.mul_le_mul_left' (norm_nonneg _) hB))))
  have hre : R.Le L.re (R.ofQ (mq (m + 1)) + norm (L + -cPole m)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [L.re] (e1 := .var 0)
      (e2 := .add (.const (mq (m + 1))) (.add (.var 0) (.neg (.const (mq (m + 1)))))) fun v => by qr34))
      (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' (L + -cPole m).re) (abs_re_le (L + -cPole m))))
  have hn := norm_nonneg (L + -cPole m)
  generalize norm (L + -cPole m) = n at hXc hre hn
  generalize hK : mq (etaDB 0 2) + mq (m + 1) * mq (etaB 0 2) = K at hXc
  have k1 : R.Le (n * R.ofQ (mq (etaB 0 2))) (n * R.ofQ (mq (m + 1) * invSucc 1)) :=
    R.mul_le_mul_left' hn (R.ofQ_le (qhalfB hm))
  have k2 : R.Le (R.ofQ (mq (m + 1) * invSucc 1) * n) (R.ofQ K) :=
    R.le_trans (R.le_of_eqv (RE.eqv [n] (e1 := .mul (.const (mq (m + 1) * invSucc 1)) (.var 0))
      (e2 := .add (.mul (.const (mq (m + 1))) (.var 0)) (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1)))))
      fun v => by qr34)) (R.le_trans (R.add_le_add (R.le_trans hXc (R.add_le_add (R.le_refl _) k1))
        (R.le_refl _)) (R.le_of_eqv (RE.eqv [n] (e1 := .add (.add (.const K) (.mul (.var 0)
          (.const (mq (m + 1) * invSucc 1)))) (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1)))))
          (e2 := .const K) fun v => by qr34)))
  have k3 : R.Le n (R.ofQ (mq 2 * invSucc m * K)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [n] (e1 := .var 0)
      (e2 := .mul (.const (mq 2 * invSucc m)) (.mul (.const (mq (m + 1) * invSucc 1)) (.var 0))) fun v => by qr34))
      (R.le_trans (R.mul_le_mul_ofQ (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg m)) k2) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq 2 * invSucc m)) (.const K)) (e2 := .const (mq 2 * invSucc m * K)) fun _ => Q.eqv_refl _)))
  subst hK
  refine R.le_trans hre (R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans k3 (R.ofQ_le (qfinB m _ _))))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (m + 1))) (.const (mq (2 * (etaB 0 2 + etaDB 0 2)))))
      (e2 := .const (mq (m + 1) + mq (2 * (etaB 0 2 + etaDB 0 2)))) fun _ => Q.eqv_refl _)))

end Cx

end TDLean.Constructive
