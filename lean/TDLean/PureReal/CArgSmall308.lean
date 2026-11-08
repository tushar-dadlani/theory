/-
  TDLean.PureReal.CArgSmall308 -- **H191: `arg ζ` is small on the far right edge, with no axioms at all** (the parts
  of `TDLean.Constructive.CxZetaExp` and `TDLean.Constructive.CxArgSmall` the height-308 chain uses).

  `n1 (ζ_C(s) − 1) ≤ 2·2^{2−σ}` for the continuation too (`C.zetaC_near_exp`); `|arg z| ≤ 2·n1 (z − 1)` near `1`
  (`C.arg_near_one`); `2^{−m} ≤ 1/2^m` (`C.rpowNeg_two_pow`, with `2^m − 1 + 1 = 2^m` from `Nat.succ_pred_eq_of_pos`
  instead of the subtraction lemmas, which carry `propext`); hence **`|arg ζ(2w)| ≤ 4/2^m` on the right edge when
  `2x₂ ≥ m + 2`, `m ≥ 2`** (`C.zlogR_im_small`).

  Guards: `TDLean/Audit/PureRealWave231.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaRight308
import TDLean.PureReal.CKneser308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- The same for the continuation `ζ_C`. -/
theorem zetaC_near_exp {j S k : Nat} {s : C} (hC : CDom j S k s) (hs : ZHalf 0 s) (hσ : R.Le (R.ofQ (qn 2)) s.re) :
    R.Le (n1 (zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩ + -ofR (R.ofQ 1))) (zNc s.re) :=
  R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm (zeta_eqv_zetaC hs hC.1.1 hC.1.2 _)) (eqv_refl _)))
    (zeta_near_exp hs hσ)

/-- **`|arg z| ≤ 2 n1 (z − 1)`** for `n1 (z − 1) ≤ ε ≤ ½`. -/
theorem arg_near_one {z : C} (hz : LD 1 2 z) {ε : R} (hε : R.Le (n1 (z + -ofR (R.ofQ 1))) ε)
    (hε2 : R.Le ε (R.ofQ (invSucc 1))) : R.Le (R.abs (lgD 1 2 z hz).im) (R.ofQ (qn 2) * ε) := by
  have e : R.Eqv z.im (z + -ofR (R.ofQ 1)).im := by
    show R.Eqv z.im (z.im + -(R.ofQ 0))
    exact RE.eqv [z.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by
      show Q.Eqv (v 0) (v 0 + -0); generalize v 0 = x; pring
  have him : R.Le (R.abs z.im) ε :=
    R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (abs_im_le (z + -ofR (R.ofQ 1))) hε)
  have hi := inv_le_of_ge hz.1
  have hi0 := R.inv_nonneg (R.posBound_of_ge 1 hz.1)
  have hx : R.Le (R.abs (z.im * R.inv z.re (R.posBound_of_ge 1 hz.1))) (ε * R.ofQ (qn 2)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg' hi0))))
      (rmul_le2 him hi (R.le_trans (R.abs_nonneg _) him) hi0)
  have hx1 : R.Le (R.abs (z.im * R.inv z.re (R.posBound_of_ge 1 hz.1))) (R.ofQ (qn 1)) :=
    R.le_trans hx (R.le_trans (R.mul_le_mul_right_r hε2 (R.ofQ_le (Q.ofNat_nonneg _))) (R.le_of_eqv (RE.eqvQ []
      (e1 := .mul (.const (invSucc 1)) (.const (qn 2))) (e2 := .const (qn 1)) (by decide +kernel))))
  exact R.le_trans (R.abs_arctan_le (Nat.le_refl 1) hx1) (R.le_trans hx (R.le_of_eqv (R.mul_comm _ _)))

/-- `2^{−1} = ½`. -/
theorem rpow1_half : R.Eqv (R.rpowNeg (R.ofQ 1) 1) (R.ofQ (invSucc 1)) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 1] (e1 := .neg (.mul (.const 1) (.var 0))) (e2 := .neg (.var 0))
    fun v => by show Q.Eqv (-(1 * v 0)) (-(v 0)); generalize v 0 = x; pring)) (R.exp_neg_lnat 1)

theorem two_pow_pred (m : Nat) : 2 ^ m - 1 + 1 = 2 ^ m := Nat.succ_pred_eq_of_pos (Nat.two_pow_pos m)

theorem inv_half_q (p : Nat) : Q.Eqv (invSucc p * invSucc 1) (invSucc ((0 + (p + 1)) + p)) := by pring

theorem two_pow_step_q (m : Nat) : Q.Eqv (invSucc (2 ^ m - 1) * invSucc 1) (invSucc (2 ^ (m + 1) - 1)) := by
  have hn := two_pow_pred m
  show Q.Eqv (invSucc (2 ^ m - 1) * invSucc 1) (invSucc (2 ^ m * 2 - 1))
  generalize 2 ^ m - 1 = p at hn ⊢
  rw [← hn]
  exact inv_half_q p

theorem rpow_split (a b : R) (n : Nat) : R.Eqv (R.rpowNeg (a + b) n) (R.rpowNeg a n * R.rpowNeg b n) := rpow_splitR a b n

/-- **`2^{−m} ≤ 1/2^m`.** -/
theorem rpowNeg_two_pow (m : Nat) : R.Le (R.rpowNeg (R.ofQ (qn m)) 1) (R.ofQ (invSucc (2 ^ m - 1))) := by
  induction m with
  | zero =>
    exact R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 1] (e1 := .neg (.mul (.const (qn 0)) (.var 0)))
      (e2 := .const 0) fun v => by show Q.Eqv (-(qn 0 * v 0)) 0; generalize v 0 = x; pring))
      (R.eqv_trans R.exp_zero (R.ofQ_eqv (by decide))))
  | succ m ih =>
    have hs : R.Eqv (R.rpowNeg (R.ofQ (qn (m + 1))) 1) (R.rpowNeg (R.ofQ (qn m)) 1 * R.rpowNeg (R.ofQ 1) 1) :=
      R.eqv_trans (R.exp_respects (R.neg_respects (R.mul_respects (RE.eqv [] (e1 := .const (qn (m + 1)))
        (e2 := .add (.const (qn m)) (.const 1)) fun v => by
          show Q.Eqv (qn (m + 1)) (qn m + 1); pring) (R.eqv_refl _)))) (rpow_split _ _ _)
    refine R.le_trans (R.le_of_eqv hs) (R.le_trans (rmul_le2 ih (R.le_of_eqv rpow1_half)
      (R.ofQ_le (Q.invSucc_nonneg _)) (R.exp_nonneg _)) (R.le_of_eqv ?_))
    exact R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (two_pow_step_q m))

/-- The constant of `C.zeta_near_exp` decreases in `σ`. -/
theorem zNc_mono {σ σ' : R} (h : R.Le σ' σ) : R.Le (zNc σ) (zNc σ') := by
  have hL : R.Le (R.ofQ 0) (R.lnat 1) := R.lnat_nonneg 1
  refine R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_mono (R.neg_le_neg ?_))
  exact R.mul_le_mul_right_r (R.add_le_add h (R.le_refl _)) hL

/-- **`n1 (ζ(s) − 1) ≤ 2/2^m` for `Re s ≥ m + 2`**: the constant `zNc σ ≤ 2/2^m`. -/
theorem zNc_le_pow {σ : R} {m : Nat} (h : R.Le (R.ofQ (qn (2 + m))) σ) :
    R.Le (zNc σ) (R.ofQ (qn 2 * invSucc (2 ^ m - 1))) := by
  refine R.le_trans (zNc_mono h) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects (R.neg_respects (R.mul_respects (RE.eqv []
      (e1 := .add (.const (qn (2 + m))) (.neg (.const (qn 2)))) (e2 := .const (qn m)) fun v => by
        show Q.Eqv (qn (2 + m) + -qn 2) (qn m); pring)
      (R.eqv_refl _))))) (rpowNeg_two_pow m))) (R.le_of_eqv (R.ofQ_mulE _ _)))

theorem two_pow_inv_half {m : Nat} (hm : 2 ≤ m) : Q.Le (qn 2 * invSucc (2 ^ m - 1)) (invSucc 1) := by
  have h4 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have h3 : 3 ≤ 2 ^ m - 1 := Nat.pred_le_pred h4
  exact Q.le_trans (Q.mul_le_mul_left' (Q.ofNat_nonneg 2) (Q.invSucc_anti h3)) (by decide)

/-- **On the right edge, `|arg ζ(2w)| ≤ 4/2^m`** when `2x₂ ≥ m + 2`, `m ≥ 2`. -/
theorem zlogR_im_small {r : Rct} {M : Nat} (hM : r.Bd M) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2)
    (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (hσ : Q.Le (qn sig0) (r.x2 + r.x2)) {m : Nat} (hm : 2 ≤ m)
    (hσm : Q.Le (qn (2 + m)) (r.x2 + r.x2)) (s : Q) (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) :
    R.Le (R.abs (zlogR hM h14 hk hσ s h1 h2).im) (R.ofQ (qn 2) * R.ofQ (qn 2 * invSucc (2 ^ m - 1))) := by
  have hre : R.Le (R.ofQ (qn (2 + m))) (vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s)).re :=
    R.le_trans (R.ofQ_le hσm) (R.le_of_eqv (R.eqv_symm R.ofQ_add))
  have hre2 : R.Le (R.ofQ (qn 2)) (vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s)).re :=
    R.le_trans (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_right 2 m)))) hre
  have hN := R.le_trans (zetaC_near_exp (FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2)) (vp_ZH hσ) hre2) (zNc_le_pow hre)
  exact arg_near_one _ hN (R.ofQ_le (two_pow_inv_half hm))

end C

end TDLean.PureReal
