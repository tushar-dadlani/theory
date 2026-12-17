/-
  TDLean.Constructive.CxArgSmall -- **the argument of `ζ` on the right edge is exponentially small** (W622, Turing's
  bound TB5, part 9).

  * **`|arg z| ≤ 2|z − 1|`** for `|z − 1| ≤ ½` (`Cx.arg_near_one`): `Im log z = arctan(Im z / Re z)`, `Re z ≥ ½`
    (`Cx.inv_le_of_ge`) and `|arctan x| ≤ |x|` (`R.abs_arctan_le`);
  * `2^{−m}` exactly: `2^{−1} = ½` (`Cx.rpow1_half`) and `2^{−m} ≤ 1/2^m` (`Cx.rpowNeg_two_pow`); the constant of
    `Cx.zeta_near_exp` decreases in `σ` (`Cx.zNc_mono`), so **`|ζ(s) − 1| ≤ 2/2^m` for `Re s ≥ m + 2`**
    (`Cx.zNc_le_pow`);
  * on the right edge `Re w = x₂` of the rectangle with `2x₂ ≥ m + 2`, `m ≥ 2`, the principal logarithm of `ζ(2w)` used
    for the right side of the contour (`Cx.zlogR`, `Cx.xi_rgt_far`) has **`|arg ζ(2w)| ≤ 4/2^m`** at every point
    (`Cx.zlogR_im_small`), improving the bound `π/2` behind `Cx.zlogR_im_bd`. With `2^m ≥ T²` the weighted right-side
    integral of Turing's rectangle is `O(1)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaExp
import TDLean.Constructive.CxKneser
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`|arg z| ≤ 2|z − 1|`** for `|z − 1| ≤ ε ≤ ½`. -/
theorem arg_near_one {z : Cx} (hz : LD 1 2 z) {ε : R} (hε : R.Le (norm (z + -ofR (R.ofQ 1))) ε)
    (hε2 : R.Le ε (R.ofQ (invSucc 1))) : R.Le (R.abs (lgD 1 2 z hz).im) (R.ofQ (mq 2) * ε) := by
  have e : R.Eqv z.im (z + -ofR (R.ofQ 1)).im := by
    show R.Eqv z.im (z.im + -(R.ofQ 0))
    exact RE.eqv [z.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qringc
  have him : R.Le (R.abs z.im) ε :=
    R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (abs_im_le (z + -ofR (R.ofQ 1))) hε)
  have hi := inv_le_of_ge hz.1
  have hi0 := R.inv_nonneg z.re (R.posBound_of_ge 1 hz.1)
  have hx : R.Le (R.abs (z.im * R.inv z.re (R.posBound_of_ge 1 hz.1))) (ε * R.ofQ (mq 2)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg hi0))))
      (rmul_le2 him hi (R.le_trans (R.abs_nonneg _) him) hi0)
  have hx1 : R.Le (R.abs (z.im * R.inv z.re (R.posBound_of_ge 1 hz.1))) (R.ofQ (mq 1)) :=
    R.le_trans hx (R.le_trans (R.mul_le_mul_nonneg hε2 (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc 1)) (.const (mq 2))) (e2 := .const (mq 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)))
  exact R.le_trans (R.abs_arctan_le (Nat.le_refl 1) hx1) (R.le_trans hx (R.le_of_eqv (R.mul_comm _ _)))

/-- `2^{−1} = ½`. -/
theorem rpow1_half : R.Eqv (R.rpowNeg (R.ofQ 1) 1) (R.ofQ (invSucc 1)) := by
  have hE : R.Eqv (R.exp (R.ofQ 1 * R.lnat 1)) (R.ofQ (mq 2)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 1] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2))
      (R.exp_lnat 1)
  refine R.eqv_trans (RE.eqv [R.rpowNeg (R.ofQ 1) 1] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.const (mq 2))) (.const (invSucc 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)) ?_
  refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hE)) (R.eqv_refl _)) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg _)) (R.eqv_refl _)) ?_
  exact RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc 1))) (e2 := .const (invSucc 1)) fun v => by qr2

/-- **`2^{−m} ≤ 1/2^m`.** -/
theorem rpowNeg_two_pow : ∀ m : Nat, R.Le (R.rpowNeg (R.ofQ (mq m)) 1) (R.ofQ (invSucc (2 ^ m - 1)))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 1] (e1 := .neg (.mul (.const (mq 0)) (.var 0)))
      (e2 := .const 0) fun v => by qringc)) (R.eqv_trans R.exp_zero (R.ofQ_eqv (by unfold Q.Eqv invSucc; decide))))
  | m + 1 => by
    have hs : R.Eqv (R.rpowNeg (R.ofQ (mq (m + 1))) 1) (R.rpowNeg (R.ofQ (mq m)) 1 * R.rpowNeg (R.ofQ 1) 1) :=
      R.eqv_trans (R.exp_respects (R.neg_respects (R.mul_respects (RE.eqv [] (e1 := .const (mq (m + 1)))
        (e2 := .add (.const (mq m)) (.const 1)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)) (R.eqv_refl _)))) (rpow_split _ _ _)
    refine R.le_trans (R.le_of_eqv hs) (R.le_trans (rmul_le2 (rpowNeg_two_pow m) (R.le_of_eqv rpow1_half)
      (R.ofQ_le (invSucc_nonneg _)) (R.exp_nonneg _)) (R.le_of_eqv ?_))
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    refine RE.eqv [] (e1 := .mul (.const (invSucc (2 ^ m - 1))) (.const (invSucc 1)))
      (e2 := .const (invSucc (2 ^ (m + 1) - 1))) fun v => ?_
    simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast
    rw [Int.natCast_sub h1, Int.natCast_sub h2, Nat.pow_succ]; first | iring | (push_cast; iring)

/-- The constant of `Cx.zeta_near_exp` decreases in `σ`. -/
theorem zNc_mono {σ σ' : R} (h : R.Le σ' σ) : R.Le (zNc σ) (zNc σ') := by
  have hL : R.Le (R.ofQ 0) (R.lnat 1) := R.le_trans (R.le_of_eqv (R.eqv_symm R.lnat_zero)) (R.lnat_le (Nat.zero_le 1))
  refine R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.exp_mono (R.neg_le_neg ?_))
  exact R.mul_le_mul_nonneg (R.add_le_add h (R.le_refl _)) hL

/-- **`|ζ(s) − 1| ≤ 2/2^m` for `Re s ≥ m + 2`**: the constant `zNc σ ≤ 2/2^m`. -/
theorem zNc_le_pow {σ : R} {m : Nat} (h : R.Le (R.ofQ (mq (2 + m))) σ) :
    R.Le (zNc σ) (R.ofQ (mq 2 * invSucc (2 ^ m - 1))) := by
  refine R.le_trans (zNc_mono h) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects (R.neg_respects (R.mul_respects (RE.eqv []
      (e1 := .add (.const (mq (2 + m))) (.neg (.const (mq 2)))) (e2 := .const (mq m)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring))
      (R.eqv_refl _))))) (rpowNeg_two_pow m))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (invSucc (2 ^ m - 1))))
    (e2 := .const (mq 2 * invSucc (2 ^ m - 1))) fun _ => Q.eqv_refl _

theorem two_pow_inv_half {m : Nat} (hm : 2 ≤ m) : Q.Le (mq 2 * invSucc (2 ^ m - 1)) (invSucc 1) := by
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  generalize 2 ^ m = P at h4 h1 ⊢
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  rw [Int.natCast_sub h1]; push_cast; omega

/-- **On the right edge, `|arg ζ(2w)| ≤ 4/2^m`** when `2x₂ ≥ m + 2`, `m ≥ 2`. -/
theorem zlogR_im_small {r : Rct} {M : Nat} (hM : r.Bd M) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2)
    (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (hσ : Q.Le (mq sig0) (r.x2 + r.x2)) {m : Nat} (hm : 2 ≤ m)
    (hσm : Q.Le (mq (2 + m)) (r.x2 + r.x2)) (s : Q) (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) :
    R.Le (R.abs (zlogR hM h14 hk hσ s h1 h2).im) (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ m - 1))) := by
  have hre : R.Le (R.ofQ (mq (2 + m))) (vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s)).re :=
    R.le_trans (R.ofQ_le hσm) (R.le_of_eqv (R.eqv_symm R.ofQ_add))
  have hre2 : R.Le (R.ofQ (mq 2)) (vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s)).re :=
    R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega)) hre
  have hN := R.le_trans (zetaC_near_exp (FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2)) (vp_ZH hσ) hre2) (zNc_le_pow hre)
  exact arg_near_one _ hN (R.ofQ_le (two_pow_inv_half hm))

end Cx

end TDLean.Constructive
