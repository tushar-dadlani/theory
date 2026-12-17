/-
  TDLean.Constructive.CxGamLow -- **`|Γ|` bounded below** for `‖w‖ ≥ Z₀`, `Re w ≥ 1/(2j+2)`.

  Stirling relative to a reference point (`Cx.stirling_exp`) gives `Γ(w) = Γ(w₀)·e^{−Sx w₀}·e^{Sx w}`.
  With `w₀ = 1 + 1 + ⋯ + 1` (`Cx.gpt`, so `Γ(w₀) = Z₀!` by the recurrence and `|Γ(w₀)|² ≥ 1`) and
  `‖Sx w − Sx w₀‖ ≤ φ_C‖w − w₀‖ + 2ρ_K` (`Cx.phk_lip`, `Cx.rhoS_bd`):
  * `Cx.gam_low`: `|Γ(w)|² ≥ E₁^{−2K}` with `K = Cx.gK2 j S` explicit;
  * `Cx.gam_low_norm`: the same for `‖Γ(w)‖`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaConj
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- `−|x| ≤ x`. -/
theorem R.neg_abs_le_self' (x : R) : R.Le (-R.abs x) x :=
  R.le_trans (R.neg_le_neg (R.le_trans (R.le_abs_self' (-x)) (R.le_of_eqv (R.abs_neg_eqv x))))
    (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qringc))

/-- `w₀ = 1 + 1 + ⋯ + 1` (`n + 1` ones). -/
def gpt : Nat → Cx
  | 0 => ofR (R.ofQ 1)
  | n + 1 => gpt n + ofR (R.ofQ 1)

theorem gpt_re : ∀ n, R.Eqv (gpt n).re (R.ofQ (mq (n + 1)))
  | 0 => R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide)
  | n + 1 => R.eqv_trans (R.add_respects (gpt_re n) (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const (mq (n + 1))) (.const 1))
      (e2 := .const (mq (n + 1 + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; iring)

theorem gpt_im : ∀ n, R.Eqv (gpt n).im (R.ofQ 0)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.add_respects (gpt_im n) (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 0) (.const 0))
      (e2 := .const 0) fun v => by show Q.Eqv (0 + 0) 0; decide)

theorem gpt_norm_le (n : Nat) : R.Le (norm (gpt n)) (R.ofQ (mq (n + 1))) :=
  R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_respects (gpt_re n))) (abs_ofQ_mq _))
    (R.le_of_eqv (R.eqv_trans (R.abs_respects (gpt_im n)) R.abs_zero_eqv)))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (n + 1))) (.const 0)) (e2 := .const (mq (n + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring))

theorem gpt_norm_ge (n : Nat) : R.Le (R.ofQ (mq (n + 1))) (norm (gpt n)) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (gpt_re n))) (R.le_trans (R.le_abs_self' _) (abs_re_le _))

theorem gpt_re_ge (j n : Nat) : R.Le (R.ofQ (invSucc j)) (gpt n).re := by
  refine R.le_of_le_of_eqv (R.ofQ_le (show Q.Le (invSucc j) (mq (n + 1)) by
    unfold Q.Le invSucc mq ofInt
    have h := Int.ofNat_le.mpr (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos j)); push_cast at h ⊢; omega)) (R.eqv_symm (gpt_re n))

theorem gpt_normSq (n : Nat) : R.Le (R.ofQ 1) (normSq (gpt n)) := by
  have hq : Q.Le 1 (mq (n + 1) * mq (n + 1)) := by
    unfold Q.Le mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    have h := Int.ofNat_le.mpr (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)); push_cast at h ⊢; omega
  have e : R.Eqv (R.ofQ (mq (n + 1) * mq (n + 1))) ((gpt n).re * (gpt n).re) :=
    R.eqv_symm (R.eqv_trans (R.mul_respects (gpt_re n) (gpt_re n)) (ofQ_mulE _ _))
  have h1 : R.Le (R.ofQ 1) ((gpt n).re * (gpt n).re) := R.le_of_le_of_eqv (R.ofQ_le hq) e
  exact R.le_trans h1 (R.le_trans (R.le_of_eqv (RE.eqv [(gpt n).re * (gpt n).re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _)))

/-- `1 ≤ a`, `1 ≤ b` ⇒ `1 ≤ ab`. -/
theorem R.one_le_mul {a b : R} (ha : R.Le (R.ofQ 1) a) (hb : R.Le (R.ofQ 1) b) : R.Le (R.ofQ 1) (a * b) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by
    show Q.Eqv 1 (1 * 1); decide)) (rmul_le2 ha hb (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) ha) (R.ofQ_le (by unfold Q.Le; decide)))

/-- **`|Γ(w₀)|² ≥ 1`** at `w₀ = 1 + ⋯ + 1`, by `Γ(s+1) = sΓ(s)`. -/
theorem gam_gpt (j : Nat) : ∀ n (hs : ZStrip j (gpt n)) (hS : R.Le (norm (gpt n)) (R.ofQ (mq (n + 1)))),
    R.Le (R.ofQ 1) (normSq (Gam j (n + 1) (gpt n) hs hS))
  | 0, hs, hS => by
    have e1 : R.Eqv (normSq (Gam j (0 + 1) (gpt 0) hs hS)) (normSq (ofR (R.ofQ 1))) := normSq_respects (Gam_one hs hS)
    have e2 : R.Eqv (normSq (ofR (R.ofQ 1))) (R.ofQ 1 * R.ofQ 1) := normSq_ofR _
    exact R.le_of_le_of_eqv (R.le_of_eqv (R.eqv_symm (R.eqv_trans (ofQ_mulE 1 1) (R.ofQ_eqv (show Q.Eqv (1 * 1) 1 by decide)))))
      (R.eqv_symm (R.eqv_trans e1 e2))
  | n + 1, hs, hS => by
    have hs0 : ZStrip j (gpt n) := gpt_re_ge j n
    have hS0 : R.Le (norm (gpt n)) (R.ofQ (mq (n + 1))) := gpt_norm_le n
    have e := Gam_succ (S' := n + 1 + 1) hs0 hS0 hs hS
    exact R.le_of_le_of_eqv (R.one_le_mul (gpt_normSq n) (gam_gpt j n hs0 hS0))
      (R.eqv_symm (R.eqv_trans (normSq_respects e) (normSq_mul _ _)))

/-- The exponent bound `K`. -/
abbrev gK2 (j S : Nat) : Nat := phC j (S + Z0 + 1) * (S + Z0 + 1) + 2 * (rhoK j * 2 + 2)

theorem sx_diff {j S : Nat} {w w0 : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j + 1))) w0.re) (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (hZ0 : R.Le (R.ofQ (mq Z0)) (norm w0))
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hS0 : R.Le (norm w0) (R.ofQ (mq (Z0 + 1)))) :
    R.Le (norm (Sx w hd hZ + -Sx w0 hd0 hZ0)) (R.ofQ (mq (gK2 j S))) := by
  have hS2 : R.Le (norm w) (R.ofQ (mq (S + Z0 + 1))) := R.le_trans hS (mq_cast_le (by omega))
  have hS2' : R.Le (norm w0) (R.ofQ (mq (S + Z0 + 1))) := R.le_trans hS0 (mq_cast_le (by omega))
  have hw : R.Le (norm (w + -w0)) (R.ofQ (mq (S + Z0 + 1))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hS (R.le_of_eqv_of_le (norm_neg _) hS0)) (R.le_of_eqv
      (RE.eqv [] (e1 := .add (.const (mq S)) (.const (mq (Z0 + 1)))) (e2 := .const (mq (S + Z0 + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring)))
  have hp := R.le_trans (phk_lip hd hd0 hS2 hS2') (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hw)
  have hr := rhoS_bd hd hZ
  have hr0 := rhoS_bd hd0 hZ0
  have e : Eqv (Sx w hd hZ + -Sx w0 hd0 hZ0) ((phk w hd 0 + -phk w0 hd0 0) + (rhoS w hd hZ + -rhoS w0 hd0 hZ0)) :=
    ⟨RE.eqv [(phk w hd 0).re, (rhoS w hd hZ).re, (phk w0 hd0 0).re, (rhoS w0 hd0 hZ0).re]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
        (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qringc,
      RE.eqv [(phk w hd 0).im, (rhoS w hd hZ).im, (phk w0 hd0 0).im, (rhoS w0 hd0 hZ0).im]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
        (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qringc⟩
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hp
    (R.le_trans (norm_add_le _ _) (R.add_le_add hr (R.le_of_eqv_of_le (norm_neg _) hr0)))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (phC j (S + Z0 + 1)))) (.const (mq (S + Z0 + 1))))
      (.add (.const (mq (rhoK j * 2 + 2))) (.const (mq (rhoK j * 2 + 2)))))
    (e2 := .const (mq (gK2 j S))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring

/-- **`|Γ(w)|² ≥ E₁^{−2K}`** for `Re w ≥ 1/(2j+2)`, `Z₀ ≤ ‖w‖ ≤ S`. -/
theorem gam_low {j S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) :
    R.Le (R.ofQ (invSucc (E1 ^ (2 * gK2 j S) - 1))) (normSq (Gam (2 * j + 1) S w hd hS)) := by
  have hd0 : R.Le (R.ofQ (invSucc (2 * j + 1))) (gpt Z0).re := gpt_re_ge _ _
  have hS0 : R.Le (norm (gpt Z0)) (R.ofQ (mq (Z0 + 1))) := gpt_norm_le _
  have hZ0 : R.Le (R.ofQ (mq Z0)) (norm (gpt Z0)) := R.le_trans (mq_cast_le (Nat.le_succ _)) (gpt_norm_ge _)
  have st := stirling_exp hd hd0 hS hS0 hZ hZ0
  have g0 := gam_gpt (2 * j + 1) Z0 hd0 hS0
  generalize Gam (2 * j + 1) (Z0 + 1) (gpt Z0) hd0 hS0 = G0 at st g0
  have hdiff := sx_diff hd hd0 hZ hZ0 hS hS0
  generalize Sx w hd hZ = B at st hdiff
  generalize Sx (gpt Z0) hd0 hZ0 = A at st hdiff
  -- `|Γ|² = |Γ₀|² e^{2 Re(B − A)}`
  have eN : R.Eqv (normSq (Gam (2 * j + 1) S w hd hS)) (normSq G0 * R.exp ((B + -A).re + (B + -A).re)) := by
    refine R.eqv_trans (normSq_respects st) (R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects (normSq_mul _ _)
      (R.eqv_refl _)) (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (normSq_exp _)) (normSq_exp _)) ?_)))
    refine R.eqv_trans (RE.eqv [normSq G0, R.exp ((-A).re + (-A).re), R.exp (B.re + B.re)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qringc)
      (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)))
    exact RE.eqv [A.re, B.re] (e1 := .add (.add (.neg (.var 0)) (.neg (.var 0))) (.add (.var 1) (.var 1)))
      (e2 := .add (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.neg (.var 0)))) fun v => by qringc
  -- `2 Re(B − A) ≥ −2K`
  have hy : R.Le (-R.ofQ (mq (2 * gK2 j S))) ((B + -A).re + (B + -A).re) := by
    have h1 : R.Le (-R.ofQ (mq (gK2 j S))) (B + -A).re :=
      R.le_trans (R.neg_le_neg (R.le_trans (abs_re_le _) hdiff)) (R.neg_abs_le_self' _)
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add h1 h1)
    exact RE.eqv [] (e1 := .neg (.const (mq (2 * gK2 j S)))) (e2 := .add (.neg (.const (mq (gK2 j S)))) (.neg (.const (mq (gK2 j S)))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt]; push_cast; iring
  have he := R.le_trans (exp_neg_ge (2 * gK2 j S)) (R.exp_mono hy)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (rmul_le2 g0 he (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) g0)
    (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv (R.eqv_symm eN)))
  exact RE.eqv [] (e1 := .const (invSucc (E1 ^ (2 * gK2 j S) - 1))) (e2 := .mul (.const 1) (.const (invSucc (E1 ^ (2 * gK2 j S) - 1))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **`‖Γ(w)‖ ≥ E₁^{−2K}`**. -/
theorem gam_low_norm {j S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) :
    R.Le (R.ofQ (invSucc (E1 ^ (2 * gK2 j S) - 1))) (norm (Gam (2 * j + 1) S w hd hS)) :=
  norm_ge_of_normSq (gam_low hd hS hZ)

end Cx

end TDLean.Constructive
