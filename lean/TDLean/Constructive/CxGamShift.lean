/-
  TDLean.Constructive.CxGamShift -- **`|Γ(w)|` bounded below on every vertical line `Re w > 0`**,
  at all heights: `Γ(w + N) = w(w+1)⋯(w+N−1)Γ(w)` (`Cx.gam_pp`), the product is at most
  `(S+N)^N` (`Cx.Pp_norm_le`), and for `N = Z₀` Stirling's lower bound (`Cx.gam_low`) applies at
  `w + N`. So `|Γ(w)|² ≥ 1/(K+1)` with `K` explicit in `j, S` (`Cx.gam_shift_low`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGamLow
import TDLean.Constructive.CxGammaLeft
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem shN_re_ge {j : Nat} {w : Cx} (hs : ZStrip j w) (n : Nat) : ZStrip j (shN n w) :=
  R.le_trans hs (R.le_trans (R.le_of_eqv (RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.ofQ_le (ofInt_nonneg n))))

theorem norm_shN_le {S : Nat} {w : Cx} (hS : R.Le (norm w) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (shN n w)) (R.ofQ (mq (S + n))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hS (R.le_of_eqv (R.eqv_trans (norm_ofR _)
    (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg n)))))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq S)) (.const (mq n))) (e2 := .const (mq (S + n))) fun v => by qr2)))

/-- **`Γ(w + n) = w(w+1)⋯(w+n−1) Γ(w)`.** -/
theorem gam_pp {j S : Nat} {w : Cx} (hs : ZStrip j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    ∀ n (h1 : ZStrip j (shN n w)) (h2 : R.Le (norm (shN n w)) (R.ofQ (mq (S + n)))),
      Eqv (Gam j (S + n) (shN n w) h1 h2) (Pp n w * Gam j S w hs hS)
  | 0, h1, h2 => eqv_trans (Gam_resp (shN_zero w) _ _ hs hS) (eqv_symm (one_mul_eqv _))
  | n + 1, h1, h2 => by
    have h1' := shN_re_ge hs n
    have h2' := norm_shN_le hS n
    have g1 : ZStrip j (shN n w + ofR (R.ofQ 1)) := R.le_trans h1 (R.le_of_eqv (shN_succ n w).1)
    have g2 : R.Le (norm (shN n w + ofR (R.ofQ 1))) (R.ofQ (mq (S + (n + 1)))) :=
      R.le_of_eqv_of_le (norm_respects (eqv_symm (shN_succ n w))) h2
    have ih := gam_pp hs hS n h1' h2'
    refine eqv_trans (Gam_resp (shN_succ n w) h1 h2 g1 g2) (eqv_trans (Gam_succ h1' h2' g1 g2) ?_)
    show Eqv (shN n w * Gam j (S + n) (shN n w) h1' h2') ((Pp n w * shN n w) * Gam j S w hs hS)
    exact eqv_trans (mul_respects (eqv_refl _) ih) (eqv_trans (eqv_symm (mul_assoc _ _ _))
      (mul_respects (mul_comm' _ _) (eqv_refl _)))

/-- `‖w(w+1)⋯(w+n−1)‖ ≤ B^n` when every factor is at most `B`. -/
theorem Pp_norm_le {w : Cx} {B : Nat} : ∀ n, (∀ k, k < n → R.Le (norm (shN k w)) (R.ofQ (mq B))) →
    R.Le (norm (Pp n w)) (R.ofQ (mq (B ^ n)))
  | 0, _ => one_le_mq1
  | n + 1, h => bd_mul (Pp_norm_le n fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

/-- The constant of the lower bound. -/
abbrev KG (j S : Nat) : Nat :=
  (E1 ^ (2 * gK2 j (S + Z0)) - 1) * ((S + Z0) ^ Z0 * (S + Z0) ^ Z0 + 1) + (S + Z0) ^ Z0 * (S + Z0) ^ Z0

theorem kg_arith (c P : Nat) : Q.Le (invSucc (c * (P + 1) + P) * mq (P + 1)) (invSucc c) :=
  Q.le_of_eqv (by unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)

theorem norm_shN_ge {w : Cx} (h0 : R.Le (R.ofQ 0) w.re) (N : Nat) :
    R.Le (R.ofQ (mq N)) (norm (shN N w)) :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq N))
    (e2 := .add (.const 0) (.const (mq N))) fun v => by qr2)) (R.add_le_add h0 (R.le_refl _)))
    (R.le_trans (R.le_abs_self' _) (abs_re_le _))

theorem normSq_le_P {z : Cx} {P : Nat} (hb : R.Le (norm z) (R.ofQ (mq P))) :
    R.Le (normSq z) (R.ofQ (mq (P * P + 1))) :=
  R.le_trans (normSq_le_sq _) (R.le_trans (R.le_trans (R.mul_le_mul_nonneg hb (norm_nonneg _))
    (R.mul_le_mul_ofQ (ofInt_nonneg _) hb)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq P)) (.const (mq P))) (e2 := .const (mq (P * P))) fun v => by qr2))
      (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _))))))

/-- **`|Γ(w)|² ≥ 1/(K+1)`** on `Re w ≥ 1/(2j+2)`, `‖w‖ ≤ S`, at every height. -/
theorem gam_shift_low {j S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    R.Le (R.ofQ (invSucc (KG j S))) (normSq (Gam (2 * j + 1) S w hd hS)) := by
  have h1 := shN_re_ge hd Z0
  have h2 := norm_shN_le hS Z0
  -- `‖w + Z₀‖ ≥ Re(w + Z₀) ≥ Z₀`
  have hZ : R.Le (R.ofQ (mq Z0)) (norm (shN Z0 w)) :=
    norm_shN_ge (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hd) Z0
  have hl := gam_low h1 h2 hZ
  have e := normSq_respects (gam_pp hd hS Z0 h1 h2)
  have hP : R.Le (normSq (Pp Z0 w)) (R.ofQ (mq ((S + Z0) ^ Z0 * (S + Z0) ^ Z0 + 1))) := by
    have hb := Pp_norm_le (w := w) (B := S + Z0) Z0 fun k hk =>
      R.le_mq_up (norm_shN_le hS k) (Nat.add_le_add_left (Nat.le_of_lt hk) S)
    exact normSq_le_P hb
  have h3 : R.Le (R.ofQ (invSucc (E1 ^ (2 * gK2 j (S + Z0)) - 1)))
      (R.ofQ (mq ((S + Z0) ^ Z0 * (S + Z0) ^ Z0 + 1)) * normSq (Gam (2 * j + 1) S w hd hS)) :=
    R.le_trans hl (R.le_of_eqv_of_le e (R.le_trans (R.le_of_eqv (normSq_mul _ _))
      (R.mul_le_mul_nonneg hP (normSq_nonneg _))))
  exact div_out1 (A := (S + Z0) ^ Z0 * (S + Z0) ^ Z0) (K := KG j S) h3
    (kg_arith (E1 ^ (2 * gK2 j (S + Z0)) - 1) ((S + Z0) ^ Z0 * (S + Z0) ^ Z0))

end Cx

end TDLean.Constructive
