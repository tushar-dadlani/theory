/-
  TDLean.Constructive.CxSelGrid -- **H4a (Selberg): the decision grid** (W708).

  `selberg_cond` runs over a grid `t_j = T₀ + jδ` with windows of `m′+1` steps. For a window length `1/(h_d+1)`, a
  range of `Λ` (integer) and a refinement `w ≥ 1`: `δ = 1/((h_d+1)w)`, `m′ + 1 = w`, `L + 1 = Λ(h_d+1)w`,
  `J_m = 2m′ + L + 1`, `T₀ = T_l + 1 − m′δ`. Then the window is exactly `(m′+1)δ = 1/(h_d+1)` (`g_hq`), the lower bound
  runs over `[t_{m′}, t_{m′+L+1}] = [T_l+1, T_l+1+Λ]` (`g_tm`, `g_tend`), the grid stays in `[0, T_l+2+Λ]`
  (`g_nn`, `g_top`), `m′+L+1 ≤ w(1 + Λ(h_d+1))` (`g_Lm`), `(m′+2)δ ≤ 2/(h_d+1)` (`g_m2`), and `δ ≤ 1/w` (`g_le`), so
  every modulus can be beaten by taking `w` large while the race conditions do not depend on `w`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelWire
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

abbrev sgδ (hd w : Nat) : Q := invSucc ((hd + 1) * w - 1)
abbrev sgm (w : Nat) : Nat := w - 1
abbrev sgL (hd Λ w : Nat) : Nat := Λ * (hd + 1) * w - 1
abbrev sgJ (hd Λ w : Nat) : Nat := sgm w + sgL hd Λ w + sgm w + 1
abbrev sgT0 (Tl hd w : Nat) : Q := mq (Tl + 1) + -(mq (sgm w) * sgδ hd w)

section G
variable {hd Λ w : Nat} (hw : 1 ≤ w) (hΛ : 1 ≤ Λ)

include hw in
theorem g_pos : Q.Lt 0 (sgδ hd w) := by
  unfold sgδ Q.Lt invSucc; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega

include hw in
theorem g_le : Q.Le (sgδ hd w) (invSucc (w - 1)) := invSucc_anti (by
  have : w ≤ (hd + 1) * w := Nat.le_mul_of_pos_left w (Nat.succ_pos hd)
  omega)

include hw in
theorem g_iota : Q.Eqv (sgδ hd w * mq ((hd + 1) * w)) 1 := by
  have h1 : 1 ≤ (hd + 1) * w := Nat.mul_pos (Nat.succ_pos _) hw
  unfold sgδ Q.Eqv invSucc mq ofInt
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  have e : (hd + 1) * w - 1 + 1 = (hd + 1) * w := by omega
  rw [e]; push_cast; iring

include hw in
/-- **The window**: `1/(h_d+1) = (m′+1)δ`. -/
theorem g_hq : Q.Eqv (invSucc hd) (mq (sgm w + 1) * sgδ hd w) := by
  have h1 : 1 ≤ (hd + 1) * w := Nat.mul_pos (Nat.succ_pos _) hw
  have e1 : sgm w + 1 = w := by unfold sgm; omega
  have e : (hd + 1) * w - 1 + 1 = (hd + 1) * w := by omega
  unfold sgδ Q.Eqv invSucc mq ofInt; rw [e1]
  simp only [mul_num, mul_den]; rw [e]; push_cast; iring

include hw hΛ in
/-- **The range**: `(L+1)δ = Λ`. -/
theorem g_len : Q.Eqv (mq (sgL hd Λ w + 1) * sgδ hd w) (mq Λ) := by
  have h1 : 1 ≤ (hd + 1) * w := Nat.mul_pos (Nat.succ_pos _) hw
  have h2 : 1 ≤ Λ * (hd + 1) * w := Nat.mul_pos (Nat.mul_pos hΛ (Nat.succ_pos _)) hw
  have e1 : sgL hd Λ w + 1 = Λ * (hd + 1) * w := by unfold sgL; omega
  have e : (hd + 1) * w - 1 + 1 = (hd + 1) * w := by omega
  unfold sgδ Q.Eqv invSucc mq ofInt; rw [e1]
  simp only [mul_num, mul_den]; rw [e]; push_cast; iring

include hw in
theorem g_tm (Tl : Nat) : Q.Eqv (tgc (sgT0 Tl hd w) (sgδ hd w) (sgJ hd Λ w) (sgm w)) (mq (Tl + 1)) := by
  rw [tgc_eq _ _ (show sgm w ≤ sgJ hd Λ w by unfold sgJ; omega)]
  unfold sgT0; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

include hw hΛ in
theorem g_tend (Tl : Nat) :
    Q.Eqv (tgc (sgT0 Tl hd w) (sgδ hd w) (sgJ hd Λ w) (sgm w + sgL hd Λ w + 1)) (mq (Tl + 1) + mq Λ) := by
  rw [tgc_eq _ _ (show sgm w + sgL hd Λ w + 1 ≤ sgJ hd Λ w by unfold sgJ; omega)]
  have hl := g_len (hd := hd) hw hΛ
  have e : Q.Eqv (sgT0 Tl hd w + mq (sgm w + sgL hd Λ w + 1) * sgδ hd w)
      (mq (Tl + 1) + mq (sgL hd Λ w + 1) * sgδ hd w) := by
    unfold sgT0; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
  exact Q.eqv_trans e (Q.add_respects (Q.eqv_refl _) hl)

theorem mq_inv_le_one {a b : Nat} (h : a ≤ b + 1) : Q.Le (mq a * invSucc b) 1 := by
  have hZ : ((a : Nat) : Int) ≤ ((b + 1 : Nat) : Int) := Int.ofNat_le.mpr h
  unfold Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast at hZ ⊢; omega

include hw in
/-- `m′δ ≤ 1`. -/
theorem g_mδ : Q.Le (mq (sgm w) * sgδ hd w) 1 := by
  have h1 : 1 ≤ (hd + 1) * w := Nat.mul_pos (Nat.succ_pos _) hw
  have : w ≤ (hd + 1) * w := Nat.le_mul_of_pos_left w (Nat.succ_pos hd)
  exact mq_inv_le_one (by unfold sgm; omega)

include hw in
theorem g_nn (Tl : Nat) (j : Nat) : Q.Le 0 (tgc (sgT0 Tl hd w) (sgδ hd w) (sgJ hd Λ w) j) := by
  have h := g_mδ (hd := hd) hw
  have hδ := Q.le_of_lt (g_pos (hd := hd) hw)
  have h0 : Q.Le 0 (mq (Tl + 1) + -1) := by
    unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hT0 : Q.Le 0 (sgT0 Tl hd w) := Q.le_trans h0 (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' h))
  exact Q.le_trans hT0 (Q.le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) hδ))

include hw hΛ in
theorem g_top (Tl : Nat) (j : Nat) : Q.Le (tgc (sgT0 Tl hd w) (sgδ hd w) (sgJ hd Λ w) j) (mq (Tl + 1) + mq Λ + 1) := by
  have hδ := Q.le_of_lt (g_pos (hd := hd) hw)
  have h1 : Q.Le (tgc (sgT0 Tl hd w) (sgδ hd w) (sgJ hd Λ w) j) (sgT0 Tl hd w + mq (sgJ hd Λ w) * sgδ hd w) :=
    Q.add_le_add (Q.le_refl _) (Q.mul_le_mul (ofInt_nonneg _) (ofInt_le (Int.ofNat_le.mpr (Nat.min_le_right _ _))) hδ (Q.le_refl _))
  have hl := g_len (hd := hd) hw hΛ
  have hm := g_mδ (hd := hd) hw
  have e : Q.Eqv (sgT0 Tl hd w + mq (sgJ hd Λ w) * sgδ hd w)
      (mq (Tl + 1) + mq (sgL hd Λ w + 1) * sgδ hd w + mq (sgm w) * sgδ hd w) := by
    unfold sgT0 sgJ; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
  exact Q.le_trans h1 (Q.le_trans (Q.le_of_eqv e) (Q.add_le_add (Q.add_le_add (Q.le_refl _) (Q.le_of_eqv hl)) hm))

include hw in
theorem g_Lm : sgm w + sgL hd Λ w + 1 ≤ w * (1 + Λ * (hd + 1)) := by
  have e : w * (1 + Λ * (hd + 1)) = w + Λ * (hd + 1) * w := by iring
  rw [e]; unfold sgm sgL; omega

include hw in
/-- **`(m′+2)δ ≤ 2/(h_d+1)`.** -/
theorem g_m2 : Q.Le (mq (sgm w + 2) * sgδ hd w) (mq 2 * invSucc hd) := by
  have h1 : 1 ≤ (hd + 1) * w := Nat.mul_pos (Nat.succ_pos _) hw
  have e1 : sgm w + 2 = w + 1 := by unfold sgm; omega
  have e : (hd + 1) * w - 1 + 1 = (hd + 1) * w := by omega
  unfold sgδ Q.Le invSucc mq ofInt; rw [e1]
  simp only [mul_num, mul_den]; rw [e]; push_cast
  have : (w : Int) + 1 ≤ 2 * w := by omega
  have hh : (0 : Int) ≤ (hd : Int) + 1 := by omega
  calc ((w : Int) + 1) * 1 * (1 * ((hd : Int) + 1)) = ((w : Int) + 1) * ((hd : Int) + 1) := by iring
    _ ≤ (2 * w) * ((hd : Int) + 1) := Int.mul_le_mul_of_nonneg_right this hh
    _ = 2 * (1 * (((hd : Int) + 1) * w)) := by iring

include hw hΛ in
/-- **`(m′+L+1)δ ≤ Λ + 1`.** -/
theorem g_Kδ : Q.Le (mq (sgm w + sgL hd Λ w + 1) * sgδ hd w) (mq Λ + 1) := by
  have hl := g_len (hd := hd) hw hΛ
  have hm := g_mδ (hd := hd) hw
  have e : Q.Eqv (mq (sgm w + sgL hd Λ w + 1) * sgδ hd w) (mq (sgL hd Λ w + 1) * sgδ hd w + mq (sgm w) * sgδ hd w) := by
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  exact Q.le_trans (Q.le_of_eqv e) (Q.add_le_add (Q.le_of_eqv hl) hm)

/-- The decision mesh: twice the sum of the moduli over the windows. -/
abbrev sgNm (f : Nat → Nat) (K : Nat) : Nat := 2 * ((List.range (K + 1)).foldr (fun i s => f i + s) 0 + 1)

include hw in
/-- **The decision mesh** beats every window's modulus. -/
theorem g_mesh (Tl : Nat) (f : Nat → Nat) :
    ∀ k, k ≤ sgm w + sgL hd Λ w → Q.Le (Q.abs (R.step (tgc (sgT0 Tl hd w) (sgδ hd w) (sgJ hd Λ w) k)
      (tgc (sgT0 Tl hd w) (sgδ hd w) (sgJ hd Λ w) (k + sgm w + 1)) (sgNm f (sgm w + sgL hd Λ w)))) (invSucc (f k)) := by
  intro k hk
  have hs := tgc_shift (sgT0 Tl hd w) (sgδ hd w) (invSucc hd) (Jm := sgJ hd Λ w) (m' := sgm w) (i := k)
    (by unfold sgJ; omega) (g_hq hw)
  have hab : Q.Le (Q.abs (tgc (sgT0 Tl hd w) (sgδ hd w) (sgJ hd Λ w) (k + sgm w + 1) -
      tgc (sgT0 Tl hd w) (sgδ hd w) (sgJ hd Λ w) k)) (mq 1) := by
    have e : Q.Eqv (tgc (sgT0 Tl hd w) (sgδ hd w) (sgJ hd Λ w) (k + sgm w + 1) -
        tgc (sgT0 Tl hd w) (sgδ hd w) (sgJ hd Λ w) k) (invSucc hd) := by
      show Q.Eqv (tgc (sgT0 Tl hd w) (sgδ hd w) (sgJ hd Λ w) (k + sgm w + 1) +
        -tgc (sgT0 Tl hd w) (sgδ hd w) (sgJ hd Λ w) k) (invSucc hd)
      refine Q.eqv_trans (Q.add_respects hs (Q.eqv_refl _)) ?_
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
    refine Q.le_trans (Q.le_of_eqv (Q.eqv_trans (Q.abs_of_nonneg (Q.le_trans (invSucc_nonneg hd) (Q.le_of_eqv (Q.eqv_symm e)))) e)) ?_
    unfold Q.Le invSucc mq ofInt; simp only; push_cast; omega
  refine step_small hab ?_
  have := le_natSum f (n := sgm w + sgL hd Λ w) (k := k) hk
  unfold sgNm; omega

end G

end Cx

end TDLean.Constructive
