/-
  TDLean.Constructive.CxWin -- **C3 (Selberg): the grid, its cells and windows, and AM–GM on windows**.

  The grid `t_j = T₀ + jδ` is clamped at `J_m` (`Cx.tgc`), so every grid point stays in `[−M, M]` and cell integrals
  `∫_{t_j}^{t_{j+1}}` are defined for all `j`. A window of `m′+1` cells is the sum of its cells (`Cx.win_split`, by
  `Cx.intI_split`). From `2ν|x| ≤ ν² + x²`: **`2ν∫_W|Re g| ≤ ν²|W| + Re∫_W g ḡ`** (`Cx.amgm_win`) and
  **`2λ|Re J| ≤ λ² + Re(J J̄)`** (`Cx.amgm_b`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCount
import TDLean.Constructive.CxRectCauchy
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The clamped grid `t_j = T₀ + min(j, J_m)·δ`. -/
abbrev tgc (T0 δ : Q) (Jm j : Nat) : Q := T0 + mq (min j Jm) * δ

theorem tgc_le (T0 : Q) {δ : Q} (hδ : Q.Le 0 δ) (Jm : Nat) {i j : Nat} (h : i ≤ j) : Q.Le (tgc T0 δ Jm i) (tgc T0 δ Jm j) :=
  Q.add_le_add (Q.le_refl T0) (Q.mul_le_mul (ofInt_nonneg _) (ofInt_le (Int.ofNat_le.mpr (by omega))) hδ (Q.le_refl _))

theorem qmul_posL {a b : Q} (ha : Q.Lt 0 a) (hb : Q.Lt 0 b) : Q.Lt 0 (a * b) := by
  unfold Q.Lt at ha hb ⊢; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
    Int.zero_mul] at ha hb ⊢; push_cast at ha hb ⊢
  have := Int.mul_pos (show 0 < a.num by omega) (show 0 < b.num by omega)
  omega

theorem tgc_lt (T0 : Q) {δ : Q} (hδ : Q.Lt 0 δ) (Jm : Nat) {i j : Nat} (h : i < j) (hj : j ≤ Jm) :
    Q.Lt (tgc T0 δ Jm i) (tgc T0 δ Jm j) := by
  have hi : min i Jm = i := Nat.min_eq_left (by omega)
  have hj' : min j Jm = j := Nat.min_eq_left hj
  have e : Q.Eqv (tgc T0 δ Jm j) (tgc T0 δ Jm i + (mq j + -mq i) * δ) := by
    show Q.Eqv (T0 + mq (min j Jm) * δ) (T0 + mq (min i Jm) * δ + (mq j + -mq i) * δ)
    rw [hi, hj']; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, mq, ofInt]; push_cast; iring
  refine Q.lt_of_lt_of_le (Q.lt_add_of_pos ?_) (Q.le_of_eqv (Q.eqv_symm e))
  have hp : Q.Lt 0 (mq j + -mq i) := by
    unfold Q.Lt mq ofInt; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  exact qmul_posL hp hδ

theorem tgc_bd {T0 δ : Q} (hδ : Q.Le 0 δ) {Jm M : Nat} (h0 : Q.Le (Q.abs T0) (mq M))
    (h1 : Q.Le (Q.abs (tgc T0 δ Jm Jm)) (mq M)) (j : Nat) : Q.Le (Q.abs (tgc T0 δ Jm j)) (mq M) :=
  Q.abs_le_between h0 h1 (Q.le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) hδ))
    (Q.add_le_add (Q.le_refl T0) (Q.mul_le_mul (ofInt_nonneg _) (ofInt_le (Int.ofNat_le.mpr (by omega))) hδ (Q.le_refl _)))

/-- **A window is the sum of its cells.** -/
theorem win_split {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y))
    {T0 δ : Q} (hδ : Q.Lt 0 δ) {Jm : Nat} (hb : ∀ j, Q.Le (Q.abs (tgc T0 δ Jm j)) (mq M)) (k : Nat) :
    ∀ m', k + m' + 1 ≤ Jm →
      Eqv (intI g hg (hb k) (hb (k + m' + 1))) (dsum (fun j => intI g hg (hb (k + j)) (hb (k + j + 1))) m')
  | 0, _ => eqv_refl _
  | m' + 1, hm => by
    have s := intI_split hg hge (hb k) (hb (k + m' + 1)) (hb (k + (m' + 1) + 1)) (tgc_lt T0 hδ Jm (by omega) (by omega))
      (tgc_lt T0 hδ Jm (by omega) hm)
    exact eqv_trans s (add_respects (win_split hg hge hδ hb k m' (by omega)) (eqv_refl _))

/-- `2ν|x| ≤ ν² + x²`. -/
theorem amgm_pt (ν x : R) : R.Le (R.ofQ 2 * ν * R.abs x) (ν * ν + x * x) := by
  have h := R.mul_self_nonneg (ν + -R.abs x)
  refine R.le_trans (R.le_of_eqv (RE.eqv [ν, R.abs x] (e1 := .mul (.mul (.const 2) (.var 0)) (.var 1))
    (e2 := .add (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.const 0)) fun _ => by qfm)) (R.le_trans (R.add_le_add (R.le_refl _) h) ?_)
  refine R.le_of_eqv (R.eqv_trans (RE.eqv [ν, R.abs x] (e1 := .add (.mul (.mul (.const 2) (.var 0)) (.var 1))
    (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun _ => by qfm) (R.add_respects (R.eqv_refl _) (st_abs_sq x)))

/-- **AM–GM on a window**: `2ν∫|Re g| ≤ ν²(q−p) + Re∫ g ḡ`. -/
theorem amgm_win {g : R → Cx} {M : Nat} {ω ω2 : Nat → Nat} (hg : UCI g M ω) (h2 : UCI (fun t => g t * conj (g t)) M ω2)
    (hM : 1 ≤ M) {p q : Q} (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) (hpq : Q.Le p q) {ν : Q} (hν : Q.Le 0 ν) :
    R.Le (R.ofQ 2 * R.ofQ ν * (intI _ (uci_absre hg) hp hq).re)
      (R.ofQ ν * R.ofQ ν * (R.ofQ q + -R.ofQ p) + (intI _ h2 hp hq).re) := by
  have hc := uci_cmul (ofR (R.ofQ 2 * R.ofQ ν)) (uci_absre hg)
  have hk := uciC (ofR (R.ofQ ν * R.ofQ ν)) M
  have hs := uci_add hk h2
  have hmono := intI_re_mono' hc hs hM hp hq hpq fun t _ _ => by
    show R.Le (R.ofQ 2 * R.ofQ ν * R.abs (g t).re + -(R.ofQ 0 * R.ofQ 0)) (R.ofQ ν * R.ofQ ν + (g t * conj (g t)).re)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ 2 * R.ofQ ν * R.abs (g t).re] (e1 := .add (.var 0) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .var 0) fun _ => by qfm)) (R.le_trans (amgm_pt _ _) (R.add_le_add (R.le_refl _) ?_))
    refine R.le_trans (R.le_of_eqv (RE.eqv [(g t).re] (e1 := .mul (.var 0) (.var 0)) (e2 := .add (.mul (.var 0) (.var 0)) (.const 0))
      fun _ => by qfm)) (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_self_nonneg (g t).im)) (R.le_of_eqv (R.eqv_symm (mulconj_re _))))
  have e1 := intI_cmul _ (uci_absre hg) hc hp hq
  have e2 := eqv_trans (intI_add hk h2 hs hp hq) (add_respects (intI_const _ hM hp hq) (eqv_refl _))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hmono (R.le_of_eqv ?_))
  · exact R.eqv_trans (R.eqv_trans (RE.eqv [R.ofQ 2 * R.ofQ ν, (intI _ (uci_absre hg) hp hq).re, (intI _ (uci_absre hg) hp hq).im]
      (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) fun _ => by qfm)
      (R.eqv_refl _)) (R.eqv_symm e1.1)
  · refine R.eqv_trans e2.1 ?_
    exact RE.eqv [R.ofQ ν * R.ofQ ν, R.ofQ q + -R.ofQ p, (intI _ h2 hp hq).re]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 1)) (.var 2)) fun _ => by qfm

/-- **AM–GM for the averaged integral**: `2λ|Re J| ≤ λ² + Re(J J̄)`. -/
theorem amgm_b (J : Cx) (lam : R) : R.Le (R.ofQ 2 * lam * R.abs J.re) (lam * lam + (J * conj J).re) := by
  refine R.le_trans (amgm_pt _ _) (R.add_le_add (R.le_refl _) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [J.re] (e1 := .mul (.var 0) (.var 0)) (e2 := .add (.mul (.var 0) (.var 0)) (.const 0))
    fun _ => by qfm)) (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_self_nonneg J.im)) (R.le_of_eqv (R.eqv_symm (mulconj_re _))))

end Cx

end TDLean.Constructive
