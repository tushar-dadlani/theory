/-
  TDLean.Constructive.CxZetaRegionA -- **W369a: parts for `|ζ| ≫ 1/log T` on the region `σ ≥ 1 − c/log T`**.

  * `Cx.big_okW`: past an explicit threshold, the size conditions for the line `M′ + 1 = 28(M + 1)` (`σ₁ = 1 + δ/4`,
    `δ = 1/(7(M + 1))`) and for the final constant hold at `T₁ + 8`;
  * `Cx.K_far`, `Cx.K_left`, `Cx.K_zone`: for `K = 1/u`: `‖K‖ ≤ 2/r` when `‖u‖ ≥ r`; `Re K ≥ 0` when `Re u ≥ 0`;
    `Re K ≤ 1/q` when `Re u ≥ q > 0`;
  * `Cx.rsumL_lin`: `Σ_a (A Re K_a + B) = A Re Σ_a K_a + B·#roots`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLamRe
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ### The threshold -/

abbrev mW (a b c : Nat) : Nat := 28 * mCz a b c
abbrev CcW (a b c C : Nat) : Nat :=
  2 * (116 + 8 * mW a b c * ((a + b) + 3)) * (4 * mW a b c + 8) + 64 * C * (4 * mW a b c + 8)
/-- The line `M′ = 28(M + 1) − 1`, so `1/(M′ + 1) = δ/4`. -/
abbrev MmW (a b c L : Nat) : Nat := 28 * MmL a b c L + 27

theorem mw_aux {X Y L : Nat} (h : X + 1 ≤ Y * L) : 28 * X + 27 + 1 ≤ 28 * Y * L := by
  have := Nat.mul_le_mul_left 28 h
  have e : 28 * (Y * L) = 28 * Y * L := by rw [Nat.mul_assoc]
  omega

theorem b1_aux {Mm m L C : Nat} (hL : 1 ≤ L) (hMW : Mm + 1 ≤ m * L) :
    64 * C * (4 * Mm + 12) ≤ 64 * C * (4 * m + 8) * (L * L * L) := by
  have hL3 : L ≤ L * L * L := Nat.le_trans (Nat.le_mul_of_pos_right _ hL) (Nat.le_mul_of_pos_right _ hL)
  have h4 : 4 * Mm + 12 ≤ (4 * m + 8) * L := by
    have e : (4 * m + 8) * L = 4 * (m * L) + 8 * L := by iring
    omega
  have h5 : (4 * m + 8) * L ≤ (4 * m + 8) * (L * L * L) := Nat.mul_le_mul_left _ hL3
  have e2 : 64 * C * (4 * m + 8) * (L * L * L) = 64 * C * ((4 * m + 8) * (L * L * L)) := by iring
  rw [e2]; exact Nat.mul_le_mul_left _ (Nat.le_trans h4 h5)

theorem fin_aux {X Y P1 P2 S T : Nat} (hs : S = P1 + P2) (h : S ≤ T) (h1 : X ≤ P1) (h2 : Y ≤ P2) : X ≤ T ∧ Y ≤ T :=
  ⟨by omega, by omega⟩

theorem q_mul_inv1 (q : Q) (h : 0 < q.num) : Q.Eqv (q * Q.inv q h) 1 := by
  have t : ((q.num.toNat : Nat) : Int) = q.num := Int.toNat_of_nonneg (by omega)
  unfold Q.Eqv Q.inv
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul, t]
  iring

theorem big_okW (a b c C : Nat) {T1 : Nat} (hbig : 2 * blen (4 * CcW a b c C) + 32 ≤ blen (T1 + 8)) :
    2 * (116 + 8 * (MmW a b c (blen (2 * T1 + 10)) + 1) * (DmL a b (blen (2 * T1 + 10)) + 3)) *
        (4 * MmW a b c (blen (2 * T1 + 10)) + 12) ≤ T1 + 8 ∧
      64 * C * (4 * MmW a b c (blen (2 * T1 + 10)) + 12) ≤ T1 + 8 := by
  have hL1 : blen (T1 + 8) ≤ blen (2 * T1 + 10) := blen_mono (by omega)
  have hL2 : blen (2 * T1 + 10) ≤ blen (T1 + 8) + 1 :=
    Nat.le_trans (blen_mono (show 2 * T1 + 10 ≤ 2 * (T1 + 8) by omega)) (blen_two_mul _)
  generalize blen (2 * T1 + 10) = L at *
  have hL : 1 ≤ L := by omega
  have hM := MmL_le a b c hL
  have hMW : MmW a b c L + 1 ≤ mW a b c * L := mw_aux hM
  have b1 := big_le (D := DmL a b L) (M := MmW a b c L) hL (DmL_le a b hL) hMW
  have b1' : 64 * C * (4 * MmW a b c L + 12) ≤ 64 * C * (4 * mW a b c + 8) * (L * L * L) := b1_aux hL hMW
  have b2 := cube_le_pow (4 * CcW a b c C) L (by omega)
  have b3 : 2 ^ L = 4 * 2 ^ (L - 2) := by
    rw [show L = L - 2 + 2 by omega, Nat.pow_add]; simp only [Nat.add_sub_cancel]; iring
  have b4 : 2 ^ (L - 2) ≤ 2 ^ (blen (T1 + 8) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have b5 := pow_blen_pred (show 1 ≤ T1 + 8 by omega)
  have b6 : CcW a b c C * (L * L * L) ≤ 2 ^ (L - 2) := by
    have e : 4 * CcW a b c C * (L * L * L) = 4 * (CcW a b c C * (L * L * L)) := by iring
    rw [e, b3] at b2
    generalize CcW a b c C * (L * L * L) = P at b2 ⊢
    generalize 2 ^ (L - 2) = Q at b2 ⊢
    omega
  have hsum : CcW a b c C * (L * L * L) = 2 * (116 + 8 * mW a b c * ((a + b) + 3)) * (4 * mW a b c + 8) * (L * L * L) +
      64 * C * (4 * mW a b c + 8) * (L * L * L) := Nat.add_mul _ _ _
  exact fin_aux hsum (Nat.le_trans b6 (Nat.le_trans b4 b5)) b1 b1'

/-! ### `K = 1/u` -/

theorem K_far {u K : Cx} (hK : Eqv (u * K) (ofR (R.ofQ 1))) {r : Q} (hr : 0 < r.num) (hu : R.Le (R.ofQ r) (norm u)) :
    R.Le (norm K) (R.ofQ (mq 2 * Q.inv r hr)) := norm_invW_le hK hr hu

theorem uK_comm {u K : Cx} (hK : Eqv (u * K) (ofR (R.ofQ 1))) : Eqv (K * u) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_comm' _ _) hK

theorem K_left {u K : Cx} (hK : Eqv (u * K) (ofR (R.ofQ 1))) (hu : R.Le (R.ofQ 0) u.re) : R.Le (R.ofQ 0) K.re :=
  R.le_trans (R.mul_nonneg hu (normSq_nonneg K)) (R.le_of_eqv (R.eqv_symm (re_eq_K (uK_comm hK))))

/-- `Re K · Re u ≤ 1`. -/
theorem K_re_mul {u K : Cx} (hK : Eqv (u * K) (ofR (R.ofQ 1))) (_hu : R.Le (R.ofQ 0) u.re) :
    R.Le (K.re * u.re) (R.ofQ 1) := by
  have e := re_eq_K (uK_comm hK)
  have hn : R.Eqv (normSq u * normSq K) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (normSq_mul u K)) (R.eqv_trans (normSq_respects hK) (RE.eqv []
      (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0))) (e2 := .const 1) fun v => by qr2))
  have hsq : R.Le (u.re * u.re) (normSq u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [u.re] (e1 := .mul (.var 0) (.var 0)) (e2 := .add (.mul (.var 0) (.var 0)) (.const 0))
      fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects e (R.eqv_refl _)) (RE.eqv [u.re, normSq K]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 0)) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) fun v => by qr2)))
    (R.le_trans (R.mul_le_mul_nonneg hsq (normSq_nonneg K)) (R.le_of_eqv hn))

/-- `Re K ≤ 1/q` when `Re u ≥ q > 0`. -/
theorem K_zone {u K : Cx} (hK : Eqv (u * K) (ofR (R.ofQ 1))) {q : Q} (hq : 0 < q.num) (hu : R.Le (R.ofQ q) u.re) :
    R.Le K.re (R.ofQ (Q.inv q hq)) := by
  have hq0 : Q.Le 0 q := by
    unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hu0 := R.le_trans (R.ofQ_le hq0) hu
  have k0 := K_left hK hu0
  have k1 := K_re_mul hK hu0
  have k2 : R.Le (K.re * R.ofQ q) (R.ofQ 1) := R.le_trans (R.mul_le_mul_left' k0 hu) k1
  have k3 := R.mul_le_mul_nonneg k2 (R.ofQ_le (qinv_nonneg hq))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans k3 (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (Q.inv q hq)))
    (e2 := .const (Q.inv q hq)) fun v => by qr2)))
  refine R.eqv_trans (RE.eqv [K.re] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (Q.eqv_symm (q_mul_inv1 q hq)))) ?_)
  exact RE.eqv [K.re] (e1 := .mul (.var 0) (.const (q * Q.inv q hq))) (e2 := .mul (.mul (.var 0) (.const q)) (.const (Q.inv q hq)))
    fun v => by simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring

/-! ### The root sum -/

theorem rsumL_lin (A B : R) (m : Nat) (x : Cx) : ∀ zs : List Cx,
    R.Eqv (rsumL (fun a => A * (wkn a m x).re + B) zs) (A * (wsumL zs m x).re + B * R.ofQ (mq zs.length))
  | [] => RE.eqv [A, B] (e1 := .const 0) (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (mq 0))))
      fun v => by qr2
  | a :: zs => by
    show R.Eqv (A * (wkn a m x).re + B + rsumL (fun a => A * (wkn a m x).re + B) zs)
      (A * ((wkn a m x).re + (wsumL zs m x).re) + B * R.ofQ (mq (zs.length + 1)))
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (rsumL_lin A B m x zs)) ?_
    exact RE.eqv [A, B, (wkn a m x).re, (wsumL zs m x).re]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.var 1)) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.const (mq zs.length)))))
      (e2 := .add (.mul (.var 0) (.add (.var 2) (.var 3))) (.mul (.var 1) (.const (mq (zs.length + 1))))) fun v => by qrh2

end Cx

end TDLean.Constructive
