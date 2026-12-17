/-
  TDLean.Constructive.CxPsiX -- **W304: `ψ(X) = X + O(X · polylog · 2^{−m/2})` in terms of `X` alone**.

  `Cx.psi_rate` with the height `T = 2^m − 8`, the abscissa `c = 1 + 1/blen(X+H)` and a step `H` with
  `H·2^r ≤ X ≤ 2H·2^r` (`2r ≤ m`): the factor `E(T,j)` is at most `K_E W/(T+2)`, `W = blen(X+H)² + (m+1)¹⁹`
  (`Cx.num_gen`), and `log(X − H) ≥ 6K_d(m+1)¹⁰` once `2^{12K_d(m+1)¹⁰} ≤ X − H` (`Cx.lnat_ge_half`). Hence

    **`|ψ(X) − X| ≤ X (48 K_E W + 1) / 2^r`** (`Cx.psi_X`),

  for every `m ≥ 4` with `2^{12K_d(m+1)¹⁰} ≤ X − H`. Taking `m ≍ (log X)^{1/10}` and `r = ⌊m/2⌋` this is
  `ψ(X) = X + O(X exp(−c (log X)^{1/10}))`, every constant explicit (and astronomically large).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiDiff
import TDLean.Constructive.CxRHalf
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The shape of `K_E` (a regular `def`: the kernel never evaluates the closed constant). -/
def gKEF (e Kq Kd : Nat) : Nat := 1536 * e + 48 * e * Kq + 16 * e + 96 * Kq + 256 * Kd + 384
/-- `E(T, j) ≤ K_E ((j+1)² + (m+1)¹⁹)/(T+2)`. -/
abbrev gKE : Nat := gKEF eN1 gKq gKd

/-! ### `E(T, j) ≤ K_E W/(T+2)` -/

theorem num_gen (e Kq Kd j T A B J S : Nat) (hBA : B ≤ A) (hA : 1 ≤ A) (hS : S ≤ 48 * J) (hj : j + 4 ≤ 4 * J) :
    32 * e * S * (T + 2) + 16 * e * ((T + 5) * Kq * A + 1) + 32 * ((T + 5) * Kq * A + 2 * (4 * Kd * B + j + 4) + 2) ≤
      (T + 2) * (gKEF e Kq Kd * (J + A)) := by
  unfold gKEF
  rw [show T + 5 = T + 2 + 3 by omega]
  have hP : 2 ≤ T + 2 := by omega
  generalize T + 2 = P at hP ⊢
  have hZJ : J ≤ P * (J + A) := Nat.le_trans (Nat.le_add_right J A) (Nat.le_mul_of_pos_left _ (by omega))
  have hZA : A ≤ P * (J + A) := Nat.le_trans (Nat.le_add_left A J) (Nat.le_mul_of_pos_left _ (by omega))
  have hSP : S * P ≤ 48 * (P * (J + A)) := calc
    S * P ≤ 48 * J * P := Nat.mul_le_mul_right P hS
    _ = 48 * (P * J) := by iring
    _ ≤ 48 * (P * (J + A)) := Nat.mul_le_mul_left 48 (Nat.mul_le_mul_left P (Nat.le_add_right J A))
  have hTA : (P + 3) * A ≤ 3 * (P * (J + A)) := calc
    (P + 3) * A ≤ (3 * P) * A := Nat.mul_le_mul_right A (by omega)
    _ = 3 * (P * A) := by iring
    _ ≤ 3 * (P * (J + A)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left P (Nat.le_add_left A J))
  have e1 := Nat.mul_le_mul_left e hSP
  have e2 := Nat.mul_le_mul_left Kq hTA
  have e3 := Nat.mul_le_mul_left e e2
  have e4 := Nat.mul_le_mul_left Kd (Nat.le_trans hBA hZA)
  have e5 := Nat.mul_le_mul_left e (Nat.le_trans hA hZA)
  have L : 32 * e * S * P + 16 * e * ((P + 3) * Kq * A + 1) + 32 * ((P + 3) * Kq * A + 2 * (4 * Kd * B + j + 4) + 2) =
      32 * (e * (S * P)) + 16 * (e * (Kq * ((P + 3) * A))) + 16 * (e * 1) + 32 * (Kq * ((P + 3) * A)) +
        256 * (Kd * B) + 64 * j + 320 := by iring
  have Rr : P * ((1536 * e + 48 * e * Kq + 16 * e + 96 * Kq + 256 * Kd + 384) * (J + A)) =
      1536 * (e * (P * (J + A))) + 48 * (e * (Kq * (P * (J + A)))) + 16 * (e * (P * (J + A))) +
        96 * (Kq * (P * (J + A))) + 256 * (Kd * (P * (J + A))) + 384 * (P * (J + A)) := by iring
  rw [L, Rr]
  generalize P * (J + A) = Z at *
  have f1 : e * (48 * Z) = 48 * (e * Z) := by iring
  have f2 : Kq * (3 * Z) = 3 * (Kq * Z) := by iring
  have f3 : e * (Kq * (3 * Z)) = 3 * (e * (Kq * Z)) := by iring
  rw [f1] at e1; rw [f3] at e3; rw [f2] at e2
  omega

theorem Ebd_gen (num K W T : Nat) (h : num ≤ (T + 2) * (K * W)) (hd : 0 < (T + 2) * (T + 2)) :
    Q.Le ⟨((num : Nat) : Int), (T + 2) * (T + 2), hd⟩ ⟨((K * W : Nat) : Int), T + 2, Nat.succ_pos _⟩ := by
  have h2 : num * (T + 2) ≤ K * W * ((T + 2) * (T + 2)) := by
    have := Nat.mul_le_mul_right (T + 2) h
    have e : (T + 2) * (K * W) * (T + 2) = K * W * ((T + 2) * (T + 2)) := by iring
    omega
  show ((num : Nat) : Int) * ((T + 2 : Nat) : Int) ≤ ((K * W : Nat) : Int) * (((T + 2) * (T + 2) : Nat) : Int)
  rw [← Int.natCast_mul, ← Int.natCast_mul]; exact Int.ofNat_le.mpr h2

/-! ### `log X` from bit lengths -/

/-- **`log(B+1) ≥ k/2`** once `2^k ≤ B + 1`. -/
theorem lnat_ge_half {k B : Nat} (h : 2 ^ k ≤ B + 1) : R.Le (R.ofQ (mq k * invSucc 1)) (R.lnat B) := by
  refine R.le_of_exp_le ?_
  have h1 : R.Le (R.ofQ (mq k * invSucc 1)) (R.ofQ (mq k) * R.lnat 1) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq k * invSucc 1)) (e2 := .mul (.const (mq k)) (.const (invSucc 1)))
      fun _ => Q.eqv_refl _)) (R.mul_le_mul_ofQ (ofInt_nonneg _) R.lnat_one_ge)
  have h3 : R.Le (R.pw (R.exp (R.lnat 1)) k) (R.pw (R.ofQ (mq 2)) k) :=
    R.pw_mono (R.exp_nonneg _) (R.le_of_eqv (R.exp_lnat 1)) k
  exact R.le_trans (R.exp_mono h1) (R.le_of_eqv_of_le (R.eqv_symm (R.pw_exp _ k)) (R.le_trans h3
    (R.le_of_eqv_of_le (R.eqv_symm (mq_pow 2 k)) (R.le_trans (mq_cast_le h) (R.le_of_eqv (R.eqv_symm (R.exp_lnat B)))))))

theorem half_eqv (K M : Nat) : Q.Eqv (mq (6 * K * M)) (mq (12 * K * M) * invSucc 1) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-! ### The final rational inequality -/

theorem fin_q (h Xn Yn P Rn K W num : Nat) (hY : Yn ≤ 2 * Xn) (hHX : (h + 1) * Rn ≤ Xn)
    (hXH : Xn ≤ 2 * ((h + 1) * Rn)) (hR : Rn * Rn ≤ 2 * P) (hnum : num ≤ P * (K * W)) (hRp : 0 < Rn)
    (hd : 0 < P * P) :
    Q.Le (invSucc h * (mq (h + 1) * mq (h + 1) * invSucc 1 + mq 3 * (mq Yn * mq Yn * ⟨((num : Nat) : Int), P * P, hd⟩)))
      ⟨((Xn * (48 * K * W + 1) : Nat) : Int), Rn, hRp⟩ := by
  have key : (h + 1) * (h + 1) * (P * P) * Rn + 6 * (Yn * Yn * num) * Rn ≤
      Xn * (48 * K * W + 1) * ((h + 1) * (2 * (P * P))) := by
    generalize h + 1 = H at *
    have hYY : Yn * Yn ≤ (2 * Xn) * (2 * Xn) := Nat.mul_le_mul hY hY
    have hXR : Xn * Rn ≤ 4 * (H * P) := calc
      Xn * Rn ≤ 2 * (H * Rn) * Rn := Nat.mul_le_mul_right Rn hXH
      _ = 2 * H * (Rn * Rn) := by iring
      _ ≤ 2 * H * (2 * P) := Nat.mul_le_mul_left _ hR
      _ = 4 * (H * P) := by iring
    have t1 : H * H * (P * P) * Rn ≤ Xn * (H * (P * P)) := calc
      H * H * (P * P) * Rn = (H * Rn) * (H * (P * P)) := by iring
      _ ≤ Xn * (H * (P * P)) := Nat.mul_le_mul_right _ hHX
    have t2 : 6 * (Yn * Yn * num) * Rn ≤ 96 * ((K * W) * (Xn * (H * (P * P)))) := calc
      6 * (Yn * Yn * num) * Rn ≤ 6 * ((2 * Xn) * (2 * Xn) * (P * (K * W))) * Rn :=
        Nat.mul_le_mul_right Rn (Nat.mul_le_mul_left 6 (Nat.mul_le_mul hYY hnum))
      _ = 24 * ((K * W) * P * Xn) * (Xn * Rn) := by iring
      _ ≤ 24 * ((K * W) * P * Xn) * (4 * (H * P)) := Nat.mul_le_mul_left _ hXR
      _ = 96 * ((K * W) * (Xn * (H * (P * P)))) := by iring
    have e : Xn * (48 * K * W + 1) * (H * (2 * (P * P))) =
        96 * ((K * W) * (Xn * (H * (P * P)))) + 2 * (Xn * (H * (P * P))) := by iring
    rw [e]; omega
  have k2 := Int.ofNat_le.mpr key
  unfold Q.Le
  simp only [mul_num, mul_den, add_num, add_den, invSucc, mq, ofInt, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]
  push_cast at k2 ⊢
  revert k2; iring_nf; intro k2; omega

/-- **`|ψ(X) − X| ≤ X (48 K_E W + 1)/2^r`**, `X = B + H + 1` (`H = h + 1`), `W = blen(X+H)² + (m+1)¹⁹`:
  for `m ≥ 4`, `2r ≤ m`, `H·2^r ≤ X ≤ 2H·2^r` and `2^{12K_d(m+1)¹⁰} ≤ X − H`. -/
theorem psi_X {B h m r : Nat} (hm : 4 ≤ m) (hr : 2 * r ≤ m) (hHX : (h + 1) * 2 ^ r ≤ B + h + 2)
    (hXH : B + h + 2 ≤ 2 * ((h + 1) * 2 ^ r)) (hB : 2 ^ (12 * gKd * (m + 1) ^ 10) ≤ B + 1) :
    R.Le (R.abs (psiN (B + (h + 1)) + -R.ofQ (mq (B + (h + 1) + 1))))
      (R.ofQ ⟨(((B + h + 2) * (48 * gKE * (blen (B + (h + 1) + (h + 1)) ^ 2 + (m + 1) ^ 19) + 1) : Nat) : Int),
        2 ^ r, Nat.two_pow_pos r⟩) := by
  have h16 : 16 ≤ 2 ^ m := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hm)
  have hT : 2 ^ m - 8 + 8 ≤ 2 ^ m := by omega
  have hR : 2 ^ r * 2 ^ r ≤ 2 * (2 ^ m - 8 + 2) := by
    have : 2 ^ r * 2 ^ r ≤ 2 ^ m := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hj : R.Le (R.lnat (B + (h + 1) + (h + 1))) (R.ofQ (mq (Nat.log2 (B + (h + 1) + (h + 1)) + 1))) :=
    lnat_le_pow2 (lt_blen _)
  have hL : R.Le (R.ofQ (mq (6 * gKd * (m + 1) ^ 10))) (R.lnat B) :=
    R.le_of_eqv_of_le (R.ofQ_eqv (half_eqv gKd ((m + 1) ^ 10))) (lnat_ge_half hB)
  have p := psi_rate (B := B) (h := h) (T := 2 ^ m - 8) hT hj hL
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hnum := num_gen eN1 gKq gKd (Nat.log2 (B + (h + 1) + (h + 1))) (2 ^ m - 8) ((m + 1) ^ 19) ((m + 1) ^ 9)
    ((Nat.log2 (B + (h + 1) + (h + 1)) + 1) ^ 2) (SBn (Nat.log2 (B + (h + 1) + (h + 1))))
    (Nat.pow_le_pow_right hm1 (by decide)) (Nat.pow_pos hm1)
    (by generalize Nat.log2 (B + (h + 1) + (h + 1)) = j; unfold SBn; have : 2 * (8 * j + 8) * (2 * j + 3) + 16 * ((j + 1) * j) = 48 * (j + 1) ^ 2 := by iring
        omega)
    (by generalize Nat.log2 (B + (h + 1) + (h + 1)) = j
        have : (j + 1) ^ 2 = (j + 1) * (j + 1) := by iring
        have : j + 1 ≤ (j + 1) * (j + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
        omega)
  have fq := fin_q h (B + h + 2) (B + (h + 1) + (h + 1) + 1) (2 ^ m - 8 + 2) (2 ^ r) gKE
    ((Nat.log2 (B + (h + 1) + (h + 1)) + 1) ^ 2 + (m + 1) ^ 19) _ (by omega) hHX hXH hR hnum (Nat.two_pow_pos r)
    (Nat.mul_pos (by omega) (by omega))
  refine R.le_trans p (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le fq))
  exact RE.eqv [] (e1 := .mul (.const (invSucc h)) (.add (.const (mq (h + 1) * mq (h + 1) * invSucc 1))
      (.const (mq 3 * (mq (B + (h + 1) + (h + 1) + 1) * mq (B + (h + 1) + (h + 1) + 1) *
        EbdG eN1 ((2 ^ m - 8 + 5) * gKq * (m + 1) ^ 19) (4 * gKd * (m + 1) ^ 9 + Nat.log2 (B + (h + 1) + (h + 1)) + 4)
          (Nat.log2 (B + (h + 1) + (h + 1))) (2 ^ m - 8))))))
    (e2 := .const (invSucc h * (mq (h + 1) * mq (h + 1) * invSucc 1 + mq 3 * (mq (B + (h + 1) + (h + 1) + 1) *
      mq (B + (h + 1) + (h + 1) + 1) * EbdG eN1 ((2 ^ m - 8 + 5) * gKq * (m + 1) ^ 19)
        (4 * gKd * (m + 1) ^ 9 + Nat.log2 (B + (h + 1) + (h + 1)) + 4) (Nat.log2 (B + (h + 1) + (h + 1))) (2 ^ m - 8)))))
    fun _ => Q.eqv_refl _

end Cx

end TDLean.Constructive
