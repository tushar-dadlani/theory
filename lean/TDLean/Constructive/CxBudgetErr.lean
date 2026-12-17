/-
  TDLean.Constructive.CxBudgetErr -- **the Taylor error budget `zErr ≤ 1/(E+1)` from Nat conditions**.

  With `N₀ + 2 ≤ 2^r`, `8E₁r ≤ D + 1`, `(2^{r₁})^{16} ≤ N₀ + 2` and four Nat inequalities, each quarter of
  `zErr 4 N₀ D S 15 15 k' K_η len` is at most `1/(4(E+1))` (`Cx.zErr_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBudgetTools
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `A/P ≤ 1/M` from `A·M ≤ P`. -/
theorem frac_le {A P M : Nat} (hP : 1 ≤ P) (hM : 1 ≤ M) (h : A * M ≤ P) :
    R.Le (R.ofQ (mq A * invSucc (P - 1))) (R.ofQ (invSucc (M - 1))) := by
  refine R.ofQ_le ?_
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  rw [show ((P - 1 : Nat) : Int) + 1 = P by omega, show ((M - 1 : Nat) : Int) + 1 = M by omega]
  have := Int.ofNat_le.mpr h; push_cast at this; rw [Int.mul_one, Int.one_mul, Int.one_mul]; exact this

theorem mq_mul3 (a b c : Nat) : R.Eqv (R.ofQ (mq a) * (R.ofQ (mq b) * R.ofQ (mq c))) (R.ofQ (mq (a * b * c))) :=
  RE.eqv [] (e1 := .mul (.const (mq a)) (.mul (.const (mq b)) (.const (mq c)))) (e2 := .const (mq (a * b * c)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

/-- **One Taylor term**: `tErr 4 N D ≤ 2·2^{4r}/2^{D+1}` when `N + 1 ≤ 2^r` and `8E₁r ≤ D + 1`. -/
theorem tErr_bd {N D r : Nat} (hN : N + 1 ≤ 2 ^ r) (hD : 2 * E1 * (4 * r) ≤ D + 1) :
    R.Le (tErr 4 N D) (R.ofQ (mq (2 * 2 ^ (4 * r)) * invSucc (2 ^ (D + 1) - 1))) := by
  have hl : R.Le (R.ofQ (mq 4) * R.lnat N) (R.ofQ (mq (4 * r))) :=
    R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (lnat_le_pow2 hN)) (lq_mul_eqv _ _)
  have hp : R.Le (R.pw (R.ofQ (mq 4) * R.lnat N) (D + 1)) (R.pw (R.ofQ (mq (4 * r))) (D + 1)) :=
    R.pw_mono (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.lnat_nonneg _)) hl _
  have ht := R.le_trans (R.mul_le_mul_left' (R.ofQ_le (tm_nonneg 1 _)) hp)
    (R.le_of_le_of_eqv (taylor_small (x := 4 * r) hD) (inv_pow 1 (D + 1)))
  have hq : (N + 1) ^ 4 ≤ 2 ^ (4 * r) := by
    rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left hN 4
  have hq' := mq_cast_le hq
  have hpw0 := R.pw_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 4)) (R.lnat_nonneg N)) (D + 1)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv
    [R.pw (R.ofQ (mq 4) * R.lnat N) (D + 1), R.ofQ (mq ((N + 1) ^ 4))]
    (e1 := .mul (.const (tm (mq 1) (D + 1))) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.const (tm (mq 1) (D + 1))) (.var 0)) (.var 1)) fun v => by qringc))
    (rmul_le2 ht hq' (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (ofInt_nonneg _))))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.mul (.const (invSucc ((1 + 1) ^ (D + 1) - 1))) (.const (mq (2 ^ (4 * r))))))
    (e2 := .const (mq (2 * 2 ^ (4 * r)) * invSucc (2 ^ (D + 1) - 1))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

/-- **The error budget**: `zErr ≤ 1/(E+1)` from Nat conditions. -/
theorem zErr_le {N0 D S k' Kη len r r1 Ee : Nat} (hr : N0 + 2 ≤ 2 ^ r) (hD : 2 * E1 * (4 * r) ≤ D + 1)
    (hD2 : ((S + 1) * (N0 + 1) + 1 + (S + 1) + (S + 1) * S) * (2 * 2 ^ (4 * r)) * (4 * (Ee + 1)) ≤ 2 ^ (D + 1))
    (hr1 : (2 ^ r1) ^ 16 ≤ N0 + 1 + 1) (hT5 : (S + 1) * emK S 0 * 17 * (4 * (Ee + 1)) ≤ 2 ^ r1)
    (hk : 2 * (S + 1) * (4 * (Ee + 1)) ≤ k' + 1) (hKη : 4 ^ len * (4 * (Ee + 1)) ≤ Kη + 1) :
    R.Le (zErr 4 N0 D S 15 15 k' Kη len) (R.ofQ (invSucc Ee)) := by
  have h0 := tErr_bd (N := N0) (by omega) hD
  have h1 := tErr_bd (N := N0 + 1) hr hD
  have hM1 : 1 ≤ 4 * (Ee + 1) := by omega
  have hP : 1 ≤ 2 ^ (D + 1) := Nat.one_le_two_pow
  generalize hBt : R.ofQ (mq (2 * 2 ^ (4 * r)) * invSucc (2 ^ (D + 1) - 1)) = Bt at h0 h1
  have hB0 : R.Le (R.ofQ 0) Bt := by rw [← hBt]; exact R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have hs := R.ofQ_le (ofInt_nonneg (S + 1))
  have hT14 : R.Le (R.ofQ (mq (S + 1)) * (R.ofQ (mq (N0 + 1)) * tErr 4 N0 D) + tErr 4 (N0 + 1) D +
      R.ofQ (mq (S + 1)) * tErr 4 (N0 + 1) D + R.ofQ (mq (S + 1)) * (R.ofQ (mq S) * tErr 4 (N0 + 1) D))
      (R.ofQ (invSucc (4 * (Ee + 1) - 1))) := by
    refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add
      (R.mul_le_mul_left' hs (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h0)) h1)
      (R.mul_le_mul_left' hs h1)) (R.mul_le_mul_left' hs (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h1))) ?_
    rw [← hBt]
    refine R.le_trans (R.le_of_eqv ?_) (frac_le hP hM1 hD2)
    exact RE.eqv [] (e1 := .add (.add (.add (.mul (.const (mq (S + 1))) (.mul (.const (mq (N0 + 1)))
        (.const (mq (2 * 2 ^ (4 * r)) * invSucc (2 ^ (D + 1) - 1))))) (.const (mq (2 * 2 ^ (4 * r)) * invSucc (2 ^ (D + 1) - 1))))
        (.mul (.const (mq (S + 1))) (.const (mq (2 * 2 ^ (4 * r)) * invSucc (2 ^ (D + 1) - 1)))))
        (.mul (.const (mq (S + 1))) (.mul (.const (mq S)) (.const (mq (2 * 2 ^ (4 * r)) * invSucc (2 ^ (D + 1) - 1))))))
      (e2 := .const (mq (((S + 1) * (N0 + 1) + 1 + (S + 1) + (S + 1) * S) * (2 * 2 ^ (4 * r))) * invSucc (2 ^ (D + 1) - 1)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring
  have hT5a : R.Le (R.ofQ (mq (S + 1)) * ((R.ofQ (mq (emK S 0)) * R.rpowNeg (R.ofQ (invSucc 15)) (N0 + 1)) * R.ofQ (mq (15 + 2))))
      (R.ofQ (invSucc (4 * (Ee + 1) - 1))) := by
    have hrp := rpow16_le (n := N0 + 1) (Y := 2 ^ r1) Nat.one_le_two_pow hr1
    refine R.le_trans (R.mul_le_mul_left' hs (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hrp)
      (R.ofQ_le (ofInt_nonneg _)))) (R.le_trans (R.le_of_eqv ?_) (frac_le Nat.one_le_two_pow hM1 hT5))
    exact RE.eqv [] (e1 := .mul (.const (mq (S + 1))) (.mul (.mul (.const (mq (emK S 0))) (.const (invSucc (2 ^ r1 - 1))))
      (.const (mq (15 + 2))))) (e2 := .const (mq ((S + 1) * emK S 0 * 17) * invSucc (2 ^ r1 - 1))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring
  have hT5b : R.Le (R.ofQ (mq (S + 1)) * R.ofQ (invSucc k' + invSucc k')) (R.ofQ (invSucc (4 * (Ee + 1) - 1))) := by
    refine R.le_trans (R.le_of_eqv ?_) (frac_le (show 1 ≤ k' + 1 by omega) hM1 hk)
    exact RE.eqv [] (e1 := .mul (.const (mq (S + 1))) (.const (invSucc k' + invSucc k')))
      (e2 := .const (mq (2 * (S + 1)) * invSucc (k' + 1 - 1))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring
  have hT6 : R.Le (R.ofQ (invSucc Kη) * R.pw (R.ofQ (mq 4)) len) (R.ofQ (invSucc (4 * (Ee + 1) - 1))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (mq_pow 4 len))) ?_))
      (frac_le (show 1 ≤ Kη + 1 by omega) hM1 hKη)
    exact RE.eqv [] (e1 := .mul (.const (invSucc Kη)) (.const (mq (4 ^ len)))) (e2 := .const (mq (4 ^ len) * invSucc (Kη + 1 - 1)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring
  refine R.le_trans (R.add_le_add (R.add_le_add hT14 (R.le_trans (R.le_of_eqv (RE.eqv
    [R.ofQ (mq (S + 1)), (R.ofQ (mq (emK S 0)) * R.rpowNeg (R.ofQ (invSucc 15)) (N0 + 1)) * R.ofQ (mq (15 + 2)),
      R.ofQ (invSucc k' + invSucc k')]
    (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    fun v => by qringc)) (R.add_le_add hT5a hT5b))) hT6) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc (4 * (Ee + 1) - 1))) (.add (.const (invSucc (4 * (Ee + 1) - 1)))
    (.const (invSucc (4 * (Ee + 1) - 1))))) (.const (invSucc (4 * (Ee + 1) - 1)))) (e2 := .const (invSucc Ee)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, invSucc]
      rw [show (4 * (Ee + 1) - 1 + 1 : Nat) = 4 * (Ee + 1) by omega]; push_cast; iring

end Cx

end TDLean.Constructive
