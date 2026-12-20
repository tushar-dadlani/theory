/-
  TDLean.Constructive.CxTrigSmall -- **Small-angle bounds**.

  `|sin x| ≤ |x|`, `cos x ≥ 1 − x²/2`, `|eˣ − 1| ≤ E₁|x|` on `[−1, 1]`, and `cos(π/2 − t) = sin t`,
  `sin(π/2 − t) = cos t`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyNearI
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

theorem R.abs_sin_le_abs {x : R} {M : Nat} (hM : 1 ≤ M) (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (R.sin x)) (R.abs x) := by
  have m := R.mean_value_le (R.sin_hasDerivR M) (fun h => R.sin_respects h) (B := 1) (fun z _ => R.abs_cos_le_one z)
    (by unfold Q.Le; decide) hM (x := R.ofQ 0) (y := x) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _)))
      (R.ofQ_le (ofInt_nonneg _))) hx
  refine R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_trans (RE.eqv [R.sin x] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
    fun v => by qr2) (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm R.sin_zero)))))) (R.le_trans m ?_)
  exact R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_respects (RE.eqv [x] (e1 := .add (.var 0) (.neg (.const 0)))
    (e2 := .var 0) fun v => by qr2))) (RE.eqv [R.abs x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2))

/-- **`cos x ≥ 1 − x²/2`**. -/
theorem R.cos_ge_quad {x : R} {M : Nat} (hM : 1 ≤ M) (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.ofQ 1 + -(R.ofQ (invSucc 1) * (x * x))) (R.cos x) := by
  have hx2 : R.Le (R.abs (R.ofQ (invSucc 1) * x)) (R.ofQ (mq M)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.eqv_refl _))))
      (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one 1)) (R.abs_nonneg _)) (R.le_trans (R.le_of_eqv
        (RE.eqv [R.abs x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2)) hx))
  have hs := R.abs_sin_le_abs hM hx2
  have hss : R.Le (R.sin (R.ofQ (invSucc 1) * x) * R.sin (R.ofQ (invSucc 1) * x))
      (R.abs (R.ofQ (invSucc 1) * x) * R.abs (R.ofQ (invSucc 1) * x)) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_mul_eqv _ _))) (Cx.rmul_le2 hs hs (R.abs_nonneg _) (R.abs_nonneg _))
  have hsq : R.Eqv (R.abs (R.ofQ (invSucc 1) * x) * R.abs (R.ofQ (invSucc 1) * x)) ((R.ofQ (invSucc 1) * x) * (R.ofQ (invSucc 1) * x)) :=
    R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg (R.mul_self_nonneg _))
  have hc : R.Eqv (R.cos x) (R.ofQ 1 + -(R.ofQ 2 * (R.sin (R.ofQ (invSucc 1) * x) * R.sin (R.ofQ (invSucc 1) * x)))) := by
    have e2 : R.Eqv x (R.ofQ (invSucc 1) * x + R.ofQ (invSucc 1) * x) :=
      RE.eqv [x] (e1 := .var 0) (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
    refine R.eqv_trans (R.cos_respects e2) (R.eqv_trans (R.cos_add _ _) ?_)
    have p := R.pyth (R.ofQ (invSucc 1) * x)
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))))
    refine R.eqv_trans (RE.eqv [R.sin (R.ofQ (invSucc 1) * x), R.cos (R.ofQ (invSucc 1) * x)]
      (e1 := .add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 0) (.var 0))))
      (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.neg (.mul (.const 2) (.mul (.var 0) (.var 0)))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring) ?_
    exact R.add_respects p (R.eqv_refl _)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm hc))
  refine R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide))
    (R.le_trans hss (R.le_of_eqv hsq))) (R.le_of_eqv ?_)))
  exact RE.eqv [x] (e1 := .mul (.const 2) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0))))
    (e2 := .mul (.const (invSucc 1)) (.mul (.var 0) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl]; push_cast; iring

/-- **`|eˣ − 1| ≤ E₁|x|`** on `[−1, 1]`. -/
theorem R.exp_sub_one_abs {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq 1))) :
    R.Le (R.abs (R.exp x + -R.ofQ 1)) (R.ofQ (mq Cx.E1) * R.abs x) := by
  have m := R.mean_value_le (R.exp_hasDerivR 1) (fun h => R.exp_respects h) (B := mq Cx.E1)
    (fun z hz => R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.exp_nonneg _))) (R.le_trans (R.exp_mono (R.le_trans (R.le_abs_self' z)
      (R.le_trans hz (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv (mq 1) 1 by unfold Q.Eqv mq ofInt; decide))))))
      Cx.exp_one_le_E1)) (ofInt_nonneg _) (Nat.le_refl 1) (x := R.ofQ 0) (y := x) (R.abs_zero_le 1) hx
  refine R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm R.exp_zero))))) (R.le_trans m ?_)
  exact R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.abs_respects (RE.eqv [x] (e1 := .add (.var 0) (.neg (.const 0)))
    (e2 := .var 0) fun v => by qr2)))

theorem R.cos_piHalf_sub (t : R) : R.Eqv (R.cos (R.piHalf + -t)) (R.sin t) :=
  R.eqv_trans (R.cos_add _ _) (R.eqv_trans (R.add_respects (R.mul_respects R.cos_piHalf (R.cos_neg t))
    (R.neg_respects (R.mul_respects R.sin_piHalf (R.sin_neg t)))) (RE.eqv [R.cos t, R.sin t]
      (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.neg (.var 1))))) (e2 := .var 1) fun v => by qr2))

theorem R.sin_piHalf_sub (t : R) : R.Eqv (R.sin (R.piHalf + -t)) (R.cos t) :=
  R.eqv_trans (R.sin_add _ _) (R.eqv_trans (R.add_respects (R.mul_respects R.sin_piHalf (R.cos_neg t))
    (R.mul_respects R.cos_piHalf (R.sin_neg t))) (RE.eqv [R.cos t, R.sin t]
      (e1 := .add (.mul (.const 1) (.var 0)) (.mul (.const 0) (.neg (.var 1)))) (e2 := .var 0) fun v => by qr2))

namespace Cx

theorem q_tlo {K N : Nat} (hN : 3 * (K + 1) ≤ N) : Q.Le (mq 2 * invSucc 2 * invSucc K) (-(invSucc N) + invSucc K) := by
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring_nf
  have hN' : (3 : Int) * ((K : Int) + 1) ≤ (N : Int) := by have := Int.ofNat_le.mpr hN; push_cast at this; exact this
  have m1 := Int.mul_le_mul_of_nonneg_left hN' (Int.natCast_nonneg K)
  have m2 : (K : Int) * N = N * K := Int.mul_comm _ _
  have m3 : (K : Int) ^ 2 = K * K := by iring
  iring_nf at m1
  omega

theorem q_thi {K N : Nat} (hN : 3 * (K + 1) ≤ N) : Q.Le (invSucc N + mq 3 * invSucc 1 * invSucc K) (mq 11 * invSucc 5 * invSucc K) := by
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring_nf
  have hN' : (3 : Int) * ((K : Int) + 1) ≤ (N : Int) := by have := Int.ofNat_le.mpr hN; push_cast at this; exact this
  have m1 := Int.mul_le_mul_of_nonneg_left hN' (Int.natCast_nonneg K)
  have m2 : (K : Int) * N = N * K := Int.mul_comm _ _
  have m3 : (K : Int) ^ 2 = K * K := by iring
  iring_nf at m1
  omega

theorem rle_sub_of_add_le {a b c : R} (h : R.Le (a + b) c) : R.Le b (c + -a) :=
  R.le_trans (R.le_of_eqv (RE.eqv [a, b] (e1 := .var 1) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) fun v => by qring))
    (R.add_le_add h (R.le_refl _))

theorem rle_of_le_sub {a b c : R} (h : R.Le b (c + -a)) : R.Le (a + b) c :=
  R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv (RE.eqv [a, c] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
    (e2 := .var 1) fun v => by qring))

theorem qofQ_sub (p y : Q) : R.Eqv (R.ofQ (p + -y)) (R.ofQ p + -R.ofQ y) :=
  RE.eqv [] (e1 := .const (p + -y)) (e2 := .add (.const p) (.neg (.const y))) fun _ => Q.eqv_refl _

theorem qofQ_add (p y : Q) : R.Eqv (R.ofQ (p + y)) (R.ofQ p + R.ofQ y) :=
  RE.eqv [] (e1 := .const (p + y)) (e2 := .add (.const p) (.const y)) fun _ => Q.eqv_refl _


/-- `η = 1/(K+1)`: the rational facts. -/
abbrev etaK (K : Nat) : Q := invSucc K

theorem qa_lo {K : Nat} (hK : 79 ≤ K) : Q.Le (invSucc (4 * K + 3)) ((1 + -(invSucc 1 * (invSucc K * invSucc K))) * (mq 2 * invSucc 2 * invSucc K * qhalf)) := by
  unfold Q.Le mq ofInt invSucc qhalf; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring_nf
  have k2 := Int.natCast_nonneg (K ^ 2); have k3 := Int.natCast_nonneg (K ^ 3); have k4 := Int.natCast_nonneg (K ^ 4)
  have k5 := Int.natCast_nonneg (K ^ 5); have k6 := Int.natCast_nonneg (K ^ 6); have k7 := Int.natCast_nonneg (K ^ 7)
  push_cast at k2 k3 k4 k5 k6 k7
  have k1 : (79 : Int) ≤ K := Int.ofNat_le.mpr hK
  omega

theorem qb_hi {K : Nat} (hK : 79 ≤ K) : Q.Le ((1 + invSucc 1 * (invSucc K * invSucc K)) * (mq 11 * invSucc 5 * invSucc K)) (mq 2 * invSucc K) := by
  unfold Q.Le; simp only [mq, ofInt, invSucc]; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring_nf
  have k2 := Int.natCast_nonneg (K ^ 2); have k3 := Int.natCast_nonneg (K ^ 3); have k4 := Int.natCast_nonneg (K ^ 4)
  have k5 := Int.natCast_nonneg (K ^ 5); have k6 := Int.natCast_nonneg (K ^ 6); have k7 := Int.natCast_nonneg (K ^ 7)
  have k8 := Int.natCast_nonneg (K ^ 8); have k9 := Int.natCast_nonneg (K ^ 9)
  push_cast at k2 k3 k4 k5 k6 k7 k8 k9
  have k1 : (79 : Int) ≤ K := Int.ofNat_le.mpr hK
  have s1 := ipow_step _ (show (2 : Int) ≤ K by omega) 1; have s2 := ipow_step _ (show (2 : Int) ≤ K by omega) 2
  have s3 := ipow_step _ (show (2 : Int) ≤ K by omega) 3; have s4 := ipow_step _ (show (2 : Int) ≤ K by omega) 4
  simp only [Nat.reduceAdd, Int.pow_one] at s1 s2 s3 s4
  omega

theorem qc_lo {K : Nat} (hK : 79 ≤ K) : Q.Le (-(mq 3 * (invSucc K * invSucc K))) ((1 + -(invSucc 1 * (invSucc K * invSucc K))) * (1 + -(invSucc 1 * ((mq 11 * invSucc 5 * invSucc K) * (mq 11 * invSucc 5 * invSucc K)))) + -1) := by
  unfold Q.Le; simp only [mq, ofInt, invSucc]; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring_nf
  have k2 := Int.natCast_nonneg (K ^ 2); have k3 := Int.natCast_nonneg (K ^ 3); have k4 := Int.natCast_nonneg (K ^ 4)
  have k5 := Int.natCast_nonneg (K ^ 5); have k6 := Int.natCast_nonneg (K ^ 6); have k7 := Int.natCast_nonneg (K ^ 7)
  have k8 := Int.natCast_nonneg (K ^ 8); have k9 := Int.natCast_nonneg (K ^ 9)
  push_cast at k2 k3 k4 k5 k6 k7 k8 k9
  have k1 : (79 : Int) ≤ K := Int.ofNat_le.mpr hK
  have s1 := ipow_step _ (show (2 : Int) ≤ K by omega) 1; have s2 := ipow_step _ (show (2 : Int) ≤ K by omega) 2
  have s3 := ipow_step _ (show (2 : Int) ≤ K by omega) 3; have s4 := ipow_step _ (show (2 : Int) ≤ K by omega) 4
  simp only [Nat.reduceAdd, Int.pow_one] at s1 s2 s3 s4
  omega

theorem qd_hi {K : Nat} (hK : 79 ≤ K) : Q.Le ((1 + invSucc 1 * (invSucc K * invSucc K)) + -1) (mq 3 * (invSucc K * invSucc K)) := by
  unfold Q.Le; simp only [mq, ofInt, invSucc]; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring_nf
  have k2 := Int.natCast_nonneg (K ^ 2); have k3 := Int.natCast_nonneg (K ^ 3); have k4 := Int.natCast_nonneg (K ^ 4)
  have k5 := Int.natCast_nonneg (K ^ 5); have k6 := Int.natCast_nonneg (K ^ 6); have k7 := Int.natCast_nonneg (K ^ 7)
  have k8 := Int.natCast_nonneg (K ^ 8); have k9 := Int.natCast_nonneg (K ^ 9)
  push_cast at k2 k3 k4 k5 k6 k7 k8 k9
  have k1 : (79 : Int) ≤ K := Int.ofNat_le.mpr hK
  have s1 := ipow_step _ (show (2 : Int) ≤ K by omega) 1; have s2 := ipow_step _ (show (2 : Int) ≤ K by omega) 2
  have s3 := ipow_step _ (show (2 : Int) ≤ K by omega) 3; have s4 := ipow_step _ (show (2 : Int) ≤ K by omega) 4
  simp only [Nat.reduceAdd, Int.pow_one] at s1 s2 s3 s4
  omega

theorem q_thi1 {K : Nat} (hK : 79 ≤ K) : Q.Le (mq 11 * invSucc 5 * invSucc K) 1 := by
  unfold Q.Le; simp only [mq, ofInt, invSucc]; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring_nf
  have k2 := Int.natCast_nonneg (K ^ 2); have k3 := Int.natCast_nonneg (K ^ 3); have k4 := Int.natCast_nonneg (K ^ 4)
  have k5 := Int.natCast_nonneg (K ^ 5); have k6 := Int.natCast_nonneg (K ^ 6); have k7 := Int.natCast_nonneg (K ^ 7)
  have k8 := Int.natCast_nonneg (K ^ 8); have k9 := Int.natCast_nonneg (K ^ 9)
  push_cast at k2 k3 k4 k5 k6 k7 k8 k9
  have k1 : (79 : Int) ≤ K := Int.ofNat_le.mpr hK
  have s1 := ipow_step _ (show (2 : Int) ≤ K by omega) 1; have s2 := ipow_step _ (show (2 : Int) ≤ K by omega) 2
  have s3 := ipow_step _ (show (2 : Int) ≤ K by omega) 3; have s4 := ipow_step _ (show (2 : Int) ≤ K by omega) 4
  simp only [Nat.reduceAdd, Int.pow_one] at s1 s2 s3 s4
  omega

theorem q_a1 {K : Nat} (hK : 79 ≤ K) : Q.Le (mq 2 * invSucc 2 * invSucc K) 1 := by
  unfold Q.Le; simp only [mq, ofInt, invSucc]; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring_nf
  have k2 := Int.natCast_nonneg (K ^ 2); have k3 := Int.natCast_nonneg (K ^ 3); have k4 := Int.natCast_nonneg (K ^ 4)
  have k5 := Int.natCast_nonneg (K ^ 5); have k6 := Int.natCast_nonneg (K ^ 6); have k7 := Int.natCast_nonneg (K ^ 7)
  have k8 := Int.natCast_nonneg (K ^ 8); have k9 := Int.natCast_nonneg (K ^ 9)
  push_cast at k2 k3 k4 k5 k6 k7 k8 k9
  have k1 : (79 : Int) ≤ K := Int.ofNat_le.mpr hK
  have s1 := ipow_step _ (show (2 : Int) ≤ K by omega) 1; have s2 := ipow_step _ (show (2 : Int) ≤ K by omega) 2
  have s3 := ipow_step _ (show (2 : Int) ≤ K by omega) 3; have s4 := ipow_step _ (show (2 : Int) ≤ K by omega) 4
  simp only [Nat.reduceAdd, Int.pow_one] at s1 s2 s3 s4
  omega

theorem q_cos0 {K : Nat} (hK : 79 ≤ K) : Q.Le 0 (1 + -(invSucc 1 * ((mq 11 * invSucc 5 * invSucc K) * (mq 11 * invSucc 5 * invSucc K)))) := by
  unfold Q.Le; simp only [mq, ofInt, invSucc]; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring_nf
  have k2 := Int.natCast_nonneg (K ^ 2); have k3 := Int.natCast_nonneg (K ^ 3); have k4 := Int.natCast_nonneg (K ^ 4)
  have k5 := Int.natCast_nonneg (K ^ 5); have k6 := Int.natCast_nonneg (K ^ 6); have k7 := Int.natCast_nonneg (K ^ 7)
  have k8 := Int.natCast_nonneg (K ^ 8); have k9 := Int.natCast_nonneg (K ^ 9)
  push_cast at k2 k3 k4 k5 k6 k7 k8 k9
  have k1 : (79 : Int) ≤ K := Int.ofNat_le.mpr hK
  have s1 := ipow_step _ (show (2 : Int) ≤ K by omega) 1; have s2 := ipow_step _ (show (2 : Int) ≤ K by omega) 2
  have s3 := ipow_step _ (show (2 : Int) ≤ K by omega) 3; have s4 := ipow_step _ (show (2 : Int) ≤ K by omega) 4
  simp only [Nat.reduceAdd, Int.pow_one] at s1 s2 s3 s4
  omega

theorem q_e0 {K : Nat} (hK : 79 ≤ K) : Q.Le 0 (1 + -(invSucc 1 * (invSucc K * invSucc K))) := by
  unfold Q.Le; simp only [mq, ofInt, invSucc]; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring_nf
  have k2 := Int.natCast_nonneg (K ^ 2); have k3 := Int.natCast_nonneg (K ^ 3); have k4 := Int.natCast_nonneg (K ^ 4)
  have k5 := Int.natCast_nonneg (K ^ 5); have k6 := Int.natCast_nonneg (K ^ 6); have k7 := Int.natCast_nonneg (K ^ 7)
  have k8 := Int.natCast_nonneg (K ^ 8); have k9 := Int.natCast_nonneg (K ^ 9)
  push_cast at k2 k3 k4 k5 k6 k7 k8 k9
  have k1 : (79 : Int) ≤ K := Int.ofNat_le.mpr hK
  have s1 := ipow_step _ (show (2 : Int) ≤ K by omega) 1; have s2 := ipow_step _ (show (2 : Int) ≤ K by omega) 2
  have s3 := ipow_step _ (show (2 : Int) ≤ K by omega) 3; have s4 := ipow_step _ (show (2 : Int) ≤ K by omega) 4
  simp only [Nat.reduceAdd, Int.pow_one] at s1 s2 s3 s4
  omega

/-- **`δ = e^{x + iy} − i` near `i`**: for `π/2 − y ∈ [η − 1/(N+1), 3η/2 + 1/(N+1)]` and `|x| ≤ ξ`, `E₁ξ ≤ η²/2`. -/
theorem delta_est {K N : Nat} (hK : 79 ≤ K) (hN : 3 * (K + 1) ≤ N) {p : Q}
    (hp : R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ (invSucc N))) {y : Q} (hy1 : Q.Le (y + invSucc K) p)
    (hy2 : Q.Le p (y + mq 3 * invSucc 1 * invSucc K)) {x : R} {ξ : Q} (hx : R.Le (R.abs x) (R.ofQ ξ))
    (hξ : Q.Le (mq E1 * ξ) (invSucc 1 * (invSucc K * invSucc K))) (hξ1 : Q.Le ξ 1) :
    R.Le (R.ofQ (invSucc (4 * K + 3))) (exp ⟨x, R.ofQ y⟩ + -I).re ∧ R.Le (exp ⟨x, R.ofQ y⟩ + -I).re (R.ofQ (mq 2 * invSucc K)) ∧
      R.Le (R.abs (exp ⟨x, R.ofQ y⟩ + -I).im) (R.ofQ (mq 3 * (invSucc K * invSucc K))) := by
  -- `t = π/2 − y`
  have et : R.Eqv (R.piHalf + -R.ofQ y) ((R.piHalf + -R.ofQ p) + (R.ofQ p + -R.ofQ y)) :=
    RE.eqv [R.piHalf] (e1 := .add (.var 0) (.neg (.const y))) (e2 := .add (.add (.var 0) (.neg (.const p))) (.add (.const p) (.neg (.const y))))
      fun v => by qring
  have pl : R.Le (-R.ofQ (invSucc N)) (R.piHalf + -R.ofQ p) := R.le_trans (R.neg_le_neg hp) (Cx.fb_negabs_le _)
  have pu : R.Le (R.piHalf + -R.ofQ p) (R.ofQ (invSucc N)) := R.le_trans (R.le_abs_self' _) hp
  have d1 : R.Le (R.ofQ (invSucc K)) (R.ofQ p + -R.ofQ y) :=
    rle_sub_of_add_le (R.le_trans (R.le_of_eqv (R.eqv_symm (qofQ_add _ _))) (R.ofQ_le hy1))
  have d2 : R.Le (R.ofQ p + -R.ofQ y) (R.ofQ (mq 3 * invSucc 1 * invSucc K)) :=
    R.le_trans (R.add_le_add (R.le_trans (R.ofQ_le hy2) (R.le_of_eqv (qofQ_add _ _))) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [R.ofQ y, R.ofQ (mq 3 * invSucc 1 * invSucc K)] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0)))
        (e2 := .var 1) fun v => by qring))
  have tlo : R.Le (R.ofQ (mq 2 * invSucc 2 * invSucc K)) (R.piHalf + -R.ofQ y) :=
    R.le_trans (R.le_trans (R.ofQ_le (q_tlo hN)) (R.le_of_eqv (RE.eqv [] (e1 := .const (-(invSucc N) + invSucc K))
      (e2 := .add (.neg (.const (invSucc N))) (.const (invSucc K))) fun _ => Q.eqv_refl _)))
      (R.le_trans (R.add_le_add pl d1) (R.le_of_eqv (R.eqv_symm et)))
  have thi : R.Le (R.piHalf + -R.ofQ y) (R.ofQ (mq 11 * invSucc 5 * invSucc K)) :=
    R.le_trans (R.le_of_eqv et) (R.le_trans (R.add_le_add pu d2) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc N)) (.const (mq 3 * invSucc 1 * invSucc K)))
      (e2 := .const (invSucc N + mq 3 * invSucc 1 * invSucc K)) fun _ => Q.eqv_refl _)) (R.ofQ_le (q_thi hN))))
  have t0 : R.Le (R.ofQ 0) (R.piHalf + -R.ofQ y) := R.le_trans (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
    (invSucc_nonneg _))) tlo
  have t1 : R.Le (R.piHalf + -R.ofQ y) (R.ofQ 1) := R.le_trans thi (R.ofQ_le (q_thi1 hK))
  have tabs : R.Le (R.abs (R.piHalf + -R.ofQ y)) (R.ofQ (mq 1)) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg t0)) (R.le_trans t1 (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv 1 (mq 1) by unfold Q.Eqv mq ofInt; decide))))
  have ey : R.Eqv (R.ofQ y) (R.piHalf + -(R.piHalf + -R.ofQ y)) :=
    RE.eqv [R.piHalf] (e1 := .const y) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const y))))) fun v => by qring
  have cy : R.Eqv (R.cos (R.ofQ y)) (R.sin (R.piHalf + -R.ofQ y)) := R.eqv_trans (R.cos_respects ey) (R.cos_piHalf_sub _)
  have sy : R.Eqv (R.sin (R.ofQ y)) (R.cos (R.piHalf + -R.ofQ y)) := R.eqv_trans (R.sin_respects ey) (R.sin_piHalf_sub _)
  -- the sine of `t`
  have slo : R.Le (R.ofQ (mq 2 * invSucc 2 * invSucc K * qhalf)) (R.sin (R.piHalf + -R.ofQ y)) :=
    R.sin_ge_half_real (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _)) (q_a1 hK) tlo t1
  have shi : R.Le (R.sin (R.piHalf + -R.ofQ y)) (R.ofQ (mq 11 * invSucc 5 * invSucc K)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (R.abs_sin_le_abs (Nat.le_refl 1) tabs) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg t0)) thi))
  -- the cosine of `t`
  have clo : R.Le (R.ofQ (1 + -(invSucc 1 * ((mq 11 * invSucc 5 * invSucc K) * (mq 11 * invSucc 5 * invSucc K)))))
      (R.cos (R.piHalf + -R.ofQ y)) := by
    refine R.le_trans ?_ (R.cos_ge_quad (Nat.le_refl 1) tabs)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -(invSucc 1 * ((mq 11 * invSucc 5 * invSucc K) * (mq 11 * invSucc 5 * invSucc K)))))
      (e2 := .add (.const 1) (.neg (.mul (.const (invSucc 1)) (.mul (.const (mq 11 * invSucc 5 * invSucc K)) (.const (mq 11 * invSucc 5 * invSucc K))))))
      fun _ => Q.eqv_refl _)) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1))
        (rmul_le2 thi thi (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _))) t0))))
  have chi : R.Le (R.cos (R.piHalf + -R.ofQ y)) (R.ofQ 1) := R.le_trans (R.le_abs_self' _) (R.abs_cos_le_one _)
  -- `eˣ`
  have hx1 : R.Le (R.abs x) (R.ofQ (mq 1)) :=
    R.le_trans hx (R.le_trans (R.ofQ_le hξ1) (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv 1 (mq 1) by unfold Q.Eqv mq ofInt; decide))))
  have ex := R.le_trans (R.exp_sub_one_abs hx1) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hx)
    (R.le_trans (R.le_of_eqv (fq_mul _ _)) (R.ofQ_le hξ)))
  have elo : R.Le (R.ofQ (1 + -(invSucc 1 * (invSucc K * invSucc K)))) (R.exp x) := by
    have h := R.le_trans (R.neg_le_neg ex) (Cx.fb_negabs_le _)
    refine R.le_trans (R.le_of_eqv (qofQ_sub _ _)) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ 1)) h) (R.le_of_eqv ?_))
    exact RE.eqv [R.exp x] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0) fun v => by qr2
  have ehi : R.Le (R.exp x) (R.ofQ (1 + invSucc 1 * (invSucc K * invSucc K))) := by
    have h := R.le_trans (R.le_abs_self' _) ex
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ 1)) h) (R.le_of_eqv (R.eqv_symm (qofQ_add _ _))))
    exact RE.eqv [R.exp x] (e1 := .var 0) (e2 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) fun v => by qr2
  have ex0 := R.exp_nonneg x
  have s0 : R.Le (R.ofQ 0) (R.sin (R.piHalf + -R.ofQ y)) :=
    R.le_trans (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _))
      (by unfold Q.Le qhalf; decide))) slo
  have ere : R.Eqv (exp ⟨x, R.ofQ y⟩ + -I).re (R.exp x * R.sin (R.piHalf + -R.ofQ y)) :=
    R.eqv_trans (show R.Eqv (R.exp x * R.cos (R.ofQ y) + -R.ofQ 0) (R.exp x * R.cos (R.ofQ y)) from
      RE.eqv [R.exp x * R.cos (R.ofQ y)] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2)
      (R.mul_respects (R.eqv_refl _) cy)
  have eim : R.Eqv (exp ⟨x, R.ofQ y⟩ + -I).im (R.exp x * R.cos (R.piHalf + -R.ofQ y) + -R.ofQ 1) :=
    R.add_respects (R.mul_respects (R.eqv_refl _) sy) (R.eqv_refl _)
  refine ⟨?_, ?_, ?_⟩
  · exact R.le_trans (R.ofQ_le (qa_lo hK)) (R.le_trans (R.le_of_eqv (R.eqv_symm (fq_mul _ _))) (R.le_trans
      (rmul_le2 elo slo ex0 (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _))
        (by unfold Q.Le qhalf; decide)))) (R.le_of_eqv (R.eqv_symm ere))))
  · exact R.le_trans (R.le_of_eqv ere) (R.le_trans (rmul_le2 ehi shi (R.le_trans ex0 ehi) s0)
      (R.le_trans (R.le_of_eqv (fq_mul _ _)) (R.ofQ_le (qb_hi hK))))
  · have up : R.Le (exp ⟨x, R.ofQ y⟩ + -I).im (R.ofQ (mq 3 * (invSucc K * invSucc K))) :=
      R.le_trans (R.le_of_eqv eim) (R.le_trans (R.add_le_add (R.le_trans (R.mul_le_mul_left' ex0 chi) (R.le_trans
        (R.le_of_eqv (RE.eqv [R.exp x] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2)) ehi)) (R.le_refl (-R.ofQ 1)))
        (R.le_trans (R.le_of_eqv (R.eqv_symm (qofQ_sub _ _))) (R.ofQ_le (qd_hi hK))))
    have lo := rmul_le2 elo clo ex0 (R.ofQ_le (q_cos0 hK))
    have dn : R.Le (R.ofQ (-(mq 3 * (invSucc K * invSucc K)))) (exp ⟨x, R.ofQ y⟩ + -I).im :=
      R.le_trans (R.ofQ_le (qc_lo hK)) (R.le_trans (R.le_of_eqv (qofQ_sub _ _)) (R.le_trans (R.add_le_add (R.le_trans
        (R.le_of_eqv (R.eqv_symm (fq_mul _ _))) lo) (R.le_refl (-R.ofQ 1))) (R.le_of_eqv (R.eqv_symm eim))))
    refine R.abs_le_of_both up (R.le_trans (R.neg_le_neg dn) ?_)
    exact R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq 3 * (invSucc K * invSucc K))))) (e2 := .const (mq 3 * (invSucc K * invSucc K)))
      fun v => by qr2)

end Cx

end TDLean.Constructive
