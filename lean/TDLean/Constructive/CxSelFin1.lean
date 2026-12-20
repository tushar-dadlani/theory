/-
  TDLean.Constructive.CxSelFin1 -- **H5b (Selberg): the main term on the schedule** (W711).

  On the schedule of W710, the main term of the race is bounded below by a positive rational multiple of its
  length: with `q₀ = G^{−1}·2^{−10i}·½ ≤ κ₀` (`kap0_pow_ge`), the first-moment error `64√(N₀+1)(N+1) ≤ Λ/64`
  (`schX_le`), the ζ-head error `B_φ·zhE ≤ 1/128` (`schZ_le`) and any pointwise error `E ≤ q₀/256`,
  **`Lo ≥ q₀Λ/32`** (`lo_alg`, `schLo_ge`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelSched
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrprN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
    show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; try iring))


/-- **The algebra of the main term**: `q ≤ κ`, `x ≤ L/64`, `0 ≤ z ≤ 1/128`, `e ≤ q/256` give
  `qL/32 ≤ ¼κ(¼L − x) − (e + ½κz)L`. -/
theorem lo_alg {κ q L x z e : R} (hq0 : R.Le (R.ofQ 0) q) (hqκ : R.Le q κ) (hL : R.Le (R.ofQ 0) L)
    (hx : R.Le x (R.ofQ (invSucc 63) * L)) (hz0 : R.Le (R.ofQ 0) z) (hz : R.Le z (R.ofQ (invSucc 127)))
    (he : R.Le e (R.ofQ (invSucc 255) * q)) :
    R.Le (R.ofQ (invSucc 31) * (q * L))
      (R.ofQ (invSucc 3) * κ * (R.ofQ (invSucc 3) * L + -x) + -((e + R.ofQ (invSucc 1) * κ * z) * L)) := by
  have hκ0 : R.Le (R.ofQ 0) κ := R.le_trans hq0 hqκ
  -- `¼κ(¼L − x) ≥ ¼κ(¼L − L/64)`
  have a1 : R.Le (R.ofQ (invSucc 3) * κ * (R.ofQ (invSucc 3) * L + -(R.ofQ (invSucc 63) * L)))
      (R.ofQ (invSucc 3) * κ * (R.ofQ (invSucc 3) * L + -x)) :=
    R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) hκ0) (R.add_le_add (R.le_refl _) (R.neg_le_neg hx))
  -- `(e + ½κz)L ≤ (q/256 + κ/256)L`
  have a2 : R.Le ((e + R.ofQ (invSucc 1) * κ * z) * L) ((R.ofQ (invSucc 255) * q + R.ofQ (invSucc 1) * κ * R.ofQ (invSucc 127)) * L) :=
    R.mul_le_mul_nonneg (R.add_le_add he (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hκ0) hz)) hL
  have a3 := R.add_le_add a1 (R.neg_le_neg a2)
  refine R.le_trans ?_ a3
  -- the remaining comparison is `qL/32 ≤ (14/256)κL − (1/256)qL`, from `qL ≤ κL`
  have hqL : R.Le (q * L) (κ * L) := R.mul_le_mul_nonneg hqκ hL
  have e1 : R.Eqv (R.ofQ (invSucc 3) * κ * (R.ofQ (invSucc 3) * L + -(R.ofQ (invSucc 63) * L)) +
      -((R.ofQ (invSucc 255) * q + R.ofQ (invSucc 1) * κ * R.ofQ (invSucc 127)) * L))
      (R.ofQ ⟨14, 256, by decide⟩ * (κ * L) + -(R.ofQ (invSucc 255) * (q * L))) :=
    RE.eqv [κ, q, L] (e1 := .add (.mul (.mul (.const (invSucc 3)) (.var 0)) (.add (.mul (.const (invSucc 3)) (.var 2))
        (.neg (.mul (.const (invSucc 63)) (.var 2)))))
      (.neg (.mul (.add (.mul (.const (invSucc 255)) (.var 1)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const (invSucc 127))))
        (.var 2))))
      (e2 := .add (.mul (.const ⟨14, 256, by decide⟩) (.mul (.var 0) (.var 2))) (.neg (.mul (.const (invSucc 255)) (.mul (.var 1) (.var 2)))))
      fun v => by qrprN
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e1))
  refine R.le_trans ?_ (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (by decide)) hqL) (R.le_refl _))
  have hqL0 : R.Le (R.ofQ 0) (q * L) := R.mul_nonneg hq0 hL
  refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (show Q.Le (invSucc 31) ⟨13, 256, by decide⟩ by decide)) hqL0) ?_
  exact R.le_of_eqv (RE.eqv [q * L] (e1 := .mul (.const ⟨13, 256, by decide⟩) (.var 0))
    (e2 := .add (.mul (.const ⟨14, 256, by decide⟩) (.var 0)) (.neg (.mul (.const (invSucc 255)) (.var 0))))
    fun v => by qrprN)

/-! ## Dyadic comparisons -/

theorem q2i_eq (n : Nat) : Q.Eqv (q2i n) ⟨1, 2 ^ n, Nat.two_pow_pos n⟩ := by
  unfold q2i Q.Eqv invSucc; simp only; rw [two_pow_sub_one_add]

theorem mq_q2i_le {A B C : Nat} (h : A * 2 ^ C ≤ 2 ^ B) : Q.Le (mq A * q2i B) (q2i C) := by
  refine Q.le_trans (Q.le_of_eqv (Q.mul_respects (Q.eqv_refl _) (q2i_eq B))) (Q.le_trans ?_ (Q.le_of_eqv (Q.eqv_symm (q2i_eq C))))
  unfold Q.Le mq ofInt; simp only [mul_num, mul_den]
  have hZ := Int.ofNat_le.mpr h; push_cast at hZ ⊢; simp only [Int.mul_one, Int.one_mul]; exact hZ

theorem q2i_mul (a b : Nat) : Q.Eqv (q2i a * q2i b) (q2i (a + b)) := by
  refine Q.eqv_trans (Q.mul_respects (q2i_eq a) (q2i_eq b)) (Q.eqv_trans ?_ (Q.eqv_symm (q2i_eq (a + b))))
  unfold Q.Eqv; simp only [mul_num, mul_den]; rw [Nat.pow_add]; push_cast; iring

theorem q2i_half (k : Nat) : Q.Eqv (q2i (k + 1) + q2i (k + 1)) (q2i k) := by
  refine Q.eqv_trans (Q.add_respects (q2i_eq _) (q2i_eq _)) (Q.eqv_trans ?_ (Q.eqv_symm (q2i_eq k)))
  unfold Q.Eqv; simp only [add_num, add_den]; rw [Nat.pow_succ]; push_cast; iring

theorem q2i_anti {a b : Nat} (h : a ≤ b) : Q.Le (q2i b) (q2i a) := by
  unfold q2i; exact invSucc_anti (by have := Nat.pow_le_pow_right (show 0 < 2 by decide) h; omega)

theorem q2i_nn (n : Nat) : Q.Le 0 (q2i n) := invSucc_nonneg _

/-- `R`-form: `A·2^{−B} ≤ 2^{−C}`. -/
theorem rq2i_le {A B C : Nat} (h : A * 2 ^ C ≤ 2 ^ B) : R.Le (R.ofQ (mq A) * R.ofQ (q2i B)) (R.ofQ (q2i C)) :=
  R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (mq_q2i_le h))

/-! ## The first-moment error on the schedule -/

section S
variable {a r : Nat} (ha : 1 ≤ a) (hr : 1 ≤ r) (hs : 15 * r ≤ schS a r)

include ha hr hs in
/-- **`64√(N₀+1)(N+1) ≤ Λ/64`.** -/
theorem schX_le : R.Le (R.ofQ (mq 64) * (R.rpowNeg (-R.ofQ (invSucc 1)) (schN0 a r) * R.ofQ (mq (schN a r + 1))))
    (R.ofQ (invSucc 63) * R.ofQ (mq (schΛ a r))) := by
  have hi := schI_pos ha hr
  have hi45 : 45 ≤ schI a r := by unfold schI; omega
  have hsq : schN0 a r + 1 ≤ 2 ^ (36 * schI a r) * 2 ^ (36 * schI a r) := by
    have hM := two_pow_sub_one_add (36 * schI a r)
    have hM1 : 1 ≤ schMz a r := by
      have := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ 36 * schI a r by omega))
      unfold schMz; omega
    have e : schMz a r * schMz a r + 2 * schMz a r + 1 = 2 ^ (36 * schI a r) * 2 ^ (36 * schI a r) := by
      unfold schMz
      generalize 2 ^ (36 * schI a r) = X at hM ⊢
      obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; iring
    unfold schN0; have := Nat.mul_pos hM1 hM1; omega
  have hr2 := sqrt_le_mq (Nat.one_le_two_pow) hsq
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 64)) (R.mul_le_mul_nonneg hr2 (R.ofQ_le (ofInt_nonneg _)))) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (mq_mulR _ _)) (mq_mulR _ _))) ?_
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))
  rw [schN_succ]
  have hN : 64 * (64 * (2 ^ (36 * schI a r) * 2 ^ schI a r)) ≤ schΛ a r := by
    unfold schΛ
    rw [← Nat.pow_add]
    calc 64 * (64 * 2 ^ (36 * schI a r + schI a r)) = 2 ^ (36 * schI a r + schI a r + 12) := by
          rw [Nat.pow_add 2 _ 12]; iring
      _ ≤ 2 ^ (40 * schI a r - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  have hZ := Int.ofNat_le.mpr hN; push_cast at hZ ⊢; omega

end S

theorem qmul3 (a b c : Nat) (q : Q) : Q.Eqv (mq a * mq b * (mq c * q)) (mq (a * b * c) * q) := by
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem qmul2 (a b : Nat) (q : Q) : Q.Eqv (mq a * (mq b * q)) (mq (a * b) * q) := by
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring


theorem eB1_le : eB 1 ≤ 8 := by decide

/-- `emC(S) ≤ 2^{14}S⁷` for `S ≥ 2`. -/
theorem emC_le {S : Nat} (hS : 2 ≤ S) : emC S ≤ 2 ^ 14 * S ^ 7 := by
  unfold emC emCB
  have hP : S ≤ S * S := Nat.le_mul_of_pos_left S (by omega)
  have hP2 : 2 ≤ S * S := Nat.le_trans hS hP
  have h1 : (S + 1) + (S * (S + 1) + S * (S + 1)) + 1 ≤ 8 * (S * S) := by
    rw [Nat.mul_succ]; generalize S * S = P at hP hP2 ⊢; omega
  have h2 : (S + 2) ^ 5 ≤ (2 * S) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  calc 5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * eB 1) * (S + 2) ^ 5
      ≤ 5 * (8 * (S * S) * 8) * (2 * S) ^ 5 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 eB1_le)) h2
    _ = 10240 * S ^ 7 := by iring
    _ ≤ 2 ^ 14 * S ^ 7 := Nat.mul_le_mul_right _ (by decide)

theorem q2i_prod5 (E a1 a2 a3 a4 : Nat) :
    Q.Eqv (mq 2 * q2i a1 * (mq E * (q2i a2 * (q2i a3 * q2i a3 * q2i a4)))) (mq (2 * E) * q2i (a1 + a2 + a3 + a3 + a4)) := by
  refine Q.eqv_trans (Q.mul_respects (Q.mul_respects (Q.eqv_refl _) (q2i_eq _)) (Q.mul_respects (Q.eqv_refl _)
    (Q.mul_respects (q2i_eq _) (Q.mul_respects (Q.mul_respects (q2i_eq _) (q2i_eq _)) (q2i_eq _)))))
    (Q.eqv_trans ?_ (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm (q2i_eq _))))
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; simp only [Int.pow_add]; iring

section Z
variable {a r : Nat} (ha : 1 ≤ a) (hr : 1 ≤ r) (hs : 15 * r ≤ schS a r)

include ha hr in
theorem schN0_succ : schN0 a r + 1 = 2 ^ (72 * schI a r) - 1 := by
  have hM := two_pow_sub_one_add (36 * schI a r)
  have hi := schI_pos ha hr
  have hM1 : 1 ≤ schMz a r := by
    have := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ 36 * schI a r by omega))
    unfold schMz; omega
  have e : schMz a r * schMz a r + 2 * schMz a r + 1 = 2 ^ (72 * schI a r) := by
    rw [show 72 * schI a r = 36 * schI a r + 36 * schI a r by iring, Nat.pow_add]
    unfold schMz
    generalize 2 ^ (36 * schI a r) = X at hM ⊢
    obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; iring
  unfold schN0; have := Nat.mul_pos hM1 hM1; omega

include ha hr hs in
/-- **`B_φ·zhE ≤ 1/128`** on the schedule. -/
theorem schZ_le : R.Le (R.ofQ (mq (2 * (schN a r + 1))) * R.ofQ (mq (2 * (schN a r + 1))) *
    zhE (schTl a r) (schT a r) (schN0 a r) (schMz a r)) (R.ofQ (invSucc 127)) := by
  have hi := schI_pos ha hr
  have hi45 : 45 ≤ schI a r := by unfold schI; omega
  iset i := schI a r with hid
  have hN0 : schN0 a r + 1 = 2 ^ (72 * i) - 1 := schN0_succ ha hr
  have hTl : schTl a r = 2 ^ (40 * i - 1) - 1 := rfl
  have hMz : schMz a r + 1 = 2 ^ (36 * i) := two_pow_sub_one_add _
  have hpow : ∀ x y : Nat, x ≤ y → 2 ^ x ≤ 2 ^ y := fun x y h => Nat.pow_le_pow_right (by decide) h
  -- the four terms, each `≤ 2^{−(2i+11)}`
  have t1 : Q.Le (mq 2 * mq (schMz a r + 1) * (mq 2 * invSucc (schTl a r))) (q2i (2 * i + 11)) := by
    refine Q.le_trans (Q.le_of_eqv (qmul3 _ _ _ _)) (mq_q2i_le ?_)
    rw [hMz]
    calc 2 * 2 ^ (36 * i) * 2 * 2 ^ (2 * i + 11) = 2 ^ (36 * i + (2 * i + 11) + 2) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
      _ ≤ 2 ^ (40 * i - 1) := hpow _ _ (by omega)
  have t2 : Q.Le (mq 2 * invSucc (schMz a r)) (q2i (2 * i + 11)) := by
    refine mq_q2i_le ?_
    calc 2 * 2 ^ (2 * i + 11) = 2 ^ (2 * i + 11 + 1) := by rw [Nat.pow_succ]; iring
      _ ≤ 2 ^ (36 * i) := hpow _ _ (by omega)
  have t3 : Q.Le (mq (schT a r + 1) * (mq 2 * invSucc (schN0 a r + 1))) (q2i (2 * i + 11)) := by
    have e : invSucc (schN0 a r + 1) = q2i (72 * i) := by unfold q2i; rw [hN0]
    rw [e]; refine Q.le_trans (Q.le_of_eqv (qmul2 _ _ _)) (mq_q2i_le ?_)
    rw [schT_succ]
    calc 2 ^ (40 * i) * 2 * 2 ^ (2 * i + 11) = 2 ^ (40 * i + 1 + (2 * i + 11)) := by simp only [Nat.pow_add, Nat.pow_succ]
      _ ≤ 2 ^ (72 * i) := hpow _ _ (by omega)
  have t4 : R.Le (R.ofQ (mq 2 * invSucc (schTl a r)) * (R.ofQ (mq (2 * emC (schT a r + 1))) * (R.ofQ (invSucc (schMz a r)) *
      R.ofQ (invSucc (schN0 a r + 1) * invSucc (schN0 a r + 1) * invSucc (schN0 a r))))) (R.ofQ (q2i (2 * i + 11))) := by
    have e : invSucc (schN0 a r + 1) = q2i (72 * i) := by unfold q2i; rw [hN0]
    have hN0' : Q.Le (invSucc (schN0 a r)) (q2i (72 * i - 1)) := by
      unfold q2i; refine invSucc_anti ?_
      have h1 : 2 ^ (72 * i) = 2 ^ (72 * i - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      have h2 := Nat.one_le_two_pow (n := 72 * i - 1)
      omega
    have hT1' : schT a r + 1 = 2 ^ (40 * i) := schT_succ a r
    have hS : 2 ≤ 2 ^ (40 * i) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (hpow _ _ (by omega))
    have hE : emC (2 ^ (40 * i)) ≤ 2 ^ 14 * (2 ^ (40 * i)) ^ 7 := emC_le hS
    have hE' : 2 * (2 * emC (schT a r + 1)) ≤ 2 ^ (280 * i + 16) := by
      rw [hT1']
      calc 2 * (2 * emC (2 ^ (40 * i))) ≤ 2 * (2 * (2 ^ 14 * (2 ^ (40 * i)) ^ 7)) := by omega
        _ = 2 ^ (280 * i + 16) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
    -- the rational bound
    have hq : Q.Le (mq 2 * invSucc (schTl a r) * (mq (2 * emC (schT a r + 1)) * (invSucc (schMz a r) *
        (invSucc (schN0 a r + 1) * invSucc (schN0 a r + 1) * invSucc (schN0 a r))))) (q2i (2 * i + 11)) := by
      rw [e]
      have m : Q.Le (mq 2 * q2i (40 * i - 1) * (mq (2 * emC (schT a r + 1)) * (q2i (36 * i) *
          (q2i (72 * i) * q2i (72 * i) * invSucc (schN0 a r)))))
          (mq 2 * q2i (40 * i - 1) * (mq (2 * emC (schT a r + 1)) * (q2i (36 * i) *
          (q2i (72 * i) * q2i (72 * i) * q2i (72 * i - 1))))) :=
        Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg _) (q2i_nn _)) (Q.le_refl _)
          (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (q2i_nn _) (Q.mul_nonneg (Q.mul_nonneg (q2i_nn _) (q2i_nn _))
            (invSucc_nonneg _)))) (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (Q.mul_nonneg (q2i_nn _)
              (Q.mul_nonneg (Q.mul_nonneg (q2i_nn _) (q2i_nn _)) (invSucc_nonneg _))) (Q.mul_le_mul (q2i_nn _) (Q.le_refl _)
                (Q.mul_nonneg (Q.mul_nonneg (q2i_nn _) (q2i_nn _)) (invSucc_nonneg _)) (Q.mul_le_mul
                  (Q.mul_nonneg (q2i_nn _) (q2i_nn _)) (Q.le_refl _) (invSucc_nonneg _) hN0')))
      refine Q.le_trans m (Q.le_trans (Q.le_of_eqv (q2i_prod5 _ _ _ _ _)) (mq_q2i_le ?_))
      calc 2 * (2 * emC (schT a r + 1)) * 2 ^ (2 * i + 11) ≤ 2 ^ (280 * i + 16) * 2 ^ (2 * i + 11) :=
            Nat.mul_le_mul_right _ hE'
        _ = 2 ^ (280 * i + 16 + (2 * i + 11)) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ (40 * i - 1 + 36 * i + 72 * i + 72 * i + (72 * i - 1)) := hpow _ _ (by omega)
    refine R.le_trans (R.le_of_eqv ?_) (R.ofQ_le hq)
    exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (ofQ_mulE _ _))
      (ofQ_mulE _ _))) (ofQ_mulE _ _)
  -- the sum and the factor `(2(N+1))²`
  have hz : R.Le (zhE (schTl a r) (schT a r) (schN0 a r) (schMz a r)) (R.ofQ (q2i (2 * i + 9))) := by
    refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add (R.ofQ_le t1) (R.ofQ_le t2)) (R.ofQ_le t3)) t4) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.add_respects (R.add_respects R.ofQ_add (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_trans
      (R.add_respects R.ofQ_add (R.eqv_refl _)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_)))
    have h1 := q2i_half (2 * i + 10)
    have h2 := q2i_half (2 * i + 9)
    exact Q.eqv_trans (Q.eqv_trans (by unfold Q.Eqv; simp only [add_num, add_den]; push_cast; iring) (Q.add_respects h1 h1)) h2
  have hNq : schN a r + 1 = 2 ^ i := schN_succ a r
  have hq7 : Q.Le (mq ((2 * (schN a r + 1)) * (2 * (schN a r + 1))) * q2i (2 * i + 9)) (invSucc 127) := by
    refine mq_q2i_le (C := 7) ?_
    rw [hNq]
    calc 2 * 2 ^ i * (2 * 2 ^ i) * 2 ^ 7 = 2 ^ (2 * i + 9) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
      _ ≤ 2 ^ (2 * i + 9) := Nat.le_refl _
  refine R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg _) hz) (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le hq7))
  exact R.eqv_trans (R.mul_respects (mq_mulR _ _) (R.eqv_refl _)) (ofQ_mulE _ _)

end Z

/-! ## The pointwise errors on the schedule -/

/-- The collapse of the bound of `ptE1_le` into one rational, regrouped. -/
theorem pt1_collapse (n b D c Dt : Nat) (q q'' : Q) :
    R.Eqv (R.ofQ (mq n) * (R.ofQ (mq n) * (R.ofQ (mq 1) *
        (R.ofQ (mq 4) * ((R.ofQ (mq 2) * (R.ofQ (mq b) * R.ofQ q)) * R.ofQ (mq D)) +
          R.ofQ (mq 4) * ((R.ofQ (mq 2) * (R.ofQ (mq b) * R.ofQ q)) * R.ofQ (mq c))))) +
        R.ofQ (mq 4) * ((R.ofQ (mq 2) * (R.ofQ (mq n) * (R.ofQ (mq n) * (R.ofQ (mq 1) *
          (R.ofQ (mq b) * R.ofQ q''))))) * R.ofQ (mq Dt)))
      (R.ofQ (mq (n * n * (8 * b * (D + c))) * q + mq (8 * (n * n * b) * Dt) * q'')) := by
  refine R.eqv_trans (RE.eqv [] (e1 := .add (.mul (.const (mq n)) (.mul (.const (mq n)) (.mul (.const (mq 1))
      (.add (.mul (.const (mq 4)) (.mul (.mul (.const (mq 2)) (.mul (.const (mq b)) (.const q))) (.const (mq D))))
        (.mul (.const (mq 4)) (.mul (.mul (.const (mq 2)) (.mul (.const (mq b)) (.const q))) (.const (mq c))))))))
      (.mul (.const (mq 4)) (.mul (.mul (.const (mq 2)) (.mul (.const (mq n)) (.mul (.const (mq n)) (.mul (.const (mq 1))
        (.mul (.const (mq b)) (.const q'')))))) (.const (mq Dt)))))
      (e2 := .const (mq n * (mq n * (mq 1 * (mq 4 * ((mq 2 * (mq b * q)) * mq D) + mq 4 * ((mq 2 * (mq b * q)) * mq c)))) +
        mq 4 * ((mq 2 * (mq n * (mq n * (mq 1 * (mq b * q''))))) * mq Dt))) fun _ => Q.eqv_refl _) (R.ofQ_eqv ?_)
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- The collapse of the bound of `ptE2_le` (times `B_φ·E_m`) into one rational. -/
theorem pt2_collapse (B b E5 c : Nat) (q : Q) :
    R.Eqv (R.ofQ (mq B) * R.ofQ (mq B) * R.ofQ (mq E5) *
      (((R.ofQ (mq b) * R.ofQ q * (R.ofQ (mq 2) * R.ofQ (mq E5))) * R.ofQ 2 +
          (R.ofQ (mq b) * R.ofQ q * (R.ofQ (mq 2) * R.ofQ (mq E5))) * R.ofQ 2) +
        ((R.ofQ (mq b) * R.ofQ q * (R.ofQ (mq 2) * R.ofQ (mq E5))) * R.ofQ 2 +
          (R.ofQ (mq b) * R.ofQ q * (R.ofQ (mq 2) * R.ofQ (mq E5))) * R.ofQ 2) +
        (((R.ofQ (mq 2) * (R.ofQ (mq c) * R.ofQ q)) * R.ofQ (mq (0 + 2))) +
          ((R.ofQ (mq 2) * (R.ofQ (mq c) * R.ofQ q)) * R.ofQ (mq (0 + 2))))))
      (R.ofQ (mq (B * B * E5 * (16 * b * E5 + 8 * c)) * q)) := by
  refine R.eqv_trans (RE.eqv [] (e1 := .mul (.mul (.mul (.const (mq B)) (.const (mq B))) (.const (mq E5)))
      (.add (.add (.add (.mul (.mul (.mul (.const (mq b)) (.const q)) (.mul (.const (mq 2)) (.const (mq E5)))) (.const 2))
          (.mul (.mul (.mul (.const (mq b)) (.const q)) (.mul (.const (mq 2)) (.const (mq E5)))) (.const 2)))
        (.add (.mul (.mul (.mul (.const (mq b)) (.const q)) (.mul (.const (mq 2)) (.const (mq E5)))) (.const 2))
          (.mul (.mul (.mul (.const (mq b)) (.const q)) (.mul (.const (mq 2)) (.const (mq E5)))) (.const 2))))
        (.add (.mul (.mul (.const (mq 2)) (.mul (.const (mq c)) (.const q))) (.const (mq (0 + 2))))
          (.mul (.mul (.const (mq 2)) (.mul (.const (mq c)) (.const q))) (.const (mq (0 + 2)))))))
      (e2 := .const (mq B * mq B * mq E5 * (((mq b * q * (mq 2 * mq E5)) * 2 + (mq b * q * (mq 2 * mq E5)) * 2) +
        ((mq b * q * (mq 2 * mq E5)) * 2 + (mq b * q * (mq 2 * mq E5)) * 2) +
        (((mq 2 * (mq c * q)) * mq (0 + 2)) + ((mq 2 * (mq c * q)) * mq (0 + 2)))))) fun _ => Q.eqv_refl _) (R.ofQ_eqv ?_)
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl]; push_cast; iring

theorem selLinPow (i c m : Nat) (h : c ≤ 2 ^ m) : c * (i + 1) ≤ 2 ^ (m + i) := by
  rw [Nat.pow_add]; exact Nat.mul_le_mul h (Nat.lt_two_pow_self)

section E
variable {a r : Nat} (ha : 1 ≤ a) (hr : 1 ≤ r) (hs : 15 * r ≤ schS a r)

include ha hr in
theorem schbHD_le : bHD (schA' a r 0 + 1) (schC0 a r) ≤ 2 ^ (80 * schI a r + 11) := by
  have hX : schC0 a r + 1 = 2 ^ (40 * schI a r + 4) := schC0_succ ha hr
  have hX4 : 4 ≤ 2 ^ (40 * schI a r + 4) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  unfold bHD bPs0
  rw [hX]
  have e : 2 ^ (80 * schI a r + 11) = 8 * (2 ^ (40 * schI a r + 4) * 2 ^ (40 * schI a r + 4)) := by
    simp only [Nat.pow_add, Nat.pow_mul']; iring
  rw [e]
  generalize 2 ^ (40 * schI a r + 4) = X at hX4 ⊢
  have h1 : 12 * X + 1 ≤ 4 * (X * X) := by
    have : 4 * X ≤ X * X := Nat.mul_le_mul_right X hX4
    omega
  have e2 : 1 + 2 * (X * (X * (0 + 2) + 2 + 4)) = 4 * (X * X) + 12 * X + 1 := by iring
  rw [e2]; generalize X * X = P at h1 ⊢; omega

include ha hr hs in
/-- **The pointwise errors on the schedule** (with `V = 0`): `ptE1 + B_φE_m·ptE2 ≤ 2^{−100i}`. -/
theorem schE_le {p : Q} (hyq0 : Q.Le 0 (schyq p a r)) (hy2 : Q.Le (schyq p a r) 2) :
    R.Le (ptE1 (schA' a r 0 + 1) (schC0 a r) (schU a r 0) (schD a r) (schRb a r) (schc0 a r) (schDt a r 0)
        (cMol (betaM (invSucc (schmη a r)) (schN a r))) (schN a r) +
      R.ofQ (mq (2 * (schN a r + 1))) * R.ofQ (mq (2 * (schN a r + 1))) * R.exp (R.ofQ (mq (schT a r))) *
        ptE2 (schA' a r 0 + 1) (schC0 a r) (schT a r) (schU a r 0) (schyq p a r))
      (R.ofQ (q2i (100 * schI a r))) := by
  have hi := schI_pos ha hr
  have hi45 : 45 ≤ schI a r := by unfold schI; omega
  iset i := schI a r with hid
  have hpow : ∀ x y : Nat, x ≤ y → 2 ^ x ≤ 2 ^ y := fun x y h => Nat.pow_le_pow_right (by decide) h
  have hT1 : schT a r + 1 = 2 ^ (40 * i) := schT_succ a r
  have hTbig : 4096 * i + 200 ≤ schT a r := by
    have h1 := selLinPow i 4096 12 (by decide)
    have h2 : 2 ^ (12 + i) ≤ 2 ^ (40 * i) := hpow _ _ (by omega)
    omega
  have hu : schU a r 0 + 1 = 4 * schu a r 0 := by unfold schU schu; omega
  have a17 : 17 ≤ 80 * i + 15 := by omega
  have hsb := sch_bd ha hr hs
  rw [← hid] at hsb
  have a182 : 182 * i + 20 + 5 * schT a r ≤ schu a r 0 := by have := hsb.2.2.1; unfold schu; omega
  have hE1 : R.Le (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (schU a r 0 + 1))))) (R.ofQ (q2i (schu a r 0))) := by
    rw [hu]; exact exp_quarter_le _
  have hu2 : schU a r 0 + 1 + schD a r - (schRb a r + 1) - schRb a r = 4 * schu a r 0 := by
    rw [hu]; unfold schD; omega
  have hE2 : R.Le (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (schU a r 0 + 1 + schD a r - (schRb a r + 1) - schRb a r)))))
      (R.ofQ (q2i (schu a r 0))) := by rw [hu2]; exact exp_quarter_le _
  have hE3 : R.Le (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (schc0 a r))))) (R.ofQ (q2i (244 * i - 1))) := by
    obtain ⟨k, hk, hk2⟩ : ∃ k, schc0 a r = 4 * k ∧ 244 * i - 1 ≤ k := by
      have h1 := hsb.2.2.1
      unfold schc0 schS' schRb at *
      rw [← hid]
      generalize r * 2 ^ schA a r = X at *
      exact ⟨1536 * X - 12 * i - 1, by omega, by omega⟩
    rw [hk]; exact R.le_trans (exp_quarter_le k) (R.ofQ_le (q2i_anti hk2))
  have h1 := ptE1_le (A := schA' a r 0 + 1) (C0 := schC0 a r) (Dt := schDt a r 0) (invSucc_nonneg (schmη a r)) (N := schN a r)
    hE1 hE2 hE3
  have h2 := ptE2_le (A := schA' a r 0 + 1) (C0 := schC0 a r) (T := schT a r) hyq0 hy2 hE1
  have hEm := exp_nat_le (schT a r)
  have hB0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * (schN a r + 1))) * R.ofQ (mq (2 * (schN a r + 1)))) := R.mul_self_nonneg _
  have h2' := rmul_le2 (R.mul_le_mul_left' hB0 hEm) h2 (R.mul_nonneg hB0 (R.ofQ_le (ofInt_nonneg _))) (ptE2_nonneg _ _ _ _ _)
  have hc1 := pt1_collapse (schN a r + 1) (2 * bHD (schA' a r 0 + 1) (schC0 a r)) (schD a r) (schRb a r + 1) (schDt a r 0)
    (q2i (schu a r 0)) (q2i (244 * i - 1))
  have hc2 := pt2_collapse (2 * (schN a r + 1)) (bHD (schA' a r 0 + 1) (schC0 a r)) (eN1 ^ schT a r) (9 * (256 * E1))
    (q2i (schu a r 0))
  -- the three rational terms
  have hN : schN a r + 1 = 2 ^ i := schN_succ a r
  have hb := schbHD_le ha hr
  have hE5 : eN1 ^ schT a r * eN1 ^ schT a r ≤ 2 ^ (5 * schT a r) := by
    rw [← Nat.mul_pow, Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have hE51 : 1 ≤ eN1 ^ schT a r := Nat.one_le_pow _ _ (by decide)
  have q1 : Q.Le (mq ((schN a r + 1) * (schN a r + 1) * (8 * (2 * bHD (schA' a r 0 + 1) (schC0 a r)) * (schD a r + (schRb a r + 1)))) *
      q2i (schu a r 0)) (q2i (100 * i + 2)) := by
    refine mq_q2i_le ?_
    rw [hN]
    have hDc : schD a r + (schRb a r + 1) ≤ 2 ^ (8 * i) := by
      have h1 := selLinPow i 144 8 (by decide)
      have h2 : 2 ^ (8 + i) ≤ 2 ^ (8 * i) := hpow _ _ (by omega)
      unfold schD schRb; omega
    calc 2 ^ i * 2 ^ i * (8 * (2 * bHD (schA' a r 0 + 1) (schC0 a r)) * (schD a r + (schRb a r + 1))) * 2 ^ (100 * i + 2)
        ≤ 2 ^ i * 2 ^ i * (8 * (2 * 2 ^ (80 * i + 11)) * 2 ^ (8 * i)) * 2 ^ (100 * i + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)) hDc))
      _ = 2 ^ (190 * i + 17) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
      _ ≤ 2 ^ schu a r 0 := hpow _ _ (by unfold schu; omega)
  have q2 : Q.Le (mq (8 * ((schN a r + 1) * (schN a r + 1) * (2 * bHD (schA' a r 0 + 1) (schC0 a r))) * schDt a r 0) *
      q2i (244 * i - 1)) (q2i (100 * i + 2)) := by
    refine mq_q2i_le ?_
    rw [hN]
    have hDt : schDt a r 0 ≤ 2 ^ (40 * i + 5) := by
      have := hsb.2.2.2.1
      unfold schDt; rw [hu]; unfold schu schD schRb
      have : 2 ^ (40 * i + 5) = 32 * 2 ^ (40 * i) := by rw [Nat.pow_add]; iring
      have h3 : 4096 * i + 200 ≤ 2 ^ (40 * i) := by omega
      omega
    calc 8 * (2 ^ i * 2 ^ i * (2 * bHD (schA' a r 0 + 1) (schC0 a r))) * schDt a r 0 * 2 ^ (100 * i + 2)
        ≤ 8 * (2 ^ i * 2 ^ i * (2 * 2 ^ (80 * i + 11))) * 2 ^ (40 * i + 5) * 2 ^ (100 * i + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb))) hDt)
      _ = 2 ^ (222 * i + 22) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
      _ ≤ 2 ^ (244 * i - 1) := hpow _ _ (by omega)
  have q3 : Q.Le (mq (2 * (schN a r + 1) * (2 * (schN a r + 1)) * eN1 ^ schT a r *
      (16 * bHD (schA' a r 0 + 1) (schC0 a r) * eN1 ^ schT a r + 8 * (9 * (256 * E1)))) * q2i (schu a r 0)) (q2i (100 * i + 2)) := by
    refine mq_q2i_le ?_
    rw [hN]
    have hc : 8 * (9 * (256 * E1)) ≤ 2 ^ 17 * eN1 ^ schT a r := by
      have : 8 * (9 * (256 * E1)) ≤ 2 ^ 17 := by decide
      exact Nat.le_trans this (Nat.le_mul_of_pos_right _ hE51)
    have hin : 16 * bHD (schA' a r 0 + 1) (schC0 a r) * eN1 ^ schT a r + 8 * (9 * (256 * E1)) ≤
        2 ^ (80 * i + 16) * eN1 ^ schT a r := by
      have h4 : 16 * bHD (schA' a r 0 + 1) (schC0 a r) ≤ 2 ^ (80 * i + 15) := by
        calc 16 * bHD (schA' a r 0 + 1) (schC0 a r) ≤ 16 * 2 ^ (80 * i + 11) := Nat.mul_le_mul_left _ hb
          _ = 2 ^ (80 * i + 15) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
      have h5 : 2 ^ 17 ≤ 2 ^ (80 * i + 15) := hpow 17 (80 * i + 15) a17
      have e : 2 ^ (80 * i + 16) = 2 ^ (80 * i + 15) + 2 ^ (80 * i + 15) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
      rw [e, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ h4) (Nat.le_trans hc (Nat.mul_le_mul_right _ h5))
    calc 2 * 2 ^ i * (2 * 2 ^ i) * eN1 ^ schT a r * (16 * bHD (schA' a r 0 + 1) (schC0 a r) * eN1 ^ schT a r +
          8 * (9 * (256 * E1))) * 2 ^ (100 * i + 2)
        ≤ 2 * 2 ^ i * (2 * 2 ^ i) * eN1 ^ schT a r * (2 ^ (80 * i + 16) * eN1 ^ schT a r) * 2 ^ (100 * i + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hin)
      _ = (2 * 2 ^ i * (2 * 2 ^ i) * 2 ^ (80 * i + 16) * 2 ^ (100 * i + 2)) * (eN1 ^ schT a r * eN1 ^ schT a r) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
      _ ≤ (2 * 2 ^ i * (2 * 2 ^ i) * 2 ^ (80 * i + 16) * 2 ^ (100 * i + 2)) * 2 ^ (5 * schT a r) := Nat.mul_le_mul_left _ hE5
      _ = 2 ^ (182 * i + 20 + 5 * schT a r) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
      _ ≤ 2 ^ schu a r 0 := hpow (182 * i + 20 + 5 * schT a r) (schu a r 0) a182
  -- the sum
  have hsum : Q.Le (mq ((schN a r + 1) * (schN a r + 1) * (8 * (2 * bHD (schA' a r 0 + 1) (schC0 a r)) * (schD a r + (schRb a r + 1)))) *
      q2i (schu a r 0) + mq (8 * ((schN a r + 1) * (schN a r + 1) * (2 * bHD (schA' a r 0 + 1) (schC0 a r))) * schDt a r 0) *
      q2i (244 * i - 1) + mq (2 * (schN a r + 1) * (2 * (schN a r + 1)) * eN1 ^ schT a r *
      (16 * bHD (schA' a r 0 + 1) (schC0 a r) * eN1 ^ schT a r + 8 * (9 * (256 * E1)))) * q2i (schu a r 0)) (q2i (100 * i)) := by
    refine Q.le_trans (Q.add_le_add (Q.add_le_add q1 q2) q3) ?_
    have h1 := q2i_half (100 * i + 1)
    have h2 := q2i_half (100 * i)
    refine Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans (Q.le_add_of_nonneg_right (q2i_nn (100 * i + 2))) (Q.le_refl _))) ?_
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_of_eqv h2)
    refine Q.eqv_trans ?_ (Q.add_respects h1 h1)
    first | (unfold Q.Eqv; simp only [add_num, add_den]; push_cast; iring) | (unfold Q.Eqv; simp only [add_num, add_den])
  have t1 := R.le_trans h1 (R.le_of_eqv hc1)
  have t2 := R.le_trans h2' (R.le_of_eqv hc2)
  exact R.le_trans (R.add_le_add t1 t2) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le hsum))

end E


/-- The main-term constant as a real: `q₀ = G^{−1}·2^{−10i}·½`, `G = kapG`. -/
abbrev schq0 (i : Nat) : R :=
  R.ofQ (invSucc (kapG - 1)) * (R.ofQ (q2i (10 * i)) * R.ofQ (invSucc 1))

theorem schq0_nn (i : Nat) : R.Le (R.ofQ 0) (schq0 i) :=
  R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.mul_nonneg (R.ofQ_le (q2i_nn _)) (R.ofQ_le (invSucc_nonneg _)))

/-- `2^{−100i} ≤ (1/G)2^{−10i}/512` when `G ≤ 2^{80i}` (generic in `G`, so the kernel never sees `6^{n_G}`). -/
theorem q2i_le_qG {G i : Nat} (hG1 : 1 ≤ G) (hG : G ≤ 2 ^ (80 * i)) (hi : 1 ≤ i) :
    R.Le (R.ofQ (q2i (100 * i))) (R.ofQ (invSucc 255) * (R.ofQ (invSucc (G - 1)) * (R.ofQ (q2i (10 * i)) * R.ofQ (invSucc 1)))) := by
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (ofQ_mulE _ _)) (ofQ_mulE _ _))) (ofQ_mulE _ _))))
  refine Q.le_trans (Q.le_of_eqv (q2i_eq _)) (Q.le_trans ?_ (Q.le_of_eqv (Q.eqv_symm (Q.mul_respects (Q.eqv_refl _)
    (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (q2i_eq _) (Q.eqv_refl _)))))))
  have e : G - 1 + 1 = G := by omega
  unfold Q.Le invSucc; simp only [mul_num, mul_den]; rw [e]
  have h : 256 * (G * (2 ^ (10 * i) * 2)) ≤ 2 ^ (100 * i) := by
    calc 256 * (G * (2 ^ (10 * i) * 2)) ≤ 256 * (2 ^ (80 * i) * (2 ^ (10 * i) * 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hG)
      _ = 2 ^ (90 * i + 9) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
      _ ≤ 2 ^ (100 * i) := Nat.pow_le_pow_right (by decide) (by omega)
  have hZ := Int.ofNat_le.mpr h
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one, Int.cast_ofNat_Int, Int.one_mul] at hZ ⊢
  calc ((255 : Int) + 1) * ((G : Int) * ((2 : Int) ^ (10 * i) * (1 + 1))) = 256 * (G * (2 ^ (10 * i) * 2)) := by iring
    _ ≤ 2 ^ (100 * i) := hZ

theorem q2i_le_q0 {i : Nat} (hG : kapG ≤ 2 ^ (80 * i)) (hi : 1 ≤ i) :
    R.Le (R.ofQ (q2i (100 * i))) (R.ofQ (invSucc 255) * schq0 i) :=
  q2i_le_qG (by decide) hG hi

section L
variable {a r : Nat} (ha : 1 ≤ a) (hr : 1 ≤ r) (hs : 15 * r ≤ schS a r)

include ha hr hs in
/-- **The main term on the schedule**: `Lo ≥ q₀Λ/32`, with the pointwise errors `E` of `schE_le`. -/
theorem schLo_ge {p : Q} (hyq0 : Q.Le 0 (schyq p a r)) (hy2 : Q.Le (schyq p a r) 2)
    (hG : kapG ≤ 2 ^ (80 * schI a r)) :
    R.Le (R.ofQ (invSucc 31) * (schq0 (schI a r) * R.ofQ (mq (schΛ a r))))
      (selLo (schT a r) (schN0 a r) (schN a r) (schΛ a r)
        (ptE1 (schA' a r 0 + 1) (schC0 a r) (schU a r 0) (schD a r) (schRb a r) (schc0 a r) (schDt a r 0)
            (cMol (betaM (invSucc (schmη a r)) (schN a r))) (schN a r) +
          R.ofQ (mq (2 * (schN a r + 1))) * R.ofQ (mq (2 * (schN a r + 1))) * R.exp (R.ofQ (mq (schT a r))) *
            ptE2 (schA' a r 0 + 1) (schC0 a r) (schT a r) (schU a r 0) (schyq p a r) +
          R.ofQ (invSucc 1) * kap0 (schT a r) * (R.ofQ (mq (2 * (schN a r + 1))) * R.ofQ (mq (2 * (schN a r + 1))) *
            zhE (schTl a r) (schT a r) (schN0 a r) (schMz a r)))) := by
  have hi := schI_pos ha hr
  have hk : R.Le (schq0 (schI a r)) (kap0 (schT a r)) := by
    have h := kap0_pow_ge (10 * schI a r)
    have e : 2 ^ (4 * (10 * schI a r)) - 1 = schT a r := by unfold schT; rw [show 4 * (10 * schI a r) = 40 * schI a r by iring]
    rw [e] at h; exact h
  have hz0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * (schN a r + 1))) * R.ofQ (mq (2 * (schN a r + 1))) *
      zhE (schTl a r) (schT a r) (schN0 a r) (schMz a r)) := R.mul_nonneg (R.mul_self_nonneg _) (zhE_nonneg _ _ _ _)
  exact lo_alg (schq0_nn _) hk (R.ofQ_le (ofInt_nonneg _)) (schX_le ha hr hs) hz0
    (R.le_trans (schZ_le ha hr hs) (R.le_refl _))
    (R.le_trans (schE_le ha hr hs hyq0 hy2) (q2i_le_q0 hG (by omega)))

end L

end Cx

end TDLean.Constructive
