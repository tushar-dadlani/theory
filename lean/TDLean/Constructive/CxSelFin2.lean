/-
  TDLean.Constructive.CxSelFin2 -- **H5c (Selberg): the mean squares on the schedule** (W712).

  On the schedule of W710, every piece of the closed bounds `pKB` (`Pᴷ`) and `q2B` (`Q₂ᴷ`) becomes rational: the
  square root `√(C₀+1) = 2^{20i+2}`, the arithmetic constant `S_b ≤ c_S/(2s+1)` (`cSN`, a natural number), the block
  weights `B ≤ 2^{3i+1}`, `e^{(N₀′+1)/2} ≤ 2^{12i}`, `1 + log(N₁+1) ≤ 2^i`. The dominant term is `√(C₀+1)·S_b`; every
  other term is at most `2^{17i+O(1)}`. Hence **`U_b, V_b ≤ 2^{20i+4}c_S/(2s+1)`**, **`U + V ≤ 2^{20i+14}c_S/(2s+1)`**,
  **`Pᴷ ≤ 2^{20i+9}c_S/((2s+1)r)`** for `2^a ≥ 2^{20}` (`schPK_le`) and **`Q₂ᴷ ≤ 2^{20i+28}c_S`** (`schQ2_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelFin1
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

namespace Cx

/-- The arithmetic constant `c_S` as a natural number. -/
abbrev cSN : Nat := 4 * ((64 * ((eN1 ^ 6 * (4608 * etaB 0 2 + 384)) * (eN1 ^ 6 * (4608 * etaB 0 2 + 384))) * eN1 ^ 3) *
  (64 * ((eN1 ^ 6 * (4608 * etaB 0 2 + 384)) * (eN1 ^ 6 * (4608 * etaB 0 2 + 384))) * eN1 ^ 3)) * eN1 ^ 71

theorem cSq_eq : Q.Eqv cSq (mq cSN) := by
  unfold cSq KSq ESq C13q cSN; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; iring

theorem cSN_pos : 1 ≤ cSN := by
  unfold cSN
  have h1 : 1 ≤ eN1 := by decide
  have h2 : 1 ≤ eN1 ^ 6 * (4608 * etaB 0 2 + 384) := Nat.mul_pos (Nat.pow_pos h1) (by omega)
  have h3 : 1 ≤ 64 * ((eN1 ^ 6 * (4608 * etaB 0 2 + 384)) * (eN1 ^ 6 * (4608 * etaB 0 2 + 384))) * eN1 ^ 3 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos h2 h2)) (Nat.pow_pos h1)
  exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos h3 h3)) (Nat.pow_pos h1)

/-- `S_b ≤ c_S/(m+1)` with `c_S` natural. -/
theorem SbE_leN (m : Nat) : R.Le (SbE m) (R.ofQ (mq cSN * invSucc m)) :=
  R.le_trans (SbE_le m) (R.ofQ_le (Q.le_of_eqv (Q.mul_respects cSq_eq (Q.eqv_refl _))))

/-- `A ≤ B/(m+1)` when `A(m+1) ≤ B`. -/
theorem mq_le_inv {A B m : Nat} (h : A * (m + 1) ≤ B) : Q.Le (mq A) (mq B * invSucc m) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  have hZ := Int.ofNat_le.mpr h; push_cast at hZ ⊢; simp only [Int.mul_one, Int.one_mul]; exact hZ

theorem mq_inv_mono {A B m : Nat} (h : A ≤ B) : Q.Le (mq A * invSucc m) (mq B * invSucc m) :=
  Q.mul_le_mul (ofInt_nonneg _) (ofInt_le (Int.ofNat_le.mpr h)) (invSucc_nonneg _) (Q.le_refl _)

/-! ## The building blocks on the schedule -/

section B
variable {a r : Nat} (ha : 1 ≤ a) (hr : 1 ≤ r) (hs : 15 * r ≤ schS a r)

include ha hr in
theorem sch_sqrt : R.Le (R.rpowNeg (-R.ofQ (invSucc 1)) (schC0 a r)) (R.ofQ (mq (2 ^ (20 * schI a r + 2)))) :=
  sqrt_le_mq Nat.one_le_two_pow (by rw [schC0_succ ha hr]; unfold schkc; rw [← Nat.pow_add]; exact Nat.le_of_eq (by congr 1; iring))

theorem sch_Bb (a r : Nat) : R.Le (selBb (schN a r)) (R.ofQ (mq (2 ^ (3 * schI a r + 1)))) := by
  refine R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (Q.le_trans (Q.le_of_eqv (by
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring :
      Q.Eqv (mq ((schN a r + 1) * ((schN a r + 1) * (schN a r + 1))) + mq ((schN a r + 1) * (schN a r + 1)))
        (mq ((schN a r + 1) * ((schN a r + 1) * (schN a r + 1)) + (schN a r + 1) * (schN a r + 1))))) (ofInt_le (Int.ofNat_le.mpr ?_))))
  rw [schN_succ]
  have e : 2 ^ (3 * schI a r + 1) = 2 ^ schI a r * (2 ^ schI a r * 2 ^ schI a r) + 2 ^ schI a r * (2 ^ schI a r * 2 ^ schI a r) := by
    simp only [Nat.pow_add, Nat.pow_mul']; iring
  rw [e]
  have hX : 1 ≤ 2 ^ schI a r := Nat.one_le_two_pow
  generalize 2 ^ schI a r = X at hX ⊢
  have h : X * X ≤ X * (X * X) := by
    calc X * X = X * X * 1 := by iring
      _ ≤ X * X * X := Nat.mul_le_mul_left _ hX
      _ = X * (X * X) := by iring
  omega

include ha hr hs in
theorem sch_E : R.Le (R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (schN0p a r + 1)))) (R.ofQ (mq (2 ^ (12 * schI a r)))) := by
  have hi := schI_pos ha hr
  have e8 : schN0p a r + 1 ≤ 8 * schI a r := (sch_bd ha hr hs).2.1
  refine R.le_trans (R.exp_mono (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.ofQ_le (ofInt_le
    (Int.ofNat_le.mpr e8))))) ?_
  have e : R.Eqv (R.ofQ (invSucc 1) * R.ofQ (mq (8 * schI a r))) (R.ofQ (mq (4 * schI a r))) :=
    R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))
  refine R.le_trans (R.le_of_eqv (R.exp_respects e)) (R.le_trans (exp_nat_le _) (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr ?_))))
  rw [show 12 * schI a r = 3 * (4 * schI a r) by iring, show 2 ^ (3 * (4 * schI a r)) = (2 ^ 3) ^ (4 * schI a r) from Nat.pow_mul 2 3 _]
  exact Nat.pow_le_pow_left (show eN1 ≤ 2 ^ 3 by decide) (4 * schI a r)

/-- The bit length of `N₁ + 1`. -/
abbrev schBits (a r : Nat) : Nat :=
  2 * schI a r + 6 * schRb a r + (schS0 a r + schN0p a r + 1) + (1 + 3 * (schS0 a r + schRb a r)) +
    (3 * (schAD' a r + 1) + schkc a r)

include ha hr in
theorem sch_N1_bits : schN1 a r + 1 ≤ 2 ^ schBits a r := by
  have hi := schI_pos ha hr
  have h1 : 1 ≤ (schN a r + 1) * (schN a r + 1) * schWv a r := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)) (Nat.mul_pos (by decide)
      (Nat.pow_pos (by decide)))) (Nat.succ_pos _))
  have e : schN1 a r + 1 = (schN a r + 1) * (schN a r + 1) * schWv a r := by unfold schN1; omega
  rw [e, schN_succ]
  have hp5 : ∀ x, 5 ^ x ≤ 2 ^ (3 * x) := fun x => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have hlin : ∀ x, x ≤ 2 ^ x := fun x => Nat.le_of_lt Nat.lt_two_pow_self
  have hbK : bK (schAD' a r + 1) (schC0 a r) + 1 ≤ 2 ^ (3 * (schAD' a r + 1) + schkc a r) := by
    unfold bK
    have h6 : E1 ^ (schAD' a r + 1) ≤ 2 ^ (3 * (schAD' a r + 1)) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (show E1 ≤ 2 ^ 3 by decide) _
    have hC := schC0_succ ha hr
    have hpos : 1 ≤ E1 ^ (schAD' a r + 1) * (schC0 a r + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
    rw [Nat.sub_add_cancel hpos, hC, Nat.pow_add 2 (3 * (schAD' a r + 1)) (schkc a r)]
    exact Nat.mul_le_mul_right _ h6
  unfold schWv schBits
  generalize schN0p a r = P at *
  generalize schS0 a r = S0 at *
  generalize schAD' a r = AD at *
  generalize schRb a r = Rb at *
  generalize schkc a r = kc at *
  generalize schI a r = i at *
  generalize bK (AD + 1) (schC0 a r) = bk at *
  calc 2 ^ i * 2 ^ i * (5 ^ (2 * Rb) * (S0 + P + 1) * (2 * 5 ^ (S0 + Rb)) * (bk + 1))
      ≤ 2 ^ i * 2 ^ i * (2 ^ (3 * (2 * Rb)) * 2 ^ (S0 + P + 1) * (2 * 2 ^ (3 * (S0 + Rb))) * 2 ^ (3 * (AD + 1) + kc)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp5 _) (hlin _))
          (Nat.mul_le_mul_left _ (hp5 _))) hbK)
    _ = 2 ^ (2 * i + 6 * Rb + (S0 + P + 1) + (1 + 3 * (S0 + Rb)) + (3 * (AD + 1) + kc)) := by simp only [Nat.pow_add, Nat.pow_mul']; iring

include ha hr hs in
theorem sch_bits_le : schBits a r + 1 ≤ 2 ^ (2 * schI a r) := by
  have hi := schI_pos ha hr
  have hi45 : 3 ≤ schI a r := hi
  have hb := sch_bd ha hr hs
  have hB : schBits a r + 1 ≤ 65536 * (schI a r + 1) := by
    have e1 : schRb a r = 48 * schI a r + 4 := rfl
    have e3 : schS0 a r = schS' a r + 2 * schRb a r + 1 := rfl
    have e4 : schL4 a r = schS0 a r + 2 * schRb a r + 1 := rfl
    have e5 : schAD' a r = 4 * (schL4 a r + 1) + schRb a r + schS' a r + schRb a r := rfl
    have e7 : schkc a r = 40 * schI a r + 4 := rfl
    have := hb.2.1; have := hb.2.2.2.1
    unfold schBits; omega
  have := selLinPow (schI a r) 65536 16 (by decide)
  have h2 : 2 ^ (16 + schI a r) ≤ 2 ^ (2 * schI a r) := Nat.pow_le_pow_right (by decide) (by
    have : 16 ≤ schI a r := by unfold schI; omega
    omega)
  omega

include ha hr hs in
theorem sch_L : R.Le (R.ofQ 1 + R.lnat (schN1 a r)) (R.ofQ (mq (2 ^ (2 * schI a r)))) := by
  have hb := sch_N1_bits ha hr
  have hl : R.Le (R.lnat (schN1 a r)) (R.ofQ (mq (schBits a r))) :=
    R.le_trans (R.lnat_le (by have := Nat.one_le_two_pow (n := schBits a r); omega)) (lnat_bits_le _)
  refine R.le_trans (R.add_le_add (R.le_refl _) hl) (R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    iring : Q.Eqv (1 + mq (schBits a r)) (mq (schBits a r + 1)))))) (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr
      (sch_bits_le ha hr hs)))))

end B

/-- **The slope of a block, monotone in its inputs.** -/
theorem blkU_le {Bb Sb E : R} {C0 N N1 : Nat} {β ρ σ ε l : Q} (hBb0 : R.Le (R.ofQ 0) Bb) (hBb : R.Le Bb (R.ofQ β))
    (hw : R.Le (R.rpowNeg (-R.ofQ (invSucc 1)) C0) (R.ofQ ρ)) (hS0 : R.Le (R.ofQ 0) Sb) (hS : R.Le Sb (R.ofQ σ))
    (hE : R.Le E (R.ofQ ε)) (hL : R.Le (R.ofQ 1 + R.lnat N1) (R.ofQ l)) :
    R.Le (blkU Bb Sb E C0 N N1)
      (R.ofQ (mq 2 * (β * β) + ρ * σ + mq 2 * (mq ((N + 1) ^ 5) * (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) *
        (mq 8 * (mq 12 * (l * l))) + mq 10 * ε)))) := by
  have hL0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.lnat N1) := R.add_nn (R.ofQ_le (by decide)) (R.lnat_nonneg _)
  have t1 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (rmul_le2 hBb hBb (R.le_trans hBb0 hBb) hBb0)
  have t2 := rmul_le2 hw hS (R.le_trans (R.exp_nonneg _) hw) hS0
  have tL := rmul_le2 hL hL (R.le_trans hL0 hL) hL0
  have t3 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg ((N + 1) ^ 5)))
    (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 8))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 12)) tL))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 10)) hE)))
  refine R.le_trans (R.add_le_add (R.add_le_add t1 t2) t3) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.mul (.const (mq 2)) (.mul (.const β) (.const β))) (.mul (.const ρ) (.const σ)))
      (.mul (.const (mq 2)) (.mul (.const (mq ((N + 1) ^ 5))) (.add (.mul (.const (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))))
        (.mul (.const (mq 8)) (.mul (.const (mq 12)) (.mul (.const l) (.const l))))) (.mul (.const (mq 10)) (.const ε))))))
    (e2 := .const (mq 2 * (β * β) + ρ * σ + mq 2 * (mq ((N + 1) ^ 5) * (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) *
        (mq 8 * (mq 12 * (l * l))) + mq 10 * ε)))) fun _ => Q.eqv_refl _

/-- **The offset of a block, monotone in its input.** -/
theorem blkV_le {N N1 : Nat} {l : Q} (hL : R.Le (R.ofQ 1 + R.lnat N1) (R.ofQ l)) :
    R.Le (blkV N N1) (R.ofQ (mq 2 * (mq ((N + 1) ^ 5) * ((1 + 1) + mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) *
      (mq 8 * (mq 12 * (l * l))))))) := by
  have hL0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.lnat N1) := R.add_nn (R.ofQ_le (by decide)) (R.lnat_nonneg _)
  have tL := rmul_le2 hL hL (R.le_trans hL0 hL) hL0
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg ((N + 1) ^ 5)))
    (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 8))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 12)) tL)))))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.mul (.const (mq ((N + 1) ^ 5))) (.add (.add (.const 1) (.const 1))
      (.mul (.const (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1))))) (.mul (.const (mq 8)) (.mul (.const (mq 12))
        (.mul (.const l) (.const l))))))))
    (e2 := .const (mq 2 * (mq ((N + 1) ^ 5) * ((1 + 1) + mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) *
      (mq 8 * (mq 12 * (l * l))))))) fun _ => Q.eqv_refl _


theorem thUB_le {C0 N S : Nat} {Sb : R} {ρ σ : Q} (hw : R.Le (R.rpowNeg (-R.ofQ (invSucc 1)) C0) (R.ofQ ρ))
    (hS0 : R.Le (R.ofQ 0) Sb) (hS : R.Le Sb (R.ofQ σ)) :
    R.Le (thUB C0 N S Sb) (R.ofQ (mq 2 * (ρ * σ + mq ((N + 1) ^ 5) + ρ * σ * mq 320 + mq (4 * (4 * S + 8)) * mq ((N + 1) ^ 5)))) := by
  have t := rmul_le2 hw hS (R.le_trans (R.exp_nonneg _) hw) hS0
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.add_le_add (R.add_le_add (R.add_le_add t (R.le_refl _))
    (R.mul_le_mul_nonneg t (R.ofQ_le (ofInt_nonneg 320)))) (R.le_refl _))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.add (.add (.add (.mul (.const ρ) (.const σ)) (.const (mq ((N + 1) ^ 5))))
      (.mul (.mul (.const ρ) (.const σ)) (.const (mq 320)))) (.mul (.const (mq (4 * (4 * S + 8)))) (.const (mq ((N + 1) ^ 5))))))
    (e2 := .const (mq 2 * (ρ * σ + mq ((N + 1) ^ 5) + ρ * σ * mq 320 + mq (4 * (4 * S + 8)) * mq ((N + 1) ^ 5)))) fun _ => Q.eqv_refl _

theorem eppB_le {e S0 S N N1 : Nat} {l : Q} (hL : R.Le (R.ofQ 1 + R.lnat N1) (R.ofQ l)) :
    R.Le (eppB e S0 S N N1) (R.ofQ ((1 + 1) + mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) * (mq 8 + mq 8 * Q.abs (mq S0 - mq 0)) *
      (mq 12 * (l * l)) + mq ((4 * S + 8) * Kpf e))) := by
  have hL0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.lnat N1) := R.add_nn (R.ofQ_le (by decide)) (R.lnat_nonneg _)
  have tL := rmul_le2 hL hL (R.le_trans hL0 hL) hL0
  have hP : R.Le (R.ofQ 0) (R.ofQ (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) *
      R.ofQ (Q.abs (mq S0 - mq 0)))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.add_nn (R.ofQ_le (ofInt_nonneg 8)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 8))
      (R.ofQ_le (Q.abs_nonneg _))))
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' hP (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 12))
    tL))) (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.add (.const 1) (.const 1)) (.mul (.mul (.const (mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1)))))
      (.add (.const (mq 8)) (.mul (.const (mq 8)) (.const (Q.abs (mq S0 - mq 0)))))) (.mul (.const (mq 12)) (.mul (.const l) (.const l)))))
      (.const (mq ((4 * S + 8) * Kpf e))))
    (e2 := .const ((1 + 1) + mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) * (mq 8 + mq 8 * Q.abs (mq S0 - mq 0)) *
      (mq 12 * (l * l)) + mq ((4 * S + 8) * Kpf e))) fun _ => Q.eqv_refl _

theorem thVB_le {Bb : R} {N N1 S0 S : Nat} {β l : Q} (hBb0 : R.Le (R.ofQ 0) Bb) (hBb : R.Le Bb (R.ofQ β))
    (hL : R.Le (R.ofQ 1 + R.lnat N1) (R.ofQ l)) :
    R.Le (thVB Bb N N1 S0 S) (R.ofQ (mq 2 * (β * β * Q.abs (mq S0 - mq 0)) + mq 2 * (mq ((N + 1) ^ 5) *
      ((1 + 1) + mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) * (mq 8 + mq 8 * Q.abs (mq S0 - mq 0)) *
        (mq 12 * (l * l)) + mq ((4 * S + 8) * Kpf 0))))) := by
  have t1 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.mul_le_mul_nonneg (rmul_le2 hBb hBb (R.le_trans hBb0 hBb) hBb0)
    (R.ofQ_le (Q.abs_nonneg (mq S0 - mq 0))))
  have t2 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg ((N + 1) ^ 5)))
    (eppB_le (e := 0) (S0 := S0) (S := S) (N := N) hL))
  refine R.le_trans (R.add_le_add t1 t2) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.mul (.mul (.const β) (.const β)) (.const (Q.abs (mq S0 - mq 0)))))
      (.mul (.const (mq 2)) (.mul (.const (mq ((N + 1) ^ 5))) (.const ((1 + 1) + mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) *
        (mq 8 + mq 8 * Q.abs (mq S0 - mq 0)) * (mq 12 * (l * l)) + mq ((4 * S + 8) * Kpf 0))))))
    (e2 := .const (mq 2 * (β * β * Q.abs (mq S0 - mq 0)) + mq 2 * (mq ((N + 1) ^ 5) *
      ((1 + 1) + mq ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) * (mq 8 + mq 8 * Q.abs (mq S0 - mq 0)) *
        (mq 12 * (l * l)) + mq ((4 * S + 8) * Kpf 0))))) fun _ => Q.eqv_refl _

/-- **`pKB` from bounds of its four blocks.** -/
theorem pKB_le {hq : Q} {Bb Sb : R} {C0 N N1 n1 N0 S0 L : Nat} {u v tu tv : Q}
    (hU : R.Le (blkU Bb Sb (R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (N0 + 1)))) C0 N N1) (R.ofQ u))
    (hV : R.Le (blkV N N1) (R.ofQ v))
    (hTU : R.Le (thUB C0 N (4 * (L + 1)) Sb) (R.ofQ tu)) (hTV : R.Le (thVB Bb N N1 S0 (4 * (L + 1))) (R.ofQ tv)) :
    R.Le (pKB hq Bb Sb C0 N N1 n1 N0 S0 L)
      (R.ofQ ((mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) * (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) *
          (mq (Pmd n1 0 + 1) * u + v) + mq 64 * (mq 2 * invSucc (Pmd n1 0)) * (u + v) +
        ((mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) * (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) *
          (mq (Pmd n1 0 + 1) * u + v) + mq 64 * (mq 2 * invSucc (Pmd n1 0)) * (u + v)) +
        mq 2 * (mq 64 * mq eN1 * (mq 2 * invSucc (Pmd N0 0)) * (tu + tv)))) := by
  have hH : R.Le (R.ofQ 0) (HmE hq * HmE hq) := R.mul_self_nonneg _
  have c1 : R.Le (R.ofQ 0) (R.ofQ (mq 64) * (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd n1 0)))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))
  have c2 : R.Le (R.ofQ 0) (R.ofQ (mq 64 * mq eN1) * (R.ofQ (mq 2) * R.ofQ (invSucc (Pmd N0 0)))) :=
    R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.ofQ_le (invSucc_nonneg _)))
  have X := R.add_le_add (R.mul_le_mul_left' hH (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg (Pmd n1 0 + 1))) hU) hV))
    (R.mul_le_mul_left' c1 (R.add_le_add hU hV))
  have Y := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.mul_le_mul_left' c2 (R.add_le_add hTU hTV))
  refine R.le_trans (R.add_le_add (R.add_le_add X X) Y) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add
      (.add (.mul (.mul (.const (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0))) (.const (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0))))
          (.add (.mul (.const (mq (Pmd n1 0 + 1))) (.const u)) (.const v)))
        (.mul (.mul (.const (mq 64)) (.mul (.const (mq 2)) (.const (invSucc (Pmd n1 0))))) (.add (.const u) (.const v))))
      (.add (.mul (.mul (.const (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0))) (.const (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0))))
          (.add (.mul (.const (mq (Pmd n1 0 + 1))) (.const u)) (.const v)))
        (.mul (.mul (.const (mq 64)) (.mul (.const (mq 2)) (.const (invSucc (Pmd n1 0))))) (.add (.const u) (.const v)))))
      (.mul (.const (mq 2)) (.mul (.mul (.const (mq 64 * mq eN1)) (.mul (.const (mq 2)) (.const (invSucc (Pmd N0 0)))))
        (.add (.const tu) (.const tv)))))
    (e2 := .const ((mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) * (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) *
          (mq (Pmd n1 0 + 1) * u + v) + mq 64 * (mq 2 * invSucc (Pmd n1 0)) * (u + v) +
        ((mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) * (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) *
          (mq (Pmd n1 0 + 1) * u + v) + mq 64 * (mq 2 * invSucc (Pmd n1 0)) * (u + v)) +
        mq 2 * (mq 64 * mq eN1 * (mq 2 * invSucc (Pmd N0 0)) * (tu + tv)))) fun _ => Q.eqv_refl _

theorem q2B_le {e C0 N N1 S0 L : Nat} {Bb Sb : R} {tu tv : Q}
    (hTU : R.Le (thUB C0 N (4 * (L + 1)) Sb) (R.ofQ tu)) (hTV : R.Le (thVB Bb N N1 S0 (4 * (L + 1))) (R.ofQ tv)) :
    R.Le (q2B e C0 N N1 S0 L Bb Sb) (R.ofQ (mq 2 * (mq eN1 * (mq (e + 1) * tu + tv)))) := by
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg eN1))
    (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg (e + 1))) hTU) hTV))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.mul (.const (mq eN1)) (.add (.mul (.const (mq (e + 1))) (.const tu)) (.const tv))))
    (e2 := .const (mq 2 * (mq eN1 * (mq (e + 1) * tu + tv)))) fun _ => Q.eqv_refl _

/-- `mq A + mq B/(m+1) ≤ mq (2B)/(m+1)` when `A(m+1) ≤ B`. -/
theorem mq_sum_inv {A B m : Nat} (h : A * (m + 1) ≤ B) : Q.Le (mq A + mq B * invSucc m) (mq (2 * B) * invSucc m) := by
  refine Q.le_trans (Q.add_le_add (mq_le_inv h) (Q.le_refl _)) (Q.le_of_eqv ?_)
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

section C
variable {a r : Nat} (ha : 1 ≤ a) (hr : 1 ≤ r) (hs : 15 * r ≤ schS a r)

include ha hr in
theorem sch_m1 : schmη a r + 1 ≤ 2 ^ schI a r := by
  have := Nat.lt_two_pow_self (n := schI a r); unfold schmη schI at *; omega

include ha hr hs in
/-- **The slope of a block on the schedule**: `U_b ≤ 2^{20i+3}c_S/(2s+1)`. -/
theorem sch_U : R.Le (blkU (selBb (schN a r)) (SbE (schmη a r)) (R.exp (R.ofQ (invSucc 1) * R.ofQ (mq (schN0p a r + 1))))
    (schC0 a r) (schN a r) (schN1 a r)) (R.ofQ (mq (2 ^ (20 * schI a r + 3) * cSN) * invSucc (schmη a r))) := by
  have hi := schI_pos ha hr
  refine R.le_trans (blkU_le (selBb_nn _) (sch_Bb a r) (sch_sqrt ha hr) (SbE_nn _) (SbE_leN _) (sch_E ha hr hs) (sch_L ha hr hs))
    (R.ofQ_le ?_)
  rw [schN_succ]
  have hi45 : 45 ≤ schI a r := by unfold schI; omega
  iset i := schI a r with hid
  have e : Q.Eqv (mq 2 * (mq (2 ^ (3 * i + 1)) * mq (2 ^ (3 * i + 1))) + mq (2 ^ (20 * i + 2)) * (mq cSN * invSucc (schmη a r)) +
      mq 2 * (mq ((2 ^ i) ^ 5) * (mq (2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i)) * (mq 8 * (mq 12 * (mq (2 ^ (2 * i)) * mq (2 ^ (2 * i))))) +
        mq 10 * mq (2 ^ (12 * i)))))
      (mq (2 * (2 ^ (3 * i + 1) * 2 ^ (3 * i + 1)) + 2 * ((2 ^ i) ^ 5 * (2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i) * (8 * (12 * (2 ^ (2 * i) *
        2 ^ (2 * i)))) + 10 * 2 ^ (12 * i)))) + mq (2 ^ (20 * i + 2) * cSN) * invSucc (schmη a r)) := by
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; iring
  refine Q.le_trans (Q.le_of_eqv e) (Q.le_trans (mq_sum_inv ?_) (Q.le_of_eqv (by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; iring)))
  have hm := sch_m1 ha hr
  have hc := cSN_pos
  calc (2 * (2 ^ (3 * i + 1) * 2 ^ (3 * i + 1)) + 2 * ((2 ^ i) ^ 5 * (2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i) * (8 * (12 * (2 ^ (2 * i) *
        2 ^ (2 * i)))) + 10 * 2 ^ (12 * i)))) * (schmη a r + 1)
      ≤ (2 ^ (17 * i + 9) + 2 ^ (17 * i + 9)) * 2 ^ i := by
        refine Nat.mul_le_mul (Nat.add_le_add ?_ ?_) hm
        · calc 2 * (2 ^ (3 * i + 1) * 2 ^ (3 * i + 1)) = 2 ^ (6 * i + 3) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
            _ ≤ 2 ^ (17 * i + 9) := Nat.pow_le_pow_right (by decide) (by omega)
        · calc 2 * ((2 ^ i) ^ 5 * (2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i) * (8 * (12 * (2 ^ (2 * i) * 2 ^ (2 * i)))) + 10 * 2 ^ (12 * i)))
              = 192 * 2 ^ (13 * i) + 20 * 2 ^ (17 * i) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
            _ ≤ 2 ^ 8 * 2 ^ (17 * i) + 2 ^ 8 * 2 ^ (17 * i) := Nat.add_le_add (Nat.mul_le_mul (by decide)
                (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.mul_le_mul_right _ (by decide))
            _ = 2 ^ (17 * i + 9) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
    _ = 2 ^ (18 * i + 10) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
    _ ≤ 2 ^ (20 * i + 2) * 1 := by rw [Nat.mul_one]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2 ^ (20 * i + 2) * cSN := Nat.mul_le_mul_left _ hc

end C

theorem abs_S0_eq (S0 : Nat) : Q.abs (mq S0 - mq 0) = mq S0 := by
  unfold Q.abs mq ofInt
  simp [HSub.hSub, Sub.sub, Q.sub, Q.add, Q.neg]

/-- `thVB` with `|S₀ − 0| = S₀`, in natural-number form. -/
theorem thVB_leN {Bb : R} {N N1 S0 S β l : Nat} (hBb0 : R.Le (R.ofQ 0) Bb) (hBb : R.Le Bb (R.ofQ (mq β)))
    (hL : R.Le (R.ofQ 1 + R.lnat N1) (R.ofQ (mq l))) :
    R.Le (thVB Bb N N1 S0 S) (R.ofQ (mq (2 * (β * β * S0) + 2 * ((N + 1) ^ 5 * (2 + (N + 1) * (N + 1) * ((N + 1) * (N + 1)) *
      (8 + 8 * S0) * (12 * (l * l)) + (4 * S + 8) * Kpf 0))))) := by
  refine R.le_trans (thVB_le hBb0 hBb hL) (R.ofQ_le (Q.le_of_eqv ?_))
  rw [abs_S0_eq]
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem lin_TU (i : Nat) : 1 + 4 * (4 * (4 * (1216 * i + 18 + 1)) + 8) ≤ 2 ^ 17 * (i + 1) := by
  rw [show (2 : Nat) ^ 17 = 131072 from rfl]; omega

theorem lin_TU' {i L : Nat} (h : L ≤ 2240 * i + 18) : 1 + 4 * (4 * (4 * (L + 1)) + 8) ≤ 2 ^ 18 * (i + 1) := by
  rw [show (2 : Nat) ^ 18 = 262144 from rfl]; omega

section D
variable {a r : Nat} (ha : 1 ≤ a) (hr : 1 ≤ r) (hs : 15 * r ≤ schS a r)

include ha hr hs in
theorem sch_V : R.Le (blkV (schN a r) (schN1 a r)) (R.ofQ (mq (2 ^ (20 * schI a r + 3) * cSN) * invSucc (schmη a r))) := by
  have hi45 : 45 ≤ schI a r := by unfold schI; omega
  refine R.le_trans (blkV_le (sch_L ha hr hs)) (R.ofQ_le ?_)
  rw [schN_succ]
  iset i := schI a r with hid
  have e : Q.Eqv (mq 2 * (mq ((2 ^ i) ^ 5) * ((1 + 1) + mq (2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i)) *
      (mq 8 * (mq 12 * (mq (2 ^ (2 * i)) * mq (2 ^ (2 * i))))))))
      (mq (2 * ((2 ^ i) ^ 5 * (2 + 2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i) * (8 * (12 * (2 ^ (2 * i) * 2 ^ (2 * i)))))))) := by
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring
  refine Q.le_trans (Q.le_of_eqv e) (mq_le_inv ?_)
  have hm := sch_m1 ha hr
  calc 2 * ((2 ^ i) ^ 5 * (2 + 2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i) * (8 * (12 * (2 ^ (2 * i) * 2 ^ (2 * i)))))) * (schmη a r + 1)
      ≤ (2 ^ 9 * 2 ^ (13 * i)) * 2 ^ i := by
        refine Nat.mul_le_mul ?_ hm
        calc 2 * ((2 ^ i) ^ 5 * (2 + 2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i) * (8 * (12 * (2 ^ (2 * i) * 2 ^ (2 * i))))))
            = 4 * 2 ^ (5 * i) + 192 * 2 ^ (13 * i) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
          _ ≤ 2 ^ 8 * 2 ^ (13 * i) + 2 ^ 8 * 2 ^ (13 * i) := Nat.add_le_add (Nat.mul_le_mul (by decide)
              (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.mul_le_mul_right _ (by decide))
          _ = 2 ^ 9 * 2 ^ (13 * i) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
    _ = 2 ^ (14 * i + 9) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
    _ ≤ 2 ^ (20 * i + 3) * 1 := by rw [Nat.mul_one]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2 ^ (20 * i + 3) * cSN := Nat.mul_le_mul_left _ cSN_pos

/-- Abstract shapes for `sch_TU` (so the kernel never unfolds `cSN`). -/
private theorem cs415 (i C : Nat) : 2 * (642 * 2 ^ (20 * i + 2) * C) = 5136 * 2 ^ (20 * i) * C := by
  rw [Nat.pow_add 2 (20 * i) 2]; generalize 2 ^ (20 * i) = X; iring

private theorem cs417 (i C : Nat) : 8192 * 2 ^ (20 * i) * C = 2 ^ (20 * i + 13) * C := by
  rw [Nat.pow_add 2 (20 * i) 13]; generalize 2 ^ (20 * i) = X; iring

include ha hr hs in
theorem sch_TU : R.Le (thUB (schC0 a r) (schN a r) (4 * (schL4 a r + 1)) (SbE (schmη a r)))
    (R.ofQ (mq (2 ^ (20 * schI a r + 13) * cSN) * invSucc (schmη a r))) := by
  have hi45 : 45 ≤ schI a r := by unfold schI; omega
  refine R.le_trans (thUB_le (sch_sqrt ha hr) (SbE_nn _) (SbE_leN _)) (R.ofQ_le ?_)
  rw [schN_succ]
  have hL4 : schL4 a r ≤ 2240 * schI a r + 18 := by
    have := (sch_bd ha hr hs).2.2.2.1
    have e1 : schRb a r = 48 * schI a r + 4 := rfl
    have e3 : schS0 a r = schS' a r + 2 * schRb a r + 1 := rfl
    have e4 : schL4 a r = schS0 a r + 2 * schRb a r + 1 := rfl
    omega
  iset i := schI a r with hid
  iset L := schL4 a r with hLd
  have e : Q.Eqv (mq 2 * (mq (2 ^ (20 * i + 2)) * (mq cSN * invSucc (schmη a r)) + mq ((2 ^ i) ^ 5) +
      mq (2 ^ (20 * i + 2)) * (mq cSN * invSucc (schmη a r)) * mq 320 +
      mq (4 * (4 * (4 * (L + 1)) + 8)) * mq ((2 ^ i) ^ 5)))
      (mq (2 * ((2 ^ i) ^ 5 + 4 * (4 * (4 * (L + 1)) + 8) * (2 ^ i) ^ 5)) +
        mq (642 * 2 ^ (20 * i + 2) * cSN) * invSucc (schmη a r)) := by
    as_aux_lemma => (unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; iring)
  refine Q.le_trans (Q.le_of_eqv e) (Q.le_trans (mq_sum_inv ?_) (mq_inv_mono ?_))
  · have hm := sch_m1 ha hr
    have hlin := selLinPow i (2 ^ 18) 18 (Nat.le_refl _)
    calc 2 * ((2 ^ i) ^ 5 + 4 * (4 * (4 * (L + 1)) + 8) * (2 ^ i) ^ 5) * (schmη a r + 1)
        ≤ 2 * ((2 ^ 18 * (i + 1)) * (2 ^ i) ^ 5) * 2 ^ i := by
          refine Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) hm
          have : (2 ^ i) ^ 5 + 4 * (4 * (4 * (L + 1)) + 8) * (2 ^ i) ^ 5 =
              (1 + 4 * (4 * (4 * (L + 1)) + 8)) * (2 ^ i) ^ 5 := by as_aux_lemma => iring
          rw [this]; exact Nat.mul_le_mul_right _ (lin_TU' hL4)
      _ ≤ 2 * (2 ^ (18 + i) * (2 ^ i) ^ 5) * 2 ^ i := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlin))
      _ = 2 ^ (7 * i + 19) := by as_aux_lemma => (simp only [Nat.pow_add, Nat.pow_mul']; iring)
      _ ≤ 2 ^ (20 * i + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 642 * 2 ^ (20 * i + 2) * cSN := by
          have := cSN_pos
          calc 2 ^ (20 * i + 2) = 1 * 2 ^ (20 * i + 2) * 1 := by as_aux_lemma => iring
            _ ≤ 642 * 2 ^ (20 * i + 2) * cSN := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) this
  · calc 2 * (642 * 2 ^ (20 * i + 2) * cSN) = 5136 * 2 ^ (20 * i) * cSN := cs415 i cSN
      _ ≤ 8192 * 2 ^ (20 * i) * cSN := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = 2 ^ (20 * i + 13) * cSN := cs417 i cSN

include ha hr hs in
theorem sch_TV : R.Le (thVB (selBb (schN a r)) (schN a r) (schN1 a r) (schS0 a r) (4 * (schL4 a r + 1)))
    (R.ofQ (mq (2 ^ (20 * schI a r + 13) * cSN) * invSucc (schmη a r))) := by
  have hi45 : 45 ≤ schI a r := by unfold schI; omega
  refine R.le_trans (thVB_leN (selBb_nn _) (sch_Bb a r) (sch_L ha hr hs)) (R.ofQ_le (mq_le_inv ?_))
  rw [schN_succ]
  have hSb := (sch_bd ha hr hs).2.2.2.1
  have e1 : schRb a r = 48 * schI a r + 4 := rfl
  have e3 : schS0 a r = schS' a r + 2 * schRb a r + 1 := rfl
  have e4 : schL4 a r = schS0 a r + 2 * schRb a r + 1 := rfl
  have hS0 : schS0 a r ≤ 2144 * schI a r + 9 := by omega
  have hL4 : schL4 a r ≤ 2240 * schI a r + 18 := by omega
  clear e1 e3 e4 hSb
  have hm := sch_m1 ha hr
  iset i := schI a r with hid
  iset S := schS0 a r with hSd
  iset L := schL4 a r with hLd
  have hk : Kpf 0 = 10 := rfl
  rw [hk]
  have hlin := selLinPow i (2 ^ 20) 20 (Nat.le_refl _)
  have hA : 2 * (2 ^ (3 * i + 1) * 2 ^ (3 * i + 1) * S) + 2 * ((2 ^ i) ^ 5 * (2 + 2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i) *
      (8 + 8 * S) * (12 * (2 ^ (2 * i) * 2 ^ (2 * i))) + (4 * (4 * (L + 1)) + 8) * 10)) ≤
      2 ^ 30 * (i + 1) * 2 ^ (17 * i) := by
    have hp : ∀ x y : Nat, x ≤ y → 2 ^ x ≤ 2 ^ y := fun x y h => Nat.pow_le_pow_right (by decide) h
    have q1 : 2 * (2 ^ (3 * i + 1) * 2 ^ (3 * i + 1) * S) ≤ 2 ^ 28 * (i + 1) * 2 ^ (17 * i) := by
      calc 2 * (2 ^ (3 * i + 1) * 2 ^ (3 * i + 1) * S) = 8 * S * 2 ^ (6 * i) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
        _ ≤ 2 ^ 28 * (i + 1) * 2 ^ (17 * i) := Nat.mul_le_mul (by omega) (hp _ _ (by omega))
    have q2 : 2 * ((2 ^ i) ^ 5 * (2 + 2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i) * (8 + 8 * S) * (12 * (2 ^ (2 * i) * 2 ^ (2 * i))) +
        (4 * (4 * (L + 1)) + 8) * 10)) ≤ 3 * (2 ^ 28 * (i + 1) * 2 ^ (17 * i)) := by
      have r1 : 2 * ((2 ^ i) ^ 5 * 2) ≤ 2 ^ 28 * (i + 1) * 2 ^ (17 * i) := by
        calc 2 * ((2 ^ i) ^ 5 * 2) = 4 * 2 ^ (5 * i) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
          _ ≤ 2 ^ 28 * (i + 1) * 2 ^ (17 * i) := Nat.mul_le_mul (by omega) (hp _ _ (by omega))
      have r2 : 2 * ((2 ^ i) ^ 5 * (2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i) * (8 + 8 * S) * (12 * (2 ^ (2 * i) * 2 ^ (2 * i))))) ≤
          2 ^ 28 * (i + 1) * 2 ^ (17 * i) := by
        calc 2 * ((2 ^ i) ^ 5 * (2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i) * (8 + 8 * S) * (12 * (2 ^ (2 * i) * 2 ^ (2 * i)))))
            = 24 * (8 + 8 * S) * 2 ^ (13 * i) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
          _ ≤ 2 ^ 28 * (i + 1) * 2 ^ (17 * i) := Nat.mul_le_mul (by omega) (hp _ _ (by omega))
      have r3 : 2 * ((2 ^ i) ^ 5 * ((4 * (4 * (L + 1)) + 8) * 10)) ≤ 2 ^ 28 * (i + 1) * 2 ^ (17 * i) := by
        calc 2 * ((2 ^ i) ^ 5 * ((4 * (4 * (L + 1)) + 8) * 10)) = (20 * (4 * (4 * (L + 1)) + 8)) * 2 ^ (5 * i) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
          _ ≤ 2 ^ 28 * (i + 1) * 2 ^ (17 * i) := Nat.mul_le_mul (by rw [show (2 : Nat) ^ 28 = 268435456 from rfl]; omega)
              (hp _ _ (by omega))
      have e : 2 * ((2 ^ i) ^ 5 * (2 + 2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i) * (8 + 8 * S) * (12 * (2 ^ (2 * i) * 2 ^ (2 * i))) +
          (4 * (4 * (L + 1)) + 8) * 10)) = 2 * ((2 ^ i) ^ 5 * 2) + 2 * ((2 ^ i) ^ 5 * (2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i) *
          (8 + 8 * S) * (12 * (2 ^ (2 * i) * 2 ^ (2 * i))))) + 2 * ((2 ^ i) ^ 5 * ((4 * (4 * (L + 1)) + 8) * 10)) := by
        iring
      rw [e]; omega
    have e2 : 2 ^ 30 * (i + 1) * 2 ^ (17 * i) = 4 * (2 ^ 28 * (i + 1) * 2 ^ (17 * i)) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
    rw [e2]; omega
  calc (2 * (2 ^ (3 * i + 1) * 2 ^ (3 * i + 1) * S) + 2 * ((2 ^ i) ^ 5 * (2 + 2 ^ i * 2 ^ i * (2 ^ i * 2 ^ i) *
      (8 + 8 * S) * (12 * (2 ^ (2 * i) * 2 ^ (2 * i))) + (4 * (4 * (L + 1)) + 8) * 10))) * (schmη a r + 1)
      ≤ (2 ^ 30 * 2 ^ (20 + i) * 2 ^ (17 * i)) * 2 ^ i := by
        refine Nat.mul_le_mul (Nat.le_trans hA ?_) hm
        have h1 : 2 ^ 30 * (i + 1) ≤ 2 ^ 30 * 2 ^ (20 + i) := Nat.mul_le_mul_left _ (Nat.le_trans (by omega) hlin)
        exact Nat.mul_le_mul_right _ h1
    _ = 2 ^ (19 * i + 50) := by simp only [Nat.pow_add, Nat.pow_mul']; iring
    _ ≤ 2 ^ (20 * i + 13) * 1 := by rw [Nat.mul_one]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2 ^ (20 * i + 13) * cSN := Nat.mul_le_mul_left _ cSN_pos

end D

/-! ## `Pᴷ` on the schedule -/

theorem coefG1 {r : Nat} (hr : 1 ≤ r) :
    Q.Le ((mq 2 * invSucc (24 * r - 1) + mq 2 * invSucc (24 * r - 1)) * (mq 2 * invSucc (24 * r - 1) + mq 2 * invSucc (24 * r - 1)) *
      (mq (24 * r) + 1)) (invSucc (r - 1)) := by
  have e1 : 24 * r - 1 + 1 = 24 * r := by omega
  have e2 : r - 1 + 1 = r := by omega
  have h34 : (r : Int) ^ 3 ≤ (r : Int) ^ 4 := by
    have := Int.ofNat_le.mpr (Nat.pow_le_pow_right hr (show 3 ≤ 4 by decide)); push_cast at this; exact this
  have h4 : (0 : Int) ≤ (r : Int) ^ 4 := by have := Int.ofNat_le.mpr (Nat.zero_le (r ^ 4)); push_cast at this; exact this
  unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; rw [e1, e2]; push_cast
  iring_nf; omega

theorem coefG2 {r : Nat} (hr : 1 ≤ r) : Q.Le (mq 64 * (mq 2 * invSucc (24 * r - 1)) * 2) (mq 11 * invSucc (r - 1)) := by
  have e1 : 24 * r - 1 + 1 = 24 * r := by omega
  have e2 : r - 1 + 1 = r := by omega
  unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
  rw [e1, e2]; push_cast; iring_nf; omega

theorem coefG3 {r i : Nat} (hr : 1 ≤ r) (hi1 : 1 ≤ i) (hi : 327680 * r ≤ i) :
    Q.Le (mq 2 * (mq 64 * mq eN1 * (mq 2 * invSucc (8 * i - 1))) * 2 * mq 1024) (invSucc (r - 1)) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have e2 : r' + 1 - 1 = r' := by omega
  have e3 : 8 * i - 1 + 1 = 8 * i := by omega
  have h5 : eN1 = 5 := by decide
  rw [h5, e2]
  unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
  rw [e3]; omega

theorem coefG3' {r i P : Nat} (hr : 1 ≤ r) (hP : 4 * i ≤ P) (hi : 655360 * r ≤ i) :
    Q.Le (mq 2 * (mq 64 * mq eN1 * (mq 2 * invSucc P)) * 2 * mq 1024) (invSucc (r - 1)) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have e2 : r' + 1 - 1 = r' := by omega
  have h5 : eN1 = 5 := by decide
  rw [h5, e2]
  unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
  omega

/-- **`Pᴷ` on the schedule**: `pKB ≤ 32·Ū/r` with `Ū = 2^{20i+3}c_S/(2s+1)`, for `2^a ≥ 2^{17}`. -/
theorem sch_PK {a r : Nat} (ha : 1 ≤ a) (hr : 1 ≤ r) (hs : 15 * r ≤ schS a r) (ha18 : 2 ^ 18 * r ≤ schS a r) :
    R.Le (pKB (invSucc (schhd r)) (selBb (schN a r)) (SbE (schmη a r)) (schC0 a r) (schN a r) (schN1 a r) (schn1 r)
      (schN0p a r) (schS0 a r) (schL4 a r))
      (R.ofQ (mq 32 * (mq (2 ^ (20 * schI a r + 3) * cSN) * invSucc (schmη a r)) * invSucc (r - 1))) := by
  have hPK := pKB_le (hq := invSucc (schhd r)) (n1 := schn1 r) (S0 := schS0 a r) (sch_U ha hr hs) (sch_V ha hr hs)
    (sch_TU ha hr hs) (sch_TV ha hr hs)
  refine R.le_trans hPK (R.ofQ_le ?_)
  iset u := mq (2 ^ (20 * schI a r + 3) * cSN) * invSucc (schmη a r) with hud
  have hu0 : Q.Le 0 u := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hT : Q.Eqv (mq (2 ^ (20 * schI a r + 13) * cSN) * invSucc (schmη a r)) (mq 1024 * u) := by
    rw [hud]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; iring
  have hP0 : Pmd (schn1 r) 0 = 24 * r - 1 := by unfold Pmd schn1; omega
  have hP0' : Pmd (schn1 r) 0 + 1 = 24 * r := by rw [hP0]; omega
  have hN0 : Pmd (schN0p a r) 0 = schN0p a r := by unfold Pmd; omega
  have hP4 : 4 * schI a r ≤ schN0p a r := by have := (sch_bd ha hr hs).1; omega
  have hH : Q.Eqv (mq 2 * Q.abs (invSucc (schhd r) - 0) + mq 2 * Q.abs (invSucc (schhd r) - 0))
      (mq 2 * invSucc (24 * r - 1) + mq 2 * invSucc (24 * r - 1)) := by
    have e : Q.Eqv (Q.abs (invSucc (schhd r) - 0)) (invSucc (24 * r - 1)) := by
      have e0 : Q.Eqv (invSucc (schhd r) - 0) (invSucc (schhd r)) := by
        show Q.Eqv (invSucc (schhd r) + -0) (invSucc (schhd r))
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; push_cast; iring
      exact Q.eqv_trans (Q.abs_of_nonneg (Q.le_trans (invSucc_nonneg _) (Q.le_of_eqv (Q.eqv_symm e0)))) e0
    exact Q.add_respects (Q.mul_respects (Q.eqv_refl _) e) (Q.mul_respects (Q.eqv_refl _) e)
  rw [hP0', hP0, hN0]
  iset H := mq 2 * invSucc (24 * r - 1) + mq 2 * invSucc (24 * r - 1) with hHd
  have hH0 : Q.Le 0 H := Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg _)) (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg _))
  -- the two inner blocks
  have hX : Q.Le (H * H * (mq (24 * r) * u + u) + mq 64 * (mq 2 * invSucc (24 * r - 1)) * (u + u)) (mq 12 * u * invSucc (r - 1)) := by
    have a1 : Q.Le (H * H * (mq (24 * r) * u + u)) (u * invSucc (r - 1)) := by
      refine Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring :
          Q.Eqv (H * H * (mq (24 * r) * u + u)) (u * (H * H * (mq (24 * r) + 1))))) ?_
      exact Q.mul_le_mul hu0 (Q.le_refl _) (Q.mul_nonneg (Q.mul_nonneg hH0 hH0) (Q.add_nonneg (ofInt_nonneg _) (by decide)))
        (coefG1 hr)
    have a2 : Q.Le (mq 64 * (mq 2 * invSucc (24 * r - 1)) * (u + u)) (u * (mq 11 * invSucc (r - 1))) := by
      refine Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring :
          Q.Eqv (mq 64 * (mq 2 * invSucc (24 * r - 1)) * (u + u)) (u * (mq 64 * (mq 2 * invSucc (24 * r - 1)) * 2)))) ?_
      exact Q.mul_le_mul hu0 (Q.le_refl _) (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _)
        (invSucc_nonneg _))) (by decide)) (coefG2 hr)
    refine Q.le_trans (Q.add_le_add a1 a2) (Q.le_of_eqv ?_)
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  -- the outer term
  have hi1 : 1 ≤ schI a r := by have := schI_pos ha hr; omega
  have hi : 655360 * r ≤ schI a r := by
    unfold schI; rw [show (2 : Nat) ^ 18 = 262144 from rfl] at ha18; omega
  have hY : Q.Le (mq 2 * (mq 64 * mq eN1 * (mq 2 * invSucc (schN0p a r)) *
      (mq (2 ^ (20 * schI a r + 13) * cSN) * invSucc (schmη a r) + mq (2 ^ (20 * schI a r + 13) * cSN) * invSucc (schmη a r))))
      (u * invSucc (r - 1)) := by
    refine Q.le_trans (Q.le_of_eqv (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _) (Q.add_respects hT hT)))) ?_
    refine Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
      show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring :
        Q.Eqv (mq 2 * (mq 64 * mq eN1 * (mq 2 * invSucc (schN0p a r)) * (mq 1024 * u + mq 1024 * u)))
          (u * (mq 2 * (mq 64 * mq eN1 * (mq 2 * invSucc (schN0p a r))) * 2 * mq 1024)))) ?_
    exact Q.mul_le_mul hu0 (Q.le_refl _) (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg 2) (Q.mul_nonneg
      (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))) (by decide))
        (ofInt_nonneg _)) (coefG3' hr hP4 hi)
  -- the sum
  refine Q.le_trans (Q.le_of_eqv (Q.add_respects (Q.add_respects (Q.add_respects (Q.mul_respects (Q.mul_respects hH hH)
    (Q.eqv_refl _)) (Q.eqv_refl _)) (Q.add_respects (Q.mul_respects (Q.mul_respects hH hH) (Q.eqv_refl _)) (Q.eqv_refl _)))
    (Q.eqv_refl _))) ?_
  refine Q.le_trans (Q.add_le_add (Q.add_le_add hX hX) hY) (Q.le_trans ?_ (Q.le_refl _))
  have hv0 : Q.Le 0 (u * invSucc (r - 1)) := Q.mul_nonneg hu0 (invSucc_nonneg _)
  refine Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring :
    Q.Eqv (mq 12 * u * invSucc (r - 1) + mq 12 * u * invSucc (r - 1) + u * invSucc (r - 1)) (mq 25 * (u * invSucc (r - 1))))) ?_
  refine Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (ofInt_le (by decide : (25 : Int) ≤ 32)) hv0 (Q.le_refl _)) (Q.le_of_eqv ?_)
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem mq_inv_le {A B m : Nat} (h : A ≤ B * (m + 1)) : Q.Le (mq A * invSucc m) (mq B) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  have hZ := Int.ofNat_le.mpr h; push_cast at hZ ⊢; simp only [Int.mul_one, Int.one_mul]; exact hZ

/-- `2¹⁵ · s · (2^(20I+13) c) = 2^(20I+28) c s`, with every quantity abstract. -/
private theorem pow_shift15 (I c s : Nat) : 32768 * s * (2 ^ (20 * I + 13) * c) = 2 ^ (20 * I + 28) * c * s := by
  have h : 2 ^ (20 * I + 28) = 2 ^ (20 * I + 13) * 32768 := by
    rw [show 20 * I + 28 = (20 * I + 13) + 15 by omega, Nat.pow_add 2 (20 * I + 13) 15]
  rw [h]; generalize 2 ^ (20 * I + 13) = X; iring


/-- **`Q₂ᴷ` on the schedule**: `q2B ≤ 2^{20i+28}c_S`. -/
theorem sch_Q2 {a r : Nat} (ha : 1 ≤ a) (hr : 1 ≤ r) (hs : 15 * r ≤ schS a r) :
    R.Le (q2B (schS' a r) (schC0 a r) (schN a r) (schN1 a r) (schS0 a r) (schL4 a r) (selBb (schN a r)) (SbE (schmη a r)))
      (R.ofQ (mq (2 ^ (20 * schI a r + 28) * cSN))) := by
  refine R.le_trans (q2B_le (e := schS' a r) (sch_TU ha hr hs) (sch_TV ha hr hs)) (R.ofQ_le ?_)
  have h5 : eN1 = 5 := by decide
  rw [h5]
  iset X := 2 ^ (20 * schI a r + 13) * cSN with hX
  refine Q.le_trans (Q.le_of_eqv (by as_aux_lemma => (unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; iring) :
    Q.Eqv (mq 2 * (mq 5 * (mq (schS' a r + 1) * (mq X * invSucc (schmη a r)) + mq X * invSucc (schmη a r))))
      (mq (10 * (schS' a r + 2) * X) * invSucc (schmη a r)))) (mq_inv_le ?_)
  have hSb := (sch_bd ha hr hs).2.2.2.1
  have e2 : schmη a r = 2 * schS a r := rfl
  rw [e2, hX]
  have hc : 10 * (schS' a r + 2) ≤ 32768 * (2 * schS a r + 1) := by unfold schI at hSb; omega
  calc 10 * (schS' a r + 2) * (2 ^ (20 * schI a r + 13) * cSN)
      ≤ 32768 * (2 * schS a r + 1) * (2 ^ (20 * schI a r + 13) * cSN) := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (20 * schI a r + 28) * cSN * (2 * schS a r + 1) := pow_shift15 (schI a r) cSN (2 * schS a r + 1)

end Cx

end TDLean.Constructive
