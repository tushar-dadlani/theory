/-
  TDLean.Constructive.CxCosFix -- **a fixed-point evaluator for `cos`** at rationals of any size:
  `cos a` within `M^K/K!` of `cosT a K` for `|a| ≤ M`, `2M ≤ K` (`R.cos_ofQ_geM`, `R.cos_ofQ_leM`), and
  rounded alternating sums bracketing `cosT` (`Cx.cosLo_le`, `Cx.cosHi_ge`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxExpFix

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem R.ofSeries_ofQ_closeM (S : Series) {a : Q} {M : Nat} (ha : Q.Le (Q.abs a) (mq M)) {K : Nat}
    (hK : 2 * M ≤ K) (n : Nat) :
    Q.Le (Q.abs ((R.ofSeries S (R.ofQ a)).seq n - S.P a K)) (tm (mq M) K + invSucc n) := by
  change Q.Le (Q.abs (S.P a (deg (R.bound (R.ofQ a)) n) - S.P a K)) _
  have hu : Q.Le (Q.abs a) (mq (R.bound (R.ofQ a))) := R.bound_spec (R.ofQ a) 0
  cases Nat.decLe K (deg (R.bound (R.ofQ a)) n) with
  | isTrue h =>
    exact Q.le_trans (S.tail ha hK h) (Q.le_add_of_nonneg_right (invSucc_nonneg n))
  | isFalse h =>
    have t := Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (S.tail hu (le_deg _ n) (Nat.le_of_lt (Nat.lt_of_not_le h)))) (tm_deg_le _ n))
      (invSucc_anti (show n ≤ 2 * n + 1 by omega))
    exact Q.le_trans t (Q.le_add_of_nonneg_left (tm_nonneg _ K))

theorem R.cos_ofQ_geM {a : Q} {M : Nat} (ha : Q.Le (Q.abs a) (mq M)) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.ofQ (cosT a K + -(tm (mq M) K))) (R.cos (R.ofQ a)) := fun n =>
  shift_ge (Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
    (R.ofSeries_ofQ_closeM cosSeries ha hK n))) (invSucc_nonneg n)

theorem R.cos_ofQ_leM {a : Q} {M : Nat} (ha : Q.Le (Q.abs a) (mq M)) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.cos (R.ofQ a)) (R.ofQ (cosT a K + tm (mq M) K)) := fun n =>
  shift_le (Q.le_add_of_abs_sub_le (R.ofSeries_ofQ_closeM cosSeries ha hK n)) (invSucc_nonneg n)

namespace Cx

/-- Rounded lower sum of `cosT`. -/
def cosLo (P : Nat) (q : Q) : Nat → Q
  | 0 => 1
  | K + 1 => rdn P (cosLo P q K + (if (K + 1) % 2 = 0 then tmLo P q (2 * (K + 1)) else -tmHi P q (2 * (K + 1))))

/-- Rounded upper sum of `cosT`. -/
def cosHi (P : Nat) (q : Q) : Nat → Q
  | 0 => 1
  | K + 1 => rup P (cosHi P q K + (if (K + 1) % 2 = 0 then tmHi P q (2 * (K + 1)) else -tmLo P q (2 * (K + 1))))

theorem cosLo_le (P : Nat) {q : Q} (hq : Q.Le 0 q) : ∀ K, Q.Le (cosLo P q K) (cosT q K)
  | 0 => Q.le_refl _
  | K + 1 => by
    show Q.Le (rdn P (cosLo P q K + _)) (cosT q K + TDLean.Constructive.sgn (K + 1) (tm q (2 * (K + 1))))
    refine Q.le_trans (rdn_le P _) ?_
    unfold TDLean.Constructive.sgn
    split
    · exact Q.add_le_add (cosLo_le P hq K) (tmLo_spec P hq _).2
    · exact Q.add_le_add (cosLo_le P hq K) (Q.neg_le_neg' (tmHi_spec P hq _))

theorem cosHi_ge (P : Nat) {q : Q} (hq : Q.Le 0 q) : ∀ K, Q.Le (cosT q K) (cosHi P q K)
  | 0 => Q.le_refl _
  | K + 1 => by
    show Q.Le (cosT q K + TDLean.Constructive.sgn (K + 1) (tm q (2 * (K + 1)))) (rup P (cosHi P q K + _))
    refine Q.le_trans ?_ (rup_ge P _)
    unfold TDLean.Constructive.sgn
    split
    · exact Q.add_le_add (cosHi_ge P hq K) (tmHi_spec P hq _)
    · exact Q.add_le_add (cosHi_ge P hq K) (Q.neg_le_neg' (tmLo_spec P hq _).2)

/-- **`cos q ≥ cosLo − M^K/K!`** for `0 ≤ q ≤ M`. -/
theorem cos_lo {q : Q} (hq : Q.Le 0 q) {M : Nat} (hM : Q.Le (Q.abs q) (mq M)) (P : Nat) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.ofQ (cosLo P q K + -(tm (mq M) K))) (R.cos (R.ofQ q)) :=
  R.le_trans (R.ofQ_le (Q.add_le_add (cosLo_le P hq K) (Q.le_refl _))) (R.cos_ofQ_geM hM hK)

/-- **`cos q ≤ cosHi + M^K/K!`**. -/
theorem cos_hi {q : Q} (hq : Q.Le 0 q) {M : Nat} (hM : Q.Le (Q.abs q) (mq M)) (P : Nat) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.cos (R.ofQ q)) (R.ofQ (cosHi P q K + tm (mq M) K)) :=
  R.le_trans (R.cos_ofQ_leM hM hK) (R.ofQ_le (Q.add_le_add (cosHi_ge P hq K) (Q.le_refl _)))

/-! ## Single-pass `cos` -/

/-- One step of the rounded alternating sum: terms of degree `2k → 2k+2`, sums of index `k → k+1`. -/
def cpStepF (P : Nat) (q : Q) (k : Nat) (st : (Q × Q) × (Q × Q)) : (Q × Q) × (Q × Q) :=
  (fun tl th => if (k + 1) % 2 = 0 then ((tl, th), (rdn P (st.2.1 + tl), rup P (st.2.2 + th)))
    else ((tl, th), (rdn P (st.2.1 + -th), rup P (st.2.2 + -tl))))
    (rdn P (rdn P (st.1.1 * q * invSucc (2 * k)) * q * invSucc (2 * k + 1)))
    (rup P (rup P (st.1.2 * q * invSucc (2 * k)) * q * invSucc (2 * k + 1)))

def cpStep (P : Nat) (q : Q) : Nat → (Q × Q) × (Q × Q)
  | 0 => ((1, 1), (1, 1))
  | k + 1 => cpStepF P q k (cpStep P q k)

theorem cpStep_spec (P : Nat) {q : Q} (hq : Q.Le 0 q) : ∀ k,
    (Q.Le 0 (cpStep P q k).1.1 ∧ Q.Le (cpStep P q k).1.1 (tm q (2 * k)) ∧ Q.Le (tm q (2 * k)) (cpStep P q k).1.2) ∧
      Q.Le (cpStep P q k).2.1 (cosT q k) ∧ Q.Le (cosT q k) (cpStep P q k).2.2
  | 0 => ⟨⟨one_nonneg, Q.le_refl _, Q.le_refl _⟩, Q.le_refl _, Q.le_refl _⟩
  | k + 1 => by
    obtain ⟨⟨h0, h1, h2⟩, h3, h4⟩ := cpStep_spec P hq k
    have c1 := invSucc_nonneg (2 * k)
    have c2 := invSucc_nonneg (2 * k + 1)
    have a0 := rdn_nonneg P (Q.mul_nonneg (Q.mul_nonneg h0 hq) c1)
    have a1 := Q.le_trans (rdn_le P _) (mul3_leQ h0 h1 hq c1)
    have tl0 := rdn_nonneg P (Q.mul_nonneg (Q.mul_nonneg a0 hq) c2)
    have tl1 : Q.Le (rdn P (rdn P ((cpStep P q k).1.1 * q * invSucc (2 * k)) * q * invSucc (2 * k + 1))) (tm q (2 * (k + 1))) :=
      Q.le_trans (rdn_le P _) (mul3_leQ a0 a1 hq c2)
    have b1 := Q.le_trans (mul3_leQ (tm_nonneg' hq _) h2 hq c1) (rup_ge P _)
    have th1 : Q.Le (tm q (2 * (k + 1))) (rup P (rup P ((cpStep P q k).1.2 * q * invSucc (2 * k)) * q * invSucc (2 * k + 1))) :=
      Q.le_trans (mul3_leQ (tm_nonneg' hq _) b1 hq c2) (rup_ge P _)
    rw [show cpStep P q (k + 1) = cpStepF P q k (cpStep P q k) from rfl]
    unfold cpStepF
    dsimp only
    have hc : cosT q (k + 1) = cosT q k + TDLean.Constructive.sgn (k + 1) (tm q (2 * (k + 1))) := rfl
    rw [hc]
    unfold TDLean.Constructive.sgn
    by_cases h : (k + 1) % 2 = 0
    · rw [if_pos h, if_pos h]
      exact ⟨⟨tl0, tl1, th1⟩, Q.le_trans (rdn_le P _) (Q.add_le_add h3 tl1),
          Q.le_trans (Q.add_le_add h4 th1) (rup_ge P _)⟩
    · rw [if_neg h, if_neg h]
      exact ⟨⟨tl0, tl1, th1⟩, Q.le_trans (rdn_le P _) (Q.add_le_add h3 (Q.neg_le_neg' th1)),
          Q.le_trans (Q.add_le_add h4 (Q.neg_le_neg' tl1)) (rup_ge P _)⟩


/-- Single-pass version of `cos_lo`. -/
theorem cos_lo_step {q : Q} (hq : Q.Le 0 q) {M : Nat} (hM : Q.Le (Q.abs q) (mq M)) (P : Nat) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.ofQ ((cpStep P q K).2.1 + -(tm (mq M) K))) (R.cos (R.ofQ q)) :=
  R.le_trans (R.ofQ_le (Q.add_le_add (cpStep_spec P hq K).2.1 (Q.le_refl _))) (R.cos_ofQ_geM hM hK)

/-- Single-pass version of `cos_hi`. -/
theorem cos_hi_step {q : Q} (hq : Q.Le 0 q) {M : Nat} (hM : Q.Le (Q.abs q) (mq M)) (P : Nat) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.cos (R.ofQ q)) (R.ofQ ((cpStep P q K).2.2 + tm (mq M) K)) :=
  R.le_trans (R.cos_ofQ_leM hM hK) (R.ofQ_le (Q.add_le_add (cpStep_spec P hq K).2.2 (Q.le_refl _)))

end Cx

end TDLean.Constructive
