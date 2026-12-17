/-
  TDLean.Constructive.CxLem13C -- **A5f (Selberg): dyadic bounds for integrals over symmetric intervals**.

  `‖∫_{−b}^{b} f‖ ≤ ‖∫_{−a}^{a} f‖ + 4(b − a)C` when `‖f‖ ≤ C` on `a ≤ |t| ≤ b` (`sym_step`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLem13B
import TDLean.Constructive.CxHardyComb

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem absQ_mq (n M : Nat) (h : n ≤ M) : Q.Le (Q.abs (mq n)) (mq M) := by
  unfold Q.Le Q.abs mq ofInt
  show (((n : Int)).natAbs : Int) * 1 ≤ (M : Int) * 1
  rw [Int.natAbs_natCast]; omega

theorem absQ_negmq (n M : Nat) (h : n ≤ M) : Q.Le (Q.abs (-mq n)) (mq M) := by
  unfold Q.Le Q.abs mq ofInt; simp only [neg_num, neg_den]
  show ((-(n : Int)).natAbs : Int) * 1 ≤ (M : Int) * 1
  rw [Int.natAbs_neg, Int.natAbs_natCast]; omega

theorem qlt_negmq {a b : Nat} (h : a < b) : Q.Lt (-mq b) (-mq a) := by
  unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega

theorem qlt_mq {a b : Nat} (h : a < b) : Q.Lt (mq a) (mq b) := by
  unfold Q.Lt mq ofInt; simp only; push_cast; omega

theorem qlt_negmq_mq {a b : Nat} (h : 0 < a + b) : Q.Lt (-mq a) (mq b) := by
  unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega

theorem negofQ_eqv (q : Q) : R.Eqv (-R.ofQ q) (R.ofQ (-q)) :=
  RE.eqv [] (e1 := .neg (.const q)) (e2 := .const (-q)) fun _ => Q.eqv_refl _

/-- **One step**: from `[−a, a]` to `[−b, b]`. -/
theorem sym_step {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y))
    {a b : Nat} (ha : 0 < a) (hab : a < b) (hbM : b ≤ M) {C : R} (hC : R.Le (R.ofQ 0) C)
    (hb : ∀ y, R.Le (R.ofQ (mq a)) (R.abs y) → R.Le (R.abs y) (R.ofQ (mq b)) → R.Le (norm (f y)) C) :
    R.Le (norm (intI f hf (absQ_negmq b M hbM) (absQ_mq b M hbM)))
      (norm (intI f hf (absQ_negmq a M (by omega)) (absQ_mq a M (by omega))) + C * R.ofQ (mq (4 * (b - a)))) := by
  have haM : a ≤ M := by omega
  have s1 := intI_split hf hfe (absQ_negmq b M hbM) (absQ_negmq a M haM) (absQ_mq b M hbM) (qlt_negmq hab) (qlt_negmq_mq (by omega))
  have s2 := intI_split hf hfe (absQ_negmq a M haM) (absQ_mq a M haM) (absQ_mq b M hbM) (qlt_negmq_mq (by omega)) (qlt_mq hab)
  have bL := intI_bound_on hf (absQ_negmq b M hbM) (absQ_negmq a M haM) (Q.le_of_lt (qlt_negmq hab)) hC
    fun y h1 h2 => hb y
      (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq a)) (e2 := .neg (.const (-mq a)))
        fun _ => by simp only [RE.ev]; qeqA)) (R.neg_le_neg h2)) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))))
      (R.abs_le_of_both (R.le_trans h2 (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega)))
        (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-mq b))) (e2 := .const (mq b))
          fun _ => by simp only [RE.ev]; qeqA))))
  have bR := intI_bound_on hf (absQ_mq a M haM) (absQ_mq b M hbM) (Q.le_of_lt (qlt_mq hab)) hC
    fun y h1 h2 => hb y (R.le_trans h1 (R.le_abs_self' _))
      (R.abs_le_of_both h2 (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv (negofQ_eqv _))
        (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega)))))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans s1 (add_respects (eqv_refl _) s2))) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add bL (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) bR))) (R.le_of_eqv ?_)))
  have q1 : Q.Eqv (Q.abs (-mq a - -mq b)) (mq (b - a)) := by
    show ((-(a : Int) * 1 + -(-(b : Int)) * 1).natAbs : Int) * 1 = ((b - a : Nat) : Int) * (1 * 1)
    rw [show -(a : Int) * 1 + -(-(b : Int)) * 1 = ((b - a : Nat) : Int) by push_cast [Int.natCast_sub (Nat.le_of_lt hab)]; iring,
      Int.natAbs_natCast]; iring
  have q2 : Q.Eqv (Q.abs (mq b - mq a)) (mq (b - a)) := by
    show (((b : Int) * 1 + -(a : Int) * 1).natAbs : Int) * 1 = ((b - a : Nat) : Int) * (1 * 1)
    rw [show (b : Int) * 1 + -(a : Int) * 1 = ((b - a : Nat) : Int) by push_cast [Int.natCast_sub (Nat.le_of_lt hab)]; iring,
      Int.natAbs_natCast]; iring
  refine R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv q1)) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv q1)))
    (R.add_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv q2)) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv q2))))) ?_
  exact RE.eqv [C, norm (intI f hf (absQ_negmq a M haM) (absQ_mq a M haM))]
    (e1 := .add (.add (.mul (.var 0) (.const (mq (b - a)))) (.mul (.var 0) (.const (mq (b - a)))))
      (.add (.var 1) (.add (.mul (.var 0) (.const (mq (b - a)))) (.mul (.var 0) (.const (mq (b - a)))))))
    (e2 := .add (.var 1) (.mul (.var 0) (.const (mq (4 * (b - a)))))) fun _ => by simp only [RE.ev]; qeqA

theorem pow4_pos : ∀ k : Nat, 0 < 4 ^ k
  | 0 => Nat.one_pos
  | k + 1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (pow4_pos k) (by decide)

theorem pow4_lt (k : Nat) : 4 ^ k < 4 ^ (k + 1) := by
  rw [Nat.pow_succ]; have := pow4_pos k; omega

theorem pow4_mono {a b : Nat} (h : a ≤ b) : 4 ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by decide) h

/-- `Σ_{i<n} C(a+i)·12·4^{a+i}`. -/
def dsumC (C : Nat → R) (a : Nat) : Nat → R
  | 0 => R.ofQ 0
  | n + 1 => dsumC C a n + C (a + n) * R.ofQ (mq (4 * (4 ^ (a + n + 1) - 4 ^ (a + n))))

/-- **Iterated steps** from `[−4^a, 4^a]` to `[−4^{a+n}, 4^{a+n}]`. -/
theorem sym_sum {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y))
    (C : Nat → R) (hC : ∀ k, R.Le (R.ofQ 0) (C k)) (a : Nat) :
    ∀ n (hn : 4 ^ (a + n) ≤ M),
    (∀ k, a ≤ k → k < a + n → ∀ y, R.Le (R.ofQ (mq (4 ^ k))) (R.abs y) → R.Le (R.abs y) (R.ofQ (mq (4 ^ (k + 1)))) →
      R.Le (norm (f y)) (C k)) →
    R.Le (norm (intI f hf (absQ_negmq (4 ^ (a + n)) M hn) (absQ_mq (4 ^ (a + n)) M hn)))
      (norm (intI f hf (absQ_negmq (4 ^ a) M (Nat.le_trans (pow4_mono (Nat.le_add_right a n)) hn))
        (absQ_mq (4 ^ a) M (Nat.le_trans (pow4_mono (Nat.le_add_right a n)) hn))) + dsumC C a n)
  | 0, hn, _ => R.le_of_eqv (RE.eqv [norm (intI f hf (absQ_negmq (4 ^ (a + 0)) M hn) (absQ_mq (4 ^ (a + 0)) M hn))]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by simp only [RE.ev]; qeqA)
  | n + 1, hn, hb => by
    have hn' : 4 ^ (a + n) ≤ M := Nat.le_trans (pow4_mono (by omega)) hn
    have ih := sym_sum hf hfe C hC a n hn' (fun k h1 h2 => hb k h1 (by omega))
    have st := sym_step hf hfe (a := 4 ^ (a + n)) (b := 4 ^ (a + n + 1)) (pow4_pos _) (pow4_lt _) hn (hC (a + n))
      (fun y h1 h2 => hb (a + n) (Nat.le_add_right _ _) (by omega) y h1 h2)
    refine R.le_trans st (R.le_trans (R.add_le_add ih (R.le_refl _)) (R.le_of_eqv ?_))
    exact RE.eqv [norm (intI f hf (absQ_negmq (4 ^ a) M (Nat.le_trans (pow4_mono (Nat.le_add_right a n)) hn'))
        (absQ_mq (4 ^ a) M (Nat.le_trans (pow4_mono (Nat.le_add_right a n)) hn'))), dsumC C a n,
        C (a + n) * R.ofQ (mq (4 * (4 ^ (a + n + 1) - 4 ^ (a + n))))]
      (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun _ => by simp only [RE.ev]; qeqA

end Cx

end TDLean.Constructive
