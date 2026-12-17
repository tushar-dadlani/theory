/-
  TDLean.Constructive.E -- `e = Σ 1/t!` as a constructive real, through completeness.

  A test of the completeness layer: the partial sums `Sᵢ = Σ_{t ≤ i} 1/t!` form a Cauchy sequence
  with the explicit modulus `μ k = k + 1`, because the tail telescopes:

      1/(q+2)! + 1/(q+2) ≤ 1/(q+1)      so      S_{p+1+d} + 1/(p+d+1) ≤ S_{p+1} + 1/(p+1),

  and `e` is `CauchySeq.lim` of it: a diagonal, computed, no choice.
-/
import TDLean.Constructive.Complete
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-- `1/t!`. -/
def term (t : Nat) : Q := ⟨1, fact t, fact_pos t⟩

/-- `Sᵢ = Σ_{t ≤ i} 1/t!`. -/
def partialE : Nat → Q
  | 0 => term 0
  | i + 1 => partialE i + term (i + 1)

theorem term_nonneg (t : Nat) : Le 0 (term t) := by
  unfold Le; change (0 : Int) * ((fact t : Nat) : Int) ≤ 1 * 1; rw [Int.zero_mul]; decide

/-- The partial sums increase. -/
theorem partialE_mono (i : Nat) : ∀ d, Le (partialE i) (partialE (i + d))
  | 0 => Q.le_refl _
  | d + 1 => Q.le_trans (partialE_mono i d) (Q.le_add_of_nonneg_right (term_nonneg _))

/-- `1/(q+2)! + 1/(q+2) ≤ 1/(q+1)`: from `(q+1)(q+2) ≤ (q+2)!`. -/
theorem term_step (q : Nat) : Le (term (q + 2) + invSucc (q + 1)) (invSucc q) := by
  unfold Le; simp only [add_num, add_den]
  change (1 * ((q + 1 + 1 : Nat) : Int) + 1 * ((fact (q + 2) : Nat) : Int)) * ((q + 1 : Nat) :
      Int) ≤
    1 * (((fact (q + 2)) * (q + 1 + 1) : Nat) : Int)
  have hf : fact (q + 2) = (q + 2) * ((q + 1) * fact q) := rfl
  have h1 := fact_pos q
  rw [hf]
  have key : (q + 2) * (q + 1) ≤ (q + 2) * ((q + 1) * fact q) := by
    apply Nat.mul_le_mul_left
    exact Nat.le_mul_of_pos_right _ h1
  generalize (q + 2) * ((q + 1) * fact q) = F at key ⊢
  have e : (q + 2) * (q + 1) = q * q + 3 * q + 2 := by iring
  rw [e] at key
  have := Int.ofNat_le.2 key
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int] at this ⊢
  have e2 : (1 * ((q : Int) + 1 + 1) + 1 * F) * (q + 1) = q * q + 3 * q + 2 + F * (q + 1) := by iring
  have e3 : 1 * (F * ((q : Int) + 1 + 1)) = F * (q + 1) + F := by iring
  rw [e2, e3]; omega

/-- **The tail bound** (additive form): `S_{p+1+d} + 1/(p+d+1) ≤ S_{p+1} + 1/(p+1)`. -/
theorem tail (p : Nat) : ∀ d, Le (partialE (p + 1 + d) + invSucc (p + d)) (partialE (p + 1) +
    invSucc p)
  | 0 => Q.le_refl _
  | d + 1 => by
    -- `S_{a+1} + 1/(m+1) = S_a + (1/(m+2)! + 1/(m+1)) ≤ S_a + 1/m` with `m = p + d + 1`
    have h := Q.add_le_add (Q.le_refl (partialE (p + 1 + d))) (term_step (p + d))
    have e : Eqv (partialE (p + 1 + (d + 1)) + invSucc (p + (d + 1)))
        (partialE (p + 1 + d) + (term (p + d + 2) + invSucc (p + d + 1))) := by
      change Eqv (partialE (p + 1 + d) + term (p + 1 + d + 1) + invSucc (p + (d + 1))) _
      have h1 : p + 1 + d + 1 = p + d + 2 := by omega
      have h2 : p + (d + 1) = p + d + 1 := by omega
      rw [h1, h2]; exact Q.add_assoc _ _ _
    exact Q.le_trans (Q.le_of_eqv_of_le (Q.eqv_symm e) h) (tail p d)

/-- The partial sums as a Cauchy sequence of reals, with modulus `μ k = k + 1`. -/
def eSeq : CauchySeq where
  xs i := R.ofQ (partialE i)
  μ k := k + 1
  cauchy k i j hi hj n := by
    change Le (abs (partialE i - partialE j)) (invSucc k + (invSucc n + invSucc n))
    -- both one-sided bounds `S_i ≤ S_j + 1/(k+1)` and `S_j ≤ S_i + 1/(k+1)`, plus slack `2/(n+1)`
    have bnd : ∀ a b, k + 1 ≤ a → a ≤ b → Le (partialE b) (partialE a + invSucc k) := by
      intro a b ha hab
      obtain ⟨p, rfl⟩ : ∃ p, a = p + 1 := ⟨a - 1, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = p + 1 + d := ⟨b - (p + 1), by omega⟩
      have t := tail p d
      exact Q.le_trans (Q.le_add_of_nonneg_right (Q.invSucc_nonneg _))
        (Q.le_trans t (Q.add_le_add (Q.le_refl _) (Q.invSucc_anti (by omega))))
    have mono : ∀ a b, a ≤ b → Le (partialE a) (partialE b + invSucc k) := by
      intro a b hab
      obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
      exact Q.le_add_of_le (partialE_mono a d) (Q.invSucc_nonneg _)
    have slack : Le (invSucc k) (invSucc k + (invSucc n + invSucc n)) :=
      Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
    apply Q.le_trans _ slack
    cases Nat.decLe i j with
    | isTrue h => exact Q.abs_sub_le_of (mono i j h) (bnd i j hi h)
    | isFalse h =>
      exact Q.abs_sub_le_of (bnd j i hj (Nat.le_of_lt (Nat.lt_of_not_le h)))
        (mono j i (Nat.le_of_lt (Nat.lt_of_not_le h)))

/-- **`e`** as a constructive real. -/
def e : R := eSeq.lim

end TDLean.Constructive
