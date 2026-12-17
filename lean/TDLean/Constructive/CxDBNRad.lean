/-
  TDLean.Constructive.CxDBNRad -- **W1216: the coefficients of coshⁿ (Rademacher moments) and their two-sided
  bounds** (de Bruijn plan, Part C, first module).

  Let `c_{n,k}` be the coefficient of `x^{2k}` in `cosh(x)ⁿ`, i.e. `E[S_n^{2k}]/(2k)!` for a sum `S_n` of `n` independent
  signs (`Cx.dbrC`, by the convolution recursion `c_{n+1,k} = Σ_{i ≤ k} c_{n,i}/(2(k−i))!`, `c_{0,k} = δ_{k0}`).
  In the coordinate `y = iz` the `n`-fold cosine step `cos(λD)ⁿ` acts on `y^{2m}` with the weights `λ^{2k}c_{n,k}`
  (part C, next module), and `λ² = 2t/n` turns them into `tᵏ/k!` as `n → ∞`. This module proves the bounds:

  * `Cx.dbr_nonneg`; `Cx.dbr_tm2`: `1/(2j)! ≤ (1/2)ʲ/j!`;
  * **`Cx.dbr_up`**: `c_{n,k} ≤ (n/2)ᵏ/k!` (`coshⁿ ≤ e^{nx²/2}` coefficientwise; from `Cx.tm_add`, the binomial
    theorem of `ExpAdd`);
  * `Cx.dbrF n k = n(n−1)⋯(n−k+1)`, `Cx.dbrF_succ`, `Cx.dbrF_le`, **`Cx.dbr_lo`**: `c_{n,k} ≥ n(n−1)⋯(n−k+1)/(2ᵏk!)`;
  * **`Cx.dbrF_pow`**: `nᵏ·n ≤ n(n−1)⋯(n−k+1)·n + k²·nᵏ` (so the two bounds agree up to a factor `1 − k²/n`).

  Combinatorics only. Nothing here concerns `ζ`; RH is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNDef
import TDLean.Constructive.ExpAdd
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The coefficients of `coshⁿ` -/

/-- **`c_{n,k}`**, the coefficient of `x^{2k}` in `cosh(x)ⁿ`. -/
def dbrC : Nat → Nat → Q
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k => sumTo (fun i => dbrC n i * tm (mq 1) (2 * (k - i))) k

theorem dbr_sum_nonneg {f : Nat → Q} : ∀ {k : Nat}, (∀ i, i ≤ k → Q.Le 0 (f i)) → Q.Le 0 (sumTo f k)
  | 0, h => h 0 (Nat.le_refl 0)
  | _ + 1, h => Q.add_nonneg (dbr_sum_nonneg fun i hi => h i (Nat.le_succ_of_le hi)) (h _ (Nat.le_refl _))

theorem dbr_nonneg : ∀ n k, Q.Le 0 (dbrC n k)
  | 0, 0 => by decide
  | 0, _ + 1 => Q.le_refl _
  | n + 1, _ => dbr_sum_nonneg fun i _ => Q.mul_nonneg (dbr_nonneg n i) (tm_nonneg 1 _)

/-- `1/(2j)! ≤ (1/2)ʲ/j!`. -/
theorem dbr_tm2 : ∀ j, Q.Le (tm (mq 1) (2 * j)) (tm (invSucc 1) j)
  | 0 => Q.le_refl _
  | j + 1 => by
    have ih := dbr_tm2 j
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 from by omega]
    show Q.Le (tm (mq 1) (2 * j) * mq 1 * invSucc (2 * j) * mq 1 * invSucc (2 * j + 1))
      (tm (invSucc 1) j * invSucc 1 * invSucc j)
    have h0 := tm_nonneg 1 (2 * j)
    have hq : Q.Le (mq 1 * invSucc (2 * j) * mq 1 * invSucc (2 * j + 1)) (invSucc 1 * invSucc j) := by
      have m0 := Q.mul_le_mul (invSucc_nonneg (2 * j)) (invSucc_le_one (2 * j)) (invSucc_nonneg (2 * j + 1))
        (Q.le_refl (invSucc (2 * j + 1)))
      refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans m0 (Q.le_of_eqv ?_))
      · unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
      · unfold Q.Eqv invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; iring
    have hq0 : Q.Le 0 (mq 1 * invSucc (2 * j) * mq 1 * invSucc (2 * j + 1)) :=
      Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg 1) (invSucc_nonneg _)) (ofInt_nonneg 1)) (invSucc_nonneg _)
    have m := Q.mul_le_mul h0 ih hq0 hq
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans m (Q.le_of_eqv ?_))
    · generalize tm (mq 1) (2 * j) = a
      unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring
    · generalize tm (invSucc 1) j = a
      unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

theorem dbr_half (n : Nat) : Q.Eqv (mq n * invSucc 1 + invSucc 1) (mq (n + 1) * invSucc 1) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- **`c_{n,k} ≤ (n/2)ᵏ/k!`** (`coshⁿ ≤ e^{nx²/2}` coefficientwise). -/
theorem dbr_up : ∀ n k, Q.Le (dbrC n k) (tm (mq n * invSucc 1) k)
  | 0, 0 => Q.le_refl _
  | 0, k + 1 => tm_nonneg_of (Q.mul_nonneg (ofInt_nonneg 0) (invSucc_nonneg 1)) (k + 1)
  | n + 1, k => by
    show Q.Le (sumTo (fun i => dbrC n i * tm (mq 1) (2 * (k - i))) k) _
    refine Q.le_trans (sumTo_le fun i _ => Q.mul_le_mul (dbr_nonneg n i) (dbr_up n i) (tm_nonneg 1 _)
      (dbr_tm2 (k - i))) (Q.le_of_eqv ?_)
    exact Q.eqv_trans (Q.eqv_symm (tm_add _ _ k)) (tm_respects (dbr_half n) k)

/-! ## The lower bound -/

/-- The falling factorial `n(n−1)⋯(n−k+1)`. -/
def dbrF (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => dbrF n k * (n - k)

theorem dbrF_succ (n : Nat) : ∀ k, dbrF (n + 1) (k + 1) = dbrF n (k + 1) + (k + 1) * dbrF n k
  | 0 => by show 1 * (n + 1 - 0) = 1 * (n - 0) + (0 + 1) * 1; omega
  | k + 1 => by
    have ih := dbrF_succ n k
    show dbrF (n + 1) (k + 1) * (n + 1 - (k + 1)) = dbrF n (k + 1) * (n - (k + 1)) + (k + 1 + 1) * dbrF n (k + 1)
    rw [ih]
    have e : dbrF n (k + 1) = dbrF n k * (n - k) := rfl
    rcases Nat.lt_or_ge k n with h | h
    · obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
      rw [show k + 1 + d + 1 - (k + 1) = d + 1 from by omega, show k + 1 + d - (k + 1) = d from by omega]
      rw [e, show k + 1 + d - k = d + 1 from by omega]; iring
    · have h0 : dbrF n (k + 1) = 0 := by rw [e, show n - k = 0 from by omega, Nat.mul_zero]
      rw [h0, show n + 1 - (k + 1) = 0 from by omega]; simp

theorem dbrF_le (n : Nat) : ∀ k, dbrF n k ≤ n ^ k
  | 0 => Nat.le_refl _
  | k + 1 => by
    show dbrF n k * (n - k) ≤ n ^ (k + 1)
    rw [Nat.pow_succ]; exact Nat.mul_le_mul (dbrF_le n k) (Nat.sub_le _ _)

theorem dbr_sum_ge {f : Nat → Q} : ∀ {k : Nat}, (∀ i, i ≤ k → Q.Le 0 (f i)) → Q.Le (f k) (sumTo f k)
  | 0, _ => Q.le_refl _
  | _ + 1, h => Q.le_add_of_nonneg_left (dbr_sum_nonneg fun i hi => h i (Nat.le_succ_of_le hi))

theorem dbr_lo_q (a b k : Nat) (t : Q) :
    Q.Eqv (mq a * (t * invSucc 1 * invSucc k) + mq b * t * (mq 1 * mq 1 * invSucc 0 * mq 1 * invSucc 1))
      (mq (a + (k + 1) * b) * (t * invSucc 1 * invSucc k)) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
  push_cast; iring

/-- **`c_{n,k} ≥ n(n−1)⋯(n−k+1)/(2ᵏk!)`**. -/
theorem dbr_lo : ∀ n k, Q.Le (mq (dbrF n k) * tm (invSucc 1) k) (dbrC n k)
  | 0, 0 => by decide
  | 0, k + 1 => by
    show Q.Le (mq (dbrF 0 k * (0 - k)) * tm (invSucc 1) (k + 1)) 0
    rw [Nat.zero_sub, Nat.mul_zero]
    refine Q.le_of_eqv ?_
    generalize tm (invSucc 1) (k + 1) = t
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring
  | n + 1, 0 => by
    have ih := dbr_lo n 0
    show Q.Le (mq 1 * 1) (dbrC n 0 * tm (mq 1) (2 * (0 - 0)))
    refine Q.le_trans ih (Q.le_of_eqv ?_)
    show Q.Eqv (dbrC n 0) (dbrC n 0 * 1)
    generalize dbrC n 0 = a
    unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring
  | n + 1, k + 1 => by
    have i0 := dbr_lo n k
    have i1 := dbr_lo n (k + 1)
    show Q.Le _ (sumTo (fun i => dbrC n i * tm (mq 1) (2 * (k + 1 - i))) k +
      dbrC n (k + 1) * tm (mq 1) (2 * (k + 1 - (k + 1))))
    have hf : ∀ i, i ≤ k → Q.Le 0 (dbrC n i * tm (mq 1) (2 * (k + 1 - i))) :=
      fun i _ => Q.mul_nonneg (dbr_nonneg n i) (tm_nonneg 1 _)
    have s := dbr_sum_ge hf
    rw [show 2 * (k + 1 - k) = 0 + 1 + 1 from by omega] at s
    rw [show 2 * (k + 1 - (k + 1)) = 0 from by omega]
    have t0 : Q.Le (mq (dbrF n k) * tm (invSucc 1) k * tm (mq 1) (0 + 1 + 1))
        (dbrC n k * tm (mq 1) (0 + 1 + 1)) := Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg _)
      (tm_nonneg_of (invSucc_nonneg 1) k)) i0 (tm_nonneg 1 _) (Q.le_refl _)
    have t1 : Q.Le (mq (dbrF n (k + 1)) * tm (invSucc 1) (k + 1) * tm (mq 1) 0)
        (dbrC n (k + 1) * tm (mq 1) 0) := Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg _)
      (tm_nonneg_of (invSucc_nonneg 1) (k + 1))) i1 (tm_nonneg 1 _) (Q.le_refl _)
    refine Q.le_trans ?_ (Q.add_le_add (Q.le_trans t0 s) t1)
    rw [dbrF_succ]
    refine Q.le_of_eqv (Q.eqv_symm ?_)
    show Q.Eqv (mq (dbrF n k) * tm (invSucc 1) k * (1 * mq 1 * invSucc 0 * mq 1 * invSucc 1) +
      mq (dbrF n (k + 1)) * (tm (invSucc 1) k * invSucc 1 * invSucc k) * 1)
      (mq (dbrF n (k + 1) + (k + 1) * dbrF n k) * (tm (invSucc 1) k * invSucc 1 * invSucc k))
    generalize tm (invSucc 1) k = t
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; iring

/-! ## Falling factorials against powers -/

/-- **`nᵏ·n ≤ n(n−1)⋯(n−k+1)·n + k²·nᵏ`**. -/
theorem dbrF_pow (n : Nat) : ∀ k, n ^ k * n ≤ dbrF n k * n + k * k * n ^ k
  | 0 => by
    show n ^ 0 * n ≤ 1 * n + 0 * 0 * n ^ 0
    rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_add_right _ _
  | k + 1 => by
    have ih := dbrF_pow n k
    have hle := dbrF_le n k
    show n ^ (k + 1) * n ≤ dbrF n k * (n - k) * n + (k + 1) * (k + 1) * n ^ (k + 1)
    rw [Nat.pow_succ]
    rcases Nat.lt_or_ge k n with h | h
    · obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
      rw [show k + d - k = d from by omega]
      have h1 : dbrF (k + d) k * k ≤ (k + d) ^ k * k := Nat.mul_le_mul_right _ hle
      have e1 : (k + d) ^ k * (k + d) * (k + d) = ((k + d) ^ k * (k + d)) * (k + d) := rfl
      have m1 := Nat.mul_le_mul_right (k + d) ih
      have e2 : (dbrF (k + d) k * (k + d) + k * k * (k + d) ^ k) * (k + d) =
          dbrF (k + d) k * d * (k + d) + dbrF (k + d) k * k * (k + d) + k * k * ((k + d) ^ k * (k + d)) := by iring
      rw [e2] at m1
      have m2 := Nat.mul_le_mul_right (k + d) h1
      have e3 : (k + 1) * (k + 1) * ((k + d) ^ k * (k + d)) =
          k * k * ((k + d) ^ k * (k + d)) + 2 * ((k + d) ^ k * k * (k + d)) + (k + d) ^ k * (k + d) := by iring
      rw [e3]
      have e4 : (k + d) ^ k * k * (k + d) ≤ 2 * ((k + d) ^ k * k * (k + d)) := by omega
      omega
    · have h0 : n - k = 0 := by omega
      rw [h0, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
      have : n ^ k * n ≤ k * k * n ^ k := by
        have := Nat.mul_le_mul_left (n ^ k) h
        calc n ^ k * n ≤ n ^ k * k := this
          _ ≤ n ^ k * (k * k) := Nat.mul_le_mul_left _ (Nat.le_mul_self k)
          _ = k * k * n ^ k := Nat.mul_comm _ _
      calc n ^ k * n * n ≤ k * k * n ^ k * n := Nat.mul_le_mul_right _ this
        _ ≤ (k + 1) * (k + 1) * (n ^ k * n) := by
          have : k * k ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ k)
          calc k * k * n ^ k * n = k * k * (n ^ k * n) := by iring
            _ ≤ (k + 1) * (k + 1) * (n ^ k * n) := Nat.mul_le_mul_right _ this

end Cx

end TDLean.Constructive
