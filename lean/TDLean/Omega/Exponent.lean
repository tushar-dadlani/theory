/-
  TDLean.Omega.Exponent -- the matrix multiplication exponent ω, and its first bounds (L2).

  NOT a cross-verification file and NOT imported by TDLean.lean.

      ω(K) = inf { τ : ∃ C, ∀ n ≥ 1, R(n) ≤ C · n^τ },   R(n) = rank of ⟨n, n, n⟩ over K.

  This is the bilinear (rank) definition. That it agrees with the definition by total
  arithmetic operation count is Strassen's theorem, which is NOT formalised here; this
  file is about ω as defined above.

  Proved, for every field K:
  * `rk_ge`            -- rank of ⟨n, m, p⟩ is at least n·m (p ≥ 1): a matrix-rank argument;
  * `two_le_omega`     -- 2 ≤ ω;
  * `omega_le_three`   -- ω ≤ 3 (the schoolbook algorithm);
  * `omega_le_logb`    -- any algorithm with r products for k×k gives ω ≤ log_k r;
  * `omega_le_logb_two_seven`, `omega_lt_three` -- Strassen: ω ≤ log₂ 7 < 3.
-/
import TDLean.Omega.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log

namespace TDLean.Omega

open Filter Topology

/-! ## The lower bound: rank ≥ n·m -/

section LowerBound

-- As in `Omega.Basic`: finiteness of `L` is used in the proof of `rk_ge` (the rank is
-- attained), not in its statement.
set_option linter.unusedFintypeInType false

variable {K : Type*} [Field K]
variable {I J L ι : Type*} [Fintype I] [Fintype J] [Fintype L] [Fintype ι]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

omit [Fintype L] in
/-- A valid algorithm needs at least `|I|·|J|` products. Fix an output column `l₀`: the
    Brent equations say the `(I×J) × ι` matrix of `U`-coefficients, times the matrix
    `X t (a, j') = V t j' l₀ · W t a l₀`, is the identity on `I×J`. So
    `|I×J| = rank 1 ≤ rank U ≤ |ι|`. -/
theorem card_mul_le_of_valid [Nonempty L] (A : Alg K I J L ι) (h : A.Valid) :
    Fintype.card I * Fintype.card J ≤ Fintype.card ι := by
  let l₀ : L := Classical.arbitrary L
  let P : Matrix (I × J) ι K := fun ij t => A.U t ij.1 ij.2
  let X : Matrix ι (I × J) K := fun t aj => A.V t aj.2 l₀ * A.W t aj.1 l₀
  have hPX : P * X = 1 := by
    unfold Alg.Valid at h
    ext ⟨i, j⟩ ⟨a, j'⟩
    simp only [Matrix.mul_apply, P, X, ← mul_assoc, h, Matrix.one_apply, Prod.mk.injEq,
      and_true]
    by_cases hj : j = j' <;> by_cases hi : i = a <;> simp [hj, hi]
  calc Fintype.card I * Fintype.card J = (1 : Matrix (I × J) (I × J) K).rank := by
        rw [Matrix.rank_one, Fintype.card_prod]
    _ = (P * X).rank := by rw [hPX]
    _ ≤ P.rank := Matrix.rank_mul_le_left P X
    _ ≤ Fintype.card ι := Matrix.rank_le_card_width P

theorem rk_ge [Nonempty L] : Fintype.card I * Fintype.card J ≤ rk K I J L := by
  obtain ⟨A, hA⟩ := exists_valid_rk (K := K) (I := I) (J := J) (L := L)
  simpa using card_mul_le_of_valid A hA

/-- `n² ≤ R(n)`. -/
theorem sq_le_R (n : ℕ) : n ^ 2 ≤ R K n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [R, sq] using rk_ge (K := K) (I := Fin n) (J := Fin n) (L := Fin n)

end LowerBound

/-! ## ω -/

section Exponent

variable (K : Type*) [Field K]

/-- The exponents τ with `R(n) = O(n^τ)`. -/
def omegaSet : Set ℝ :=
  {τ | ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (R K n : ℝ) ≤ C * (n : ℝ) ^ τ}

/-- **The matrix multiplication exponent** over `K` (bilinear-rank definition). -/
noncomputable def omega : ℝ := sInf (omegaSet K)

variable {K}

theorem three_mem_omegaSet : (3 : ℝ) ∈ omegaSet K := by
  refine ⟨1, fun n _ => ?_⟩
  rw [one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast R_le_cube n

/-- Every admissible exponent is at least 2, because `R(n) ≥ n²`. -/
theorem two_le_of_mem {τ : ℝ} (hτ : τ ∈ omegaSet K) : 2 ≤ τ := by
  obtain ⟨C, hC⟩ := hτ
  by_contra hlt
  push_neg at hlt
  have hgrow : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 - τ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn1, hnC⟩ :=
    ((eventually_ge_atTop 1).and (hgrow.eventually_gt_atTop C)).exists
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsq : (n : ℝ) ^ (2 : ℝ) ≤ C * (n : ℝ) ^ τ := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (by exact_mod_cast sq_le_R (K := K) n) (hC n hn1)
  have : (n : ℝ) ^ (2 - τ) ≤ C := by
    rw [Real.rpow_sub hpos, div_le_iff₀ (Real.rpow_pos_of_pos hpos τ)]
    exact hsq
  linarith

theorem omegaSet_bddBelow : BddBelow (omegaSet K) := ⟨2, fun _ h => two_le_of_mem h⟩

/-- **2 ≤ ω.** -/
theorem two_le_omega : 2 ≤ omega K :=
  le_csInf ⟨3, three_mem_omegaSet⟩ fun _ h => two_le_of_mem h

/-- **ω ≤ 3.** -/
theorem omega_le_three : omega K ≤ 3 :=
  csInf_le omegaSet_bddBelow three_mem_omegaSet

/-- **From one algorithm to a bound on ω.** If `k×k` matrices (k ≥ 2) can be multiplied
    with `r` products, then `ω ≤ log_k r`. Proof: Kronecker powers give
    `R(k^e) ≤ r^e`; pad `n` up to the next power of `k`. -/
theorem omega_le_logb {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) (h : R K k ≤ r) :
    omega K ≤ Real.logb k r := by
  refine csInf_le omegaSet_bddBelow ⟨r, fun n hn => ?_⟩
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set τ := Real.logb k r
  set e := Nat.log k n
  -- n < k^(e+1), and k^e ≤ n.
  have hup : n ≤ k ^ (e + 1) := (Nat.lt_pow_succ_log_self (by omega) n).le
  have hdown : k ^ e ≤ n := Nat.pow_log_le_self k (by omega)
  have hR : (R K n : ℝ) ≤ (r : ℝ) ^ (e + 1) := by
    exact_mod_cast (R_mono hup).trans (R_pow_le h (e + 1))
  have hτ0 : 0 ≤ τ := Real.logb_nonneg hk1 (by exact_mod_cast hr)
  -- r^e = (k^e)^τ ≤ n^τ.
  have hre : (r : ℝ) ^ e = ((k : ℝ) ^ e) ^ τ := by
    rw [← Real.rpow_natCast_mul hk0.le, mul_comm, Real.rpow_mul_natCast hk0.le,
      Real.rpow_logb hk0 hk1.ne' hr0]
  have hmono : ((k : ℝ) ^ e) ^ τ ≤ (n : ℝ) ^ τ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdown) hτ0
  calc (R K n : ℝ) ≤ (r : ℝ) ^ (e + 1) := hR
    _ = r * (r : ℝ) ^ e := by ring
    _ ≤ r * (n : ℝ) ^ τ := by
        rw [hre]; exact mul_le_mul_of_nonneg_left hmono hr0.le

/-- **Strassen (1969): ω ≤ log₂ 7**, over every field. -/
theorem omega_le_logb_two_seven : omega K ≤ Real.logb 2 7 := by
  simpa using omega_le_logb (K := K) (k := 2) (r := 7) le_rfl (by norm_num) R_two_le_seven

/-- So ω < 3 over every field. -/
theorem omega_lt_three : omega K < 3 := by
  refine omega_le_logb_two_seven.trans_lt ?_
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

end Exponent

end TDLean.Omega
