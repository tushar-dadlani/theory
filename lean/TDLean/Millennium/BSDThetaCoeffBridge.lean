import TDLean.Millennium.BSDThetaCoeff
import TDLean.Millennium.BSDSeriesBridge

/-!
# Bridge: the choice-free theta coefficients as a `Finset` sum, and `BSD.an` for `y² = x³ − x`

Classical tier (mathlib's `Finset.sum` over `ℤ` uses `Classical.choice`).

* `thetaCoeff_eq_finset`: `CF.thetaCoeff n = Σ_{(a, c) ∈ [−n, n]²} tcTerm n a c`;
* **`an_W32_eq_theta`**: `BSD.an W32 n = Σ_{a ≡ 1 (4), a² + 4c² = n} (−1)^c a` for `n ≥ 1`, from the
  choice-free `CF.aN_W32_eq` and `aN_eq`.
-/

namespace TDLean.Millennium.BSD

open Finset

theorem tcS_eq_sum (f : ℕ → ℤ) : ∀ k, CF.tcS f k = ∑ i ∈ range k, f i
  | 0 => rfl
  | k + 1 => by rw [sum_range_succ, ← tcS_eq_sum f k]; rfl

theorem sum_Icc_eq_range (n : ℕ) (g : ℤ → ℤ) :
    ∑ x ∈ Icc (-(n : ℤ)) n, g x = ∑ i ∈ range (2 * n + 1), g ((i : ℤ) - n) := by
  symm
  apply Finset.sum_nbij' (fun i : ℕ => (i : ℤ) - n) (fun x : ℤ => (x + n).toNat)
  · intro i hi; simp only [mem_range, mem_Icc] at hi ⊢; omega
  · intro x hx; simp only [mem_range, mem_Icc] at hx ⊢; omega
  · intro i _; simp
  · intro x hx; simp only [mem_Icc] at hx; omega
  · intro i _; rfl

/-- **`c_n` as a `Finset` sum over the box `[−n, n]²`.** -/
theorem thetaCoeff_eq_finset (n : ℕ) : CF.thetaCoeff n =
    ∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n, CF.tcTerm n p.1 p.2 := by
  rw [sum_product, sum_Icc_eq_range]
  unfold CF.thetaCoeff
  rw [tcS_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [tcS_eq_sum, sum_Icc_eq_range]

/-- **The L-series coefficients of `y² = x³ − x` are the CM theta coefficients**, classical form. -/
theorem an_W32_eq_theta {n : ℕ} (hn : 0 < n) : an CF.W32 n =
    ∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n, CF.tcTerm n p.1 p.2 := by
  rw [← aN_eq CF.W32 hn, CF.aN_W32_eq n hn, thetaCoeff_eq_finset]

end TDLean.Millennium.BSD
