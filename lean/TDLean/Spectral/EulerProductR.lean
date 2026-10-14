/-
  TDLean.Spectral.EulerProductR

  ORACLE: spectral-theory/EulerProductR.v

  What the Rocq file proves. Two results: `Un_cv_const` (a constant sequence converges to its
  value) and `euler_product_R`: for a finite list `xs` of reals with `|x| < 1`, the product
  over `xs` of the geometric partial sums `Σ_{k≤N} x^k` tends, as `N → ∞`, to `∏ 1/(1 − x)`.

  Transcription. Coq `Zpartial xs N = fold_right Rmult 1 (map (Σ_{k≤N} x^k) xs)` is
  `List.prod` of the mapped list; `Zfactor xs = ∏_{x ∈ xs} (1 − x)⁻¹`. Coq `Un_cv` is
  `Tendsto · atTop (𝓝 ·)` (`CoqReals.Un_cv_iff`); Coq `/ 0 = 0` matches mathlib's `⁻¹`.

  mathlib identification. The proof is `Filter.Tendsto.mul` (stdlib `CV_mult`) inductively
  along the list, with each factor `EulerFactorR.geom_limit` (mathlib
  `hasSum_geometric_of_abs_lt_one`). Also given: the `Finset` form
  `euler_product_finset` (`∏ i ∈ S, Σ_{k≤N} (x i)^k → ∏ i ∈ S, (1 − x i)⁻¹`, via
  `tendsto_finset_prod`) and its specialisation to prime Euler factors
  `euler_product_primes` (`x p = p^{−s}`, `s > 0`, any finite set of primes).

  Findings. Statements are true as stated. Only FINITE products: no infinite product and no
  ζ appear. The fugacities need not be distinct or come from primes. No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.EulerFactorR
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Data.Nat.Prime.Basic

namespace TDLean.Spectral.EulerProductR

open Filter Topology Finset

/-- Coq `Zpartial xs N`: the product over `xs` of the `N`-th geometric partial sums. -/
def Zpartial (xs : List ℝ) (N : ℕ) : ℝ :=
  (xs.map fun x => ∑ k ∈ range (N + 1), x ^ k).prod

/-- Coq `Zfactor xs`: the product over `xs` of the Euler factors `1/(1 − x)`. -/
noncomputable def Zfactor (xs : List ℝ) : ℝ := (xs.map fun x => (1 - x)⁻¹).prod

/-- ORACLE: spectral-theory/EulerProductR.v : Un_cv_const.
    A constant sequence converges to its value. -/
theorem Un_cv_const (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/EulerProductR.v : euler_product_R.
    For a finite list `xs` with every `|x| < 1`,
    `∏_{x ∈ xs} Σ_{k≤N} x^k → ∏_{x ∈ xs} (1 − x)⁻¹` as `N → ∞`. -/
theorem euler_product_R (xs : List ℝ) (hxs : ∀ x ∈ xs, |x| < 1) :
    Tendsto (Zpartial xs) atTop (𝓝 (Zfactor xs)) := by
  induction xs with
  | nil => exact Un_cv_const 1
  | cons x xs ih =>
    have hx := EulerFactorR.geom_limit x (hxs x (by simp))
    have hrest := ih fun y hy => hxs y (by simp [hy])
    simpa [Zpartial, Zfactor] using hx.mul hrest

/-- The finite Euler product indexed by a `Finset` (mathlib `tendsto_finset_prod`). -/
theorem euler_product_finset {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, |x i| < 1) :
    Tendsto (fun N => ∏ i ∈ S, ∑ k ∈ range (N + 1), x i ^ k) atTop
      (𝓝 (∏ i ∈ S, (1 - x i)⁻¹)) :=
  tendsto_finset_prod S fun i hi => EulerFactorR.geom_limit (x i) (hx i hi)

/-- The finite Euler product over a finite set of primes at real `s > 0`:
    `∏_{p ∈ S} Σ_{k≤N} (p^{−s})^k → ∏_{p ∈ S} (1 − p^{−s})⁻¹`. -/
theorem euler_product_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N => ∏ p ∈ S, ∑ k ∈ range (N + 1), ((p : ℝ) ^ (-s)) ^ k) atTop
      (𝓝 (∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹)) := by
  refine euler_product_finset S _ fun p hp => ?_
  have h1 : (1 : ℝ) < p := by exact_mod_cast (hS p hp).one_lt
  obtain ⟨h0, hlt⟩ := EulerFactorR.rpow_neg_mem_Ioo h1 hs
  rw [abs_of_pos h0]; exact hlt

end TDLean.Spectral.EulerProductR
