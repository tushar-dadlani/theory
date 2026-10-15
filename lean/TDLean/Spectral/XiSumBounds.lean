/-
  TDLean.Spectral.XiSumBounds

  ORACLE: spectral-theory/XiSumBounds.v

  WHAT THE ROCQ FILE PROVES. The two dyadic sums of `CDyadicSum2` instantiated at `ξ = XiC`
  (counting majorant `XiZeroDensity.Bxi`, growth `XiHgrow.xi_Hgrow`, admissible lists
  `XiPeel`, i.e. lists counted with multiplicity):
  * `xi_sum_inv1`: a peel list of zeros in `1 ≤ |ρ| < 2^K` has `∑ 1/|ρ| ≤ agrow · Aser K`,
    `Aser K = K(K+1)/2` (`CDyadicSum2.Aser_closed`);
  * `xi_sum_tail`: a peel list of zeros in `2^K ≤ |ρ| < 2^N` (`K ≤ N`) has
    `∑ 1/|ρ|² ≤ agrow · 2(K+2)/2^K`, uniformly in `N`.
  Both Rocq theorems are ported with the same statements.

  BEYOND ROCQ.
  * `xi_sum_inv1_642`, `xi_sum_tail_642`: the same with the numeric constant `642`
    (`XiZeroDensity.Bxi_growth`) in place of the symbolic `agrow`, and without the redundant
    hypothesis that the list consists of zeros (`XiZeroDensity.XiPeel_zero`).
  * `xi_finset_inv1`: over every finite set of distinct zeros with `1 ≤ |ρ| < 2^K`,
    `∑ ‖ρ‖⁻¹ ≤ 642 · K(K+1)/2`.
  * `xi_finset_tail`: over every finite set of distinct zeros with `2^K ≤ |ρ|` (no upper
    radius), `∑ ‖ρ‖⁻² ≤ 642 · 2(K+2)/2^K`; `xi_tsum_tail`: the same for the `tsum` over all
    zeros with `|ρ| ≥ 2^K`, which therefore tends to `0` as `K → ∞`.

  FINDINGS. True as stated and not vacuous (`s = []`; for `K ≥ 5` the six kernel-checked
  zeros of `XiZeroCount.xi_six_zeros` satisfy the range of `xi_sum_inv1`). The hypothesis
  `∀ x ∈ s, XiC x = 0` is redundant given `XiPeel s`. The `K²` growth of the first bound is
  consistent with `∑ 1/|ρ| = ∞` (not proved here). Nothing about where the zeros lie (no RH
  content). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CDyadicSum2
import TDLean.Spectral.XiZeroDensity
import TDLean.Spectral.XiHgrow

namespace TDLean.Spectral.XiSumBounds

open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroDensity (Bxi XiPeel XiPeel_filter xi_count_peel xi_count_below
  XiPeel_zero Bxi_growth)
open TDLean.Spectral.XiHgrow (agrow agrow_nonneg xi_Hgrow)
open TDLean.Spectral.CDyadicSum (sumlist invsq sumlist_eq)
open TDLean.Spectral.CDyadicSum2 (invmod Aser Aser_closed dyadic_sum_inv1 dyadic_sum_tail)

/-- ORACLE: spectral-theory/XiSumBounds.v : xi_sum_inv1.
A peel list of zeros of `ξ` in `1 ≤ |ρ| < 2^K` has `∑ 1/|ρ| ≤ agrow · Aser K`. -/
theorem xi_sum_inv1 (K : ℕ) (s : List ℂ) (Hpeel : XiPeel s) (HP : ∀ x ∈ s, XiC x = 0)
    (Hrange : ∀ x ∈ s, 1 ≤ ‖x‖ ∧ ‖x‖ < 2 ^ K) : sumlist invmod s ≤ agrow * Aser K :=
  dyadic_sum_inv1 (fun z => XiC z = 0) Bxi XiPeel XiPeel_filter
    (fun r s' hr hq _ hsm => xi_count_peel r s' hr hq hsm) agrow xi_Hgrow K s Hpeel HP Hrange

/-- ORACLE: spectral-theory/XiSumBounds.v : xi_sum_tail.
A peel list of zeros of `ξ` in `2^K ≤ |ρ| < 2^N` has `∑ 1/|ρ|² ≤ agrow · 2(K+2)/2^K`. -/
theorem xi_sum_tail (K N : ℕ) (HKN : K ≤ N) (s : List ℂ) (Hpeel : XiPeel s)
    (HP : ∀ x ∈ s, XiC x = 0) (Hrange : ∀ x ∈ s, 2 ^ K ≤ ‖x‖ ∧ ‖x‖ < 2 ^ N) :
    sumlist invsq s ≤ agrow * (2 * ((K : ℝ) + 2) / 2 ^ K) :=
  dyadic_sum_tail (fun z => XiC z = 0) Bxi XiPeel XiPeel_filter
    (fun r s' hr hq _ hsm => xi_count_peel r s' hr hq hsm) agrow agrow_nonneg xi_Hgrow
    K N HKN s Hpeel HP Hrange

/-! ## Beyond Rocq: numeric constant, sets of distinct zeros, the `tsum` tail -/

/-- `xi_sum_inv1` with `a = 642`; the zero hypothesis is dropped (it follows from `XiPeel`). -/
theorem xi_sum_inv1_642 (K : ℕ) (s : List ℂ) (Hpeel : XiPeel s)
    (Hrange : ∀ x ∈ s, 1 ≤ ‖x‖ ∧ ‖x‖ < 2 ^ K) :
    sumlist invmod s ≤ 642 * ((K : ℝ) * ((K : ℝ) + 1) / 2) := by
  rw [← Aser_closed]
  exact dyadic_sum_inv1 (fun z => XiC z = 0) Bxi XiPeel XiPeel_filter
    (fun r s' hr hq _ hsm => xi_count_peel r s' hr hq hsm) 642 Bxi_growth K s Hpeel
    (XiPeel_zero s Hpeel) Hrange

/-- `xi_sum_tail` with `a = 642`; the zero hypothesis is dropped. -/
theorem xi_sum_tail_642 (K N : ℕ) (HKN : K ≤ N) (s : List ℂ) (Hpeel : XiPeel s)
    (Hrange : ∀ x ∈ s, 2 ^ K ≤ ‖x‖ ∧ ‖x‖ < 2 ^ N) :
    sumlist invsq s ≤ 642 * (2 * ((K : ℝ) + 2) / 2 ^ K) :=
  dyadic_sum_tail (fun z => XiC z = 0) Bxi XiPeel XiPeel_filter
    (fun r s' hr hq _ hsm => xi_count_peel r s' hr hq hsm) 642 (by norm_num) Bxi_growth
    K N HKN s Hpeel (XiPeel_zero s Hpeel) Hrange

/-- **First-power sum over distinct zeros.** Every finite set of zeros of `ξ` in
`1 ≤ |ρ| < 2^K` has `∑ ‖ρ‖⁻¹ ≤ 642 · K(K+1)/2`. -/
theorem xi_finset_inv1 (K : ℕ) (t : Finset ℂ) (HP : ∀ x ∈ t, XiC x = 0)
    (Hrange : ∀ x ∈ t, 1 ≤ ‖x‖ ∧ ‖x‖ < 2 ^ K) :
    ∑ x ∈ t, ‖x‖⁻¹ ≤ 642 * ((K : ℝ) * ((K : ℝ) + 1) / 2) := by
  have h := dyadic_sum_inv1 (fun z => XiC z = 0) Bxi List.Nodup (fun p _ h => h.filter p)
    (fun r s' hr hq hp hsm => xi_count_below r s' hr hq hp hsm) 642 Bxi_growth K t.toList
    t.nodup_toList (fun x hx => HP x (Finset.mem_toList.1 hx))
    (fun x hx => Hrange x (Finset.mem_toList.1 hx))
  rw [sumlist_eq, Finset.sum_map_toList, Aser_closed] at h
  exact h

/-- **Tail over distinct zeros, no upper radius.** Every finite set of zeros of `ξ` with
`2^K ≤ |ρ|` has `∑ ‖ρ‖⁻² ≤ 642 · 2(K+2)/2^K`. -/
theorem xi_finset_tail (K : ℕ) (t : Finset ℂ) (HP : ∀ x ∈ t, XiC x = 0)
    (Hlow : ∀ x ∈ t, 2 ^ K ≤ ‖x‖) :
    ∑ x ∈ t, (‖x‖ ^ 2)⁻¹ ≤ 642 * (2 * ((K : ℝ) + 2) / 2 ^ K) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (∑ x ∈ t, ‖x‖)
  have hle : ∀ x ∈ t, ‖x‖ < 2 ^ (K + M) := by
    intro x hx
    have h1 : ‖x‖ ≤ ∑ y ∈ t, ‖y‖ :=
      Finset.single_le_sum (f := fun y => ‖y‖) (fun _ _ => norm_nonneg _) hx
    have h2 : (M : ℝ) < 2 ^ M := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ M ≤ 2 ^ (K + M) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left M K)
    linarith
  have h := dyadic_sum_tail (fun z => XiC z = 0) Bxi List.Nodup (fun p _ h => h.filter p)
    (fun r s' hr hq hp hsm => xi_count_below r s' hr hq hp hsm) 642 (by norm_num) Bxi_growth
    K (K + M) (Nat.le_add_right K M) t.toList t.nodup_toList
    (fun x hx => HP x (Finset.mem_toList.1 hx))
    (fun x hx => ⟨Hlow x (Finset.mem_toList.1 hx), hle x (Finset.mem_toList.1 hx)⟩)
  rw [sumlist_eq, Finset.sum_map_toList] at h
  exact h

/-- **The `tsum` tail.** `∑'_{ξ(ρ) = 0, |ρ| ≥ 2^K} ‖ρ‖⁻² ≤ 642 · 2(K+2)/2^K`. -/
theorem xi_tsum_tail (K : ℕ) :
    ∑' ρ : {z : ℂ | XiC z = 0 ∧ 2 ^ K ≤ ‖z‖}, (‖(ρ : ℂ)‖ ^ 2)⁻¹ ≤
      642 * (2 * ((K : ℝ) + 2) / 2 ^ K) := by
  refine Real.tsum_le_of_sum_le (fun _ => by positivity) fun u => ?_
  have h := xi_finset_tail K (u.map (Function.Embedding.subtype _))
    (fun x hx => by
      obtain ⟨ρ, -, rfl⟩ := Finset.mem_map.1 hx
      exact ρ.2.1)
    (fun x hx => by
      obtain ⟨ρ, -, rfl⟩ := Finset.mem_map.1 hx
      exact ρ.2.2)
  rwa [Finset.sum_map] at h

/-- The tail bound `642 · 2(K+2)/2^K` tends to `0`. -/
theorem tail_bound_tendsto :
    Filter.Tendsto (fun K : ℕ => 642 * (2 * ((K : ℝ) + 2) / 2 ^ K)) Filter.atTop
      (nhds 0) := by
  have h := CDyadicSum.Gser_tendsto
  have h2 : Filter.Tendsto (fun K : ℕ => 4 - CDyadicSum.Gser K) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub h
  have h3 := h2.const_mul 642
  rw [mul_zero] at h3
  refine h3.congr fun K => ?_
  rw [CDyadicSum.Gser_closed]; ring

end TDLean.Spectral.XiSumBounds
