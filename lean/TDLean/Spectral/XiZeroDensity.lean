/-
  TDLean.Spectral.XiZeroDensity

  ORACLE: spectral-theory/XiZeroDensity.v

  WHAT THE ROCQ FILE PROVES. With `Bxi r := ln(4 · XiM(8(r + 1)))/ln 3`
  (`XiZeroCount.XiM`, the circle bound for `ξ = XiC`):
  * `xi_count_below`: every duplicate-free list of zeros of `ξ` in `|z| < r` (`r > 0`) has
    length `≤ Bxi r` (from `XiZeroCount.xi_zero_count`, whose Jensen radius is `≥ r + 1`);
  * `xi_sum_inv_sq`: IF `Bxi(2^{k+1}) ≤ a(k+1)2^k` for all `k` (hypothesis `Hgrow`), then
    `∑ 1/|ρ|² ≤ 4a` over every duplicate-free list of zeros of `ξ` with `|ρ| ≥ 1`
    (`CDyadicSum.dyadic_sum_bound`);
  * the multiplicity version: `XiPeel s` (`ξ = prodfac s · G`, `G` entire), `prodfac_holo`,
    `prodfac_filter_split`, `XiPeel_filter`, `xi_count_peel` (`#s ≤ Bxi r` for peel lists in
    `|z| < r`, via `CPeelBound.peel_count_explicit`), `xi_sum_inv_sq_mult` (conditional on
    `Hgrow` as above). All 7 Rocq results and the definitions `Bxi`, `XiPeel` are ported.

  BEYOND ROCQ.
  * `Bxi_growth`: the hypothesis `Hgrow` HOLDS, with `a = 642` (crude: from
    `XiGrowthBound.Tgb_le_rpow`, `XiM R ≤ exp(4(R + 2) log(R + 2))`, `XiM_le_exp`). Hence
    `xi_sum_inv_sq_uncond`, `xi_sum_inv_sq_mult_uncond`: `∑ 1/|ρ|² ≤ 2568` unconditionally.
  * `summable_xi_zeros_inv_sq`: over the set of (distinct) zeros of `ξ`,
    `ρ ↦ ‖ρ‖⁻²` is `Summable` — the genus-1 convergence input of the Hadamard product.
  * `XiPeel_iff`: `XiPeel s ↔ ∃ G` entire (`Differentiable ℂ G`) with `ξ = prodfac s · G`;
    `XiPeel_zero`: every member of a peel list is a zero of `ξ`.

  FINDINGS. All true as stated, none vacuous (`s = []`). The "density" of the file name is a
  counting bound `n(r) ≤ Bxi r` (`n(r) = O(r log r)`, see `XiZeroCount.xi_zeros_ncard_le`) and
  a bound on `∑ 1/|ρ|²`; nothing about where the zeros lie (no zero-density estimate in the
  `N(σ, T)` sense, nothing about RH). The Rocq `xi_sum_inv_sq*` are REDUCTIONS: `Hgrow` is left
  as a hypothesis in Rocq; here it is proved (`Bxi_growth`). In `xi_sum_inv_sq_mult` the
  hypothesis that every `x ∈ s` is a zero is redundant given `XiPeel s` (`XiPeel_zero`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiZeroCount
import TDLean.Spectral.CPeelBound
import TDLean.Spectral.CDyadicSum

namespace TDLean.Spectral.XiZeroDensity

open Complex Real TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo ptcont_iff disk_holo_iff)
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC)
open TDLean.Spectral.XiZeroCount (XiM)
open TDLean.Spectral.CDyadicSum (sumlist invsq dyadic_sum_bound sumlist_eq)

/-- ORACLE (definition): spectral-theory/XiZeroDensity.v : Bxi.
The counting majorant `ln(4 · XiM(8(r + 1)))/ln 3`. -/
noncomputable def Bxi (r : ℝ) : ℝ := Real.log (4 * XiM (8 * (r + 1))) / Real.log 3

/-- ORACLE: spectral-theory/XiZeroDensity.v : xi_count_below.
A duplicate-free list of zeros of `ξ` in `|z| < r` has length `≤ Bxi r`. -/
theorem xi_count_below (r : ℝ) (s : List ℂ) (HR : 0 < r) (Hnd : s.Nodup)
    (Hzero : ∀ rho ∈ s, XiC rho = 0) (Hsmall : ∀ rho ∈ s, ‖rho‖ < r) :
    (s.length : ℝ) ≤ Bxi r := by
  obtain ⟨l, Rj, -, -, HRjlo, -, -, Hcomp, Hcount, -⟩ :=
    XiZeroCount.xi_zero_count (8 * (r + 1)) (by linarith)
  have hincl : s ⊆ l := fun rho hrho =>
    Hcomp rho (by linarith [Hsmall rho hrho]) (Hzero rho hrho)
  have hlen : s.length ≤ l.length := (Hnd.subperm hincl).length_le
  exact (Nat.cast_le.2 hlen).trans Hcount

/-- ORACLE: spectral-theory/XiZeroDensity.v : xi_sum_inv_sq.
Conditional on `Hgrow` (proved: `Bxi_growth`; see `xi_sum_inv_sq_uncond`). -/
theorem xi_sum_inv_sq (a : ℝ) (Ha : 0 ≤ a)
    (Hgrow : ∀ k : ℕ, Bxi (2 ^ (k + 1)) ≤ a * ((k + 1 : ℕ) : ℝ) * 2 ^ k)
    (s : List ℂ) (Hnd : s.Nodup) (HP : ∀ x ∈ s, XiC x = 0) (Hlow : ∀ x ∈ s, 1 ≤ ‖x‖) :
    sumlist invsq s ≤ 4 * a :=
  dyadic_sum_bound (fun z => XiC z = 0) Bxi List.Nodup (fun p _ h => h.filter p)
    (fun r s' hr hq hp hsm => xi_count_below r s' hr hq hp hsm) a Ha Hgrow s Hnd HP Hlow

/-! ## The multiplicity version -/

/-- ORACLE (definition): spectral-theory/XiZeroDensity.v : XiPeel.
`ξ = prodfac s · G` with `G` continuous and holomorphic on every disc. -/
def XiPeel (s : List ℂ) : Prop :=
  ∃ G : ℂ → ℂ, (∀ z, XiC z = prodfac s z * G z) ∧ ptcont G ∧ ∀ R2, disk_holo G R2

/-- `prodfac l` is entire. -/
theorem differentiable_prodfac (l : List ℂ) : Differentiable ℂ (prodfac l) := by
  induction l with
  | nil => exact differentiable_const 1
  | cons w l ih =>
    have : prodfac (w :: l) = fun z => (z - w) * prodfac l z := rfl
    rw [this]; exact (differentiable_id.sub_const w).mul ih

/-- ORACLE: spectral-theory/XiZeroDensity.v : prodfac_holo. -/
theorem prodfac_holo (l : List ℂ) (z : ℂ) : ∃ d, HasDerivAt (prodfac l) d z :=
  ⟨_, (differentiable_prodfac l z).hasDerivAt⟩

/-- ORACLE: spectral-theory/XiZeroDensity.v : prodfac_filter_split. -/
theorem prodfac_filter_split (p : ℂ → Bool) (l : List ℂ) (z : ℂ) :
    prodfac l z = prodfac (l.filter p) z * prodfac (l.filter fun x => !p x) z := by
  induction l with
  | nil => simp [prodfac]
  | cons w l ih =>
    cases hp : p w <;> simp [hp, prodfac, ih] <;> ring

/-- `XiPeel s` iff `ξ = prodfac s · G` for an entire `G`. -/
theorem XiPeel_iff (s : List ℂ) :
    XiPeel s ↔ ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, XiC z = prodfac s z * G z := by
  constructor
  · rintro ⟨G, hid, -, hhol⟩
    exact ⟨G, fun z => (hhol (‖z‖ + 1) z (by linarith)).choose_spec.differentiableAt, hid⟩
  · rintro ⟨G, hG, hid⟩
    exact ⟨G, hid, (ptcont_iff G).2 hG.continuous, fun _ z _ => ⟨_, (hG z).hasDerivAt⟩⟩

/-- Every member of a peel list is a zero of `ξ`. -/
theorem XiPeel_zero (s : List ℂ) (h : XiPeel s) : ∀ x ∈ s, XiC x = 0 := by
  obtain ⟨G, hid, -⟩ := h
  intro x hx
  rw [hid x, JensenMultiZero.prodfac_eq_prod]
  exact mul_eq_zero_of_left (List.prod_eq_zero (List.mem_map.2 ⟨x, hx, sub_self x⟩)) _

/-- ORACLE: spectral-theory/XiZeroDensity.v : XiPeel_filter. -/
theorem XiPeel_filter (p : ℂ → Bool) (s : List ℂ) (h : XiPeel s) : XiPeel (s.filter p) := by
  obtain ⟨G, hG, hid⟩ := (XiPeel_iff s).1 h
  refine (XiPeel_iff _).2 ⟨fun z => prodfac (s.filter fun x => !p x) z * G z,
    (differentiable_prodfac _).mul hG, fun z => ?_⟩
  rw [hid z, prodfac_filter_split p s z]; ring

/-- ORACLE: spectral-theory/XiZeroDensity.v : xi_count_peel.
A peel list of `ξ` in `|z| < r` (counted with repetition) has length `≤ Bxi r`. -/
theorem xi_count_peel (r : ℝ) (s : List ℂ) (HR : 0 < r) (hs : XiPeel s)
    (Hsmall : ∀ x ∈ s, ‖x‖ < r) : (s.length : ℝ) ≤ Bxi r := by
  obtain ⟨G, Hid, Hptc, Hhol⟩ := hs
  have HRc : 0 < 8 * (r + 1) := by linarith
  have Hpc := CPeelBound.peel_count_explicit XiC G (8 * (r + 1)) (XiM (8 * (r + 1))) s HRc
    XiNonzero.XiC_ne0_at0 Hid Hptc (Hhol _) (XiZeroCount.XiC_circle_bound _ HRc)
    (fun w hw => by linarith [Hsmall w hw])
  rw [XiZeroCount.Cmod_XiC_C0,
    show 2 * XiM (8 * (r + 1)) / 2⁻¹ = 4 * XiM (8 * (r + 1)) by ring] at Hpc
  exact Hpc

/-- ORACLE: spectral-theory/XiZeroDensity.v : xi_sum_inv_sq_mult.
Conditional on `Hgrow` (proved: `Bxi_growth`; see `xi_sum_inv_sq_mult_uncond`). -/
theorem xi_sum_inv_sq_mult (a : ℝ) (Ha : 0 ≤ a)
    (Hgrow : ∀ k : ℕ, Bxi (2 ^ (k + 1)) ≤ a * ((k + 1 : ℕ) : ℝ) * 2 ^ k)
    (s : List ℂ) (Hpeel : XiPeel s) (HP : ∀ x ∈ s, XiC x = 0) (Hlow : ∀ x ∈ s, 1 ≤ ‖x‖) :
    sumlist invsq s ≤ 4 * a :=
  dyadic_sum_bound (fun z => XiC z = 0) Bxi XiPeel XiPeel_filter
    (fun r s' hr hq _ hsm => xi_count_peel r s' hr hq hsm) a Ha Hgrow s Hpeel HP Hlow

/-! ## Beyond Rocq: the growth hypothesis holds -/

/-- `XiM R ≤ exp(4(R + 2) log(R + 2))` for `R ≥ 0`. -/
theorem XiM_le_exp (R : ℝ) (hR : 0 ≤ R) :
    XiM R ≤ Real.exp (4 * (R + 2) * Real.log (R + 2)) := by
  set M := R + 1 with hMdef
  set N := R + 2 with hNdef
  have hM1 : 1 ≤ M := by linarith
  have hMN : M ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hpow : M ^ (M / 2) ≤ N ^ (N / 2) :=
    (Real.rpow_le_rpow (by linarith) hMN (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hx1 : 1 ≤ N ^ (N / 2) := Real.one_le_rpow (by linarith) (by linarith)
  have hT := XiGrowthBound.Tgb_le_rpow M hM1
  have hM2 : M ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by linarith) hMN 2
  have hstep : XiM R ≤ 2⁻¹ + N ^ 2 * N ^ (N / 2) := by
    have : M ^ 2 * XiGrowthBound.Tgb M ≤ N ^ 2 * N ^ (N / 2) :=
      mul_le_mul hM2 (hT.trans hpow) (XiGrowthBound.Tgb_nonneg M (by linarith)) (by positivity)
    simp only [XiM]; linarith
  have hN3 : 2⁻¹ + N ^ 2 * N ^ (N / 2) ≤ N ^ 3 * N ^ (N / 2) := by
    have h1 : N ^ 2 * 1 ≤ N ^ 2 * N ^ (N / 2) := mul_le_mul_of_nonneg_left hx1 (by positivity)
    have h2 : 2 * N ^ 2 ≤ N ^ 3 := by nlinarith
    nlinarith
  have hexp : N ^ 3 * N ^ (N / 2) = Real.exp ((N / 2 + 3) * Real.log N) := by
    have e1 : N ^ (N / 2) = Real.exp (Real.log N * (N / 2)) := Real.rpow_def_of_pos hN0 _
    have e2 : N ^ 3 = Real.exp (3 * Real.log N) := by
      rw [← Real.exp_log (pow_pos hN0 3), Real.log_pow]; norm_num
    rw [e1, e2, ← Real.exp_add]; ring_nf
  refine hstep.trans (hN3.trans ?_)
  rw [hexp]
  apply Real.exp_le_exp.2
  nlinarith

theorem XiM_pos (R : ℝ) (hR : 0 ≤ R) : 0 < XiM R := by
  have := XiGrowthBound.Tgb_nonneg (R + 1) (by linarith)
  simp only [XiM]; positivity

/-- `Bxi r ≤ (log 4 + 4(8r + 10) log(8r + 10))/log 3` for `r ≥ 0`. -/
theorem Bxi_le (r : ℝ) (hr : 0 ≤ r) :
    Bxi r ≤ (Real.log 4 + 4 * (8 * r + 10) * Real.log (8 * r + 10)) / Real.log 3 := by
  have h8 : 0 ≤ 8 * (r + 1) := by linarith
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold Bxi
  apply div_le_div_of_nonneg_right _ hl3.le
  have hpos := XiM_pos _ h8
  calc Real.log (4 * XiM (8 * (r + 1)))
      ≤ Real.log (4 * Real.exp (4 * (8 * (r + 1) + 2) * Real.log (8 * (r + 1) + 2))) :=
        Real.log_le_log (by positivity)
          (mul_le_mul_of_nonneg_left (XiM_le_exp _ h8) (by norm_num))
    _ = _ := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        ring_nf

/-- **The Rocq hypothesis `Hgrow` holds**, with `a = 642`:
`Bxi (2^{k+1}) ≤ 642 (k + 1) 2^k`. -/
theorem Bxi_growth (k : ℕ) : Bxi (2 ^ (k + 1)) ≤ 642 * ((k + 1 : ℕ) : ℝ) * 2 ^ k := by
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact (Real.exp_one_lt_d9).le.trans (by norm_num)
  have hl2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  set x : ℝ := 8 * 2 ^ (k + 1) + 10 with hx
  have hx32 : x ≤ 2 ^ (k + 5) := by
    rw [hx, pow_succ, pow_add]; norm_num; linarith
  have hx1 : 1 ≤ x := by
    have : (0 : ℝ) ≤ 8 * 2 ^ (k + 1) := by positivity
    linarith
  have hlogx : Real.log x ≤ 5 * ((k : ℝ) + 1) := by
    calc Real.log x ≤ Real.log (2 ^ (k + 5)) := Real.log_le_log (by linarith) hx32
      _ = ((k : ℝ) + 5) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ ((k : ℝ) + 5) * 1 := by
          apply mul_le_mul_of_nonneg_left hl2.le; positivity
      _ ≤ _ := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hx' : x ≤ 32 * 2 ^ k := by
    have : (2 : ℝ) ^ (k + 5) = 32 * 2 ^ k := by rw [pow_add]; norm_num; ring
    linarith
  have hnum : Real.log 4 + 4 * x * Real.log x ≤ 642 * ((k : ℝ) + 1) * 2 ^ k := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : 4 * x * Real.log x ≤ 4 * (32 * 2 ^ k) * (5 * ((k : ℝ) + 1)) := by
      apply mul_le_mul (by linarith) hlogx hlx0 (by positivity)
    nlinarith
  have hnum0 : 0 ≤ Real.log 4 + 4 * x * Real.log x := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  refine (Bxi_le _ (by positivity)).trans ?_
  rw [← hx, div_le_iff₀ (by linarith)]
  push_cast
  have hR : 0 ≤ 642 * ((k : ℝ) + 1) * 2 ^ k := by positivity
  nlinarith

/-- **Unconditional `xi_sum_inv_sq`**: `∑ 1/|ρ|² ≤ 2568` over every duplicate-free list of
zeros of `ξ` with `|ρ| ≥ 1`. -/
theorem xi_sum_inv_sq_uncond (s : List ℂ) (Hnd : s.Nodup) (HP : ∀ x ∈ s, XiC x = 0)
    (Hlow : ∀ x ∈ s, 1 ≤ ‖x‖) : sumlist invsq s ≤ 2568 := by
  have h := xi_sum_inv_sq 642 (by norm_num) Bxi_growth s Hnd HP Hlow
  linarith

/-- **Unconditional `xi_sum_inv_sq_mult`**: with multiplicity (peel lists), `|ρ| ≥ 1`. -/
theorem xi_sum_inv_sq_mult_uncond (s : List ℂ) (Hpeel : XiPeel s)
    (Hlow : ∀ x ∈ s, 1 ≤ ‖x‖) : sumlist invsq s ≤ 2568 := by
  have h := xi_sum_inv_sq_mult 642 (by norm_num) Bxi_growth s Hpeel
    (XiPeel_zero s Hpeel) Hlow
  linarith

/-- **`∑_ρ 1/|ρ|²` converges** over the set of distinct zeros of `ξ`. -/
theorem summable_xi_zeros_inv_sq :
    Summable fun ρ : {z : ℂ | XiC z = 0} => (‖(ρ : ℂ)‖ ^ 2)⁻¹ := by
  obtain ⟨hfin, -⟩ := XiZeroCount.xi_zeros_ncard_le 1 one_pos
  set Z1 := hfin.toFinset
  refine summable_of_sum_le (c := ∑ z ∈ Z1, (‖z‖ ^ 2)⁻¹ + 2568)
    (fun _ => by positivity) fun u => ?_
  set v : Finset ℂ := u.map (Function.Embedding.subtype _)
  have hv : ∑ ρ ∈ u, (‖(ρ : ℂ)‖ ^ 2)⁻¹ = ∑ z ∈ v, (‖z‖ ^ 2)⁻¹ := by
    rw [Finset.sum_map]; rfl
  have hvz : ∀ z ∈ v, XiC z = 0 := by
    intro z hz
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_map.1 hz
    exact ρ.2
  rw [hv, ← Finset.sum_filter_add_sum_filter_not v (fun z => ‖z‖ < 1)]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨hzv, hz1⟩ := Finset.mem_filter.1 hz
      exact hfin.mem_toFinset.2 ⟨hz1, hvz z hzv⟩
    · intros; positivity
  · set w := v.filter fun z => ¬ ‖z‖ < 1
    have h := xi_sum_inv_sq_uncond w.toList (Finset.nodup_toList w)
      (fun x hx => hvz x (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).1)
      (fun x hx => not_lt.1 (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2)
    rw [sumlist_eq, Finset.sum_map_toList] at h
    exact h

end TDLean.Spectral.XiZeroDensity
