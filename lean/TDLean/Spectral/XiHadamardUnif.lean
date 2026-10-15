/-
  TDLean.Spectral.XiHadamardUnif

  ORACLE: spectral-theory/XiHadamardUnif.v

  WHAT THE ROCQ FILE PROVES ("phase 2"): the Hadamard partial products
  `Pprod_N z = ∏_{n ≤ N} Efac z ρₙ` converge UNIFORMLY on every closed disc `‖z‖ ≤ Rr`,
  for `‖ρₙ‖ ≥ 1` and a cap `Sb` on the partial sums of `1/‖ρₙ‖²` (section hypotheses
  `Hlow`, `Hsum`, `0 < Rr`). Steps: `KR_mono`, `exp_m1_le`, `Cmod_minus_sym`, `invsq_pos`;
  `Ssum_cv`/`Ssum`/`Ssum_spec`/`invsq_partial_le` (the limit `∑ 1/‖ρₙ‖²`); `dev_unif`
  (the deviation bound with no `z` on the right), `sumdev_le_TU`, `Pprod_near1`, `dtail`,
  `dtail_nonneg`, `tail_unif`, `small_M`; `hadamard_prod_unif` (uniform Cauchy-to-limit, for
  any pointwise limit `P`); `enum_invsq_bound`, `shift_invsq_tail`, and the corollary
  `hadamard_prod_unif_inst` at the limit of `XiHadamardProd.hadamard_prod_cv`.
  All 16 results and the definitions `Ssum_cv`, `Ssum`, `TU`, `dtail` are ported.
  `sum_f_R0 b N` is `∑ i ∈ range (N + 1), b i`, `Un_cv`/`CUn_cv` are `Tendsto`, `Ssum` is
  `∑'` (the Rocq `sig` becomes `∃`). In `hadamard_prod_unif_inst` the Rocq limit
  `proj1_sig (hadamard_prod_cv …)` is `XiHadamardProd.hadProd ρ` (`hadProd_tendsto`).

  MATHLIB IDENTIFICATION. `hadamard_prod_unif` is mathlib's `TendstoUniformlyOn`
  (`hadamard_prod_unif_iff`, `hadProd_tendstoUniformlyOn`), the partial-product form of
  `XiHadamardProd.hadProd_hasProdUniformlyOn` (already proved there, beyond Rocq).

  FINDINGS. All true as stated, none vacuous (`Hlow`, `Hsum` hold for every `ZeroEnum`:
  `XiHadamardProd.zeroEnum_hadSeq`, `enum_invsq_bound`). The file proves convergence only:
  NOT the identity `ξ = e^{A+Bz} ∏ Efac` (now `XiProdFactor.xi_hadamard`). Nothing about
  where the zeros lie. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiHadamardProd
import TDLean.Spectral.CInfProdUnif

namespace TDLean.Spectral.XiHadamardUnif

open Finset Filter Topology Metric
open TDLean.Spectral.CInfProd (Pprod dev dev_nonneg sumtail_eq Pprod_dev_bound RPdev_le_exp)
open TDLean.Spectral.CDyadicSum (invsq)
open TDLean.Spectral.XiZeroEnum (ZeroEnum)
open TDLean.Spectral.XiHgrow (agrow)
open TDLean.Spectral.XiHadamardProd (Efac KR KR_nonneg Efac_dev_le hadProd)

/-! ## A. Two elementary facts -/

/-- ORACLE: spectral-theory/XiHadamardUnif.v : KR_mono. -/
theorem KR_mono (r1 r2 : ℝ) (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) : KR r1 ≤ KR r2 :=
  XiHadamardProd.KR_mono h1 h12

/-- ORACLE: spectral-theory/XiHadamardUnif.v : exp_m1_le. `eᵘ − 1 ≤ u eᵘ` for `u ≥ 0`. -/
theorem exp_m1_le (u : ℝ) (_hu : 0 ≤ u) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := Real.add_one_le_exp (-u)
  have hp := Real.exp_pos u
  have hprod : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- ORACLE: spectral-theory/XiHadamardUnif.v : Cmod_minus_sym. -/
theorem Cmod_minus_sym (a b : ℂ) : ‖a - b‖ = ‖b - a‖ := norm_sub_rev a b

/-! ## B. The section: `‖ρₙ‖ ≥ 1`, a cap `Sb` on `∑ 1/‖ρₙ‖²`, a radius `Rr` -/

section Unif

variable (rho : ℕ → ℂ) (Hlow : ∀ n, 1 ≤ ‖rho n‖) (Sb : ℝ)
  (Hsum : ∀ N, ∑ n ∈ range (N + 1), invsq (rho n) ≤ Sb) (Rr : ℝ)

include Hlow in
/-- ORACLE: spectral-theory/XiHadamardUnif.v : invsq_pos. -/
theorem invsq_pos (n : ℕ) : 0 < invsq (rho n) := by
  unfold invsq; have := Hlow n; positivity

include Hlow Hsum in
theorem invsq_summable : Summable fun n => invsq (rho n) := by
  refine summable_of_sum_range_le (c := Sb) (fun n => (invsq_pos rho Hlow n).le) fun n => ?_
  cases n with
  | zero => simpa using (Hsum 0).trans' (by simpa using (invsq_pos rho Hlow 0).le)
  | succ N => exact Hsum N

/-- ORACLE (definition): spectral-theory/XiHadamardUnif.v : Ssum. `∑ₙ 1/‖ρₙ‖²`. -/
noncomputable def Ssum : ℝ := ∑' n, invsq (rho n)

include Hlow Hsum in
/-- ORACLE: spectral-theory/XiHadamardUnif.v : Ssum_spec. -/
theorem Ssum_spec :
    Tendsto (fun N => ∑ n ∈ range (N + 1), invsq (rho n)) atTop (𝓝 (Ssum rho)) :=
  (tendsto_add_atTop_iff_nat 1).2 (invsq_summable rho Hlow Sb Hsum).hasSum.tendsto_sum_nat

include Hlow Hsum in
/-- ORACLE: spectral-theory/XiHadamardUnif.v : Ssum_cv. The partial sums converge. -/
theorem Ssum_cv : ∃ S, Tendsto (fun N => ∑ n ∈ range (N + 1), invsq (rho n)) atTop (𝓝 S) :=
  ⟨_, Ssum_spec rho Hlow Sb Hsum⟩

include Hlow Hsum in
/-- ORACLE: spectral-theory/XiHadamardUnif.v : invsq_partial_le. -/
theorem invsq_partial_le (N : ℕ) : ∑ n ∈ range (N + 1), invsq (rho n) ≤ Ssum rho :=
  (invsq_summable rho Hlow Sb Hsum).sum_le_tsum _ (fun n _ => (invsq_pos rho Hlow n).le)

include Hlow in
/-- ORACLE: spectral-theory/XiHadamardUnif.v : dev_unif.
On `‖z‖ ≤ Rr`: `‖Efac z ρₙ − 1‖ ≤ KR Rr / ‖ρₙ‖²` (no `z` on the right). -/
theorem dev_unif (z : ℂ) (hz : ‖z‖ ≤ Rr) (n : ℕ) :
    dev (fun k => Efac z (rho k)) n ≤ KR Rr * invsq (rho n) :=
  (Efac_dev_le z (rho n) (Hlow n)).trans
    (mul_le_mul_of_nonneg_right (KR_mono _ _ (norm_nonneg _) hz) (by positivity))

/-- ORACLE (definition): spectral-theory/XiHadamardUnif.v : TU. `KR Rr · Sb`. -/
noncomputable def TU : ℝ := KR Rr * Sb

include Hlow Hsum in
/-- ORACLE: spectral-theory/XiHadamardUnif.v : sumdev_le_TU. -/
theorem sumdev_le_TU (HR : 0 < Rr) (z : ℂ) (hz : ‖z‖ ≤ Rr) (N : ℕ) :
    ∑ i ∈ range (N + 1), dev (fun k => Efac z (rho k)) i ≤ TU Sb Rr := by
  calc ∑ i ∈ range (N + 1), dev (fun k => Efac z (rho k)) i
      ≤ ∑ i ∈ range (N + 1), KR Rr * invsq (rho i) :=
        sum_le_sum fun i _ => dev_unif rho Hlow Rr z hz i
    _ = KR Rr * ∑ i ∈ range (N + 1), invsq (rho i) := by rw [mul_sum]
    _ ≤ KR Rr * Sb := mul_le_mul_of_nonneg_left (Hsum N) (KR_nonneg _ HR.le)

include Hlow Hsum in
/-- ORACLE: spectral-theory/XiHadamardUnif.v : Pprod_near1.
Every partial product is within `e^{TU} − 1` of `1`, uniformly on `‖z‖ ≤ Rr`. -/
theorem Pprod_near1 (HR : 0 < Rr) (z : ℂ) (hz : ‖z‖ ≤ Rr) (k : ℕ) :
    ‖Pprod (fun j => Efac z (rho j)) k - 1‖ ≤ Real.exp (TU Sb Rr) - 1 :=
  (Pprod_dev_bound _ k).trans (sub_le_sub_right ((RPdev_le_exp _ (dev_nonneg _) k).trans
    (Real.exp_le_exp.2 (sumdev_le_TU rho Hlow Sb Hsum Rr HR z hz k))) 1)

/-- ORACLE (definition): spectral-theory/XiHadamardUnif.v : dtail. `Ssum − ∑_{n ≤ M}`. -/
noncomputable def dtail (M : ℕ) : ℝ := Ssum rho - ∑ n ∈ range (M + 1), invsq (rho n)

include Hlow Hsum in
/-- ORACLE: spectral-theory/XiHadamardUnif.v : dtail_nonneg. -/
theorem dtail_nonneg (M : ℕ) : 0 ≤ dtail rho M := by
  unfold dtail; linarith [invsq_partial_le rho Hlow Sb Hsum M]

include Hlow Hsum in
/-- ORACLE: spectral-theory/XiHadamardUnif.v : tail_unif.
`∑_{M < i ≤ M+k+1} dev ≤ KR Rr · dtail M` on `‖z‖ ≤ Rr`. -/
theorem tail_unif (HR : 0 < Rr) (z : ℂ) (hz : ‖z‖ ≤ Rr) (M k : ℕ) :
    ∑ i ∈ range (M + k + 1 + 1), dev (fun j => Efac z (rho j)) i
      - ∑ i ∈ range (M + 1), dev (fun j => Efac z (rho j)) i ≤ KR Rr * dtail rho M := by
  rw [← sumtail_eq]
  calc ∑ j ∈ range (k + 1), dev (fun j => Efac z (rho j)) (M + j + 1)
      ≤ ∑ j ∈ range (k + 1), KR Rr * invsq (rho (M + j + 1)) :=
        sum_le_sum fun i _ => dev_unif rho Hlow Rr z hz _
    _ = KR Rr * (∑ i ∈ range (M + k + 1 + 1), invsq (rho i)
          - ∑ i ∈ range (M + 1), invsq (rho i)) := by
        rw [← mul_sum, sumtail_eq (fun n => invsq (rho n)) M k]
    _ ≤ KR Rr * dtail rho M := by
        refine mul_le_mul_of_nonneg_left ?_ (KR_nonneg _ HR.le)
        unfold dtail; linarith [invsq_partial_le rho Hlow Sb Hsum (M + k + 1)]

include Hlow Hsum in
/-- ORACLE: spectral-theory/XiHadamardUnif.v : small_M.
`e^{TU} (e^{KR Rr · dtail M} − 1) < ε` for some `M`. -/
theorem small_M (eps : ℝ) (heps : 0 < eps) :
    ∃ M, Real.exp (TU Sb Rr) * (Real.exp (KR Rr * dtail rho M) - 1) < eps := by
  have hd : Tendsto (dtail rho) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := Ssum rho)).sub (Ssum_spec rho Hlow Sb Hsum)
    simpa [dtail] using this
  have hc : Tendsto (fun M => Real.exp (TU Sb Rr) * (Real.exp (KR Rr * dtail rho M) - 1))
      atTop (𝓝 (Real.exp (TU Sb Rr) * (Real.exp (KR Rr * 0) - 1))) :=
    ((((hd.const_mul (KR Rr)).rexp).sub_const 1).const_mul _)
  simp only [mul_zero, Real.exp_zero, sub_self] at hc
  exact (hc.eventually (gt_mem_nhds heps)).exists

include Hlow Hsum in
/-- ORACLE: spectral-theory/XiHadamardUnif.v : hadamard_prod_unif.
If the partial products converge pointwise to `P`, they converge to `P` UNIFORMLY on the
closed disc `‖z‖ ≤ Rr`. -/
theorem hadamard_prod_unif (HR : 0 < Rr) (P : ℂ → ℂ)
    (HP : ∀ z, Tendsto (Pprod fun k => Efac z (rho k)) atTop (𝓝 (P z)))
    (eps : ℝ) (heps : 0 < eps) :
    ∃ N, ∀ n, N ≤ n → ∀ z, ‖z‖ ≤ Rr →
      ‖Pprod (fun k => Efac z (rho k)) n - P z‖ < eps := by
  obtain ⟨M, hM⟩ := small_M rho Hlow Sb Hsum Rr (eps / 3) (by linarith)
  refine ⟨M, fun n hn z hz => ?_⟩
  set f := fun k => Efac z (rho k)
  have Hb : ∀ m, M ≤ m → ‖Pprod f m - Pprod f M‖ < eps / 3 := fun m hm =>
    lt_of_le_of_lt (CInfProdUnif.tail_bound_gen f (TU Sb Rr) (KR Rr * dtail rho M) M
      (sumdev_le_TU rho Hlow Sb Hsum Rr HR z hz)
      (mul_nonneg (KR_nonneg _ HR.le) (dtail_nonneg rho Hlow Sb Hsum M))
      (fun k => tail_unif rho Hlow Sb Hsum Rr HR z hz M k) m hm) hM
  -- the limit is within `eps / 3` of `Pprod f M`
  have HPM : ‖P z - Pprod f M‖ ≤ eps / 3 :=
    le_of_tendsto (((HP z).sub_const (Pprod f M)).norm)
      (eventually_atTop.2 ⟨M, fun m hm => (Hb m hm).le⟩)
  calc ‖Pprod f n - P z‖ = ‖(Pprod f n - Pprod f M) - (P z - Pprod f M)‖ := by ring_nf
    _ ≤ ‖Pprod f n - Pprod f M‖ + ‖P z - Pprod f M‖ := norm_sub_le _ _
    _ < eps := by linarith [Hb n hn]

end Unif

/-! ## C. The instantiations -/

/-- ORACLE: spectral-theory/XiHadamardUnif.v : enum_invsq_bound. -/
theorem enum_invsq_bound (rho : ℕ → ℂ) (He : ZeroEnum rho) (Hl : ∀ n, 1 ≤ ‖rho n‖) (N : ℕ) :
    ∑ n ∈ range (N + 1), invsq (rho n) ≤ 4 * agrow :=
  XiHadamardProd.enum_invsq_cap rho He Hl N

/-- ORACLE: spectral-theory/XiHadamardUnif.v : shift_invsq_tail.
A shifted tail of `ρ` is capped by the tail `T − ∑_{n ≤ M}` of the sum. -/
theorem shift_invsq_tail (rho : ℕ → ℂ) (T : ℝ) (M : ℕ) (Hpos : ∀ n, 0 ≤ invsq (rho n))
    (Hcv : Tendsto (fun N => ∑ n ∈ range (N + 1), invsq (rho n)) atTop (𝓝 T)) (N : ℕ) :
    ∑ n ∈ range (N + 1), invsq (rho (M + n + 1))
      ≤ T - ∑ n ∈ range (M + 1), invsq (rho n) := by
  rw [sumtail_eq (fun n => invsq (rho n)) M N]
  have hmono : Monotone fun N => ∑ n ∈ range (N + 1), invsq (rho n) :=
    monotone_nat_of_le_succ fun n => by rw [sum_range_succ _ (n + 1)]; linarith [Hpos (n + 1)]
  linarith [hmono.ge_of_tendsto Hcv (M + N + 1)]

/-- ORACLE: spectral-theory/XiHadamardUnif.v : hadamard_prod_unif_inst.
For an enumeration of the zeros of `ξ` with `‖ρₙ‖ ≥ 1`, the partial products converge to
`hadProd ρ` (the Rocq `proj1_sig (hadamard_prod_cv …)`) uniformly on `‖z‖ ≤ Rr`. -/
theorem hadamard_prod_unif_inst (rho : ℕ → ℂ) (He : ZeroEnum rho) (Hl : ∀ n, 1 ≤ ‖rho n‖)
    (Rr : ℝ) (HR : 0 < Rr) (eps : ℝ) (heps : 0 < eps) :
    ∃ N, ∀ n, N ≤ n → ∀ z, ‖z‖ ≤ Rr →
      ‖Pprod (fun k => Efac z (rho k)) n - hadProd rho z‖ < eps :=
  hadamard_prod_unif rho Hl (4 * agrow) (enum_invsq_bound rho He Hl) Rr HR (hadProd rho)
    (fun z => XiHadamardProd.hadProd_tendsto (XiHadamardProd.zeroEnum_hadSeq He) z) eps heps

/-! ## Beyond Rocq: mathlib's `TendstoUniformlyOn` -/

/-- The Rocq conclusion of `hadamard_prod_unif` IS `TendstoUniformlyOn` on the closed disc. -/
theorem hadamard_prod_unif_iff (F : ℕ → ℂ → ℂ) (P : ℂ → ℂ) (Rr : ℝ) :
    (∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n → ∀ z, ‖z‖ ≤ Rr → ‖F n z - P z‖ < eps) ↔
      TendstoUniformlyOn F P atTop (closedBall 0 Rr) := by
  rw [Metric.tendstoUniformlyOn_iff]
  refine forall₂_congr fun eps _ => ⟨fun ⟨N, h⟩ => eventually_atTop.2 ⟨N, fun n hn z hz =>
    by rw [dist_comm, dist_eq_norm]; exact h n hn z (by simpa using hz)⟩, fun h => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact ⟨N, fun n hn z hz => by
    have := hN n hn z (by simpa using hz); rwa [dist_comm, dist_eq_norm] at this⟩

/-- **Uniform convergence of the Hadamard partial products to `hadProd ρ`** on every closed
disc, for every enumeration of the zeros of `ξ` (no `Hlow`: `zeroEnum_hadSeq`). -/
theorem hadProd_tendstoUniformlyOn (rho : ℕ → ℂ) (He : ZeroEnum rho) (Rr : ℝ) :
    TendstoUniformlyOn (fun n z => Pprod (fun k => Efac z (rho k)) n) (hadProd rho) atTop
      (closedBall 0 Rr) := by
  rcases lt_or_ge 0 Rr with HR | HR
  · exact (hadamard_prod_unif_iff _ _ Rr).1 fun eps heps =>
      hadamard_prod_unif_inst rho He (XiHadamardProd.zeroEnum_hadSeq He).1 Rr HR eps heps
  · exact (hadamard_prod_unif_iff _ _ 1).1 (fun eps heps =>
      hadamard_prod_unif_inst rho He (XiHadamardProd.zeroEnum_hadSeq He).1 1 one_pos eps heps)
      |>.mono (closedBall_subset_closedBall (by linarith))

end TDLean.Spectral.XiHadamardUnif
