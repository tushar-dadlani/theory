/-
  TDLean.Spectral.MellinHeadSeries

  ORACLE: spectral-theory/MellinHeadSeries.v

  WHAT IS PROVED. All 14 Rocq results and the definitions `gnl`, `Hpartial`, `DA`: the head
  interchange `Hu s = Σ_{k≥0} gnear (s/2) (π(k+1)²)` for real `s > 1` (`head_series`), i.e.
  `∫₁^∞ ψ(1/u) u^{−s/2−1} du = Σ_k ∫₀¹ t^{s/2−1} e^{−π(k+1)²t} dt`. As in Rocq: the partial
  integrand `Hpartial s M = Σ_{k≤M} rk s k` lies below `hker s` (`Hpartial_le_hker`) and
  integrates termwise (`Hcv`), so the partial sums are bounded by `Hu s` (`Hu_ge_partial`,
  via `improper_le1`) and converge (`gnl_conv`); on `[1, A]` the theta tail is geometric at
  the `A`-local rate `e^{−π/A}` (`head_tail_bound`, `DA_cv`), giving the finite interchange
  `∫₁^A Hpartial s M → ∫₁^A hker s` (`head_finite`), hence `∫₁^A hker s ≤ lim` (`pint_hker_le`).

  TRANSCRIPTION. The Rocq `Section` variable `s` and hypothesis `Hs2 : 0 < s/2` become explicit
  arguments (`Hs2` only where used: `Hcv`; elsewhere `1 < s` implies it). `sum_f_R0 f M` is
  `∑ k ∈ range (M+1), f k`; `INR (S k)` is `(k : ℝ) + 1`; `Un_cv` is `Tendsto`; `ImproperCv1`,
  `pint1` are the repository's (`ImproperCv1_iff`, `∫ x in 1..A`); `Riemann_integrable` is
  `IntervalIntegrable`; `Rpower` is `rpow` on the positive `clamp u`; `/ x` is `x⁻¹`. Rocq's
  `{L | Un_cv … L}` (`gnl_conv`) is `∃ L, …`, and `pint_hker_le`'s `proj1_sig (gnl_conv Hs)` is
  any limit `L` of the partial sums (limits are unique).

  BEYOND ROCQ.
  * **`hasSum_gnl`: `HasSum (gnl s) (Hu s)`** (`s > 1`, nonnegative terms), `Hu_eq_tsum_gnl`.
  * `gnl_add_gtl`: `gnl s k + gtl s k = (π(k+1)²)^{−s/2} Γ(s/2)` (mathlib `Real.Gamma`, via
    `GammaReal.mellin_eq_Gamma`), so with `MellinTailSeries.hasSum_gtl`,
    **`hasSum_T_add_Hu`**: `T s + Hu s = Σ_k (π(k+1)²)^{−s/2} Γ(s/2)` for `s > 1` — the series
    side of `MellinHead.T_add_Hu_eq_zeta` (`π^{−s/2}Γ(s/2)ζ(s)`).

  FINDINGS. All true; none vacuous. The hypotheses `1 < s` of `head_finite` and `0 < s/2`
  (Rocq section hypothesis) of `Hpartial_le_hker`, `head_tail_bound`, `head_finite` are unused
  and dropped. `1 < s` is genuinely needed for `head_series` (`hker s u ~ u^{−(s+1)/2}/2`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JacobiTheta
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.RiemannPsiCont
import TDLean.Spectral.MellinElem
import TDLean.Spectral.GammaReal
import TDLean.Spectral.MellinCoV
import TDLean.Spectral.MellinHead
import TDLean.Spectral.MellinTailSeries
import TDLean.Spectral.ImproperCv1
import TDLean.Spectral.GaussPeriodSum
import TDLean.Spectral.GaussPeriodDeriv

namespace TDLean.Spectral.MellinHeadSeries

open Real Filter Topology MeasureTheory Set Finset
open TDLean.Spectral.JacobiTheta (theta_term theta_partial theta_term_le' theta_ratio_lt1
  summable_theta_term theta_term_pos)
open TDLean.Spectral.RiemannPsi (Psi Psi_eq_tsum)
open TDLean.Spectral.MellinElem (clamp clamp_ge1 clamp_pos clamp_id eker eker_pos cont_eker
  eker_int)
open TDLean.Spectral.GammaReal (gnear gnear_pos)
open TDLean.Spectral.MellinCoV (rk cont_rk rk_int rk_nonneg recip_eq_gnear)
open TDLean.Spectral.MellinHead (hker cont_hker hker_int Hu Hu_spec)
open TDLean.Spectral.ImproperCv1 (ImproperCv1 ImproperCv1_iff)

/-- ORACLE: spectral-theory/MellinHeadSeries.v : improper_le1.
Comparison of improper values: `f ≤ g` on `[1, ∞)` gives `∫₁^∞ f ≤ ∫₁^∞ g`. -/
theorem improper_le1 (f g : ℝ → ℝ) (Hf : ∀ a b, IntervalIntegrable f volume a b)
    (Hg : ∀ a b, IntervalIntegrable g volume a b) (If Ig : ℝ) (HF : ImproperCv1 f If)
    (HG : ImproperCv1 g Ig) (Hle : ∀ x, 1 ≤ x → f x ≤ g x) : If ≤ Ig := by
  refine le_of_tendsto_of_tendsto ((ImproperCv1_iff _ _).1 HF) ((ImproperCv1_iff _ _).1 HG) ?_
  filter_upwards [eventually_ge_atTop 1] with A hA
  exact intervalIntegral.integral_mono_on hA (Hf 1 A) (Hg 1 A) fun x hx => Hle x hx.1

/-! ## The head values and the partial-sum integrand -/

/-- ORACLE (definition): spectral-theory/MellinHeadSeries.v : gnl.
`gnear (s/2) (π(k+1)²) = ∫₀¹ t^{s/2−1} e^{−π(k+1)²t} dt`. -/
noncomputable def gnl (s : ℝ) (k : ℕ) : ℝ := gnear (s / 2) (π * ((k : ℝ) + 1) ^ 2)

/-- ORACLE (definition): spectral-theory/MellinHeadSeries.v : Hpartial. `Σ_{k≤M} rk s k u`. -/
noncomputable def Hpartial (s : ℝ) (M : ℕ) (u : ℝ) : ℝ := ∑ k ∈ range (M + 1), rk s k u

/-- ORACLE: spectral-theory/MellinHeadSeries.v : cont_Hpartial. -/
theorem cont_Hpartial (s : ℝ) (M : ℕ) : Continuous (Hpartial s M) :=
  continuous_finset_sum _ fun k _ => cont_rk s k

/-- ORACLE: spectral-theory/MellinHeadSeries.v : Hpartial_int. -/
theorem Hpartial_int (s : ℝ) (M : ℕ) (x y : ℝ) : IntervalIntegrable (Hpartial s M) volume x y :=
  (cont_Hpartial s M).intervalIntegrable x y

/-- ORACLE: spectral-theory/MellinHeadSeries.v : Hpartial_eq.
`Hpartial s M u = (max 1 u)^{−s/2−1} θ_M(1/max 1 u)`. -/
theorem Hpartial_eq (s : ℝ) (M : ℕ) (u : ℝ) :
    Hpartial s M u = clamp u ^ (-(s / 2) - 1) * theta_partial (clamp u)⁻¹ M := by
  simp only [Hpartial, rk, theta_partial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- ORACLE: spectral-theory/MellinHeadSeries.v : Hpartial_le_hker. -/
theorem Hpartial_le_hker (s : ℝ) (M : ℕ) (u : ℝ) : Hpartial s M u ≤ hker s u := by
  rw [Hpartial_eq, hker, mul_comm (Psi _)]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (clamp_pos u).le _)
  rw [Psi_eq_tsum, theta_partial]
  exact (summable_theta_term _ (inv_pos.2 (clamp_pos u))).sum_le_tsum _
    fun i _ => (theta_term_pos _ i).le

theorem integral_Hpartial (s : ℝ) (M : ℕ) (A : ℝ) :
    ∫ u in (1 : ℝ)..A, Hpartial s M u = ∑ k ∈ range (M + 1), ∫ u in (1 : ℝ)..A, rk s k u := by
  unfold Hpartial
  exact intervalIntegral.integral_finset_sum fun k _ => rk_int s k 1 A

/-- ORACLE: spectral-theory/MellinHeadSeries.v : Hcv.
`∫₁^∞ Hpartial s M = Σ_{k≤M} gnl s k`. -/
theorem Hcv (s : ℝ) (Hs2 : 0 < s / 2) (M : ℕ) :
    ImproperCv1 (Hpartial s M) (∑ k ∈ range (M + 1), gnl s k) := by
  rw [ImproperCv1_iff]
  have h : Tendsto (fun A => ∑ k ∈ range (M + 1), ∫ u in (1 : ℝ)..A, rk s k u) atTop
      (𝓝 (∑ k ∈ range (M + 1), gnl s k)) :=
    tendsto_finset_sum _ fun k _ =>
      (ImproperCv1_iff _ _).1 (recip_eq_gnear s k Hs2 (by positivity))
  refine h.congr fun A => ?_
  rw [integral_Hpartial]

/-- ORACLE: spectral-theory/MellinHeadSeries.v : Hu_ge_partial. -/
theorem Hu_ge_partial (s : ℝ) (M : ℕ) (Hs : 1 < s) : ∑ k ∈ range (M + 1), gnl s k ≤ Hu s :=
  improper_le1 _ _ (Hpartial_int s M) (hker_int s) _ _ (Hcv s (by linarith) M) (Hu_spec s Hs)
    fun x _ => Hpartial_le_hker s M x

/-- ORACLE: spectral-theory/MellinHeadSeries.v : gnl_nonneg. -/
theorem gnl_nonneg (s : ℝ) (k : ℕ) : 0 ≤ gnl s k := gnear_pos _ _

private theorem partial_mono (s : ℝ) :
    Monotone fun M => ∑ k ∈ range (M + 1), gnl s k := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun k _ _ => gnl_nonneg s k

/-- ORACLE: spectral-theory/MellinHeadSeries.v : gnl_conv.
The partial sums of `gnl s` converge (`s > 1`). -/
theorem gnl_conv (s : ℝ) (Hs : 1 < s) :
    ∃ L, Tendsto (fun M => ∑ k ∈ range (M + 1), gnl s k) atTop (𝓝 L) :=
  ⟨_, tendsto_atTop_ciSup (partial_mono s)
    ⟨Hu s, by rintro _ ⟨M, rfl⟩; exact Hu_ge_partial s M Hs⟩⟩

/-! ## The `A`-local geometric tail -/

/-- ORACLE (definition): spectral-theory/MellinHeadSeries.v : DA.
`e^{−π(M+2)/A}/(1 − e^{−π/A})`. -/
noncomputable def DA (A : ℝ) (M : ℕ) : ℝ := exp (-(π * A⁻¹)) ^ (M + 2) / (1 - exp (-(π * A⁻¹)))

/-- ORACLE: spectral-theory/MellinHeadSeries.v : head_tail_bound.
`ψ(1/u) − θ_M(1/u) ≤ DA A M` for `1 ≤ u ≤ A`. -/
theorem head_tail_bound (A : ℝ) (M : ℕ) (u : ℝ) (Hu : 1 ≤ u) (HuA : u ≤ A) :
    Psi u⁻¹ - theta_partial u⁻¹ M ≤ DA A M := by
  have hu0 : 0 < u := by linarith
  have hA0 : 0 < A := by linarith
  set t := u⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hu0
  set w := exp (-(π * t))
  set v := exp (-(π * A⁻¹))
  have hw0 : 0 ≤ w := (exp_pos _).le
  have hw1 : w < 1 := theta_ratio_lt1 t ht0
  have hv1 : v < 1 := theta_ratio_lt1 _ (inv_pos.2 hA0)
  have hwv : w ≤ v := exp_le_exp.2 (by
    have : A⁻¹ ≤ t := inv_anti₀ hu0 HuA
    nlinarith [pi_pos])
  have hsum := summable_theta_term t ht0
  have hsplit := hsum.sum_add_tsum_nat_add (M + 1)
  have hgeo : Summable fun n : ℕ => w ^ (M + 2) * w ^ n :=
    (summable_geometric_of_lt_one hw0 hw1).mul_left _
  have hle : ∑' n, theta_term t (n + (M + 1)) ≤ ∑' n : ℕ, w ^ (M + 2) * w ^ n := by
    refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff (M + 1)).2 hsum) hgeo
    refine (theta_term_le' t _ ht0).trans (le_of_eq ?_)
    rw [← pow_add]; congr 1; ring
  rw [tsum_mul_left, tsum_geometric_of_lt_one hw0 hw1] at hle
  rw [Psi_eq_tsum, ← hsplit, theta_partial]
  simp only [add_sub_cancel_left]
  refine hle.trans ?_
  have hpow : w ^ (M + 2) ≤ v ^ (M + 2) := pow_le_pow_left₀ hw0 hwv _
  rw [DA, ← div_eq_mul_inv]
  exact div_le_div₀ (by positivity) hpow (by linarith) (by linarith)

/-- ORACLE: spectral-theory/MellinHeadSeries.v : DA_cv. `DA A M → 0` as `M → ∞`. -/
theorem DA_cv (A : ℝ) (HA : 1 ≤ A) : Tendsto (fun M => DA A M) atTop (𝓝 0) := by
  have hv0 : 0 ≤ exp (-(π * A⁻¹)) := (exp_pos _).le
  have hv1 : exp (-(π * A⁻¹)) < 1 := theta_ratio_lt1 _ (inv_pos.2 (by linarith))
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hv0 hv1).comp (tendsto_add_atTop_nat 2)
  simpa [DA, Function.comp_def] using h.div_const (1 - exp (-(π * A⁻¹)))

/-! ## The finite `[1, A]` interchange -/

/-- ORACLE: spectral-theory/MellinHeadSeries.v : head_finite.
`∫₁^A Hpartial s M → ∫₁^A hker s` as `M → ∞` (every real `s`; Rocq assumes `1 < s`). -/
theorem head_finite (s A : ℝ) (HA : 1 ≤ A) :
    Tendsto (fun M => ∫ u in (1 : ℝ)..A, Hpartial s M u) atTop
      (𝓝 (∫ u in (1 : ℝ)..A, hker s u)) := by
  set KA := ∫ u in (1 : ℝ)..A, eker (-(s / 2) - 1) u
  have hlo : ∀ M, ∫ u in (1 : ℝ)..A, Hpartial s M u ≤ ∫ u in (1 : ℝ)..A, hker s u := fun M =>
    intervalIntegral.integral_mono_on HA (Hpartial_int s M 1 A) (hker_int s 1 A)
      fun u _ => Hpartial_le_hker s M u
  have hhi : ∀ M, ∫ u in (1 : ℝ)..A, hker s u
      ≤ (∫ u in (1 : ℝ)..A, Hpartial s M u) + DA A M * KA := fun M => by
    have hI : IntervalIntegrable (fun u => DA A M * eker (-(s / 2) - 1) u) volume 1 A :=
      (eker_int _ 1 A).const_mul _
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Hpartial_int s M 1 A) hI]
    refine intervalIntegral.integral_mono_on HA (hker_int s 1 A)
      ((Hpartial_int s M 1 A).add hI) fun u hu => ?_
    have hu1 : 1 ≤ u := hu.1
    rw [Hpartial_eq, hker, eker, clamp_id u hu1]
    have ht := head_tail_bound A M u hu1 hu.2
    have hR : 0 ≤ u ^ (-(s / 2) - 1) := rpow_nonneg (by linarith) _
    nlinarith
  have hDK : Tendsto (fun M => DA A M * KA) atTop (𝓝 0) := by
    simpa using (DA_cv A HA).mul_const KA
  have h0 : Tendsto (fun M => (∫ u in (1 : ℝ)..A, hker s u)
      - ∫ u in (1 : ℝ)..A, Hpartial s M u) atTop (𝓝 0) :=
    squeeze_zero (fun M => sub_nonneg.2 (hlo M)) (fun M => by linarith [hhi M]) hDK
  simpa using (tendsto_const_nhds (x := ∫ u in (1 : ℝ)..A, hker s u)).sub h0

/-- ORACLE: spectral-theory/MellinHeadSeries.v : pint_hker_le.
`∫₁^A hker s ≤ L` for the limit `L` of the partial sums of `gnl s` (`s > 1`, `A ≥ 1`). -/
theorem pint_hker_le (s A : ℝ) (Hs : 1 < s) (HA : 1 ≤ A) (L : ℝ)
    (HL : Tendsto (fun M => ∑ k ∈ range (M + 1), gnl s k) atTop (𝓝 L)) :
    ∫ u in (1 : ℝ)..A, hker s u ≤ L := by
  refine le_of_tendsto' (head_finite s A HA) fun M => ?_
  rw [integral_Hpartial]
  calc ∑ k ∈ range (M + 1), ∫ u in (1 : ℝ)..A, rk s k u
      ≤ ∑ k ∈ range (M + 1), gnl s k := Finset.sum_le_sum fun k _ =>
        MellinElem.pint1_le_improper (rk s k) (rk_int s k) _
          (recip_eq_gnear s k (by linarith) (by positivity)) (fun x _ => rk_nonneg s k x) A HA
    _ ≤ L := (partial_mono s).ge_of_tendsto HL M

/-- ORACLE: spectral-theory/MellinHeadSeries.v : head_series.
**The head interchange**: `Σ_{k≤M} gnear (s/2) (π(k+1)²) → Hu s` for `s > 1`. -/
theorem head_series (s : ℝ) (Hs : 1 < s) :
    Tendsto (fun M => ∑ k ∈ range (M + 1), gnl s k) atTop (𝓝 (Hu s)) := by
  obtain ⟨L, HL⟩ := gnl_conv s Hs
  have hLe : L ≤ Hu s := le_of_tendsto' HL fun M => Hu_ge_partial s M Hs
  have hGe : Hu s ≤ L := by
    refine le_of_tendsto ((ImproperCv1_iff _ _).1 (Hu_spec s Hs)) ?_
    filter_upwards [eventually_ge_atTop 1] with A hA
    exact pint_hker_le s A Hs hA L HL
  rwa [le_antisymm hLe hGe] at HL

/-! ## Beyond Rocq -/

/-- **`Hu s = Σ_{k≥0} gnl s k` as a `HasSum`** (`s > 1`, nonnegative terms). -/
theorem hasSum_gnl (s : ℝ) (Hs : 1 < s) : HasSum (gnl s) (Hu s) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (gnl_nonneg s) _).2 ?_
  exact (tendsto_add_atTop_iff_nat 1).1 (head_series s Hs)

theorem Hu_eq_tsum_gnl (s : ℝ) (Hs : 1 < s) : Hu s = ∑' k, gnl s k :=
  (hasSum_gnl s Hs).tsum_eq.symm

/-- `gnl s k + gtl s k = (π(k+1)²)^{−s/2} Γ(s/2)` (mathlib's `Real.Gamma`), `s > 0`. -/
theorem gnl_add_gtl (s : ℝ) (Hs : 0 < s) (k : ℕ) :
    gnl s k + MellinTailSeries.gtl s k
      = (1 / (π * ((k : ℝ) + 1) ^ 2)) ^ (s / 2) * Real.Gamma (s / 2) :=
  GammaReal.mellin_eq_Gamma _ _ (by linarith) (by positivity)

/-- **`T s + Hu s = Σ_k (π(k+1)²)^{−s/2} Γ(s/2)`** for `s > 1` (head and tail series). -/
theorem hasSum_T_add_Hu (s : ℝ) (Hs : 1 < s) :
    HasSum (fun k : ℕ => (1 / (π * ((k : ℝ) + 1) ^ 2)) ^ (s / 2) * Real.Gamma (s / 2))
      (MellinTail.T s + Hu s) := by
  have h := (MellinTailSeries.hasSum_gtl s).add (hasSum_gnl s Hs)
  refine h.congr_fun fun k => ?_
  rw [← gnl_add_gtl s (by linarith) k, add_comm]

end TDLean.Spectral.MellinHeadSeries
