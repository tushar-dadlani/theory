/-
  TDLean.Spectral.ThetaDeriv

  ORACLE: spectral-theory/ThetaDeriv.v

  WHAT IS PROVED. All 21 Rocq results and the definitions `dtheta_term`, `dtheta_partial`,
  `qd`, `Md`, `DPsi`, `dfn`, `r4`. `ψ(x) = Σ_{n≥1} e^{−πn²x}` (`RiemannPsi.Psi`) is
  differentiable termwise:
      `Psi_derivable : 1 ≤ x → HasDerivAt Psi (DPsi x) x`,
  `DPsi t = −Σ' π k² e^{−πk²t}` (`k = n + 1`) for `t ≥ 1/2` and `0` otherwise, with
  `|DPsi t| ≤ Md = 4/(1 − e^{−π/4})` (`DPsi_abs_bound`), and the derivative partial sums
  converge uniformly on any ball inside `[1/2, ∞)` (`dtheta_CVU`), with explicit tail
  `4 qd^{N+1}/(1 − qd)` (`DPsi_tail`).

  TRANSCRIPTION. `sum_f_R0 f N` is `∑ i ∈ range (N + 1), f i`; `Un_cv` is `Tendsto`;
  `Un_growing` is `Monotone`; `derivable_pt_lim f x l` is `HasDerivAt f l x`; `derivable_pt`
  is `DifferentiableAt ℝ`; `continuity_pt` is `ContinuousAt`. Rocq's `DPsi` takes
  `proj1_sig` of a `growing_cv` witness under an `Rle_dec` guard; here the guarded `tsum`
  (the limit is unique, `DPsi_spec`). `CVU fn f c r` (`∀ ε > 0, ∃ N, ∀ n y, N ≤ n →
  |y − c| < r → |f y − fn n y| < ε`) is stated literally (`dtheta_CVU`) and as mathlib's
  `TendstoUniformlyOn` on `Metric.ball c r` (`dtheta_tendstoUniformlyOn`). `Hr4 : 0 < /4`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Psi_derivable_of_gt`: the derivative exists on the open half-line `x > 1/2`, not only
    on `x ≥ 1`; it is `ThetaDerivMajorant.hasDerivAt_Psi` (mathlib's M-test
    `hasDerivAt_tsum_of_isPreconnected`) read through `DPsi`.
  * `deriv_Psi`: `deriv Psi x = DPsi x` for `x > 1/2`.
  * `hasSum_dtheta`: `HasSum (dtheta_term t) (−DPsi t)` for `t ≥ 1/2`.

  FINDINGS. All true as stated, none vacuous. The Rocq route (`derivable_pt_lim_CVU`) is
  mathlib's `hasDerivAt_of_tendstoUniformlyOn`; the domain `x ≥ 1` is only what the radius
  `r4 = 1/4` needs, the derivative exists for every `x > 1/2` (and in truth every `x > 0`,
  not claimed here). `DPsi`'s value `0` below `1/2` is a junk value, not the derivative.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JacobiTheta
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.RiemannPsiCont
import TDLean.Spectral.ThetaTailSharp
import TDLean.Spectral.ThetaDerivMajorant

namespace TDLean.Spectral.ThetaDeriv

open Real Filter Topology Finset
open TDLean.Spectral.JacobiTheta (theta_term theta_partial)
open TDLean.Spectral.RiemannPsi (Psi)

/-! ## A. The differentiated series and its limit -/

/-- ORACLE: spectral-theory/ThetaDeriv.v : dtheta_term. `π k² e^{−πk²t}`, `k = n + 1`. -/
noncomputable def dtheta_term (t : ℝ) (n : ℕ) : ℝ :=
  π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * t))

/-- ORACLE: spectral-theory/ThetaDeriv.v : dtheta_partial. -/
noncomputable def dtheta_partial (t : ℝ) (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), dtheta_term t i

/-- ORACLE: spectral-theory/ThetaDeriv.v : qd. `e^{−π/4}`. -/
noncomputable def qd : ℝ := Real.exp (-(π / 4))

/-- ORACLE: spectral-theory/ThetaDeriv.v : Md. `4/(1 − qd)`. -/
noncomputable def Md : ℝ := 4 / (1 - qd)

/-- ORACLE: spectral-theory/ThetaDeriv.v : qd_bounds. -/
theorem qd_bounds : 0 < qd ∧ qd < 1 := ⟨Real.exp_pos _, ThetaDerivMajorant.dtheta_ratio_lt1⟩

/-- ORACLE: spectral-theory/ThetaDeriv.v : dtheta_term_nonneg. -/
theorem dtheta_term_nonneg (t : ℝ) (n : ℕ) : 0 ≤ dtheta_term t n := by
  unfold dtheta_term; have := Real.pi_pos; positivity

/-- ORACLE: spectral-theory/ThetaDeriv.v : dtheta_partial_growing.
(Rocq: `Un_growing`; here `Monotone`, which is equivalent.) -/
theorem dtheta_partial_growing (t : ℝ) : Monotone (dtheta_partial t) :=
  monotone_nat_of_le_succ fun N => by
    rw [dtheta_partial, dtheta_partial, sum_range_succ _ (N + 1)]
    linarith [dtheta_term_nonneg t (N + 1)]

theorem dtheta_term_le (t : ℝ) (ht : 2⁻¹ ≤ t) (n : ℕ) : dtheta_term t n ≤ 4 * qd ^ n :=
  ThetaDerivMajorant.dtheta_term_bound t n ht

/-- `Σ dtheta_term t` converges for `t ≥ 1/2` (Weierstrass, majorant `4 qdⁿ`). -/
theorem summable_dtheta (t : ℝ) (ht : 2⁻¹ ≤ t) : Summable (dtheta_term t) :=
  Summable.of_nonneg_of_le (dtheta_term_nonneg t) (dtheta_term_le t ht)
    ThetaDerivMajorant.summable_majorant

theorem tsum_majorant : ∑' n : ℕ, 4 * qd ^ n = Md := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one qd_bounds.1.le qd_bounds.2, Md, div_eq_mul_inv]

theorem tsum_dtheta_le (t : ℝ) (ht : 2⁻¹ ≤ t) : ∑' n, dtheta_term t n ≤ Md :=
  tsum_majorant ▸ (summable_dtheta t ht).tsum_le_tsum (dtheta_term_le t ht)
    ThetaDerivMajorant.summable_majorant

theorem dtheta_partial_le_tsum (t : ℝ) (ht : 2⁻¹ ≤ t) (N : ℕ) :
    dtheta_partial t N ≤ ∑' n, dtheta_term t n :=
  (summable_dtheta t ht).sum_le_tsum _ fun i _ => dtheta_term_nonneg t i

/-- ORACLE: spectral-theory/ThetaDeriv.v : dtheta_partial_bound. -/
theorem dtheta_partial_bound (t : ℝ) (N : ℕ) (ht : 2⁻¹ ≤ t) : dtheta_partial t N ≤ Md :=
  (dtheta_partial_le_tsum t ht N).trans (tsum_dtheta_le t ht)

theorem tendsto_dtheta_partial (t : ℝ) (ht : 2⁻¹ ≤ t) :
    Tendsto (dtheta_partial t) atTop (𝓝 (∑' n, dtheta_term t n)) :=
  ((summable_dtheta t ht).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/ThetaDeriv.v : dtheta_converges. -/
theorem dtheta_converges (t : ℝ) (ht : 2⁻¹ ≤ t) :
    ∃ L, Tendsto (dtheta_partial t) atTop (𝓝 L) :=
  ⟨_, tendsto_dtheta_partial t ht⟩

/-- ORACLE: spectral-theory/ThetaDeriv.v : DPsi.
`−Σ' π k² e^{−πk²t}` for `t ≥ 1/2`, junk value `0` otherwise. -/
noncomputable def DPsi (t : ℝ) : ℝ :=
  open Classical in if 2⁻¹ ≤ t then -∑' n, dtheta_term t n else 0

theorem neg_DPsi (t : ℝ) (ht : 2⁻¹ ≤ t) : -DPsi t = ∑' n, dtheta_term t n := by
  simp [DPsi, ht]

/-- ORACLE: spectral-theory/ThetaDeriv.v : DPsi_spec. -/
theorem DPsi_spec (t : ℝ) (ht : 2⁻¹ ≤ t) : Tendsto (dtheta_partial t) atTop (𝓝 (-DPsi t)) := by
  rw [neg_DPsi t ht]; exact tendsto_dtheta_partial t ht

/-- `HasSum (dtheta_term t) (−DPsi t)` for `t ≥ 1/2`. -/
theorem hasSum_dtheta (t : ℝ) (ht : 2⁻¹ ≤ t) : HasSum (dtheta_term t) (-DPsi t) := by
  rw [neg_DPsi t ht]; exact (summable_dtheta t ht).hasSum

/-- ORACLE: spectral-theory/ThetaDeriv.v : DPsi_range. -/
theorem DPsi_range (t : ℝ) (ht : 2⁻¹ ≤ t) : 0 ≤ -DPsi t ∧ -DPsi t ≤ Md := by
  rw [neg_DPsi t ht]
  exact ⟨tsum_nonneg (dtheta_term_nonneg t), tsum_dtheta_le t ht⟩

/-- ORACLE: spectral-theory/ThetaDeriv.v : DPsi_abs_bound. `|DPsi t| ≤ Md` for `t ≥ 1/2`. -/
theorem DPsi_abs_bound (t : ℝ) (ht : 2⁻¹ ≤ t) : |DPsi t| ≤ Md := by
  obtain ⟨h1, h2⟩ := DPsi_range t ht
  rw [abs_of_nonpos (by linarith)]; exact h2

/-! ## B. Each partial derivative is the derivative of the partial -/

/-- ORACLE: spectral-theory/ThetaDeriv.v : dexp_lin. -/
theorem dexp_lin (c x : ℝ) :
    HasDerivAt (fun u => Real.exp (-(c * u))) (-c * Real.exp (-(c * x))) x := by
  have h := ((hasDerivAt_id x).const_mul c).neg.exp
  convert h using 1
  simp only [id, Pi.neg_apply]; ring

/-- ORACLE: spectral-theory/ThetaDeriv.v : deriv_sum. -/
theorem deriv_sum (F F' : ℕ → ℝ → ℝ) (N : ℕ) (x : ℝ)
    (H : ∀ k, HasDerivAt (fun s => F k s) (F' k x) x) :
    HasDerivAt (fun s => ∑ k ∈ range (N + 1), F k s) (∑ k ∈ range (N + 1), F' k x) x :=
  HasDerivAt.fun_sum fun k _ => H k

/-- ORACLE: spectral-theory/ThetaDeriv.v : sum_f_R0_opp. -/
theorem sum_f_R0_opp (A : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), -A k = -∑ k ∈ range (N + 1), A k := sum_neg_distrib _

/-- ORACLE: spectral-theory/ThetaDeriv.v : theta_term_derives. -/
theorem theta_term_derives (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u => theta_term u n) (-dtheta_term x n) x := by
  have h := dexp_lin (π * ((n + 1 : ℕ) : ℝ) ^ 2) x
  convert h using 1
  · funext u; simp only [theta_term]; push_cast; ring_nf
  · simp only [dtheta_term]; ring

/-- ORACLE: spectral-theory/ThetaDeriv.v : theta_partial_derives. -/
theorem theta_partial_derives (N : ℕ) (x : ℝ) :
    HasDerivAt (fun u => theta_partial u N) (-dtheta_partial x N) x := by
  have h := deriv_sum (fun k u => theta_term u k) (fun k u => -dtheta_term u k) N x
    (fun k => theta_term_derives k x)
  rw [sum_f_R0_opp] at h
  exact h

/-! ## C. The uniform tail bound, and CVU -/

/-- ORACLE: spectral-theory/ThetaDeriv.v : dfn. `−dtheta_partial u N`. -/
noncomputable def dfn (N : ℕ) (u : ℝ) : ℝ := -dtheta_partial u N

theorem tail_le (t : ℝ) (ht : 2⁻¹ ≤ t) (N : ℕ) :
    ∑' k, dtheta_term t (k + (N + 1)) ≤ 4 * qd ^ (N + 1) / (1 - qd) := by
  have hq := summable_geometric_of_lt_one qd_bounds.1.le qd_bounds.2
  have hg : Summable fun k : ℕ => 4 * qd ^ (N + 1) * qd ^ k := hq.mul_left _
  calc ∑' k, dtheta_term t (k + (N + 1)) ≤ ∑' k : ℕ, 4 * qd ^ (N + 1) * qd ^ k :=
        ((summable_nat_add_iff (N + 1)).2 (summable_dtheta t ht)).tsum_le_tsum
          (fun k => (dtheta_term_le t ht _).trans (le_of_eq (by ring))) hg
    _ = 4 * qd ^ (N + 1) / (1 - qd) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one qd_bounds.1.le qd_bounds.2,
          div_eq_mul_inv]

/-- ORACLE: spectral-theory/ThetaDeriv.v : DPsi_tail. -/
theorem DPsi_tail (t : ℝ) (N : ℕ) (ht : 2⁻¹ ≤ t) :
    -DPsi t ≤ dtheta_partial t N + 4 * qd ^ (N + 1) / (1 - qd) := by
  rw [neg_DPsi t ht, ← (summable_dtheta t ht).sum_add_tsum_nat_add (N + 1)]
  exact add_le_add_right (tail_le t ht N) _

/-- ORACLE: spectral-theory/ThetaDeriv.v : dtheta_partial_tail. -/
theorem dtheta_partial_tail (t : ℝ) (N M : ℕ) (ht : 2⁻¹ ≤ t) :
    dtheta_partial t M ≤ dtheta_partial t N + 4 * qd ^ (N + 1) / (1 - qd) :=
  (dtheta_partial_le_tsum t ht M).trans ((neg_DPsi t ht).symm ▸ DPsi_tail t N ht)

/-- `0 ≤ −DPsi y − dtheta_partial y n ≤ 4 qd^{n+1}/(1 − qd)`. -/
theorem abs_DPsi_sub_dfn (y : ℝ) (n : ℕ) (hy : 2⁻¹ ≤ y) :
    |DPsi y - dfn n y| ≤ 4 * qd ^ (n + 1) / (1 - qd) := by
  have hlo := dtheta_partial_le_tsum y hy n
  rw [← neg_DPsi y hy] at hlo
  have hup := DPsi_tail y n hy
  rw [dfn, abs_le]
  constructor <;> linarith

/-- ORACLE: spectral-theory/ThetaDeriv.v : dtheta_CVU.
Rocq's `CVU dfn DPsi c r`, for any ball inside `[1/2, ∞)`. -/
theorem dtheta_CVU (c r : ℝ) (_hr : 0 < r) (hdom : ∀ y, |y - c| < r → 2⁻¹ ≤ y) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n y, N ≤ n → |y - c| < r → |DPsi y - dfn n y| < ε := by
  intro ε hε
  obtain ⟨hq0, hq1⟩ := qd_bounds
  have hlim : Tendsto (fun n : ℕ => 4 * qd ^ (n + 1) / (1 - qd)) atTop (𝓝 0) := by
    have h := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
      (tendsto_add_atTop_nat 1)).const_mul 4).div_const (1 - qd)
    simpa [Function.comp_def] using h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  exact ⟨N, fun n y hn hy => (abs_DPsi_sub_dfn y n (hdom y hy)).trans_lt (hN n hn)⟩

/-- `dtheta_CVU` as mathlib's `TendstoUniformlyOn` on `Metric.ball c r`. -/
theorem dtheta_tendstoUniformlyOn (c r : ℝ) (hr : 0 < r)
    (hdom : ∀ y, |y - c| < r → 2⁻¹ ≤ y) :
    TendstoUniformlyOn dfn DPsi atTop (Metric.ball c r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := dtheta_CVU c r hr hdom ε hε
  refine eventually_atTop.2 ⟨N, fun n hn y hy => ?_⟩
  rw [Real.dist_eq]
  exact hN n y hn (by rwa [Metric.mem_ball, Real.dist_eq] at hy)

/-! ## D. Continuity of the derivative partials -/

/-- ORACLE: spectral-theory/ThetaDeriv.v : dtheta_partial_derivable. -/
theorem dtheta_partial_derivable (N : ℕ) (x : ℝ) :
    DifferentiableAt ℝ (fun u => dtheta_partial u N) x := by
  unfold dtheta_partial dtheta_term; fun_prop

/-- ORACLE: spectral-theory/ThetaDeriv.v : cont_dfn.
(Rocq: `continuity_pt` at every point; here `Continuous`.) -/
theorem cont_dfn (n : ℕ) : Continuous (dfn n) := by
  unfold dfn dtheta_partial dtheta_term; fun_prop

/-! ## E. Pointwise convergence of the partials to `Psi` -/

/-- ORACLE: spectral-theory/ThetaDeriv.v : Psi_is_limit. -/
theorem Psi_is_limit (y : ℝ) (hy : 0 < y) : Tendsto (theta_partial y) atTop (𝓝 (Psi y)) :=
  RiemannPsiCont.Psi_eq_proj y hy

/-! ## F. The theorem -/

/-- ORACLE: spectral-theory/ThetaDeriv.v : Hr4. -/
theorem Hr4 : (0 : ℝ) < 4⁻¹ := by norm_num

/-- ORACLE: spectral-theory/ThetaDeriv.v : r4. The radius `1/4`. -/
noncomputable def r4 : ℝ := 4⁻¹

/-- Beyond Rocq: `ψ` is differentiable at every `x > 1/2`, with derivative `DPsi x`. -/
theorem Psi_derivable_of_gt (x : ℝ) (hx : 2⁻¹ < x) : HasDerivAt Psi (DPsi x) x := by
  have h := ThetaDerivMajorant.hasDerivAt_Psi x hx
  rwa [show DPsi x = -∑' n, dtheta_term x n by simp [DPsi, hx.le]]

/-- ORACLE: spectral-theory/ThetaDeriv.v : Psi_derivable.
**`ψ'(x) = DPsi x`** for `x ≥ 1`, by uniform convergence of the derivative partials on
`ball x (1/4)` (mathlib's `hasDerivAt_of_tendstoUniformlyOn`, the Rocq route). -/
theorem Psi_derivable (x : ℝ) (hx : 1 ≤ x) : HasDerivAt Psi (DPsi x) x := by
  have hdom : ∀ y, |y - x| < r4 → 2⁻¹ ≤ y := fun y hy => by
    rw [r4] at hy; linarith [(abs_lt.1 hy).1]
  have hcvu := dtheta_tendstoUniformlyOn x r4 Hr4 hdom
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun N u => theta_partial u N)
    Metric.isOpen_ball hcvu
    (Eventually.of_forall fun N y _ => theta_partial_derives N y)
    (fun y hy => Psi_is_limit y ?_) (Metric.mem_ball_self Hr4)
  have := hdom y (by rwa [Metric.mem_ball, Real.dist_eq] at hy)
  linarith

/-- `deriv Psi x = DPsi x` for `x > 1/2`. -/
theorem deriv_Psi (x : ℝ) (hx : 2⁻¹ < x) : deriv Psi x = DPsi x :=
  (Psi_derivable_of_gt x hx).deriv

end TDLean.Spectral.ThetaDeriv
