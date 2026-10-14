/-
  TDLean.Spectral.JacobiTheta

  ORACLE: spectral-theory/JacobiTheta.v

  WHAT THE ROCQ FILE PROVES. With `theta_term t n = e^{−π(n+1)²t}` and
  `theta_partial t N = ∑_{n ≤ N} theta_term t n`: for `t > 0` the partial sums increase and are
  bounded by the geometric series in `q = e^{−πt}` (`theta_term_le`, `theta_partial_bound`),
  hence converge (`theta_half_converges`, a `sig` type); `theta t := 1 + 2·L`. Then
  `θ(t) > 1` (`theta_gt_1`), `θ` is antitone (`theta_antitone`), and
  `θ(t) ≤ 1 + 2q/(1 − q)` (`theta_upper`). Plus elementary toolkit lemmas
  (`exp_le_compat`, `exp_INR_pow`, `sum_f_R0_le`, `geom_partial_bound`, `sum_f_R0_scal`,
  `Un_cv_le`, `Un_cv_le_const`). 19 results, all transcribed and proved below.

  TRANSCRIPTION. `sum_f_R0 f N` ↦ `∑ i ∈ range (N+1), f i`; `Un_cv u l` ↦
  `Tendsto u atTop (𝓝 l)`; `Un_growing` ↦ `Monotone`. Rocq's `theta t Ht` takes a proof of
  `0 < t` and returns `1 + 2·proj1_sig (…)`; here `theta t := 1 + 2·∑' n, theta_term t n`
  with no proof argument (for `t ≤ 0` the series diverges and mathlib's `tsum` is the junk
  value `0`; every statement about `theta` carries `0 < t`, as in Rocq). `theta_half_converges`
  is proved in the stronger form "the partial sums converge to the `tsum`"
  (`tendsto_theta_partial`, `hasSum_theta_term`).

  LINK TO THE EXISTING FROM-SCRATCH THETA (`TDLean.FE.Theta.Transform`). Mathlib's
  `JacobiTheta` modules are banned and are not used. Instead:
  * `psiNat_eq` : `TDLean.FE.psiNat t = ∑' n, theta_term t n` — the Rocq half-sum is the
    `ψ` of cluster A;
  * `theta_eq_tsum_int` : `θ(t) = ∑_{n∈ℤ} e^{−πn²t}` (via `TDLean.FE.tsum_gaussian_eq`), so the
    Rocq `theta` is the classical `ℤ`-indexed theta series, not merely "1 + 2·(a limit)";
  * `theta_transform` : **`θ(1/t) = √t·θ(t)`**, via `TDLean.FE.psiNat_transform` (general
    Poisson summation + Gaussian self-duality). The Rocq file states this is "NOT here" and its
    footer calls it "the open next milestone"; it is in Coq now as
    `GaussThetaTransform.v : theta_transform` (the footer is stale, `LEDGER.md` §3.1d).

  FINDINGS. All 19 Rocq results are true as stated; none vacuous. `theta_partial_growing` and
  the antitone lemmas do not need `0 < t` (Rocq's section discharge already drops it for the
  former). `theta_antitone` takes `0 < t₂` although it follows from `0 < t₁ ≤ t₂` (needed in
  Rocq only because `theta` is dependently typed). `theta_upper` gives `θ(t) → 1` as
  `t → ∞`, proved here as `tendsto_theta_atTop`.

  Axioms: Rocq uses classical `Reals`; Lean reports the standard three.
-/
import TDLean.FE.Theta.Transform

namespace TDLean.Spectral.JacobiTheta

open Real Filter Topology Finset

/-- ORACLE (definition): spectral-theory/JacobiTheta.v : theta_term. `e^{−π(n+1)²t}`. -/
noncomputable def theta_term (t : ℝ) (n : ℕ) : ℝ := Real.exp (-(π * ((n : ℝ) + 1) ^ 2 * t))

/-- ORACLE (definition): spectral-theory/JacobiTheta.v : theta_partial. -/
noncomputable def theta_partial (t : ℝ) (N : ℕ) : ℝ := ∑ i ∈ range (N + 1), theta_term t i

/-- ORACLE (definition): spectral-theory/JacobiTheta.v : theta. `1 + 2·∑_{n≥1} e^{−πn²t}`. -/
noncomputable def theta (t : ℝ) : ℝ := 1 + 2 * ∑' n, theta_term t n

/-! ### Toolkit -/

/-- ORACLE: spectral-theory/JacobiTheta.v : exp_le_compat. mathlib `Real.exp_le_exp`. -/
theorem exp_le_compat (x y : ℝ) (h : x ≤ y) : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr h

/-- ORACLE: spectral-theory/JacobiTheta.v : exp_INR_pow. mathlib `Real.exp_nat_mul`. -/
theorem exp_INR_pow (x : ℝ) (k : ℕ) : Real.exp x ^ k = Real.exp ((k : ℝ) * x) :=
  (Real.exp_nat_mul x k).symm

/-- ORACLE: spectral-theory/JacobiTheta.v : sum_f_R0_le. mathlib `Finset.sum_le_sum`. -/
theorem sum_f_R0_le (A B : ℕ → ℝ) (N : ℕ) (h : ∀ i, A i ≤ B i) :
    ∑ i ∈ range (N + 1), A i ≤ ∑ i ∈ range (N + 1), B i :=
  Finset.sum_le_sum fun i _ => h i

/-- ORACLE: spectral-theory/JacobiTheta.v : geom_partial_bound. -/
theorem geom_partial_bound (x : ℝ) (N : ℕ) (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑ k ∈ range (N + 1), x ^ k ≤ (1 - x)⁻¹ :=
  sum_le_hasSum _ (fun i _ => pow_nonneg h0 i) (hasSum_geometric_of_lt_one h0 h1)

/-- ORACLE: spectral-theory/JacobiTheta.v : sum_f_R0_scal. mathlib `Finset.mul_sum`. -/
theorem sum_f_R0_scal (c : ℝ) (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range (N + 1), c * f n = c * ∑ n ∈ range (N + 1), f n :=
  (Finset.mul_sum _ _ _).symm

/-- ORACLE: spectral-theory/JacobiTheta.v : Un_cv_le. mathlib `le_of_tendsto_of_tendsto'`. -/
theorem Un_cv_le (U V : ℕ → ℝ) (u v : ℝ) (hle : ∀ n, U n ≤ V n)
    (hU : Tendsto U atTop (𝓝 u)) (hV : Tendsto V atTop (𝓝 v)) : u ≤ v :=
  le_of_tendsto_of_tendsto' hU hV hle

/-- ORACLE: spectral-theory/JacobiTheta.v : Un_cv_le_const. mathlib `le_of_tendsto'`. -/
theorem Un_cv_le_const (U : ℕ → ℝ) (l B : ℝ) (hb : ∀ n, U n ≤ B)
    (hU : Tendsto U atTop (𝓝 l)) : l ≤ B :=
  le_of_tendsto' hU hb

/-! ### Convergence -/

/-- ORACLE: spectral-theory/JacobiTheta.v : theta_ratio_lt1. `e^{−πt} < 1` for `t > 0`. -/
theorem theta_ratio_lt1 (t : ℝ) (ht : 0 < t) : Real.exp (-(π * t)) < 1 :=
  Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])

theorem theta_term_pos (t : ℝ) (n : ℕ) : 0 < theta_term t n := Real.exp_pos _

/-- ORACLE: spectral-theory/JacobiTheta.v : theta_term_le'.
The tighter bound `e^{−π(n+1)²t} ≤ q^{n+1}`, `q = e^{−πt}`. -/
theorem theta_term_le' (t : ℝ) (n : ℕ) (ht : 0 < t) :
    theta_term t n ≤ Real.exp (-(π * t)) ^ (n + 1) := by
  rw [exp_INR_pow, theta_term]
  apply Real.exp_le_exp.mpr
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  have hπt : 0 < π * t := mul_pos Real.pi_pos ht
  push_cast
  have hn : (0 : ℝ) ≤ ((n : ℝ) + 1) * (n : ℝ) * (π * t) :=
    mul_nonneg (mul_nonneg (by positivity) n.cast_nonneg) hπt.le
  nlinarith

/-- ORACLE: spectral-theory/JacobiTheta.v : theta_term_le.
`e^{−π(n+1)²t} ≤ q^n`, `q = e^{−πt}`. -/
theorem theta_term_le (t : ℝ) (ht : 0 < t) (n : ℕ) :
    theta_term t n ≤ Real.exp (-(π * t)) ^ n := by
  refine (theta_term_le' t n ht).trans ?_
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg (Real.exp_pos _).le n) (theta_ratio_lt1 t ht).le

/-- ORACLE: spectral-theory/JacobiTheta.v : theta_partial_bound. -/
theorem theta_partial_bound (t : ℝ) (ht : 0 < t) (N : ℕ) :
    theta_partial t N ≤ (1 - Real.exp (-(π * t)))⁻¹ :=
  (sum_f_R0_le _ _ N (theta_term_le t ht)).trans
    (geom_partial_bound _ N (Real.exp_pos _).le (theta_ratio_lt1 t ht))

/-- ORACLE: spectral-theory/JacobiTheta.v : theta_partial_growing.
Rocq `Un_growing` is `Monotone`; no positivity of `t` is needed. -/
theorem theta_partial_growing (t : ℝ) : Monotone (theta_partial t) := by
  refine monotone_nat_of_le_succ fun N => ?_
  simp only [theta_partial]
  rw [Finset.sum_range_succ _ (N + 1)]
  linarith [theta_term_pos t (N + 1)]

theorem summable_theta_term (t : ℝ) (ht : 0 < t) : Summable (theta_term t) :=
  Summable.of_nonneg_of_le (fun n => (theta_term_pos t n).le) (theta_term_le t ht)
    (summable_geometric_of_lt_one (Real.exp_pos _).le (theta_ratio_lt1 t ht))

theorem hasSum_theta_term (t : ℝ) (ht : 0 < t) :
    HasSum (theta_term t) (∑' n, theta_term t n) :=
  (summable_theta_term t ht).hasSum

/-- The partial sums converge to the `tsum` (the strong form of `theta_half_converges`). -/
theorem tendsto_theta_partial (t : ℝ) (ht : 0 < t) :
    Tendsto (theta_partial t) atTop (𝓝 (∑' n, theta_term t n)) := by
  have h := (hasSum_theta_term t ht).tendsto_sum_nat
  exact h.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/JacobiTheta.v : theta_half_converges.
The half-theta partial sums converge (Rocq: `{ L | Un_cv (theta_partial t) L }`). -/
theorem theta_half_converges (t : ℝ) (ht : 0 < t) :
    ∃ L, Tendsto (theta_partial t) atTop (𝓝 L) :=
  ⟨_, tendsto_theta_partial t ht⟩

/-- ORACLE: spectral-theory/JacobiTheta.v : theta_gt_1. `θ(t) > 1` for `t > 0`. -/
theorem theta_gt_1 (t : ℝ) (ht : 0 < t) : 1 < theta t := by
  have h : 0 < ∑' n, theta_term t n :=
    (summable_theta_term t ht).tsum_pos (fun n => (theta_term_pos t n).le) 0
      (theta_term_pos t 0)
  rw [theta]
  linarith

/-! ### Shape of `θ` -/

/-- ORACLE: spectral-theory/JacobiTheta.v : theta_term_antitone. -/
theorem theta_term_antitone (t1 t2 : ℝ) (n : ℕ) (hle : t1 ≤ t2) :
    theta_term t2 n ≤ theta_term t1 n := by
  apply Real.exp_le_exp.mpr
  have : 0 ≤ π * ((n : ℝ) + 1) ^ 2 := by positivity
  nlinarith

/-- ORACLE: spectral-theory/JacobiTheta.v : theta_partial_antitone. -/
theorem theta_partial_antitone (t1 t2 : ℝ) (N : ℕ) (hle : t1 ≤ t2) :
    theta_partial t2 N ≤ theta_partial t1 N :=
  sum_f_R0_le _ _ N fun i => theta_term_antitone t1 t2 i hle

/-- ORACLE: spectral-theory/JacobiTheta.v : theta_antitone. `θ` is antitone on `(0,∞)`. -/
theorem theta_antitone (t1 t2 : ℝ) (H1 : 0 < t1) (H2 : 0 < t2) (hle : t1 ≤ t2) :
    theta t2 ≤ theta t1 := by
  have h := Un_cv_le _ _ _ _ (fun N => theta_partial_antitone t1 t2 N hle)
    (tendsto_theta_partial t2 H2) (tendsto_theta_partial t1 H1)
  rw [theta, theta]
  linarith

/-- ORACLE: spectral-theory/JacobiTheta.v : theta_partial_upper. -/
theorem theta_partial_upper (t : ℝ) (N : ℕ) (ht : 0 < t) :
    theta_partial t N ≤ Real.exp (-(π * t)) / (1 - Real.exp (-(π * t))) := by
  set q := Real.exp (-(π * t))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  calc theta_partial t N ≤ ∑ n ∈ range (N + 1), q * q ^ n :=
        sum_f_R0_le _ _ N fun i => by rw [← pow_succ']; exact theta_term_le' t i ht
    _ = q * ∑ n ∈ range (N + 1), q ^ n := sum_f_R0_scal _ _ _
    _ ≤ q * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_partial_bound q N hq0 (theta_ratio_lt1 t ht)) hq0
    _ = q / (1 - q) := (div_eq_mul_inv _ _).symm

/-- ORACLE: spectral-theory/JacobiTheta.v : theta_upper. `θ(t) ≤ 1 + 2q/(1−q)`. -/
theorem theta_upper (t : ℝ) (ht : 0 < t) :
    theta t ≤ 1 + 2 * (Real.exp (-(π * t)) / (1 - Real.exp (-(π * t)))) := by
  have h := Un_cv_le_const _ _ _ (fun N => theta_partial_upper t N ht)
    (tendsto_theta_partial t ht)
  rw [theta]
  linarith

/-- `θ(t) → 1` as `t → ∞`: the consequence the Rocq comment draws from `theta_upper`. -/
theorem tendsto_theta_atTop : Tendsto theta atTop (𝓝 1) := by
  have hq : Tendsto (fun t : ℝ => Real.exp (-(π * t))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop Real.pi_pos)
  have hup : Tendsto (fun t : ℝ => 1 + 2 * (Real.exp (-(π * t)) / (1 - Real.exp (-(π * t)))))
      atTop (𝓝 1) := by
    have h10 : (1 : ℝ) - 0 ≠ 0 := by norm_num
    have := ((hq.div (tendsto_const_nhds.sub hq) h10).const_mul 2).const_add 1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht using (theta_gt_1 t ht).le
  · filter_upwards [eventually_gt_atTop 0] with t ht using theta_upper t ht

/-! ### Link to `TDLean.FE.Theta` (cluster A) -/

theorem cexp_term_eq (t : ℝ) (n : ℕ) :
    Complex.exp (-(π : ℂ) * (t : ℂ) * ((n : ℂ) + 1) ^ 2) = ((theta_term t n : ℝ) : ℂ) := by
  rw [theta_term, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The Rocq half-sum is cluster A's `ψ`: `TDLean.FE.psiNat t = ∑_{n≥1} e^{−πn²t}`. -/
theorem psiNat_eq (t : ℝ) : TDLean.FE.psiNat t = ((∑' n, theta_term t n : ℝ) : ℂ) := by
  rw [TDLean.FE.psiNat, Complex.ofReal_tsum]
  exact tsum_congr (cexp_term_eq t)

/-- **The Rocq `theta` is the classical `ℤ`-indexed theta series:**
`θ(t) = ∑_{n∈ℤ} e^{−πn²t}` for `t > 0` (via `TDLean.FE.tsum_gaussian_eq`). -/
theorem theta_eq_tsum_int (t : ℝ) (ht : 0 < t) :
    ((theta t : ℝ) : ℂ) = ∑' n : ℤ, Complex.exp (-(π : ℂ) * (t : ℂ) * (n : ℂ) ^ 2) := by
  rw [TDLean.FE.tsum_gaussian_eq ht, psiNat_eq, theta]
  push_cast
  ring

/-- **Jacobi's transformation `θ(1/t) = √t·θ(t)`** for `t > 0`. The Rocq file explicitly does
not contain it ("the open next milestone"); here it follows from cluster A's
`TDLean.FE.psiNat_transform` (Poisson summation, no mathlib `JacobiTheta`). Coq counterpart:
`GaussThetaTransform.v : theta_transform`. -/
theorem theta_transform (t : ℝ) (ht : 0 < t) : theta (1 / t) = Real.sqrt t * theta t := by
  have h := TDLean.FE.psiNat_transform ht
  rw [psiNat_eq, psiNat_eq] at h
  have h' : ∑' n, theta_term (1 / t) n
      = (Real.sqrt t - 1) / 2 + Real.sqrt t * ∑' n, theta_term t n := by
    exact_mod_cast h
  rw [theta, theta, h']
  ring

end TDLean.Spectral.JacobiTheta
