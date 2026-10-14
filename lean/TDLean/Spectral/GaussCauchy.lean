/-
  TDLean.Spectral.GaussCauchy

  ORACLE: spectral-theory/GaussCauchy.v

  WHAT IS PROVED. The "Cauchy engine" and two convergent dominating sequences:
  * `cauchy_dominated_cv`: if `|S i − S j| ≤ |C i − C j|` for all `i, j` and `C` converges, then
    `S` converges (completeness of ℝ);
  * `exp_pi_decr`: `e^{−πx²}` is decreasing on `[0, ∞)`;
  * `E_cv`: `k ↦ e^{−πk²}` converges (decreasing, bounded below);
  * `cv_infty_INR`: `k → ∞`;
  * `D_cv`: `∫_{−k}^{k} e^{−πx²} → 1` (`GaussPiValue.gauss_pi`).
  All 5 Rocq results are ported.

  TRANSCRIPTION. Rocq `{ l | Un_cv S l }` is `∃ l, Tendsto S atTop (𝓝 l)` (`Un_cv_iff`);
  `cv_infty` is `Tendsto · atTop atTop` (`cv_infty_iff`); `pintR exp_pi exp_pi_int A` is
  `GaussFull.pintR exp_pi A = ∫_{−A}^{A}` (`pintR_coq_eq`).

  MATHLIB IDENTIFICATIONS. `cauchy_dominated_cv` is `cauchySeq_tendsto_of_complete` after
  `Metric.cauchySeq_iff`; `E_cv` is `tendsto_atTop_ciInf` for an antitone sequence bounded
  below. Beyond Rocq: the limit in `E_cv` is `0` (`E_tendsto_zero`), and the limit of `D_cv`
  is mathlib's `∫ x, e^{−πx²}` (`D_cv_integral`, via `integral_gaussian`).

  FINDINGS. All true as stated, nothing vacuous. The Rocq header's announced next steps (the
  tail bounds giving the transform value) are not in this file. Rocq "no new axioms (classical
  Reals only)"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussFull
import TDLean.Spectral.GaussPiValue
import TDLean.Spectral.GaussDeriv

namespace TDLean.Spectral.GaussCauchy

open Real Filter Topology MeasureTheory TDLean.Spectral.CoqReals TDLean.Spectral.GaussFull
  TDLean.Spectral.GaussPiValue

/-- ORACLE: spectral-theory/GaussCauchy.v : cauchy_dominated_cv.
Domination of the increments by those of a convergent sequence forces convergence. -/
theorem cauchy_dominated_cv (S C : ℕ → ℝ) (Lc : ℝ)
    (hdom : ∀ i j, |S i - S j| ≤ |C i - C j|) (hC : Tendsto C atTop (𝓝 Lc)) :
    ∃ l, Tendsto S atTop (𝓝 l) := by
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hC.cauchySeq ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  have := hN m hm n hn
  rw [Real.dist_eq] at this ⊢
  exact (hdom m n).trans_lt this

/-- ORACLE: spectral-theory/GaussCauchy.v : exp_pi_decr. -/
theorem exp_pi_decr (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : exp_pi b ≤ exp_pi a := by
  unfold exp_pi
  refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ pi_pos.le))
  exact pow_le_pow_left₀ ha hab 2

/-- `k ↦ e^{−πk²}` is antitone. -/
theorem exp_pi_nat_antitone : Antitone fun k : ℕ => exp_pi k :=
  antitone_nat_of_succ_le fun n =>
    exp_pi_decr _ _ (Nat.cast_nonneg n) (by push_cast; linarith)

/-- ORACLE: spectral-theory/GaussCauchy.v : E_cv. `e^{−πk²}` converges. -/
theorem E_cv : ∃ L, Tendsto (fun k : ℕ => exp_pi k) atTop (𝓝 L) :=
  ⟨_, tendsto_atTop_ciInf exp_pi_nat_antitone
    ⟨0, fun _ ⟨_, hk⟩ => hk ▸ (Real.exp_pos _).le⟩⟩

/-- Beyond Rocq: the limit in `E_cv` is `0`. -/
theorem E_tendsto_zero : Tendsto (fun k : ℕ => exp_pi k) atTop (𝓝 0) :=
  GaussDeriv.tendsto_exp_pi_atTop.comp tendsto_natCast_atTop_atTop

/-- ORACLE: spectral-theory/GaussCauchy.v : cv_infty_INR. -/
theorem cv_infty_INR : cv_infty fun k : ℕ => (k : ℝ) :=
  (cv_infty_iff _).2 tendsto_natCast_atTop_atTop

/-- ORACLE: spectral-theory/GaussCauchy.v : D_cv. `∫_{−k}^{k} e^{−πx²} → 1`. -/
theorem D_cv : Un_cv (fun k : ℕ => pintR exp_pi k) 1 :=
  gauss_pi (fun k => k) (fun k => Nat.cast_nonneg k) cv_infty_INR

/-- `D_cv` with the literal Rocq `pintR` (every witness family). -/
theorem D_cv_coq (Hint : ∀ a b, RiemannInt.Riemann_integrable exp_pi a b) :
    Un_cv (fun k : ℕ => pintR_coq exp_pi Hint k) 1 := by
  simpa only [pintR_coq_eq] using D_cv

/-- Beyond Rocq: the limit is mathlib's Lebesgue integral `∫ x, e^{−πx²}`. -/
theorem D_cv_integral :
    Tendsto (fun k : ℕ => ∫ x in -(k : ℝ)..k, exp_pi x) atTop (𝓝 (∫ x : ℝ, exp_pi x)) := by
  rw [integral_exp_pi_eq_one]
  exact (Un_cv_iff _ _).1 D_cv

end TDLean.Spectral.GaussCauchy
