/-
  TDLean.Spectral.GaussFull

  ORACLE: spectral-theory/GaussFull.v

  WHAT IS PROVED. The full-line Gaussian `∫_ℝ e^{−x²} = √π` from the half-line value
  (`GaussValue.gauss_improper`) and evenness:
  * `refl_neg`: `∫_{−A}^0 f = ∫_0^A f(−x)` (Rocq: for `f` continuous on `[−A, 0]`);
  * `gauss_symmetric`: `∫_{−A}^A e^{−x²} = 2 ∫_0^A e^{−x²}`;
  * `nonneg_int`: the integral of a nonnegative function over `[a, b]` is `≥ 0`;
  * `pintR f A = ∫_{−A}^A f`, monotone in `A ≥ 0` for `f ≥ 0` (`pintR_mono`);
  * `ImproperCvR f I`: `∫_{−b_k}^{b_k} f → I` along every `b_k ≥ 0`, `b_k → ∞`; one sequence
    suffices for `f ≥ 0` (`improperR_welldef`);
  * `gauss_R_seq`: `∫_{−√k}^{√k} e^{−x²} → √π`, hence `gauss_R : ImproperCvR exp_sq √π`.
  All 7 Rocq results and the definitions `pintR`, `ImproperCvR` are ported.

  TRANSCRIPTION. Rocq's `RiemannInt pr` (witness `pr`) is `∫ x in a..b, f x` for every witness
  (`RiemannInt.RiemannInt_eq`); the results that take witnesses keep them. `Hint : ∀ a b,
  Riemann_integrable f a b` becomes `∀ a b, IntervalIntegrable f volume a b` (the one-way
  bridge `Riemann_integrable.intervalIntegrable`), as in `GaussImproper`; the literal
  witness versions are `pintR_coq`, `ImproperCvR_coq`, `gauss_R_coq`. `continuity_pt` is
  `ContinuousAt` (`CoqReals.continuity_pt_iff`), `Un_cv`/`cv_infty` are `Tendsto`.

  MATHLIB IDENTIFICATIONS.
  * `ImproperCvR f I ↔ Tendsto (fun A ↦ ∫ x in −A..A, f x) atTop (𝓝 I)` (`ImproperCvR_iff`),
    exact for every `f`.
  * `refl_neg` is `intervalIntegral.integral_comp_neg`; `gauss_symmetric` is evenness plus
    `integral_add_adjacent_intervals`.
  * The Rocq value is mathlib's `integral_gaussian` (`∫ x, e^{−x²} = √π`):
    `gauss_R_eq_integral` shows the symmetric improper limit is the Lebesgue integral over ℝ,
    through wave 5's `GaussValue.integral_gaussian_eq`.

  FINDINGS. All true as stated. Hypotheses that are not needed: `refl_neg` holds for every
  `f` and `A` (no continuity, no `0 ≤ A`: `refl_neg_integral`); `gauss_symmetric` holds for
  every real `A` (`gauss_symmetric_integral`). `nonneg_int` needs `f ≥ 0` only on `[a, b]`, as
  stated. Rocq "no new axioms (classical Reals)"; Lean `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.GaussValue
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.GaussSubst

namespace TDLean.Spectral.GaussFull

open Real Filter Topology MeasureTheory TDLean.Spectral.CoqReals TDLean.Spectral.GaussImproper
  TDLean.Spectral.GaussValue

/-! ## The reflection and evenness -/

/-- `∫_{−A}^0 f = ∫_0^A f(−x)` for every `f` and `A` (`intervalIntegral.integral_comp_neg`). -/
theorem refl_neg_integral (f : ℝ → ℝ) (A : ℝ) :
    ∫ x in -A..0, f x = ∫ x in (0 : ℝ)..A, f (-x) := by
  rw [intervalIntegral.integral_comp_neg]; simp

/-- ORACLE: spectral-theory/GaussFull.v : refl_neg.
(The continuity and `0 ≤ A` hypotheses are not needed: `refl_neg_integral`.) -/
theorem refl_neg (f : ℝ → ℝ) (A : ℝ) (_hA : 0 ≤ A)
    (_hcont : ∀ x, -A ≤ x ∧ x ≤ 0 → ContinuousAt f x)
    (pr1 : RiemannInt.Riemann_integrable f (-A) 0)
    (pr2 : RiemannInt.Riemann_integrable (fun x => f (-x)) 0 A) :
    RiemannInt.RiemannInt pr1 = RiemannInt.RiemannInt pr2 := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq, refl_neg_integral]

/-- `∫_{−A}^A e^{−x²} = 2 ∫_0^A e^{−x²}` for every real `A`. -/
theorem gauss_symmetric_integral (A : ℝ) :
    ∫ x in -A..A, exp_sq x = 2 * ∫ x in (0 : ℝ)..A, exp_sq x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (exp_sq_int _ _)
    (exp_sq_int _ _), refl_neg_integral]
  simp only [exp_sq, neg_sq]
  ring

/-- ORACLE: spectral-theory/GaussFull.v : gauss_symmetric. -/
theorem gauss_symmetric (A : ℝ) (_hA : 0 ≤ A)
    (prF : RiemannInt.Riemann_integrable exp_sq (-A) A)
    (prH : RiemannInt.Riemann_integrable exp_sq 0 A) :
    RiemannInt.RiemannInt prF = 2 * RiemannInt.RiemannInt prH := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq, gauss_symmetric_integral]

/-! ## The two-sided improper scaffold -/

/-- ORACLE: spectral-theory/GaussFull.v : nonneg_int. -/
theorem nonneg_int (f : ℝ → ℝ) (a b : ℝ) (pr : RiemannInt.Riemann_integrable f a b)
    (hab : a ≤ b) (hpos : ∀ x, a ≤ x ∧ x ≤ b → 0 ≤ f x) : 0 ≤ RiemannInt.RiemannInt pr := by
  rw [RiemannInt.RiemannInt_eq]
  exact intervalIntegral.integral_nonneg hab fun x hx => hpos x ⟨hx.1, hx.2⟩

/-- Rocq `pintR f A = ∫_{−A}^A f` (Riemann integral ↦ interval integral). -/
noncomputable def pintR (f : ℝ → ℝ) (A : ℝ) : ℝ := ∫ x in -A..A, f x

/-- Rocq `pintR`, literal, with the witness family `Hint`. -/
noncomputable def pintR_coq (f : ℝ → ℝ) (Hint : ∀ a b, RiemannInt.Riemann_integrable f a b)
    (A : ℝ) : ℝ :=
  RiemannInt.RiemannInt (Hint (-A) A)

/-- Bridge: the literal `pintR` is the interval integral, for every witness. Exact. -/
theorem pintR_coq_eq (f : ℝ → ℝ) (Hint : ∀ a b, RiemannInt.Riemann_integrable f a b)
    (A : ℝ) : pintR_coq f Hint A = pintR f A :=
  RiemannInt.RiemannInt_eq _

/-- ORACLE: spectral-theory/GaussFull.v : pintR_mono. -/
theorem pintR_mono (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hpos : ∀ x, 0 ≤ f x) (A B : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B) : pintR f A ≤ pintR f B :=
  intervalIntegral.integral_mono_interval (by linarith) (by linarith) hAB
    (Eventually.of_forall hpos) (hf _ _)

/-- Rocq `ImproperCvR f I`: `∫_{−b_k}^{b_k} f → I` along every `b_k ≥ 0`, `b_k → ∞`. -/
def ImproperCvR (f : ℝ → ℝ) (I : ℝ) : Prop :=
  ∀ b : ℕ → ℝ, (∀ k, 0 ≤ b k) → cv_infty b → Un_cv (fun k => pintR f (b k)) I

/-- Rocq `ImproperCvR`, literal, with the witness family. -/
def ImproperCvR_coq (f : ℝ → ℝ) (Hint : ∀ a b, RiemannInt.Riemann_integrable f a b)
    (I : ℝ) : Prop :=
  ∀ b : ℕ → ℝ, (∀ k, 0 ≤ b k) → cv_infty b → Un_cv (fun k => pintR_coq f Hint (b k)) I

/-- Bridge: `ImproperCvR f I` is the limit of `∫_{−A}^A f` as `A → ∞`. Exact. -/
theorem ImproperCvR_iff (f : ℝ → ℝ) (I : ℝ) :
    ImproperCvR f I ↔ Tendsto (fun A => ∫ x in -A..A, f x) atTop (𝓝 I) :=
  seq_tendsto_iff (pintR f) 0 I

/-- Bridge for the literal version, every witness. Exact. -/
theorem ImproperCvR_coq_iff (f : ℝ → ℝ) (Hint : ∀ a b, RiemannInt.Riemann_integrable f a b)
    (I : ℝ) : ImproperCvR_coq f Hint I ↔ ImproperCvR f I := by
  simp only [ImproperCvR_coq, ImproperCvR, pintR_coq_eq]

/-- ORACLE: spectral-theory/GaussFull.v : improperR_welldef.
For `f ≥ 0`, one sequence `a_k → ∞` pins the symmetric improper integral. -/
theorem improperR_welldef (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hpos : ∀ x, 0 ≤ f x) (a : ℕ → ℝ) (I : ℝ) (ha0 : ∀ k, 0 ≤ a k) (ha : cv_infty a)
    (haI : Un_cv (fun k => pintR f (a k)) I) : ImproperCvR f I := by
  rw [ImproperCvR_iff]
  rw [cv_infty_iff] at ha
  rw [Un_cv_iff] at haI
  exact tendsto_atTop_of_seq (fun x y hx hxy => pintR_mono f hf hpos x y hx hxy) ha0 ha haI

/-! ## The value -/

/-- `∫_{−√k}^{√k} e^{−x²} → √π`, over interval integrals. -/
theorem gauss_R_seq_integral :
    Tendsto (fun k : ℕ => ∫ x in -Real.sqrt k..Real.sqrt k, exp_sq x) atTop
      (𝓝 (Real.sqrt π)) := by
  have h := (gauss_improper_tendsto.comp cv_infty_sqrt).const_mul 2
  rw [show 2 * (Real.sqrt π / 2) = Real.sqrt π by ring] at h
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, gauss_symmetric_integral]

/-- ORACLE: spectral-theory/GaussFull.v : gauss_R_seq. -/
theorem gauss_R_seq
    (pr : ∀ k : ℕ, RiemannInt.Riemann_integrable exp_sq (-Real.sqrt k) (Real.sqrt k)) :
    Un_cv (fun k => RiemannInt.RiemannInt (pr k)) (Real.sqrt π) := by
  rw [Un_cv_iff]
  simp only [RiemannInt.RiemannInt_eq]
  exact gauss_R_seq_integral

/-- ORACLE: spectral-theory/GaussFull.v : gauss_R. `∫_ℝ e^{−x²} = √π` as a symmetric improper
integral. -/
theorem gauss_R : ImproperCvR exp_sq (Real.sqrt π) :=
  improperR_welldef exp_sq exp_sq_int (fun _ => (Real.exp_pos _).le) (fun k => Real.sqrt k) _
    (fun _ => Real.sqrt_nonneg _) ((cv_infty_iff _).2 cv_infty_sqrt)
    ((Un_cv_iff _ _).2 gauss_R_seq_integral)

/-- `gauss_R` with the literal Rocq definition, for every witness family. -/
theorem gauss_R_coq (Hint : ∀ a b, RiemannInt.Riemann_integrable exp_sq a b) :
    ImproperCvR_coq exp_sq Hint (Real.sqrt π) :=
  (ImproperCvR_coq_iff _ _ _).2 gauss_R

/-- `gauss_R` in mathlib's language. -/
theorem gauss_R_tendsto :
    Tendsto (fun A => ∫ x in -A..A, exp_sq x) atTop (𝓝 (Real.sqrt π)) :=
  (ImproperCvR_iff _ _).1 gauss_R

/-- Graph edge: the symmetric improper limit is mathlib's Lebesgue integral over ℝ
(`integral_gaussian`, via `GaussValue.integral_gaussian_eq`). -/
theorem gauss_R_eq_integral :
    Tendsto (fun A => ∫ x in -A..A, exp_sq x) atTop (𝓝 (∫ x : ℝ, exp_sq x)) := by
  rw [integral_gaussian_eq]; exact gauss_R_tendsto

end TDLean.Spectral.GaussFull
