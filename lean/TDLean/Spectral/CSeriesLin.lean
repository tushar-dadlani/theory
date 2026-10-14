/-
  TDLean.Spectral.CSeriesLin

  ORACLE: spectral-theory/CSeriesLin.v

  What the Rocq file proves. Linearity of the (partial-sum) series limit `Cseries_cv`:
  sums, differences and left scalar multiples of convergent complex series converge to the
  sum, difference and scalar multiple of the limits (`Cseries_cv_add`, `_minus`, `_cscal`),
  plus the constant-sequence limit `Un_cv_const`. The Coq proofs go componentwise through
  stdlib `CV_plus`/`CV_minus`/`CV_mult`.

  Transcription. `Cseries_cv a S` is stated as
  `Tendsto (fun N ↦ ∑ i ∈ range N, a i) atTop (𝓝 S)` (exact bridge
  `CSeries.Cseries_cv_iff`); `Un_cv u l` as `Tendsto u atTop (𝓝 l)` (`CoqReals.Un_cv_iff`).
  The Coq forms are recovered verbatim as `Cseries_cv_add_coq` etc.

  mathlib identification. These are `Filter.Tendsto.add`/`.sub`/`.const_mul` composed with
  `Finset.sum_add_distrib`/`sum_sub_distrib`/`mul_sum`; under summability they are
  `HasSum.add`/`.sub`/`.mul_left`. No componentwise argument is needed.

  Findings. All four statements are correct as stated; linearity holds for conditional
  (partial-sum) convergence, so no summability hypothesis is needed. No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CSeries

namespace TDLean.Spectral.CSeriesLin

open Filter Topology Finset TDLean.Spectral.CoqReals TDLean.Spectral.CSeries

/-- ORACLE: spectral-theory/CSeriesLin.v : Un_cv_const.
    A constant real sequence converges to its value (mathlib `tendsto_const_nhds`); the Coq
    `Un_cv` form is `Un_cv_const_coq`. -/
theorem Un_cv_const (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

theorem Un_cv_const_coq (c : ℝ) : Un_cv (fun _ => c) c :=
  (Un_cv_iff _ _).2 (Un_cv_const c)

/-- ORACLE: spectral-theory/CSeriesLin.v : Cseries_cv_add.
    `Σ a → A`, `Σ b → B` (partial sums) imply `Σ (a + b) → A + B`. -/
theorem Cseries_cv_add {a b : ℕ → ℂ} {A B : ℂ}
    (hA : Tendsto (fun N => ∑ i ∈ range N, a i) atTop (𝓝 A))
    (hB : Tendsto (fun N => ∑ i ∈ range N, b i) atTop (𝓝 B)) :
    Tendsto (fun N => ∑ i ∈ range N, (a i + b i)) atTop (𝓝 (A + B)) := by
  simpa only [sum_add_distrib] using hA.add hB

/-- ORACLE: spectral-theory/CSeriesLin.v : Cseries_cv_minus.
    `Σ a → A`, `Σ b → B` (partial sums) imply `Σ (a − b) → A − B`. -/
theorem Cseries_cv_minus {a b : ℕ → ℂ} {A B : ℂ}
    (hA : Tendsto (fun N => ∑ i ∈ range N, a i) atTop (𝓝 A))
    (hB : Tendsto (fun N => ∑ i ∈ range N, b i) atTop (𝓝 B)) :
    Tendsto (fun N => ∑ i ∈ range N, (a i - b i)) atTop (𝓝 (A - B)) := by
  simpa only [sum_sub_distrib] using hA.sub hB

/-- ORACLE: spectral-theory/CSeriesLin.v : Cseries_cv_cscal.
    `Σ a → A` (partial sums) implies `Σ c·a → c·A`. -/
theorem Cseries_cv_cscal (c : ℂ) {a : ℕ → ℂ} {A : ℂ}
    (hA : Tendsto (fun N => ∑ i ∈ range N, a i) atTop (𝓝 A)) :
    Tendsto (fun N => ∑ i ∈ range N, c * a i) atTop (𝓝 (c * A)) := by
  simpa only [mul_sum] using hA.const_mul c

/-! ## The Coq statements verbatim (over `Cseries_cv`) -/

theorem Cseries_cv_add_coq {a b : ℕ → ℂ} {A B : ℂ} (hA : Cseries_cv a A)
    (hB : Cseries_cv b B) : Cseries_cv (fun n => a n + b n) (A + B) := by
  rw [Cseries_cv_iff] at *; exact Cseries_cv_add hA hB

theorem Cseries_cv_minus_coq {a b : ℕ → ℂ} {A B : ℂ} (hA : Cseries_cv a A)
    (hB : Cseries_cv b B) : Cseries_cv (fun n => a n - b n) (A - B) := by
  rw [Cseries_cv_iff] at *; exact Cseries_cv_minus hA hB

theorem Cseries_cv_cscal_coq (c : ℂ) {a : ℕ → ℂ} {A : ℂ} (hA : Cseries_cv a A) :
    Cseries_cv (fun n => c * a n) (c * A) := by
  rw [Cseries_cv_iff] at *; exact Cseries_cv_cscal c hA

end TDLean.Spectral.CSeriesLin
