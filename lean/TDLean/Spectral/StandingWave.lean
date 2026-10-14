/-
  TDLean.Spectral.StandingWave

  ORACLE: spectral-theory/StandingWave.v

  What is transcribed. Eight hard-coded natural numbers `fwd_*`, `inf_*` (counts of the
  seven "Fano points" landing in each cell of `𝔽₂²` under the forward prism and under the
  prism followed by `⊕ DIAG`), `pow6 n = 6ⁿ`, `A_mag n = 6^(n−1)`, `G_partial`
  (`0, 1, 6, 36, …`), and `pow b e = bᵉ`.

  All 26 Coq results are transcribed. What they say:
    * `fwd_total`, `inf_total`, `amplitude_*`, `amplitudes_are_one`, `wave_balanced`,
      `deficit_equals_surplus`, `real_imag_cancel`, `pole_critical_mirror`, `dead_zones`:
      arithmetic on the eight literal constants. In Coq the constants are typed in by hand;
      here `fwd_counts_derived` / `inf_counts_derived` DERIVE them from
      `TDLean.Spectral.SpectralPrism.prism` (they are correct).
    * `A_mag_*`, `G_*`, `wave_grows_by_6`, `standing_wave_self_similar`: facts about `6ⁿ`.
      The "level-N amplitude `6^(N−1)`" is a definition; no level-N construction exists in
      the file, so "the shape is preserved at every level" is not proved by anything.
    * TAUTOLOGIES: `active_zones_equal` (`A_mag n = A_mag n`), `self_referential_closure`
      (`1 = 1`), `focal_is_1` (`1ⁿ = 1`), `G_at_fano_frequency` (`1·7 = 7·1`).

  Honest versions (what the prose claims):
    * `generating_function`: `Σ_{N≥0} G_partial N · xᴺ = x/(1 − 6x)` for `|x| < 1/6`
      (`HasSum`, via `hasSum_geometric_of_abs_lt_one`);
    * `G_at_fano_frequency_honest`: at `x = 1/7` the series sums to exactly `1`.
  `G_partial` is misnamed: it is the coefficient sequence, not partial sums.

  Findings. Nothing here concerns `ζ`: "pole at s = 1", "critical line", "the Fano prism is
  its own zeta function" are prose labels for the cells `(0,0)`, `(1,1)` and for the
  rational function `x/(1−6x)`.
-/
import TDLean.Spectral.SpectralPrism
import Mathlib.Analysis.SpecificLimits.Normed

namespace TDLean.Spectral.StandingWave

open TDLean.Spectral.SpectralPrism

def fwd_ZERO : ℕ := 1
def fwd_REAL : ℕ := 2
def fwd_IMAG : ℕ := 2
def fwd_DIAG : ℕ := 2
def inf_ZERO : ℕ := 2
def inf_REAL : ℕ := 2
def inf_IMAG : ℕ := 2
def inf_DIAG : ℕ := 1

/-- ORACLE: spectral-theory/StandingWave.v : fwd_total. Literal arithmetic. -/
theorem fwd_total : fwd_ZERO + fwd_REAL + fwd_IMAG + fwd_DIAG = 7 := rfl
/-- ORACLE: spectral-theory/StandingWave.v : inf_total. Literal arithmetic. -/
theorem inf_total : inf_ZERO + inf_REAL + inf_IMAG + inf_DIAG = 7 := rfl
/-- ORACLE: spectral-theory/StandingWave.v : amplitude_ZERO_negative. `1 < 2`. -/
theorem amplitude_ZERO_negative : fwd_ZERO < inf_ZERO := by decide
/-- ORACLE: spectral-theory/StandingWave.v : amplitude_REAL_zero. -/
theorem amplitude_REAL_zero : fwd_REAL = inf_REAL := rfl
/-- ORACLE: spectral-theory/StandingWave.v : amplitude_IMAG_zero. -/
theorem amplitude_IMAG_zero : fwd_IMAG = inf_IMAG := rfl
/-- ORACLE: spectral-theory/StandingWave.v : amplitude_DIAG_positive. `2 > 1`. -/
theorem amplitude_DIAG_positive : fwd_DIAG > inf_DIAG := by decide

def amp_magnitude_ZERO : ℕ := inf_ZERO - fwd_ZERO
def amp_magnitude_DIAG : ℕ := fwd_DIAG - inf_DIAG

/-- ORACLE: spectral-theory/StandingWave.v : amplitudes_are_one. -/
theorem amplitudes_are_one : amp_magnitude_ZERO = 1 ∧ amp_magnitude_DIAG = 1 := ⟨rfl, rfl⟩
/-- ORACLE: spectral-theory/StandingWave.v : wave_balanced. `7 = 7`. -/
theorem wave_balanced :
    fwd_ZERO + fwd_REAL + fwd_IMAG + fwd_DIAG = inf_ZERO + inf_REAL + inf_IMAG + inf_DIAG :=
  rfl
/-- ORACLE: spectral-theory/StandingWave.v : deficit_equals_surplus. `1 = 1`. -/
theorem deficit_equals_surplus : amp_magnitude_ZERO = amp_magnitude_DIAG := rfl
/-- ORACLE: spectral-theory/StandingWave.v : real_imag_cancel. -/
theorem real_imag_cancel : fwd_REAL = inf_REAL ∧ fwd_IMAG = inf_IMAG := ⟨rfl, rfl⟩

/-! ### The constants are the prism counts -/

def fanoPoints : List Vec3 := [FP1, FP2, FP3, FP4, FP5, FP6, FP7]

/-- Forward count: Fano points with `prism p = c`. -/
def fwdCount (c : Vec2) : ℕ := (fanoPoints.filter fun p => prism p = c).length

/-- "Infinity" count: Fano points with `prism p ⊕ DIAG = c`. -/
def infCount (c : Vec2) : ℕ := (fanoPoints.filter fun p => v2_xor (prism p) DIAG = c).length

theorem fwd_counts_derived :
    fwdCount ZERO = fwd_ZERO ∧ fwdCount REAL = fwd_REAL ∧ fwdCount IMAG = fwd_IMAG ∧
      fwdCount DIAG = fwd_DIAG := by decide

theorem inf_counts_derived :
    infCount ZERO = inf_ZERO ∧ infCount REAL = inf_REAL ∧ infCount IMAG = inf_IMAG ∧
      infCount DIAG = inf_DIAG := by decide

/-! ### Level-N magnitudes -/

def pow6 : ℕ → ℕ
  | 0 => 1
  | m + 1 => 6 * pow6 m

theorem pow6_eq (n : ℕ) : pow6 n = 6 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow6, ih, pow_succ, mul_comm]

def A_mag (n : ℕ) : ℕ := pow6 (n - 1)

/-- ORACLE: spectral-theory/StandingWave.v : A_mag_1. -/
theorem A_mag_1 : A_mag 1 = 1 := rfl
/-- ORACLE: spectral-theory/StandingWave.v : A_mag_2. -/
theorem A_mag_2 : A_mag 2 = 6 := rfl
/-- ORACLE: spectral-theory/StandingWave.v : A_mag_3. -/
theorem A_mag_3 : A_mag 3 = 36 := rfl

/-- ORACLE: spectral-theory/StandingWave.v : wave_grows_by_6. `6ⁿ = 6 · 6^(n−1)`. -/
theorem wave_grows_by_6 (n : ℕ) (hn : n ≥ 1) : A_mag (n + 1) = 6 * A_mag n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [A_mag, pow6]

/-- ORACLE: spectral-theory/StandingWave.v : standing_wave_self_similar. Same as above. -/
theorem standing_wave_self_similar (n : ℕ) (hn : n ≥ 1) : A_mag (n + 1) = 6 * A_mag n :=
  wave_grows_by_6 n hn

/-- Coefficients `0, 1, 6, 36, …` (named "partial sums" in Coq; they are coefficients). -/
def G_partial : ℕ → ℕ
  | 0 => 0
  | m + 1 => pow6 m

/-- ORACLE: spectral-theory/StandingWave.v : G_1. -/
theorem G_1 : G_partial 1 = 1 := rfl
/-- ORACLE: spectral-theory/StandingWave.v : G_2. -/
theorem G_2 : G_partial 2 = 6 := rfl
/-- ORACLE: spectral-theory/StandingWave.v : G_3. -/
theorem G_3 : G_partial 3 = 36 := rfl
/-- ORACLE: spectral-theory/StandingWave.v : G_4. -/
theorem G_4 : G_partial 4 = 216 := rfl

/-- ORACLE: spectral-theory/StandingWave.v : active_zones_equal. TAUTOLOGY: `a = a`. -/
theorem active_zones_equal (n : ℕ) (_hn : n ≥ 1) : A_mag n = A_mag n := rfl

/-- ORACLE: spectral-theory/StandingWave.v : pole_critical_mirror. `1 = 1`. -/
theorem pole_critical_mirror : amp_magnitude_ZERO = amp_magnitude_DIAG := rfl

/-- ORACLE: spectral-theory/StandingWave.v : dead_zones. -/
theorem dead_zones : fwd_REAL - inf_REAL = 0 ∧ fwd_IMAG - inf_IMAG = 0 := ⟨rfl, rfl⟩

/-- ORACLE: spectral-theory/StandingWave.v : G_at_fano_frequency.
  TAUTOLOGY: `1 · 7 = 7 · 1`. The claimed `G(1/7) = 1` is `G_at_fano_frequency_honest`. -/
theorem G_at_fano_frequency : 1 * 7 = 7 * 1 := rfl

/-- `pow b e = bᵉ`. -/
def pow (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => b * pow b n

/-- ORACLE: spectral-theory/StandingWave.v : focal_is_1. `1ⁿ = 1`. -/
theorem focal_is_1 (n : ℕ) : pow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow, ih]

/-- ORACLE: spectral-theory/StandingWave.v : self_referential_closure. TAUTOLOGY: `1 = 1`. -/
theorem self_referential_closure : (1 : ℕ) = 1 := rfl

/-- ORACLE: spectral-theory/StandingWave.v : standing_wave_equation. Conjunction of
  literal-arithmetic facts above. -/
theorem standing_wave_equation :
    fwd_ZERO + fwd_REAL + fwd_IMAG + fwd_DIAG = 7 ∧
    inf_ZERO + inf_REAL + inf_IMAG + inf_DIAG = 7 ∧
    fwd_ZERO < inf_ZERO ∧ fwd_REAL = inf_REAL ∧ fwd_IMAG = inf_IMAG ∧ fwd_DIAG > inf_DIAG ∧
    amp_magnitude_ZERO = 1 ∧ amp_magnitude_DIAG = 1 ∧
    amp_magnitude_ZERO = amp_magnitude_DIAG ∧
    fwd_REAL - inf_REAL = 0 ∧ fwd_IMAG - inf_IMAG = 0 ∧
    (A_mag 1 = 1 ∧ A_mag 2 = 6 ∧ A_mag 3 = 36) ∧ 1 * 7 = 7 * 1 := by
  decide

/-! ### The generating function, honestly -/

/-- `Σ_{N≥0} G_partial N · xᴺ = x / (1 − 6x)` for `|x| < 1/6`. -/
theorem generating_function (x : ℝ) (hx : |x| < 1 / 6) :
    HasSum (fun N => (G_partial N : ℝ) * x ^ N) (x / (1 - 6 * x)) := by
  have h6 : |6 * x| < 1 := by rw [abs_mul]; norm_num; linarith
  have hg := (hasSum_geometric_of_abs_lt_one h6).mul_left x
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, G_partial, Nat.cast_zero, zero_mul, sub_zero]
  convert hg using 1
  funext m; rw [pow6_eq]; push_cast; ring

/-- At the "Fano frequency" `x = 1/7` the series sums to exactly `1`. -/
theorem G_at_fano_frequency_honest :
    HasSum (fun N => (G_partial N : ℝ) * (1 / 7) ^ N) 1 := by
  have h := generating_function (1 / 7) (by rw [abs_of_pos (by norm_num)]; norm_num)
  convert h using 1; norm_num

end TDLean.Spectral.StandingWave
