/-
  TDLean.Symbols.Polygon -- inscribed regular polygons and `π`.

  Two files of the ladder rest on the same analysis and both leave it Admitted:

  * `00-foundations/projective_genesis.v:521 ngon_limit_lemma` (and its copy `:742`):
    `n · sin(π/n) → π`, Admitted twice; the banners say "no axioms remain" and "fully proved".
  * `03-symbol-triangle/unit_triangle.v`: the perimeter `2n · sin(π/n)` of the inscribed
    `n`-gon (`polygon_perimeter`) along the Fermat numbers. `fermat_perimeter_lt_2pi` (`:314`) is
    proved there; `fermat_gap_bound` (`:354`, Admitted) is **false** (the gap is about `π³/(3n²)`,
    not `< π²/(3n²)`: at `k = 0`, `2π − 3√3 ≈ 1.087 > π²/27 ≈ 0.366`). Two more Admitted lemmas,
    `fermat_polygon_cos_in_tower` (`:257`) and `fermat_perimeter_in_tower` (`:298`), carry no
    primality hypothesis and are false at `k = 5`, because `F₅ = 641 · 6700417`
    (`fermat_five_not_prime`; the constructibility side is Gauss–Wantzel, not ported).

  Proved here: the perimeter is `< 2π` (`perimeter_lt_two_pi`), the corrected gap bound
  `2π − 2n sin(π/n) < π³/(2n²)` for `n ≥ 4` (`two_pi_sub_perimeter_lt`), and the limit in the
  ε–N form of `ngon_limit_lemma` (`ngon_limit`).
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime
import TDLean.Factor.Primes

namespace TDLean.Symbols.Polygon

open Real

/-- ORACLE: 03-symbol-triangle/unit_triangle.v : polygon_perimeter, verbatim. -/
noncomputable def perimeter (n : ℕ) : ℝ := 2 * n * sin (π / n)

/-- ORACLE: 03-symbol-triangle/unit_triangle.v : fermat_perimeter_lt_2pi -- for every `n ≥ 1`. -/
theorem perimeter_lt_two_pi {n : ℕ} (hn : 1 ≤ n) : perimeter n < 2 * π := by
  unfold perimeter
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sin_lt (div_pos pi_pos hn')
  have : (n : ℝ) * sin (π / n) < n * (π / n) := mul_lt_mul_of_pos_left h hn'
  rw [mul_div_cancel₀ _ hn'.ne'] at this
  linarith

/-- The lower bound: `n sin(π/n) > π − π³/(4n²)` for `n ≥ 4`. -/
theorem n_sin_gt {n : ℕ} (hn : 4 ≤ n) :
    π - π ^ 3 / (4 * (n : ℝ) ^ 2) < n * sin (π / n) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hx1 : π / n ≤ 1 := by
    rw [div_le_one hpos]; linarith [pi_lt_four]
  have h := sin_gt_sub_cube (div_pos pi_pos hpos) hx1
  have := mul_lt_mul_of_pos_left h hpos
  have e : (n : ℝ) * (π / n - (π / n) ^ 3 / 4) = π - π ^ 3 / (4 * (n : ℝ) ^ 2) := by
    field_simp
  linarith

/-- ORACLE: 03-symbol-triangle/unit_triangle.v : fermat_gap_bound -- the corrected bound: for
  `n ≥ 4` the gap `2π − 2n sin(π/n)` is below `π³/(2n²)`. -/
theorem two_pi_sub_perimeter_lt {n : ℕ} (hn : 4 ≤ n) :
    2 * π - perimeter n < π ^ 3 / (2 * (n : ℝ) ^ 2) := by
  have := n_sin_gt hn
  unfold perimeter
  have e : π ^ 3 / (2 * (n : ℝ) ^ 2) = 2 * (π ^ 3 / (4 * (n : ℝ) ^ 2)) := by ring
  linarith

/-- ORACLE: 00-foundations/projective_genesis.v : ngon_limit_lemma, ngon_limit_lemma_closed --
  verbatim (ε–N form), Admitted in Rocq. -/
theorem ngon_limit (ε : ℝ) (hε : ε > 0) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |n * sin (π / n) - π| < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (16 / ε)
  refine ⟨max M 4, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hnM : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hpos : (0 : ℝ) < n := by linarith
  have hlow := n_sin_gt hn4
  have hup : (n : ℝ) * sin (π / n) < π := by
    have h := sin_lt (div_pos pi_pos hpos)
    have := mul_lt_mul_of_pos_left h hpos
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  -- `π³/(4n²) ≤ 16/n < ε`
  have hpi3 : π ^ 3 < 64 := by
    have h4 := pi_lt_four; have h0 := pi_pos
    have h2 : π ^ 2 < 16 := by nlinarith
    nlinarith
  have hb : π ^ 3 / (4 * (n : ℝ) ^ 2) < 16 / n := by
    rw [div_lt_div_iff₀ (by positivity) hpos]
    nlinarith
  have hε' : 16 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hε] at hM
    nlinarith
  rw [abs_lt]
  constructor <;> linarith

/-! ## Fermat numbers -/

/-- ORACLE: 03-symbol-triangle/unit_triangle.v : fermat_number -- `2^(2^k) + 1`. -/
def fermatNumber (k : ℕ) : ℕ := 2 ^ 2 ^ k + 1

/-- ORACLE: 03-symbol-triangle/unit_triangle.v : fermat_perimeter -/
noncomputable def fermatGap (k : ℕ) : ℝ := 2 * π - perimeter (fermatNumber k)

/-- ORACLE: 03-symbol-triangle/unit_triangle.v : fermat_gap_bound -- false at `k = 0`:
  `2π − 3√3 > π²/27`. (The Admitted lemma makes `unit_triangle.v` prove `False`.) -/
theorem fermat_gap_bound_false :
    ¬ ∀ k : ℕ, fermatGap k < π ^ 2 / (3 * (fermatNumber k : ℝ) ^ 2) := by
  intro h
  have h0 := h 0
  have hF : (fermatNumber 0 : ℝ) = 3 := by norm_num [fermatNumber]
  rw [fermatGap, perimeter, hF, sin_pi_div_three] at h0
  have hs : √3 < 7 / 4 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have := pi_gt_three
  have := pi_lt_four
  have hp2 : π ^ 2 < 16 := by nlinarith
  have : π ^ 2 / (3 * (3 : ℝ) ^ 2) < 16 / 27 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  nlinarith

/-- `F₅ = 2³² + 1 = 641 · 6700417` is not prime, so the unconditional `k`-quantified tower claims
  of `unit_triangle.v:257, :298` fail at `k = 5`. -/
theorem fermat_five_not_prime : ¬ (fermatNumber 5).Prime := by
  have h : fermatNumber 5 = 641 * 6700417 := by norm_num [fermatNumber]
  rw [h]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)

/-- ORACLE: 03-symbol-triangle/unit_triangle.v : F0_prime, F1_prime -- `F₀, …, F₄` are prime. -/
theorem fermat_prime_of_le_four :
    (fermatNumber 0).Prime ∧ (fermatNumber 1).Prime ∧ (fermatNumber 2).Prime ∧
      (fermatNumber 3).Prime ∧ (fermatNumber 4).Prime := by
  -- trial division through the choice-free `TDLean.Factor.primeB` (`norm_num`'s primality
  -- extension uses `Classical.choice`)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact (TDLean.Factor.primeB_iff _).1 (by decide +kernel)

end TDLean.Symbols.Polygon
