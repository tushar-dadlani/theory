/-
  TDLean.Symbols.CoqCover23 -- the unnamed results of
  `03-symbol-triangle/FanoGeneratingFunction.v`.

  Every theorem of the file is closed arithmetic on literals (`1+…+7 = 28`, `784 = 28·28`,
  `W 3 = 784`, `(4·r₃ + 3·r₂) mod 6` on six inputs, `bezout_2 + bezout_3 = 7` with the two
  "Bézout" numbers defined as `3` and `4`). They are true and are re-checked by `decide`
  (verdict TABLE); `map_contributes_7` (`7·1ⁿ = 7`) is ported.

  Context, recorded in LEDGER §3.4: the file's `Axiom W_div_7` ("`7 ∣ W n` for all
  `n ≥ 1`") is false (`Primes.W_div_7_false`; it fails exactly when `6 ∣ n`), so the file's
  global context is inconsistent; none of the theorems below uses the axiom. The file's
  literal list `GF_coeffs = [28; 140; 784; 4900; 32116]` is wrong in its last two entries
  (`W 4 = 4676`, `W 5 = 29008`, `GF_coeffs_wrong`); `GF_all_mult_7` checks the literals,
  not `W`. `crt_reconstruct` is `Triangle.crtClass` with arguments swapped.

  Tier: L1 or fewer (guards in `TDLean/Audit/SymbolsCover23.lean`).
-/
import Mathlib.Tactic.DeriveFintype

namespace TDLean.Symbols.CoqCover23

/-- ORACLE (definition): 03-symbol-triangle/FanoGeneratingFunction.v : W -/
def W (n : ℕ) : ℕ := 1 ^ n + 2 ^ n + 3 ^ n + 4 ^ n + 5 ^ n + 6 ^ n + 7 ^ n

def staircaseSum : ℕ := 7 + 6 + 5 + 4 + 3 + 2 + 1
def mapDiagTotal : ℕ := 7
def nonMapTotal : ℕ := staircaseSum - mapDiagTotal
def signalsPerCell : ℕ := 7
def cellCount : ℕ := 4
def totalSignals : ℕ := signalsPerCell * cellCount
def bezout2 : ℕ := 3
def bezout3 : ℕ := 4
/-- ORACLE (definition): 03-symbol-triangle/FanoGeneratingFunction.v : crt_reconstruct -/
def crtReconstruct (r3 r2 : ℕ) : ℕ := (4 * r3 + 3 * r2) % 6

/-- Power sums of `1..7` and their multiples of 7.
  ORACLE: 03-symbol-triangle/FanoGeneratingFunction.v : sum_1_to_7 sum_factored sum_squares_1_to_7 sum_squares_factored sum_cubes_1_to_7 sum_cubes_factored sum_cubes_is_square power_sums_div_7 W_1 W_2 W_3 W_div_7_small GF_all_mult_7 -/
theorem power_sum_table :
    1 + 2 + 3 + 4 + 5 + 6 + 7 = 28 ∧ 28 = 4 * 7 ∧ 1 + 4 + 9 + 16 + 25 + 36 + 49 = 140 ∧
    140 = 20 * 7 ∧ 1 + 8 + 27 + 64 + 125 + 216 + 343 = 784 ∧ 784 = 112 * 7 ∧ 784 = 28 * 28 ∧
    (28 % 7 = 0 ∧ 140 % 7 = 0 ∧ 784 % 7 = 0) ∧
    W 1 = 28 ∧ W 2 = 140 ∧ W 3 = 784 ∧
    (W 1 % 7 = 0 ∧ W 2 % 7 = 0 ∧ W 3 % 7 = 0 ∧ W 4 % 7 = 0) ∧
    (28 % 7 = 0 ∧ 140 % 7 = 0 ∧ 784 % 7 = 0 ∧ 4900 % 7 = 0) := by
  decide

/-- The file's literal coefficients `4900, 32116` are not `W 4, W 5`. -/
theorem GF_coeffs_wrong : W 4 = 4676 ∧ W 5 = 29008 := by decide

/-- The staircase, "quarter law", flat spectrum and Bézout literals.
  ORACLE: 03-symbol-triangle/FanoGeneratingFunction.v : staircase_sum_is_28 diag_fraction non_map_is_21 non_map_factored spectral_balance_N1 quarter_law map_provides_diag map_to_total_ratio_N1 flat_spectrum fano_tiles_square bezout_sum_is_fano square_cells_is_bezout_3 fano_bezout_split -/
theorem literal_table :
    staircaseSum = 28 ∧ mapDiagTotal * 4 = staircaseSum ∧ nonMapTotal = 21 ∧
    nonMapTotal = 3 * 7 ∧
    (mapDiagTotal = 7 ∧ nonMapTotal = 21 ∧ nonMapTotal = 3 * 7 ∧ staircaseSum = 4 * 7) ∧
    (mapDiagTotal * 4 = staircaseSum ∧ nonMapTotal = 3 * mapDiagTotal ∧ 7 * 4 = staircaseSum) ∧
    (mapDiagTotal = 7 ∧ 1 ^ 0 = 1 ∧ 1 ^ 1 = 1 ∧ 1 ^ 2 = 1 ∧ 1 ^ 3 = 1 ∧ 1 ^ 4 = 1 ∧
      1 ^ 5 = 1 ∧ 1 ^ 6 = 1) ∧
    (7 * 4 = 28 ∧ 28 / 7 = 4) ∧
    (signalsPerCell = 7 ∧ cellCount = 4 ∧ totalSignals = 28 ∧ totalSignals = staircaseSum) ∧
    (totalSignals / cellCount = signalsPerCell ∧ totalSignals / signalsPerCell = cellCount ∧
      signalsPerCell * cellCount = totalSignals) ∧
    bezout2 + bezout3 = 7 ∧ cellCount = bezout3 ∧
    (bezout2 + bezout3 = 7 ∧ bezout2 = 3 ∧ 1 + 3 = bezout3) := by
  decide

/-- The six CRT reconstructions and the capstone.
  ORACLE: 03-symbol-triangle/FanoGeneratingFunction.v : crt_correct_0 crt_correct_1 crt_correct_2 crt_correct_3 crt_correct_4 crt_correct_5 spectral_generating_function -/
theorem crt_table :
    (crtReconstruct 0 0 = 0 ∧ crtReconstruct 1 1 = 1 ∧ crtReconstruct 2 0 = 2 ∧
      crtReconstruct 0 1 = 3 ∧ crtReconstruct 1 0 = 4 ∧ crtReconstruct 2 1 = 5) ∧
    ((W 1 = 28 ∧ W 2 = 140 ∧ W 3 = 784) ∧ (28 % 7 = 0 ∧ 140 % 7 = 0 ∧ 784 % 7 = 0) ∧
      signalsPerCell * cellCount = staircaseSum ∧ totalSignals = 7 * 4 ∧
      bezout2 + bezout3 = 7 ∧ cellCount = bezout3 ∧ (bezout2 + bezout3 = 7 ∧ 1 + 3 = bezout3) ∧
      (crtReconstruct 0 0 = 0 ∧ crtReconstruct 1 1 = 1 ∧ crtReconstruct 2 0 = 2 ∧
        crtReconstruct 0 1 = 3 ∧ crtReconstruct 1 0 = 4 ∧ crtReconstruct 2 1 = 5) ∧
      mapDiagTotal * 4 = staircaseSum ∧ nonMapTotal = 3 * 7) := by
  decide

/-- `7 · 1ⁿ = 7`.
  ORACLE: 03-symbol-triangle/FanoGeneratingFunction.v : map_contributes_7 -/
theorem map_contributes_7 (n : ℕ) (_ : 1 ≤ n) : 7 * 1 ^ n = 7 := by
  rw [Nat.one_pow]

end TDLean.Symbols.CoqCover23
