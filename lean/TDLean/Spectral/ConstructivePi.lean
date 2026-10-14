/-
  TDLean.Spectral.ConstructivePi

  ORACLE: spectral-theory/ConstructivePi.v

  WHAT THE ROCQ FILE PROVES (over `Q`, limit in the constructive `CReal`). With
  `mlt k = 4(k+1)(k+2)/(2k+3)² = 1 - 1/(2k+3)²` and `cpi 0 = 4`, `cpi (k+1) = cpi k · mlt k`:
  `0 < mlt k < 1` (`mlt_pos`, `mlt_lt1`), `1 - mlt k = 1/(2k+3)²` (`mlt_compl`),
  `0 < cpi k ≤ 4` (`cpi_pos`, `cpi_le4`), the one-step and telescoped bounds
  `cpi k - cpi (k+d) ≤ 2 (1/(2k+1) - 1/(2(k+d)+1))` (`cpi_step`, `cpi_tele`), the modulus
  `N = p` at precision `1/p` (`cpi_regular`), the limit `constructive_pi` with
  `constructive_pi_cv : cvQ cpi constructive_pi`, and the finite check
  `3.14 ≤ cpi 15 ≤ 3.20` (`cpi_is_numerically_pi`). Plus helpers `qeq_le`, `Zn_succ_add`,
  `Zn_mul`, `den_pos`. All 14 results ported.

  MATHLIB IDENTIFICATIONS.
  * `cpi n = 4 · W n · (n+1)/(2n+1)` with mathlib's Wallis product `Real.Wallis.W`
    (`cpi_eq_wallis`); hence, from `Real.Wallis.le_W`/`W_le`,
    `π ≤ cpi n ≤ π · (2n+2)/(2n+1)` (`pi_le_cpi`, `cpi_le_pi_mul`).
  * **`constructive_pi = Real.pi`** (`constructive_pi_eq_pi`; `cpi_tendsto_pi`). The Rocq
    file says the identification "is Wallis's theorem, classical, not formalized"; here it
    is proved, so the limit is π, not merely "some Cauchy limit".
  * `cvQ` is `Tendsto` of the cast sequence (`CRealCv.cvQ_iff_tendsto`); `Zn n = (n : ℚ)`.

  FINDINGS.
  * All 14 statements are true and correctly stated; none is vacuous.
  * The header claims `cpi` is "bounded in [π, 4]"; the file proves only `0 < cpi ≤ 4`. The
    lower bound `π ≤ cpi n` is proved here (`pi_le_cpi`), with the matching upper bound.
  * `cpi_is_numerically_pi` is a finite check (one term, `n = 15`); it is checked here by
    `decide +kernel`. The honest general statement is `pi_le_cpi`/`cpi_le_pi_mul`.
  * `qeq_le`, `Zn_succ_add`, `Zn_mul` are setoid/cast bookkeeping for Rocq's `Q` (`==`);
    over Lean's normalised `ℚ` they are `le_of_eq` and `Nat.cast_add`/`Nat.cast_mul`.

  AXIOMS (LEDGER §2). The Rocq file is closed under the global context: `constructive_pi`
  is an axiom-free `CReal`, computed from the informative modulus. The Lean
  `constructive_pi` is a classical choice and every statement about it is tier L1
  (`propext, Classical.choice, Quot.sound`). **The Rocq constructive version is strictly
  stronger on axioms**; the Lean port is its classical shadow, which in exchange proves that
  the limit is `Real.pi`. The finite results over `ℚ` are also L1 here (mathlib's field
  structure on `ℚ`).
-/
import TDLean.Spectral.PoissonLHS
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecificLimits.Basic

namespace TDLean.Spectral.ConstructivePi

open Filter Topology TDLean.Spectral.CRealCv TDLean.Spectral.PoissonLHS

/-- ORACLE: spectral-theory/ConstructivePi.v : qeq_le. -/
theorem qeq_le (a b : ℚ) (h : a = b) : a ≤ b := h.le

/-- ORACLE: spectral-theory/ConstructivePi.v : Zn_succ_add. -/
theorem Zn_succ_add (a b : ℕ) : Zn (a + b) = Zn a + Zn b := by simp [Zn]

/-- ORACLE: spectral-theory/ConstructivePi.v : Zn_mul. -/
theorem Zn_mul (a b : ℕ) : Zn (a * b) = Zn a * Zn b := by simp [Zn]

/-- The telescoping multiplier `1 - 1/(2k+3)² = 4(k+1)(k+2)/(2k+3)²`. -/
def mlt (k : ℕ) : ℚ := Zn (4 * (k + 1) * (k + 2)) / Zn ((2 * k + 3) * (2 * k + 3))

/-- The Wallis / central-binomial sequence `cπ`. -/
def cpi : ℕ → ℚ
  | 0 => 4
  | k + 1 => cpi k * mlt k

/-- ORACLE: spectral-theory/ConstructivePi.v : den_pos. -/
theorem den_pos (k : ℕ) : 0 < Zn ((2 * k + 3) * (2 * k + 3)) := Zn_pos _ (by nlinarith)

/-- ORACLE: spectral-theory/ConstructivePi.v : mlt_pos. -/
theorem mlt_pos (k : ℕ) : 0 < mlt k := div_pos (Zn_pos _ (by nlinarith)) (den_pos k)

/-- ORACLE: spectral-theory/ConstructivePi.v : mlt_lt1. -/
theorem mlt_lt1 (k : ℕ) : mlt k < 1 := by
  rw [mlt, div_lt_one (den_pos k), Zn, Zn]
  exact_mod_cast (by nlinarith : 4 * (k + 1) * (k + 2) < (2 * k + 3) * (2 * k + 3))

/-- ORACLE: spectral-theory/ConstructivePi.v : mlt_compl. -/
theorem mlt_compl (k : ℕ) : 1 - mlt k = 1 / Zn ((2 * k + 3) * (2 * k + 3)) := by
  have h := den_pos k
  rw [mlt, Zn, Zn] at *
  push_cast at *
  field_simp
  ring

/-- ORACLE: spectral-theory/ConstructivePi.v : cpi_pos. -/
theorem cpi_pos (k : ℕ) : 0 < cpi k := by
  induction k with
  | zero => norm_num [cpi]
  | succ k ih => exact mul_pos ih (mlt_pos k)

/-- ORACLE: spectral-theory/ConstructivePi.v : cpi_le4. -/
theorem cpi_le4 (k : ℕ) : cpi k ≤ 4 := by
  induction k with
  | zero => norm_num [cpi]
  | succ k ih =>
    calc cpi (k + 1) = cpi k * mlt k := rfl
      _ ≤ cpi k * 1 := mul_le_mul_of_nonneg_left (mlt_lt1 k).le (cpi_pos k).le
      _ ≤ 4 := by rw [mul_one]; exact ih

theorem cpi_succ_le (k : ℕ) : cpi (k + 1) ≤ cpi k := by
  calc cpi (k + 1) = cpi k * mlt k := rfl
    _ ≤ cpi k * 1 := mul_le_mul_of_nonneg_left (mlt_lt1 k).le (cpi_pos k).le
    _ = cpi k := mul_one _

/-- `cpi` is decreasing. -/
theorem cpi_antitone : Antitone cpi := antitone_nat_of_succ_le cpi_succ_le

/-- ORACLE: spectral-theory/ConstructivePi.v : cpi_step. -/
theorem cpi_step (k : ℕ) :
    cpi k - cpi (k + 1) ≤ 2 * ((Zn (2 * k + 1))⁻¹ - (Zn (2 * k + 3))⁻¹) := by
  have hc0 := cpi_pos k
  have hc4 := cpi_le4 k
  have e1 : cpi k - cpi (k + 1) = cpi k / ((2 * k + 3 : ℚ) * (2 * k + 3)) := by
    have := mlt_compl k
    rw [Zn] at this
    push_cast at this
    rw [show cpi (k + 1) = cpi k * mlt k from rfl,
      show cpi k - cpi k * mlt k = cpi k * (1 - mlt k) by ring, this]
    ring
  have e2 : 2 * ((Zn (2 * k + 1))⁻¹ - (Zn (2 * k + 3))⁻¹) =
      4 / ((2 * k + 1 : ℚ) * (2 * k + 3)) := by
    simp only [Zn]; push_cast; field_simp; ring
  rw [e1, e2]
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  calc cpi k / ((2 * k + 3 : ℚ) * (2 * k + 3)) ≤ 4 / ((2 * k + 3 : ℚ) * (2 * k + 3)) :=
        div_le_div_of_nonneg_right hc4 (by positivity)
    _ ≤ 4 / ((2 * k + 1 : ℚ) * (2 * k + 3)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)

/-- ORACLE: spectral-theory/ConstructivePi.v : cpi_tele. -/
theorem cpi_tele (d k : ℕ) :
    cpi k - cpi (k + d) ≤ 2 * ((Zn (2 * k + 1))⁻¹ - (Zn (2 * (k + d) + 1))⁻¹) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := cpi_step (k + d)
    rw [show 2 * (k + d) + 3 = 2 * (k + (d + 1)) + 1 by ring] at h
    rw [show k + (d + 1) = k + d + 1 by ring] at *
    linarith

/-- ORACLE: spectral-theory/ConstructivePi.v : cpi_regular. Rocq returns the modulus
`N = p` as data (`sig`); here it is stated with that explicit `N`. -/
theorem cpi_regular (p : ℕ+) (i j : ℕ) (hi : (p : ℕ) ≤ i) (hj : (p : ℕ) ≤ j) :
    |cpi i - cpi j| ≤ 1 / (p : ℚ) := by
  have key : ∀ a b, (p : ℕ) ≤ a → a ≤ b → |cpi a - cpi b| ≤ 1 / (p : ℚ) := by
    intro a b ha hab
    have hge : 0 ≤ cpi a - cpi b := sub_nonneg.2 (cpi_antitone hab)
    rw [abs_of_nonneg hge]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have ht := cpi_tele d a
    have hb : (0 : ℚ) ≤ (Zn (2 * (a + d) + 1))⁻¹ := inv_nonneg.2 (Zn_le 0 _ (Nat.zero_le _))
    have hp : (0 : ℚ) < p := by exact_mod_cast p.pos
    have ha' : (p : ℚ) ≤ a := by exact_mod_cast ha
    have h2 : 2 * (Zn (2 * a + 1))⁻¹ ≤ 1 / (p : ℚ) := by
      rw [Zn]; push_cast
      rw [div_eq_mul_inv, one_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      field_simp
      linarith
    linarith
  rcases le_total i j with h | h
  · exact key i j hi h
  · rw [abs_sub_comm]; exact key j i hj h

theorem cpi_regular_exists :
    ∀ p : ℕ+, ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → |cpi i - cpi j| ≤ 1 / (p : ℚ) :=
  fun p => ⟨p, cpi_regular p⟩

/-- The limit of `cpi` (Rocq: `projT1 (cvQ_of_regular cpi cpi_regular)`, an axiom-free
`CReal`; here a classical choice — see the header on axioms). -/
noncomputable def constructive_pi : ℝ :=
  Classical.choose (cvQ_of_regular cpi cpi_regular_exists)

/-- ORACLE: spectral-theory/ConstructivePi.v : constructive_pi_cv. -/
theorem constructive_pi_cv : cvQ cpi constructive_pi :=
  Classical.choose_spec (cvQ_of_regular cpi cpi_regular_exists)

/-- ORACLE: spectral-theory/ConstructivePi.v : cpi_is_numerically_pi. A finite check
(`n = 15`), by kernel evaluation; the general enclosure is `pi_le_cpi`/`cpi_le_pi_mul`. -/
theorem cpi_is_numerically_pi : (314 / 100 : ℚ) ≤ cpi 15 ∧ cpi 15 ≤ 320 / 100 := by
  decide +kernel

/-! ## Identification with π (Wallis) -/

/-- `cpi n = 4 · W n · (n+1)/(2n+1)`, with mathlib's Wallis product `Real.Wallis.W`. -/
theorem cpi_eq_wallis (n : ℕ) :
    ((cpi n : ℚ) : ℝ) = 4 * Real.Wallis.W n * ((n + 1) / (2 * n + 1)) := by
  induction n with
  | zero => simp [cpi, Real.Wallis.W]
  | succ n ih =>
    rw [show cpi (n + 1) = cpi n * mlt n from rfl, Rat.cast_mul, ih, Real.Wallis.W_succ, mlt]
    simp only [Zn]
    push_cast
    field_simp
    ring

/-- `π ≤ cpi n` for every `n` (the header's "bounded below by π", unproved in Rocq). -/
theorem pi_le_cpi (n : ℕ) : Real.pi ≤ ((cpi n : ℚ) : ℝ) := by
  rw [cpi_eq_wallis]
  have h := Real.Wallis.le_W n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : 4 * Real.Wallis.W n * ((n + 1) / (2 * n + 1)) =
      Real.Wallis.W n * ((2 * n + 2) / (2 * n + 1) * 2) := by field_simp; ring
  rw [e]
  calc Real.pi = ((2 : ℝ) * n + 1) / (2 * n + 2) * (Real.pi / 2) *
        ((2 * n + 2) / (2 * n + 1) * 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

/-- `cpi n ≤ π · (2n+2)/(2n+1)`. -/
theorem cpi_le_pi_mul (n : ℕ) :
    ((cpi n : ℚ) : ℝ) ≤ Real.pi * ((2 * n + 2) / (2 * n + 1)) := by
  rw [cpi_eq_wallis]
  have h := Real.Wallis.W_le n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : 4 * Real.Wallis.W n * ((n + 1) / (2 * n + 1)) =
      Real.Wallis.W n * ((2 * n + 2) / (2 * n + 1) * 2) := by field_simp; ring
  rw [e]
  calc Real.Wallis.W n * ((2 * n + 2) / (2 * n + 1) * 2)
      ≤ Real.pi / 2 * ((2 * n + 2) / (2 * n + 1) * 2) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-- `cpi → π`. -/
theorem cpi_tendsto_pi : Tendsto (fun n => ((cpi n : ℚ) : ℝ)) atTop (𝓝 Real.pi) := by
  have hup : Tendsto (fun n : ℕ => Real.pi * ((2 * n + 2) / (2 * n + 1))) atTop
      (𝓝 Real.pi) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * n + 1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => by positivity) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have h2 := (h1.const_add 1).const_mul Real.pi
    rw [add_zero, mul_one] at h2
    refine h2.congr fun n => ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    field_simp
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup pi_le_cpi
    cpi_le_pi_mul

/-- **Headline.** The Rocq `constructive_pi` is `Real.pi`. -/
theorem constructive_pi_eq_pi : constructive_pi = Real.pi :=
  tendsto_nhds_unique ((cvQ_iff_tendsto _ _).1 constructive_pi_cv) cpi_tendsto_pi

end TDLean.Spectral.ConstructivePi
