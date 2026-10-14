/-
  TDLean.Spectral.IntervalLnSeries

  ORACLE: spectral-theory/IntervalLnSeries.v

  WHAT IS PROVED. A computable rational enclosure of `log j` at the positive integers.
  The partial sum `Lser K q = Σ_{k≤K} q^{2k+1}/(2k+1)` of `artanh` is computed over `ℚ` with a
  power accumulator (`lserAcc`, `LserQ`) and identified with the real sum of `LnSeries`
  (`lserAcc_spec`, `LserQ_spec`); with the remainder bound `ErrQ K h = h^{2K+3}/(1-h²)`
  (`Q2R_ErrQ`), `Ilfun K h` encloses `Lfun h` for `0 ≤ h < 1` (`Ilfun_sound`). Since
  `log ((i+1)/i) = 2 Lfun (1/(2i+1))` with argument `≤ 1/3` (`Ilnstep_sound`), the table
  `Ilntab p K j` accumulates `log j = log (j-1) + log (j/(j-1))` with outward rounding after
  each step and encloses `log j` for every `j ≥ 1`, every precision `p` and every
  truncation `K` (`Ilntab_sound`). All 7 Rocq results are ported.

  MATHLIB IDENTIFICATIONS. `ln` is `Real.log`; `Lfun h = artanh h` on `(-1, 1)`
  (`LnSeries.Lfun_eq_artanh`); `psumR f n = ∑ i ∈ range n, f i` (`IntervalAtan.psumR_eq`).
  `Qred` is the identity on Lean's always-reduced `ℚ`, so it is dropped from the
  accumulator; `INR` is the cast `ℕ → ℝ`.

  FINDINGS. All 7 statements are true; none vacuous. The Rocq file's header names it
  `IntervalLn.v` (a copy-paste slip; the separate `IntervalLn.v` inverts `exp` instead).
  The enclosure is kernel-computable: `ln_ten_enclosure` certifies
  `2.302585 ≤ log 10 ≤ 2.302586` by `decide +kernel` on `Ilntab` plus `Ilntab_sound` (no
  `native_decide`). Axioms: the standard three.
-/
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.IntervalArithFun
import TDLean.Spectral.IntervalAtan
import TDLean.Spectral.LnSeries

namespace TDLean.Spectral.IntervalLnSeries

open Finset TDLean.Spectral.IntervalArith TDLean.Spectral.IntervalArithFun
  TDLean.Spectral.IntervalAtan TDLean.Spectral.LnSeries

/-! ## The series over ℚ, with a power accumulator -/

/-- ORACLE: spectral-theory/IntervalLnSeries.v : lserAcc. Power `pw = q^{2n+1}`, partial
sum `acc` (Rocq's `Qred` is the identity on Lean's `ℚ`). -/
def lserAcc : ℕ → ℚ → ℕ → ℚ → ℚ → ℚ
  | 0, _, _, _, acc => acc
  | j + 1, q2, n, pw, acc => lserAcc j q2 (n + 1) (pw * q2) (acc + pw / qinj (2 * n + 1))

/-- ORACLE: spectral-theory/IntervalLnSeries.v : LserQ. -/
def LserQ (K : ℕ) (q : ℚ) : ℚ := lserAcc (K + 1) (q * q) 0 q 0

/-- ORACLE: spectral-theory/IntervalLnSeries.v : lserAcc_spec. -/
theorem lserAcc_spec (jj : ℕ) (x : ℝ) (q2 : ℚ) (n : ℕ) (pw acc : ℚ)
    (hq2 : (q2 : ℝ) = x * x) (hpw : (pw : ℝ) = x ^ (2 * n + 1))
    (hacc : (acc : ℝ) = psumR (fun k => ((2 * k + 1 : ℕ) : ℝ)⁻¹ * x ^ (2 * k + 1)) n) :
    ((lserAcc jj q2 n pw acc : ℚ) : ℝ) =
      psumR (fun k => ((2 * k + 1 : ℕ) : ℝ)⁻¹ * x ^ (2 * k + 1)) (n + jj) := by
  induction jj generalizing n pw acc with
  | zero => simpa [lserAcc] using hacc
  | succ jj ih =>
    rw [lserAcc, show n + (jj + 1) = (n + 1) + jj by omega]
    apply ih
    · rw [Rat.cast_mul, hpw, hq2, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
      ring
    · rw [Rat.cast_add, Rat.cast_div, hacc, Q2R_qinj, hpw, psumR]; ring

/-- ORACLE: spectral-theory/IntervalLnSeries.v : LserQ_spec. -/
theorem LserQ_spec (K : ℕ) (q : ℚ) : ((LserQ K q : ℚ) : ℝ) = Lser K (q : ℝ) := by
  rw [LserQ, lserAcc_spec (K + 1) (q : ℝ) (q * q) 0 q 0 (by push_cast; ring) (by simp)
    (by simp [psumR]), zero_add, psumR_eq]
  rfl

/-! ## The remainder as a rational -/

/-- ORACLE: spectral-theory/IntervalLnSeries.v : ErrQ. -/
def ErrQ (K : ℕ) (h : ℚ) : ℚ := qpow h (2 * K + 3) / (1 - h * h)

/-- ORACLE: spectral-theory/IntervalLnSeries.v : Q2R_ErrQ. (The hypothesis `h² < 1` is
needed in Rocq for `Q2R_div`; in Lean the cast commutes with `/` unconditionally.) -/
theorem Q2R_ErrQ (K : ℕ) (h : ℚ) (_hh : (h : ℝ) * (h : ℝ) < 1) :
    ((ErrQ K h : ℚ) : ℝ) = (h : ℝ) ^ (2 * K + 3) / (1 - (h : ℝ) ^ 2) := by
  rw [ErrQ, Rat.cast_div, Q2R_qpow]; push_cast; ring

/-- ORACLE: spectral-theory/IntervalLnSeries.v : Ilfun. -/
def Ilfun (K : ℕ) (h : ℚ) : Itv := ⟨LserQ K h, LserQ K h + ErrQ K h⟩

/-- ORACLE: spectral-theory/IntervalLnSeries.v : Ilfun_sound. -/
theorem Ilfun_sound (K : ℕ) (h : ℚ) (hh : 0 ≤ (h : ℝ) ∧ (h : ℝ) < 1) :
    Icontains (Ilfun K h) (Lfun (h : ℝ)) := by
  have hsq : (h : ℝ) * (h : ℝ) < 1 := by nlinarith
  obtain ⟨hlo, hhi⟩ := Lser_remainder K (h : ℝ) hh
  refine ⟨?_, ?_⟩
  · simp only [Ilfun]; rw [LserQ_spec]; linarith
  · simp only [Ilfun]; rw [Rat.cast_add, LserQ_spec, Q2R_ErrQ K h hsq]; linarith

/-! ## The ratio `log (j/(j-1))` and the table -/

/-- ORACLE: spectral-theory/IntervalLnSeries.v : Ilnstep. Encloses `log ((i+1)/i)`. -/
def Ilnstep (K i : ℕ) : Itv := Imul (Iconst 2) (Ilfun K (qinj (2 * i + 1))⁻¹)

/-- ORACLE: spectral-theory/IntervalLnSeries.v : INR_2i1. -/
theorem INR_2i1 (i : ℕ) : ((2 * i + 1 : ℕ) : ℝ) = 2 * (i : ℝ) + 1 := by push_cast; ring

/-- ORACLE: spectral-theory/IntervalLnSeries.v : Ilnstep_sound. -/
theorem Ilnstep_sound (K i : ℕ) (hi : 1 ≤ i) :
    Icontains (Ilnstep K i) (Real.log (((i + 1 : ℕ) : ℝ) / (i : ℝ))) := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hs : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
  have hx : 0 < ((i + 1 : ℕ) : ℝ) / (i : ℝ) := by rw [hs]; positivity
  have hq : (((qinj (2 * i + 1))⁻¹ : ℚ) : ℝ) = (2 * (i : ℝ) + 1)⁻¹ := by
    rw [Rat.cast_inv, Q2R_qinj, INR_2i1]
  have hh : (((i + 1 : ℕ) : ℝ) / i - 1) / (((i + 1 : ℕ) : ℝ) / i + 1) =
      (((qinj (2 * i + 1))⁻¹ : ℚ) : ℝ) := by
    rw [hq, hs]; field_simp; ring
  rw [ln_from_L _ hx, hh, ← Q2R_two]
  refine Imul_sound _ _ _ _ (Iconst_sound _) (Ilfun_sound _ _ ?_)
  rw [hq]
  refine ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- ORACLE: spectral-theory/IntervalLnSeries.v : Ilntab. `Ilntab p K j` encloses `log j`:
`log j = log (j-1) + log (j/(j-1))`, rounded outward to `2^{-p} ℤ` after each step. -/
def Ilntab (p K : ℕ) : ℕ → Itv
  | 0 => Iconst 0
  | 1 => Iconst 0
  | i + 2 => Iround p (Iadd (Ilntab p K (i + 1)) (Ilnstep K (i + 1)))

/-- ORACLE: spectral-theory/IntervalLnSeries.v : Ilntab_sound. -/
theorem Ilntab_sound (p K j : ℕ) (hj : 1 ≤ j) :
    Icontains (Ilntab p K j) (Real.log (j : ℝ)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases j with _ | i
    · simpa [Ilntab] using Iconst_sound 0
    · have hpos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
      have ha : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) := by positivity
      have E : Real.log (((i + 1 + 1 : ℕ) : ℝ)) =
          Real.log (((i + 1 : ℕ) : ℝ)) +
            Real.log (((i + 1 + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) := by
        rw [← ln_quot2 _ _ ha hpos]; ring
      rw [E, Ilntab]
      exact Iround_sound _ _ _
        (Iadd_sound _ _ _ _ (ih (by omega)) (Ilnstep_sound K (i + 1) (by omega)))

/-! ## The enclosure runs in the kernel -/

/-- Kernel-evaluated: `Ilntab 40 6 10 ⊆ [2.302585, 2.302586]`. -/
theorem Ilntab_ten_bounds :
    (2.302585 : ℚ) ≤ (Ilntab 40 6 10).ilo ∧ (Ilntab 40 6 10).ihi ≤ 2.302586 := by
  decide +kernel

/-- `2.302585 ≤ log 10 ≤ 2.302586`, certified by the table. -/
theorem ln_ten_enclosure : (2.302585 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.302586 := by
  have h := Ilntab_sound 40 6 10 (by norm_num)
  obtain ⟨lo, hi⟩ := Ilntab_ten_bounds
  have lo' : ((2.302585 : ℚ) : ℝ) ≤ ((Ilntab 40 6 10).ilo : ℝ) := by exact_mod_cast lo
  have hi' : ((Ilntab 40 6 10).ihi : ℝ) ≤ ((2.302586 : ℚ) : ℝ) := by exact_mod_cast hi
  push_cast at h lo' hi'
  exact ⟨lo'.trans h.1, h.2.trans hi'⟩

end TDLean.Spectral.IntervalLnSeries
