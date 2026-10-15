/-
  TDLean.Spectral.SelbergD2Reduce

  ORACLE: spectral-theory/SelbergD2Reduce.v

  WHAT THE ROCQ FILE PROVES. With `Vsig n = (ψ(n) − n)/n`, `Λ₂ = Λ·log + Λ∗Λ`,
  `D2 = Σ_{n≤N} (Λ₂(n)/n) Vsig⌊N/n⌋`, `w n = Λ(n) log n / n` and the not-a-deep-trough mass
  `Wc = Σ_{n≤N} w n · wnt α δ N n` (`SelbergDlogControl`):
  * `Rabs_le_inv2`: `|x| ≤ M → −M ≤ x ≤ M`;
  * **`D2_le_Wc`**: for `0 ≤ α`, `δ ≤ α`, `N ≥ 1`,
    `D2 ≤ Vsig N log² N + 2 ((−α+δ) log² N / 2 + (Kup − 1 − (−α+δ)) Wc
          + (α − δ)(2 Kup log N + 1)) + (Cs + (Kup − 1) log 2) msum N + Cs log N`,
    the lower half of `SelbergStarSigned.star_signed` plus `SelbergDlogControl.dlog_upper`.
  Both results are ported with the same statements (`seq 1 N` is `List.range' 1 N`).

  CONSISTENCY. Unlike the earlier Selberg routes (`SelbergCollapse`, `SelbergDip`,
  `SelbergPin`, …, whose `is_limsup Vrem L ∧ 0 < L` hypotheses contradict the repository's
  PNT), `D2_le_Wc` has only `0 ≤ α`, `δ ≤ α`, `N ≥ 1`: satisfiable (`α = δ = 0`, `N = 1`;
  `D2_le_Wc_hyps_consistent`), and the inequality is unconditional (Chebyshev/Mertens
  strength, no PNT). It is a true, non-vacuous reduction.

  BEYOND ROCQ.
  * `D2_le_Wc_sum`: the same over `Finset.Icc 1 N` with mathlib's `Λ`.
  * `D2_tendsto`: with the repository's PNT, `D2 / log² N → 0` (from
    `SelbergStarSigned.signed_deg2_tendsto` and `SelbergDlogControl.Dlogf_tendsto`).

  FINDINGS. The header's conclusion, "the remaining input to `D2 = o(log² N)` is exactly
  `Wc = o(log² N)`", is MISLEADING: `D2 = o(log² N)` is true (`D2_tendsto`, PNT), but the
  proposed input `Wc = o(log² N)` is FALSE for every `δ < α` (`Wc / log² N → ½`,
  `SelbergDlogControl.wnt_mass_not_littleo`; restated as `Wc_not_littleo`). So for `δ < α`
  the bound can never give `D2 = o(log² N)`: by `wnt_mass_tendsto` and `Vsig → 0` its right
  side over `log² N` tends to `Kup − 1 > 0` (not formalised). Only at `δ = α` is `Wc` the
  genuine unknown (the log-mass of `{n : Vsig⌊N/n⌋ > 0}`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.RealMobius
import TDLean.Spectral.SelbergSymmetry
import TDLean.Spectral.SelbergAverage
import TDLean.Spectral.SelbergAverageSigned
import TDLean.Spectral.SelbergStarSigned
import TDLean.Spectral.SelbergDlogControl
import TDLean.Spectral.SelbergSignedConc
import TDLean.Spectral.MertensVonMangoldt

namespace TDLean.Spectral.SelbergD2Reduce

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.SelbergSum (Rls_seq)
open TDLean.Spectral.SelbergSymmetry (Lam2)
open TDLean.Spectral.MertensVonMangoldt (msum)
open TDLean.Spectral.SelbergAverageSigned (Vsig)
open TDLean.Spectral.SelbergSignedConc (Cs)
open TDLean.Spectral.SelbergDlogControl (w wnt Dlogf)

/-- ORACLE: spectral-theory/SelbergD2Reduce.v : Rabs_le_inv2. -/
theorem Rabs_le_inv2 (x M : ℝ) (H : |x| ≤ M) : -M ≤ x ∧ x ≤ M := abs_le.1 H

/-- ORACLE: spectral-theory/SelbergD2Reduce.v : D2_le_Wc.
For `0 ≤ α`, `δ ≤ α`, `N ≥ 1`: `D2 ≤ Vsig N log² N + 2 (dlog_upper RHS) + star slack`. -/
theorem D2_le_Wc (N : ℕ) (alpha delta : ℝ) (Ha : 0 ≤ alpha) (Hda : delta ≤ alpha)
    (HN : 1 ≤ N) :
    Rls (List.range' 1 N) (fun n => Lam2 n / n * Vsig (N / n))
      ≤ Vsig N * (Real.log N * Real.log N)
        + 2 * ((-alpha + delta) * (Real.log N * Real.log N) / 2
          + (Kup - 1 - (-alpha + delta))
            * Rls (List.range' 1 N) (fun n => w n * wnt alpha delta N n)
          + (alpha - delta) * (2 * Kup * Real.log N + 1))
        + ((Cs + (Kup - 1) * Real.log 2) * msum N + Cs * Real.log N) := by
  have Hstar := (Rabs_le_inv2 _ _ (SelbergStarSigned.star_signed N HN)).1
  have Hdl := SelbergDlogControl.dlog_upper N alpha delta Ha Hda HN
  have HDeq : Dlogf N
      = Rls (List.range' 1 N) (fun n => Λ n * Real.log n / n * Vsig (N / n)) := rfl
  rw [HDeq] at Hdl
  linarith

/-- The hypotheses of `D2_le_Wc` are satisfiable (unlike the five vacuous Selberg routes). -/
theorem D2_le_Wc_hyps_consistent :
    ∃ (N : ℕ) (alpha delta : ℝ), 0 ≤ alpha ∧ delta ≤ alpha ∧ 1 ≤ N :=
  ⟨1, 0, 0, le_rfl, le_rfl, le_rfl⟩

/-- `D2_le_Wc` over `Finset.Icc 1 N`. -/
theorem D2_le_Wc_sum (N : ℕ) (alpha delta : ℝ) (Ha : 0 ≤ alpha) (Hda : delta ≤ alpha)
    (HN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, Lam2 n / n * Vsig (N / n)
      ≤ Vsig N * (Real.log N * Real.log N)
        + 2 * ((-alpha + delta) * (Real.log N * Real.log N) / 2
          + (Kup - 1 - (-alpha + delta)) * ∑ n ∈ Icc 1 N, w n * wnt alpha delta N n
          + (alpha - delta) * (2 * Kup * Real.log N + 1))
        + ((Cs + (Kup - 1) * Real.log 2) * msum N + Cs * Real.log N) := by
  have h := D2_le_Wc N alpha delta Ha Hda HN
  simp only [Rls_seq] at h
  exact h

/-- **`D2 = o(log² N)`** (repository's PNT): `D2 / log² N → 0`. -/
theorem D2_tendsto :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, Lam2 n / n * Vsig (N / n)) / Real.log N ^ 2)
      atTop (𝓝 0) := by
  have h1 := SelbergStarSigned.signed_deg2_tendsto
  have h2 := SelbergDlogControl.Dlogf_tendsto
  have h3 := h1.add (h2.const_mul 2)
  simp only [mul_zero, add_zero] at h3
  refine h3.congr fun N => ?_
  rw [SelbergDlogControl.Dlogf_eq]
  ring

/-- The header's proposed input `Wc = o(log² N)` is false for every `δ < α`
(`SelbergDlogControl.wnt_mass_not_littleo`, repository's PNT). -/
theorem Wc_not_littleo (alpha delta : ℝ) (h : delta < alpha) :
    ¬ Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, w n * wnt alpha delta N n) / Real.log N ^ 2)
      atTop (𝓝 0) :=
  SelbergDlogControl.wnt_mass_not_littleo alpha delta h

end TDLean.Spectral.SelbergD2Reduce
