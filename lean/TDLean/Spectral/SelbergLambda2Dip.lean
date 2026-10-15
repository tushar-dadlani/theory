/-
  TDLean.Spectral.SelbergLambda2Dip

  ORACLE: spectral-theory/SelbergLambda2Dip.v

  WHAT THE ROCQ FILE PROVES (its single result, ported with the same statement).
  * **`lam2_interval_mass`**: for `1 ≤ a ≤ c`, the `Λ₂`-mass of the index interval `(a, c]`,
    `Σ_{a<n≤c} Λ₂(n)/n`, is `log² c − log² a` up to
    `(Kup log c + (Kup + log 2)(log c + Kup)) + (Kup log a + (Kup + log 2)(log a + Kup))`,
    by `SmoothingLemma.lam2_over_n_bound` at both endpoints and the triangle inequality.

  TRANSCRIPTION (`DICTIONARY.md`). `Rls (seq (S a) (c − a))` is `Rls (List.range' (a+1) (c−a))`
  `= Σ_{n ∈ Ioc a c}`; `Lam2` is `SelbergSymmetry.Lam2 = (Λ·log + Λ∗Λ)` (`Lam2_eq_arith`).

  BEYOND ROCQ.
  * `lam2_interval_mass_sum`: the statement over `Finset.Ioc a c`.
  * `lam2_interval_mass_le`: the error is at most `2 (2 Kup + log 2) log c + 2 Kup (Kup + log 2)`.
  * `lambda2_dip_of_pos`: the "remaining crux" of the header (`lambda2_dip α`, a positive
    `Λ₂`-density of dip scales) holds for every `α > 0`; this is
    `SelbergSelfImprove.lambda2_dip_iff_pos`, which uses the repository's PNT.

  FINDINGS. `lam2_interval_mass` is true and unconditional (Mertens strength only, no PNT); its
  hypotheses are consistent. The header's "remaining crux" (the density of dip bands) is not
  attacked in the file; by `lambda2_dip_iff_pos` it is a consequence of the PNT, and as a route
  to the PNT it is circular (`SelbergSelfImprove`: `pnt_of_lambda2_dip`'s hypothesis is
  equivalent to `ψ(N)/N → 1`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.RealMobius
import TDLean.Spectral.MobiusOverD
import TDLean.Spectral.SelbergSymmetry
import TDLean.Spectral.SmoothingLemma
import TDLean.Spectral.SelbergSelfImprove

namespace TDLean.Spectral.SelbergLambda2Dip

open Finset
open TDLean.Spectral.RealMobius (Rls Rls_app)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.SelbergSymmetry (Lam2)

theorem seq_split (a c : ℕ) (h : a ≤ c) :
    List.range' 1 c = List.range' 1 a ++ List.range' (a + 1) (c - a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  have := List.range'_append (s := 1) (m := a) (n := k) (step := 1)
  simp only [one_mul] at this
  rw [this.symm, add_comm 1 a]

/-- ORACLE: spectral-theory/SelbergLambda2Dip.v : lam2_interval_mass.
For `1 ≤ a ≤ c`: `|Σ_{a<n≤c} Λ₂(n)/n − (log² c − log² a)|` is at most
`(Kup log c + (Kup + log 2)(log c + Kup)) + (Kup log a + (Kup + log 2)(log a + Kup))`. -/
theorem lam2_interval_mass (a c : ℕ) (Ha : 1 ≤ a) (Hac : a ≤ c) :
    |Rls (List.range' (a + 1) (c - a)) (fun n => Lam2 n / n)
        - (Real.log c * Real.log c - Real.log a * Real.log a)|
      ≤ (Kup * Real.log c + (Kup + Real.log 2) * (Real.log c + Kup))
        + (Kup * Real.log a + (Kup + Real.log 2) * (Real.log a + Kup)) := by
  have Hsplit := seq_split a c Hac
  have Heq : Rls (List.range' (a + 1) (c - a)) (fun n => Lam2 n / n)
      = Rls (List.range' 1 c) (fun n => Lam2 n / n)
        - Rls (List.range' 1 a) (fun n => Lam2 n / n) := by
    rw [Hsplit, Rls_app]; ring
  rw [Heq]
  have Hc := SmoothingLemma.lam2_over_n_bound c (by omega)
  have Haa := SmoothingLemma.lam2_over_n_bound a Ha
  calc _ = |(Rls (List.range' 1 c) (fun n => Lam2 n / n) - Real.log c * Real.log c)
          - (Rls (List.range' 1 a) (fun n => Lam2 n / n) - Real.log a * Real.log a)| := by
        congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add Hc Haa)

/-- `lam2_interval_mass` over `Finset.Ioc a c`. -/
theorem lam2_interval_mass_sum (a c : ℕ) (Ha : 1 ≤ a) (Hac : a ≤ c) :
    |∑ n ∈ Ioc a c, Lam2 n / n - (Real.log c ^ 2 - Real.log a ^ 2)|
      ≤ (Kup * Real.log c + (Kup + Real.log 2) * (Real.log c + Kup))
        + (Kup * Real.log a + (Kup + Real.log 2) * (Real.log a + Kup)) := by
  have h := lam2_interval_mass a c Ha Hac
  have hl : Rls (List.range' (a + 1) (c - a)) (fun n => Lam2 n / n)
      = ∑ n ∈ Ioc a c, Lam2 n / n := by
    have e1 := SelbergSum.Rls_seq (fun n => Lam2 n / n) c
    have e2 := SelbergSum.Rls_seq (fun n => Lam2 n / n) a
    have hs := seq_split a c Hac
    rw [hs, Rls_app] at e1
    have hI : ∑ n ∈ Icc 1 c, Lam2 n / (n : ℝ)
        = ∑ n ∈ Icc 1 a, Lam2 n / (n : ℝ) + ∑ n ∈ Ioc a c, Lam2 n / (n : ℝ) :=
      by
        have e : ∀ n : ℕ, Icc 1 n = Ioc 0 n := fun n =>
          Finset.ext fun x => by simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [e c, e a]
        exact (Finset.sum_Ioc_consecutive _ (Nat.zero_le a) Hac).symm
    linarith
  rw [hl] at h
  simpa [sq] using h

/-- The error of `lam2_interval_mass` is `O(log c)`:
at most `2 (2 Kup + log 2) log c + 2 Kup (Kup + log 2)`. -/
theorem lam2_interval_mass_le (a c : ℕ) (Ha : 1 ≤ a) (Hac : a ≤ c) :
    |∑ n ∈ Ioc a c, Lam2 n / n - (Real.log c ^ 2 - Real.log a ^ 2)|
      ≤ 2 * (2 * Kup + Real.log 2) * Real.log c + 2 * Kup * (Kup + Real.log 2) := by
  have h := lam2_interval_mass_sum a c Ha Hac
  have hla : Real.log a ≤ Real.log c :=
    Real.log_le_log (by exact_mod_cast Ha) (by exact_mod_cast Hac)
  have hK : 0 ≤ Kup := by unfold Kup; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

/-- The header's remaining crux holds: `lambda2_dip α` for every `α > 0`
(`SelbergSelfImprove.lambda2_dip_iff_pos`, through the repository's PNT). -/
theorem lambda2_dip_of_pos (alpha : ℝ) (h : 0 < alpha) :
    SelbergSelfImprove.lambda2_dip alpha :=
  (SelbergSelfImprove.lambda2_dip_iff_pos alpha).2 h

end TDLean.Spectral.SelbergLambda2Dip
