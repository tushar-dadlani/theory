/-
  TDLean.Spectral.PiUpperSplit

  ORACLE: spectral-theory/PiUpperSplit.v

  WHAT IS PROVED. Both Rocq results: `π(M) ≤ M` (`pi_count_le_INR`) and the split bound
  `pi_upper_split`: if `M ≤ N`, `L > 0` and `L ≤ log n` for every `n ∈ (M, N]`, then
  `π(N) ≤ M + θ(N)/L` (each prime in `(M, N]` contributes `1 ≤ log p / L`).

  TRANSCRIPTION. `pi_count`, `theta`, `iterm`, `tterm`, `Rsum` are the ported
  `PrimePowerReindex.pi_count` (`= #{p ≤ N prime}`), `ChebyshevPrime.theta`, … ; `INR` is the
  cast `ℕ → ℝ`.

  MATHLIB / REPOSITORY IDENTIFICATIONS AND BEYOND ROCQ.
  * `pi_upper_split_PNT`: the same bound for the repository's `TDLean.PNT.piCount` and
    `TDLean.PNT.theta` (via `pi_count_eq_piCount`, `theta_eq_PNT_theta`);
  * `pi_upper_split_log`: the hypothesis on `L` can be discharged by `L = log (M+1)`:
    `π(N) ≤ M + θ(N)/log(M+1)` for `1 ≤ M ≤ N`.

  FINDINGS. True as stated, not vacuous (instances `pi_upper_split_log`). The header's
  "sharp upper bound of PNT" with `M ~ N/(log N)²` is assembled elsewhere, not here.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ChebyshevPrime

namespace TDLean.Spectral.PiUpperSplit

open Finset TDLean.Spectral.ChebyshevBound TDLean.Spectral.ChebyshevPrime
  TDLean.Spectral.PrimePowerReindex

/-- ORACLE: spectral-theory/PiUpperSplit.v : pi_count_le_INR. `π(M) ≤ M`. -/
theorem pi_count_le_INR (M : ℕ) : pi_count M ≤ M := by
  rw [pi_count_pin]
  exact_mod_cast (List.length_filter_le _ _).trans (List.length_range' ..).le

/-- ORACLE: spectral-theory/PiUpperSplit.v : pi_upper_split.
`π(N) ≤ M + θ(N)/L` when `L ≤ log n` on `(M, N]`, `L > 0`, `M ≤ N`. -/
theorem pi_upper_split (N M : ℕ) (L : ℝ) (hMN : M ≤ N) (hL : 0 < L)
    (hlb : ∀ n, M < n → n ≤ N → L ≤ Real.log n) :
    pi_count N ≤ M + theta N / L := by
  have hsplit : ∀ f, Rsum f 1 N = Rsum f 1 M + Rsum f (1 + M) (N - M) := fun f => by
    rw [← Rsum_split]; congr 1; omega
  rw [pi_count_iterm, hsplit]
  refine add_le_add (pi_count_le_INR M) ?_
  have h1 : Rsum iterm (1 + M) (N - M) ≤ Rsum (fun n => tterm n / L) (1 + M) (N - M) := by
    refine Rsum_le _ _ _ _ fun i hi1 hi2 => ?_
    unfold iterm tterm
    split_ifs
    · rw [le_div_iff₀ hL, one_mul]; exact hlb i (by omega) (by omega)
    · simp
  have h2 : Rsum tterm (1 + M) (N - M) ≤ theta N := by
    rw [theta, hsplit]
    linarith [Rsum_nonneg tterm 1 M fun i _ _ => tterm_nonneg i]
  calc Rsum iterm (1 + M) (N - M) ≤ Rsum (fun n => tterm n / L) (1 + M) (N - M) := h1
    _ = Rsum tterm (1 + M) (N - M) / L := by
        rw [div_eq_inv_mul, Rsum_scale]; exact Rsum_ext _ _ _ _ fun i _ _ => div_eq_inv_mul ..
    _ ≤ theta N / L := div_le_div_of_nonneg_right h2 hL.le

/-- Beyond Rocq: `pi_upper_split` for the repository's `TDLean.PNT.piCount`, `TDLean.PNT.theta`. -/
theorem pi_upper_split_PNT (N M : ℕ) (L : ℝ) (hMN : M ≤ N) (hL : 0 < L)
    (hlb : ∀ n, M < n → n ≤ N → L ≤ Real.log n) :
    TDLean.PNT.piCount N ≤ M + TDLean.PNT.theta N / L := by
  rw [← pi_count_eq_piCount, ← theta_eq_PNT_theta]; exact pi_upper_split N M L hMN hL hlb

/-- Beyond Rocq: with `L = log (M+1)`, `π(N) ≤ M + θ(N)/log(M+1)` for `1 ≤ M ≤ N`. -/
theorem pi_upper_split_log (N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    pi_count N ≤ M + theta N / Real.log ((M + 1 : ℕ) : ℝ) := by
  refine pi_upper_split N M _ hMN (Real.log_pos (by exact_mod_cast (by omega : 1 < M + 1)))
    fun n hn _ => Real.log_le_log (by positivity) (by exact_mod_cast hn)

end TDLean.Spectral.PiUpperSplit
