/-
  TDLean.Spectral.CInfProdUnif

  ORACLE: spectral-theory/CInfProdUnif.v

  WHAT IS PROVED. The single Rocq result `tail_bound_gen`: the Cauchy tail bound for partial
  products `Pprod f n = f 0 ⋯ f n` with the constants supplied as hypotheses. If every
  partial sum of `dev f = |f · - 1|` is `≤ TU`, and every tail `∑_{M < i ≤ M+k+1} dev f i`
  is `≤ tl` (with `0 ≤ tl`), then `‖Pprod f n - Pprod f M‖ ≤ e^{TU} (e^{tl} - 1)` for
  every `n ≥ M`. The point (as in Rocq) is that `TU`, `tl` need not be read off a limit,
  so the bound can be uniform in a parameter carried by `f`.

  MATHLIB IDENTIFICATIONS. As in `CInfProd`: `sum_f_R0 b N = ∑ i ∈ range (N+1), b i`,
  `Cmod = ‖·‖`. Reuses `CInfProd.Pprod`, `dev`, `Pprod_split`, `sumtail_eq`, `Pprod_mod_le`,
  `RPdev_le_exp`, `Pprod_dev_bound`. `CInfProd.tail_bound` is recovered as the special case
  `TU = T`, `tl = T - ∑_{i ≤ M} dev f i` (`tail_bound_of_gen`).

  FINDINGS. True as stated, not vacuous (`tail_bound_of_gen` instantiates it). The
  hypothesis `0 ≤ tl` is only used for the case `n = M`. Axioms: the standard three.
-/
import TDLean.Spectral.CInfProd

namespace TDLean.Spectral.CInfProdUnif

open Finset TDLean.Spectral.CInfProd

/-- ORACLE: spectral-theory/CInfProdUnif.v : tail_bound_gen.
    Partial sums of `dev f` capped by `TU`, the `M`-tails capped by `tl ≥ 0`
    `⟹ ‖Pprod f n - Pprod f M‖ ≤ e^{TU} (e^{tl} - 1)` for every `n ≥ M`. -/
theorem tail_bound_gen (f : ℕ → ℂ) (TU tl : ℝ) (M : ℕ)
    (HTU : ∀ N, ∑ i ∈ range (N + 1), dev f i ≤ TU) (Htl0 : 0 ≤ tl)
    (Htail : ∀ k, ∑ i ∈ range (M + k + 1 + 1), dev f i - ∑ i ∈ range (M + 1), dev f i ≤ tl)
    (n : ℕ) (hle : M ≤ n) :
    ‖Pprod f n - Pprod f M‖ ≤ Real.exp TU * (Real.exp tl - 1) := by
  have hpos : 0 ≤ Real.exp tl - 1 := by linarith [Real.one_le_exp Htl0]
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · simp only [sub_self, norm_zero]; exact mul_nonneg (Real.exp_pos _).le hpos
  obtain ⟨k, rfl⟩ : ∃ k, n = M + k + 1 := ⟨n - M - 1, by omega⟩
  rw [Pprod_split]
  have e : Pprod f M * Pprod (fun j => f (M + j + 1)) k - Pprod f M
      = Pprod f M * (Pprod (fun j => f (M + j + 1)) k - 1) := by ring
  rw [e, norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
  · exact (Pprod_mod_le f M).trans ((RPdev_le_exp _ (dev_nonneg f) M).trans
      (exp_le _ _ (HTU M)))
  · refine (Pprod_dev_bound _ k).trans (sub_le_sub_right ?_ 1)
    refine (RPdev_le_exp _ (dev_nonneg _) k).trans (exp_le _ _ ?_)
    have hs : ∑ i ∈ range (k + 1), dev (fun j => f (M + j + 1)) i
        = ∑ i ∈ range (M + k + 1 + 1), dev f i - ∑ i ∈ range (M + 1), dev f i :=
      sumtail_eq (dev f) M k
    rw [hs]; exact Htail k

/-- `CInfProd.tail_bound` is the special case `TU = T`, `tl = T - ∑_{i ≤ M} dev f i`. -/
theorem tail_bound_of_gen (f : ℕ → ℂ) (T : ℝ) (HT : HasSum (dev f) T) (M n : ℕ)
    (hle : M ≤ n) :
    ‖Pprod f n - Pprod f M‖
      ≤ Real.exp T * (Real.exp (T - ∑ i ∈ range (M + 1), dev f i) - 1) :=
  tail_bound_gen f T _ M (sum_dev_le_T f T HT) (by linarith [sum_dev_le_T f T HT M])
    (fun k => by linarith [sum_dev_le_T f T HT (M + k + 1)]) n hle

end TDLean.Spectral.CInfProdUnif
