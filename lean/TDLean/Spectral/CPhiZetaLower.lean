/-
  TDLean.Spectral.CPhiZetaLower

  ORACLE: spectral-theory/CPhiZetaLower.v

  WHAT IS PROVED. The partial sums `PhiR σ N = Σ_{n ≤ N+1} Λ(n) n^{−σ}` are unbounded as
  `σ → 1⁺`, uniformly on a right neighbourhood of `1` for each target (`PhiR_unbounded`):
  for every `M` there are `N` and `δ > 0` with `M ≤ PhiR σ N` for all `σ ∈ [1, 1 + δ]`.
  Route as in Rocq: `mprime (N+1) ≤ PhiR 1 N` (`PhiR_one_ge_mprime`, `θ`-terms below
  `Λ`-terms), Mertens' first theorem `|Σ_{p ≤ N} log p/p − log N| ≤ C`
  (`MertensTailBound.mertens_first_prime`), and the one-line loss
  `(N+1)^{−(σ−1)} PhiR 1 N ≤ PhiR σ N` (`PhiR_sigma_ge`) with `δ = log 2 / log(N+1)`.
  All 6 Rocq results and the definition `PhiR` are ported.

  TRANSCRIPTION. Rocq's `Lam` is mathlib's `Λ` (`VonMangoldtGlobal.Lam_eq_vonMangoldt`);
  `Rpower x y` is `x ^ y` for `x > 0` (`CoqReals.Rpower_eq_rpow`); `sum_f_R0 f N` is
  `Σ_{k ∈ range (N+1)}`. `PhiR_eq_coq` is the literal Rocq `PhiR`.

  MATHLIB / REPOSITORY IDENTIFICATION. The summands are `‖pterm σ k‖`
  (`CVonMangoldtSeries.Cmod_pterm`; `PhiR_eq_norm_pterm`), and the full series is
  `−ζ'(σ)/ζ(σ)` for `σ > 1` (`CVonMangoldtSeries.pterm_hasSum_logDeriv`).

  BEYOND ROCQ. The statement the header means: `−ζ'(σ)/ζ(σ) → +∞` as `σ → 1⁺`
  (`neg_logDeriv_zeta_tendsto_atTop`), via `hasSum_PhiR_term` (the real series has sum
  `Re(−ζ'/ζ(σ))`) and the partial-sum bound.

  FINDINGS. All true as stated, none vacuous. `Rpower_neg1`'s hypothesis `0 < x` is not
  needed for mathlib's `rpow` (`Real.rpow_neg_one`). Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.ChebyshevPrime
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.MertensPrime
import TDLean.Spectral.MertensTailBound
import TDLean.Spectral.CVonMangoldtZeta
import TDLean.Spectral.CZetaTerm2
import TDLean.Spectral.CLWeightAnti
import TDLean.Spectral.RealMobius
import TDLean.Spectral.CVonMangoldtSeries

namespace TDLean.Spectral.CPhiZetaLower

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.MertensPrime (mprime tterm_le_vonMangoldt)
open TDLean.Spectral.ChebyshevBound (Rsum)
open TDLean.Spectral.CVonMangoldtSeries (pterm Cmod_pterm pterm_hasSum_logDeriv)

/-- ORACLE (definition): spectral-theory/CPhiZetaLower.v : PhiR.
`PhiR σ N = Σ_{k ≤ N} Λ(k+1) (k+1)^{−σ}`. -/
noncomputable def PhiR (sig : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range (N + 1), Λ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig)

/-- The literal Rocq `PhiR` (Rocq's `Lam`, `Rpower`, `sum_f_R0`) is `PhiR`. -/
theorem PhiR_eq_coq (sig : ℝ) (N : ℕ) :
    CoqReals.sum_f_R0
      (fun k => VonMangoldtGlobal.Lam (k + 1) * CoqReals.Rpower ((k + 1 : ℕ) : ℝ) (-sig)) N
      = PhiR sig N := by
  rw [CoqReals.sum_f_R0_eq, PhiR]
  refine sum_congr rfl fun k _ => ?_
  rw [VonMangoldtGlobal.Lam_eq_vonMangoldt, CoqReals.Rpower_eq_rpow (by positivity)]

/-- The summands are the moduli of `CVonMangoldtSeries.pterm`. -/
theorem PhiR_eq_norm_pterm (sig : ℝ) (N : ℕ) :
    PhiR sig N = ∑ k ∈ range (N + 1), ‖pterm sig k‖ := by
  refine sum_congr rfl fun k _ => ?_
  rw [Cmod_pterm, CoqReals.Rpower_eq_rpow (by positivity)]
  push_cast; rfl

/-- ORACLE: spectral-theory/CPhiZetaLower.v : Rpower_neg1. `x^{−1} = x⁻¹` (any `x` for
mathlib's `rpow`). -/
theorem Rpower_neg1 (x : ℝ) (_hx : 0 < x) : x ^ (-1 : ℝ) = x⁻¹ := Real.rpow_neg_one x

/-- ORACLE: spectral-theory/CPhiZetaLower.v : PhiR_one_ge_mprime.
`Σ_{p ≤ N+1} log p / p ≤ PhiR 1 N`. -/
theorem PhiR_one_ge_mprime (N : ℕ) : mprime (N + 1) ≤ PhiR 1 N := by
  rw [mprime, Rsum, PhiR]
  refine sum_le_sum fun k _ => ?_
  rw [Real.rpow_neg_one, add_comm 1 k, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (tterm_le_vonMangoldt _) (by positivity)

/-- ORACLE: spectral-theory/CPhiZetaLower.v : PhiR_sigma_ge.
`(N+1)^{−(σ−1)} PhiR 1 N ≤ PhiR σ N` for `σ ≥ 1`. -/
theorem PhiR_sigma_ge (sig : ℝ) (N : ℕ) (hs : 1 ≤ sig) :
    ((N + 1 : ℕ) : ℝ) ^ (-(sig - 1)) * PhiR 1 N ≤ PhiR sig N := by
  rw [PhiR, PhiR, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hx0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hxle : ((k + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk'
  have hbase : ((N + 1 : ℕ) : ℝ) ^ (-(sig - 1)) ≤ ((k + 1 : ℕ) : ℝ) ^ (-(sig - 1)) :=
    Real.rpow_le_rpow_of_nonpos hx0 hxle (by linarith)
  have hsplit : ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (-(sig - 1))
      = ((k + 1 : ℕ) : ℝ) ^ (-sig) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hL : 0 ≤ Λ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) :=
    mul_nonneg vonMangoldt_nonneg (by positivity)
  calc ((N + 1 : ℕ) : ℝ) ^ (-(sig - 1)) * (Λ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)))
      ≤ ((k + 1 : ℕ) : ℝ) ^ (-(sig - 1)) * (Λ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_right hbase hL
    _ = Λ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig) := by rw [← hsplit]; ring

/-- ORACLE: spectral-theory/CPhiZetaLower.v : PhiR_nonneg. -/
theorem PhiR_nonneg (sig : ℝ) (N : ℕ) : 0 ≤ PhiR sig N :=
  sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg (by positivity)

/-- ORACLE: spectral-theory/CPhiZetaLower.v : exists_big_ln.
For every `t` there is `N ≥ 1` with `t < log (N+1)`. -/
theorem exists_big_ln (t : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ t < Real.log ((N + 1 : ℕ) : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp t)
  refine ⟨n + 1, by omega, ?_⟩
  rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
  calc Real.exp t < n := hn
    _ ≤ ((n + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith

/-- ORACLE: spectral-theory/CPhiZetaLower.v : PhiR_unbounded.
For every `M` there are `N` and `δ > 0` with `M ≤ PhiR σ N` for all `1 ≤ σ ≤ 1 + δ`. -/
theorem PhiR_unbounded (M : ℝ) :
    ∃ (N : ℕ) (del : ℝ), 0 < del ∧ ∀ sig, 1 ≤ sig → sig ≤ 1 + del → M ≤ PhiR sig N := by
  obtain ⟨C, HC⟩ := MertensTailBound.mertens_first_prime
  obtain ⟨N, _, HlnN⟩ := exists_big_ln (max (2 * M + C) 1)
  set L := Real.log ((N + 1 : ℕ) : ℝ) with hLdef
  have hL1 : 1 < L := lt_of_le_of_lt (le_max_right _ _) HlnN
  have hL2 : 2 * M + C < L := lt_of_le_of_lt (le_max_left _ _) HlnN
  have hmert : L - C ≤ mprime (N + 1) := by
    have h := HC (N + 1) (by omega)
    rw [abs_le] at h
    have : Real.log ((N + 1 : ℕ) : ℝ) = L := rfl
    push_cast at h this ⊢; linarith [h.1]
  have H2M : 2 * M ≤ PhiR 1 N := by linarith [PhiR_one_ge_mprime N]
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨N, Real.log 2 / L, div_pos hln2 (by linarith), fun sig hs1 hs2 => ?_⟩
  have hx0 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hhalf : 2⁻¹ ≤ ((N + 1 : ℕ) : ℝ) ^ (-(sig - 1)) := by
    rw [Real.rpow_def_of_pos hx0, ← hLdef,
      show (2⁻¹ : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log two_pos]]
    apply Real.exp_le_exp.2
    have : (sig - 1) * L ≤ Real.log 2 := by
      calc (sig - 1) * L ≤ Real.log 2 / L * L :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = Real.log 2 := div_mul_cancel₀ _ (by linarith)
    linarith
  have hsig := PhiR_sigma_ge sig N hs1
  have hP0 := PhiR_nonneg 1 N
  nlinarith

/-! ## Beyond Rocq: `−ζ'(σ)/ζ(σ) → +∞` as `σ → 1⁺` -/

/-- For real `σ`, `pterm σ k` is the real number `Λ(k+1) (k+1)^{−σ}`. -/
theorem pterm_ofReal (sig : ℝ) (k : ℕ) :
    pterm sig k = ((Λ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig) : ℝ) : ℂ) := by
  rw [pterm, TDLean.Spectral.CDirichlet.cterm_eq, Real.rpow_neg (by positivity)]
  have h := Complex.ofReal_cpow (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity) sig
  push_cast at h ⊢
  rw [← h, one_div]

/-- For `σ > 1`: `Σ_k Λ(k+1)(k+1)^{−σ} = Re(−ζ'(σ)/ζ(σ))`. -/
theorem hasSum_PhiR_term (sig : ℝ) (hs : 1 < sig) :
    HasSum (fun k : ℕ => Λ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-sig))
      (-deriv TDLean.Zeta.zetaSeries (sig : ℂ) / TDLean.Zeta.zetaSeries (sig : ℂ)).re := by
  have h := Complex.hasSum_re (pterm_hasSum_logDeriv (sig : ℂ) (by simpa using hs))
  simpa only [pterm_ofReal, Complex.ofReal_re] using h

/-- **`−ζ'(σ)/ζ(σ) → +∞` as `σ → 1⁺`** (real part; the value is real). -/
theorem neg_logDeriv_zeta_tendsto_atTop :
    Tendsto (fun sig : ℝ =>
      (-deriv TDLean.Zeta.zetaSeries (sig : ℂ) / TDLean.Zeta.zetaSeries (sig : ℂ)).re)
      (𝓝[>] 1) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨N, del, hdel, hM⟩ := PhiR_unbounded M
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + del by linarith)] with sig hsig
  have hS := hasSum_PhiR_term sig hsig.1
  rw [← hS.tsum_eq]
  exact (hM sig hsig.1.le hsig.2.le).trans
    (hS.summable.sum_le_tsum _ fun k _ => mul_nonneg vonMangoldt_nonneg (by positivity))

end TDLean.Spectral.CPhiZetaLower
