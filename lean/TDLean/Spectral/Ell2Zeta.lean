/-
  TDLean.Spectral.Ell2Zeta

  ORACLE: spectral-theory/Ell2Zeta.v

  WHAT IS PROVED. For a diagonal operator `D_a = Dmul a` on the standard basis `e n` of ℓ²:
  `D_a (e n) = a(n) e n` (`diag_e_scal`, `zeta_eigen`), `D_a (e n) ∈ ℓ²` (`Ell2_diag_e`),
  `⟨D_a e n, e n⟩ = a(n)` (`diag_matrix_elt`), and the partial trace
  `diag_trace a N = Σ_{n=1}^{N} ⟨D_a e n, e n⟩` equals `Σ_{n=1}^{N} a(n)` (`diag_trace_eq`).
  With `z s n = n^{−s}` (`z s 0 = 0`): `z s n = exp(−s log n)` (`z_exp`,
  `zeta_is_exp_neg_sH`), `0 ≤ z s n ≤ 1` for `s ≥ 0` (`z_bounds`, `z_abs`, via
  `exp_le1_nonpos`), so `Z_s = D_{z s}` maps ℓ² to ℓ² (`Ell2_zeta`), is symmetric
  (`zeta_selfadjoint`) and has norm `≤ 1` (`zeta_bounded`). The finite traces:
  `diag_trace (z s) N = Σ_{n≤N} n^{−s}` (`zeta_partition`),
  `diag_trace (Λ · z s) N = Σ_{n≤N} Λ(n) n^{−s}` (`vonmangoldt_zeta_trace`); per mode
  `log n = Σ_{d∣n} Λ(d)` (`energy_eq_divisor_sum`), summatorily
  `Σ_{n≤N} log n = Σ_{d≤N} Λ(d)⌊N/d⌋` (`trace_Hlog_eq_chsum`). All 17 Rocq results are
  ported (and the definitions `diag_trace`, `z`, `dzeta`, `dvmzeta`, `Hlog`).

  TRANSCRIPTION. `ip` is the total `Ell2.ip` (membership proofs dropped, so `zeta_selfadjoint`
  needs no hypothesis); `fold_right Rplus 0 (map _ (seq 1 N))` is `∑ n ∈ Icc 1 N, _`;
  `Rpower (INR n) (−s)` is `(n : ℝ) ^ (−s)` (`CoqReals.Rpower_eq_rpow`, `n ≥ 1`); `ln (INR n)`
  is `Real.log n` (both `0` at `n = 0`); `Lam`, `dsum` from `VonMangoldtGlobal`, `chsum` from
  `Chebyshev`.

  MATHLIB / REPOSITORY IDENTIFICATIONS.
  * `Z_s` bundled: `zetaOp s hs := Ell2Operator.DmulL (z s) 1 _ : ℓ² →L[ℝ] ℓ²`, mathlib
    `IsSelfAdjoint` (`zetaOp_isSelfAdjoint`), `‖Z_s‖ ≤ 1` (`zetaOp_norm_le`), `e n` a
    `Module.End.HasEigenvector` with eigenvalue `n^{−s}` (`zetaOp_hasEigenvector`).
  * The analytic limits the Rocq file names but does not prove (its header: "a separate
    analytic step"): for real `s > 1`, `dzeta s N → TDLean.Zeta.zetaSeries s`
    (`dzeta_tendsto`; the trace of `TDLean.Operator.trace_zetaKernel`) and
    `dvmzeta s N → −ζ'(s)/ζ(s)` (`dvmzeta_tendsto`, from `TDLean.Zeta.LS_vonMangoldt_eq`).
  * `energy_eq_divisor_sum` is `ArithmeticFunction.vonMangoldt_sum`
    (`energy_eq_sum_divisors`); its complex form is `TDLean.Zeta.dconv_LamC_zetaC` and
    `TDLean.Operator.numberOp_eq_sum_vonMangoldt`, which already cite this Rocq result.

  FINDINGS. All true. `zeta_partition` and `vonmangoldt_zeta_trace` are finite identities
  ("the trace of a diagonal operator is the sum of its diagonal entries"), not statements
  about `ζ(s)` or `−ζ'/ζ`, despite the section titles; the honest analytic versions are
  `dzeta_tendsto` and `dvmzeta_tendsto` above. Nothing about ζ's zeros. Rocq: classical
  reals + functional extensionality; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2Parseval
import TDLean.Spectral.Chebyshev
import TDLean.Zeta.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TDLean.Spectral.Ell2Zeta

open Filter Topology Finset TDLean.Spectral.Ell2 TDLean.Spectral.Ell2Operator
open TDLean.Spectral.Ell2Basis TDLean.Spectral.Ell2Parseval TDLean.Spectral.VonMangoldtGlobal
open TDLean.Spectral.Chebyshev

/-! ## Diagonal operators on the standard basis -/

/-- ORACLE: spectral-theory/Ell2Zeta.v : diag_e_scal. -/
theorem diag_e_scal (a : ℕ → ℝ) (n m : ℕ) : Dmul a (e n) m = a n * e n m := Dmul_eigen a n m

/-- ORACLE: spectral-theory/Ell2Zeta.v : Ell2_diag_e. -/
theorem Ell2_diag_e (a : ℕ → ℝ) (n : ℕ) : Ell2 (Dmul a (e n)) :=
  Ell2_ext (fun m => (diag_e_scal a n m).symm) (Ell2_scal (a n) (Ell2_e n))

/-- ORACLE: spectral-theory/Ell2Zeta.v : diag_matrix_elt. `⟨D_a e n, e n⟩ = a(n)`. -/
theorem diag_matrix_elt (a : ℕ → ℝ) (n : ℕ) : ip (Dmul a (e n)) (e n) = a n := by
  rw [ip_coord_any, Dmul, e_diag, mul_one]

/-- ORACLE (definition): spectral-theory/Ell2Zeta.v : diag_trace. -/
noncomputable def diag_trace (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, ip (Dmul a (e n)) (e n)

/-- ORACLE: spectral-theory/Ell2Zeta.v : diag_trace_eq. -/
theorem diag_trace_eq (a : ℕ → ℝ) (N : ℕ) : diag_trace a N = ∑ n ∈ Icc 1 N, a n :=
  sum_congr rfl fun n _ => diag_matrix_elt a n

/-! ## Stage 1: the ζ-operator -/

/-- ORACLE (definition): spectral-theory/Ell2Zeta.v : z. `n^{−s}`, and `0` at `n = 0`. -/
noncomputable def z (s : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else (n : ℝ) ^ (-s)

/-- ORACLE: spectral-theory/Ell2Zeta.v : z_exp. -/
theorem z_exp (s : ℝ) (n : ℕ) (hn : 1 ≤ n) : z s n = Real.exp (-s * Real.log n) := by
  rw [z, if_neg (by omega), Real.rpow_def_of_pos (by exact_mod_cast hn), mul_comm]

/-- ORACLE: spectral-theory/Ell2Zeta.v : exp_le1_nonpos. -/
theorem exp_le1_nonpos (x : ℝ) (hx : x ≤ 0) : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 hx

/-- ORACLE: spectral-theory/Ell2Zeta.v : z_bounds. -/
theorem z_bounds (s : ℝ) (n : ℕ) (hs : 0 ≤ s) : 0 ≤ z s n ∧ z s n ≤ 1 := by
  unfold z
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    exact ⟨Real.rpow_nonneg (by linarith) _,
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)⟩

/-- ORACLE: spectral-theory/Ell2Zeta.v : z_abs. -/
theorem z_abs (s : ℝ) (hs : 0 ≤ s) (n : ℕ) : |z s n| ≤ 1 := by
  obtain ⟨h0, h1⟩ := z_bounds s n hs
  rwa [abs_of_nonneg h0]

/-- ORACLE: spectral-theory/Ell2Zeta.v : zeta_eigen. `Z_s e n = n^{−s} e n`. -/
theorem zeta_eigen (s : ℝ) (n m : ℕ) : Dmul (z s) (e n) m = z s n * e n m :=
  diag_e_scal _ n m

/-- ORACLE: spectral-theory/Ell2Zeta.v : Ell2_zeta. -/
theorem Ell2_zeta (s : ℝ) (hs : 0 ≤ s) {f : ℕ → ℝ} (hf : Ell2 f) : Ell2 (Dmul (z s) f) :=
  Dmul_Ell2 (z_abs s hs) hf

/-- ORACLE: spectral-theory/Ell2Zeta.v : zeta_selfadjoint. (The Rocq membership hypotheses
are not needed.) -/
theorem zeta_selfadjoint (s : ℝ) (f g : ℕ → ℝ) : ip (Dmul (z s) f) g = ip f (Dmul (z s) g) :=
  Dmul_selfadjoint _ f g

/-- ORACLE: spectral-theory/Ell2Zeta.v : zeta_bounded. -/
theorem zeta_bounded (s : ℝ) (hs : 0 ≤ s) {f : ℕ → ℝ} (hf : Ell2 f) :
    l2norm (Dmul (z s) f) ≤ 1 * l2norm f :=
  Dmul_bound (z_abs s hs) hf

/-- `Z_s` as a mathlib continuous linear operator on `ℓ²(ℕ, ℝ)`. -/
noncomputable def zetaOp (s : ℝ) (hs : 0 ≤ s) :
    lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  DmulL (z s) 1 (z_abs s hs)

theorem zetaOp_isSelfAdjoint (s : ℝ) (hs : 0 ≤ s) : IsSelfAdjoint (zetaOp s hs) :=
  DmulL_isSelfAdjoint _ _ _

theorem zetaOp_norm_le (s : ℝ) (hs : 0 ≤ s) : ‖zetaOp s hs‖ ≤ 1 := DmulL_opNorm_le _ _ _

theorem zetaOp_hasEigenvector (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    Module.End.HasEigenvector (zetaOp s hs : Module.End ℝ (lp (fun _ : ℕ => ℝ) 2)) (z s n)
      (toL2 (e n) (Ell2_e n)) :=
  DmulL_hasEigenvector _ _ _ n

/-! ## Stage 2: the partition function -/

/-- ORACLE (definition): spectral-theory/Ell2Zeta.v : dzeta. `Σ_{n=1}^{N} n^{−s}`. -/
noncomputable def dzeta (s : ℝ) (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, z s n

/-- ORACLE: spectral-theory/Ell2Zeta.v : zeta_partition. A finite identity. -/
theorem zeta_partition (s : ℝ) (N : ℕ) : diag_trace (z s) N = dzeta s N := diag_trace_eq _ N

/-! ## Stage 3: the von Mangoldt weighted trace -/

/-- ORACLE (definition): spectral-theory/Ell2Zeta.v : dvmzeta. `Σ_{n=1}^{N} Λ(n) n^{−s}`. -/
noncomputable def dvmzeta (s : ℝ) (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, Lam n * z s n

/-- ORACLE: spectral-theory/Ell2Zeta.v : vonmangoldt_zeta_trace. A finite identity. -/
theorem vonmangoldt_zeta_trace (s : ℝ) (N : ℕ) :
    diag_trace (fun n => Lam n * z s n) N = dvmzeta s N := diag_trace_eq _ N

/-! ## Stage 4: `Λ ∗ 1 = log` -/

/-- ORACLE (definition): spectral-theory/Ell2Zeta.v : Hlog. -/
noncomputable def Hlog (n : ℕ) : ℝ := Real.log n

/-- ORACLE: spectral-theory/Ell2Zeta.v : zeta_is_exp_neg_sH. -/
theorem zeta_is_exp_neg_sH (s : ℝ) (n : ℕ) (hn : 1 ≤ n) : z s n = Real.exp (-s * Hlog n) :=
  z_exp s n hn

/-- ORACLE: spectral-theory/Ell2Zeta.v : energy_eq_divisor_sum. `log n = Σ_{d∣n} Λ(d)`.
(Complex form: `TDLean.Zeta.dconv_LamC_zetaC`.) -/
theorem energy_eq_divisor_sum (n : ℕ) (hn : 1 ≤ n) : Hlog n = dsum Lam n :=
  (vonmangoldt_identity n hn).symm

/-- `energy_eq_divisor_sum` is mathlib's `ArithmeticFunction.vonMangoldt_sum`, for every `n`
(at `n = 0` both sides are `0`). -/
theorem energy_eq_sum_divisors (n : ℕ) :
    Hlog n = ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d :=
  ArithmeticFunction.vonMangoldt_sum.symm

/-- ORACLE: spectral-theory/Ell2Zeta.v : trace_Hlog_eq_chsum.
`Σ_{n≤N} log n = Σ_{d≤N} Λ(d)⌊N/d⌋`. -/
theorem trace_Hlog_eq_chsum (N : ℕ) : diag_trace Hlog N = chsum N := by
  rw [diag_trace_eq]; exact order_swap_identity N

/-! ## The analytic limits (absent from Rocq) -/

theorem sum_Icc_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (h0 : f 0 = 0)
    (N : ℕ) : ∑ n ∈ Icc 1 N, f n = ∑ n ∈ range (N + 1), f n := by
  induction N with
  | zero => simp [h0]
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ _ (N + 1)]

/-- `z s n = 1 / n^s` in `ℂ`, for `s ≠ 0` (both sides vanish at `n = 0`). -/
theorem z_ofReal (s : ℝ) (hs : s ≠ 0) (n : ℕ) :
    (z s n : ℂ) = 1 / (n : ℂ) ^ (s : ℂ) := by
  unfold z
  split_ifs with h
  · subst h; rw [Nat.cast_zero, Complex.zero_cpow (by exact_mod_cast hs)]; simp
  · rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg, Complex.cpow_neg,
      Complex.ofReal_natCast, one_div]

theorem tendsto_range_succ {u : ℕ → ℂ} {l : ℂ} (h : HasSum u l) :
    Tendsto (fun N => ∑ n ∈ range (N + 1), u n) atTop (𝓝 l) :=
  h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- For real `s > 1` the partition function converges to `ζ(s)` (`TDLean.Zeta.zetaSeries`). -/
theorem dzeta_tendsto {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N => (dzeta s N : ℂ)) atTop (𝓝 (TDLean.Zeta.zetaSeries s)) := by
  have hs0 : s ≠ 0 := by linarith
  have hsum := (TDLean.Zeta.summable_zetaTerm (s := s) (by simpa using hs)).hasSum
  refine (tendsto_range_succ hsum).congr fun N => ?_
  rw [dzeta, Complex.ofReal_sum, ← sum_Icc_eq_sum_range _ (by simp [hs0]) N]
  exact sum_congr rfl fun n _ => (z_ofReal s hs0 n).symm

/-- For real `s > 1` the von Mangoldt trace converges to `−ζ'(s)/ζ(s)`. -/
theorem dvmzeta_tendsto {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N => (dvmzeta s N : ℂ)) atTop
      (𝓝 (-deriv TDLean.Zeta.zetaSeries s / TDLean.Zeta.zetaSeries s)) := by
  have hs0 : s ≠ 0 := by linarith
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
  have hre : 1 < (s : ℂ).re := by simpa using hs
  rw [← TDLean.Zeta.LS_vonMangoldt_eq hre, TDLean.Zeta.LS_eq_tsum_nat _ hsc]
  have hsumN : Summable fun n : ℕ => TDLean.Zeta.LamC n / (n : ℂ) ^ (s : ℂ) := by
    refine Summable.of_norm ?_
    rw [← PNat.coe_injective.summable_iff (fun n hn => ?_)]
    · exact TDLean.Zeta.summable_norm_LamC hre
    · have : n = 0 := by
        by_contra h; exact hn ⟨⟨n, Nat.pos_of_ne_zero h⟩, rfl⟩
      subst this; simp [TDLean.Zeta.LamC]
  refine (tendsto_range_succ hsumN.hasSum).congr fun N => ?_
  rw [dvmzeta, Complex.ofReal_sum, ← sum_Icc_eq_sum_range _ (by simp [TDLean.Zeta.LamC]) N]
  refine sum_congr rfl fun n _ => ?_
  rw [Complex.ofReal_mul, z_ofReal s hs0, Lam_eq_vonMangoldt, TDLean.Zeta.LamC, mul_one_div]

end TDLean.Spectral.Ell2Zeta
