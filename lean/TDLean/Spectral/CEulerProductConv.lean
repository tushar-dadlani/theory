/-
  TDLean.Spectral.CEulerProductConv

  ORACLE: spectral-theory/CEulerProductConv.v

  WHAT IS PROVED. All 20 Rocq results and the 2 definitions. For `Re s > 1` (Rocq's section
  hypothesis `Hgt`, here an explicit argument), the truncated complex Euler product
  `cEF s N = ∏_{p ≤ N+1} Σ_{k ≤ N} (p^{−s})^k` converges to the Euler–Maclaurin continuation
  `zetaC s` (`cEF_cv`). Route as in Rocq: `cEF` is the sum of `m^{−s}` over the coded numbers
  (`cEF_reindex`, from `CEulerFactorSmooth.Ceuler_reindex_fin`); they include `1, …, N+1`
  (`incl_seq_codes`); the difference from the Dirichlet partial sum is bounded by the real gap
  `zeta_cont σ − Σ_{n ≤ N+1} n^{−σ}` (`cEF_diff_bound`, via `Cmod_Cwsum_incl_diff`), which
  tends to `0` (`gap_cv0`); squeeze with `CDirichlet.zetaC_eq_dirichlet` (`CUn_cv_bound`).
  The list helpers (`Cmod_C0`, `Cwsum_cons`, `Cmod_Cwsum_le`, `Cwsum_remove`, `Cpsum_Cwsum`,
  `IZR_INR_Z2Nat`) and the section facts `Hsig0`, `Hsig1`, `Hsiggt` are ported one by one.

  TRANSCRIPTION. `CUn_cv`/`Un_cv` are `Tendsto … atTop (𝓝 ·)` (`CSeries.CUn_cv_iff`,
  `CoqReals.Un_cv_iff`); `Cmod` is `‖·‖`; `Cwsum`/`Cwprod` are `DirichletLEuler`'s; `Rlsum` is
  `PrimePowerReindex.Rlsum`; `seq 0 (S N)` is `List.range (N+1)`, `seq 1 (S N)` is
  `List.range' 1 (N+1)`; `incl` is `⊆`; `remove` is `RecipSquareBound.remove`; `Cpw`,
  `cterm`, `zetaC`, `zeta_cont`, `diag_trace`, `z`, `primes_upto`, `code`, `gstates`, `fug`
  are the ported ones. Rocq's `zeta_cont sig Hsig0 Hsig1` is `Ell2ZetaCont.zeta_cont sig`.

  BEYOND ROCQ (mathlib / repository identifications). `cEF_eq_prod`: `cEF s N` is the
  `Finset` product `∏_{p ∈ [0, N+1] prime} Σ_{k ≤ N} ((p : ℂ)^{−s})^k` with mathlib's `cpow`;
  `cEF_tendsto_zetaSeries`: it tends to the repository's from-scratch
  `TDLean.Zeta.zetaSeries s = Σ' 1/n^s` for `Re s > 1` (no `H0`, `H1` needed).

  FINDINGS. All true as stated, none vacuous. In `cEF_cv` the hypotheses `0 < Re s` and
  `1 − s ≠ 0` only feed `zetaC`'s signature; both follow from `1 < Re s`. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEulerFactorSmooth
import TDLean.Spectral.CDirichlet
import TDLean.Spectral.EulerProductZeta
import TDLean.Spectral.EulerProductZetaCont
import TDLean.Spectral.PrimeFactorizationExists

namespace TDLean.Spectral.CEulerProductConv

open Complex Finset Filter Topology
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow Cpw_mod)
open TDLean.Spectral.DirichletLEuler (Cwsum Cwprod Cwsum_eq_sum Cwprod_eq_prod)
open TDLean.Spectral.PrimonGas (gstates)
open TDLean.Spectral.PrimeFactorizationN (ZPrime code)
open TDLean.Spectral.EulerReindex (fug)
open TDLean.Spectral.RecipSquareBound (Rlsum Rlsum_eq_sum remove remove_eq_erase)
open TDLean.Spectral.CSeries (Cpsum Cpsum_eq)
open TDLean.Spectral.CDirichlet (cterm)
open TDLean.Spectral.CZeta (zetaC)
open TDLean.Spectral.EulerProductZeta (primes_upto primes_upto_Forall primes_upto_nodup)
open TDLean.Spectral.Ell2Zeta (z diag_trace diag_trace_eq)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont operator_zeta_eq_cont)

/-! ## 0. Complex finite-sum modulus helpers -/

/-- ORACLE: spectral-theory/CEulerProductConv.v : Cmod_C0. -/
theorem Cmod_C0 : ‖(0 : ℂ)‖ = 0 := norm_zero

/-- ORACLE: spectral-theory/CEulerProductConv.v : Cwsum_cons. -/
theorem Cwsum_cons (x : ℂ) (l : List ℂ) : Cwsum (x :: l) = x + Cwsum l := rfl

/-- ORACLE: spectral-theory/CEulerProductConv.v : Cmod_Cwsum_le. -/
theorem Cmod_Cwsum_le (l : List ℂ) : ‖Cwsum l‖ ≤ Rlsum (l.map fun x => ‖x‖) := by
  induction l with
  | nil => simp [Cwsum, Rlsum]
  | cons a l ih =>
    rw [Cwsum_cons, List.map_cons, Rlsum_eq_sum, List.sum_cons, ← Rlsum_eq_sum]
    exact (norm_add_le _ _).trans (by linarith)

/-- ORACLE: spectral-theory/CEulerProductConv.v : Cwsum_remove. -/
theorem Cwsum_remove (g : ℕ → ℂ) (r : ℕ) (l : List ℕ) (hin : r ∈ l) (hnd : l.Nodup) :
    Cwsum (l.map g) = g r + Cwsum ((remove r l).map g) := by
  rw [Cwsum_eq_sum, Cwsum_eq_sum, remove_eq_erase r hnd, List.sum_map_erase g hin]

/-- ORACLE: spectral-theory/CEulerProductConv.v : Cmod_Cwsum_incl_diff.
Over a duplicate-free superset, the modulus of the missing part is at most the real gap of
the moduli. -/
theorem Cmod_Cwsum_incl_diff (g : ℕ → ℂ) (L S : List ℕ) (hL : L.Nodup) (hS : S.Nodup)
    (hincl : S ⊆ L) :
    ‖Cwsum (L.map g) - Cwsum (S.map g)‖
      ≤ Rlsum (L.map fun m => ‖g m‖) - Rlsum (S.map fun m => ‖g m‖) := by
  rw [Cwsum_eq_sum, Cwsum_eq_sum, Rlsum_eq_sum, Rlsum_eq_sum, ← List.sum_toFinset _ hL,
    ← List.sum_toFinset _ hS, ← List.sum_toFinset _ hL, ← List.sum_toFinset _ hS]
  have hsub : S.toFinset ⊆ L.toFinset := fun x hx =>
    List.mem_toFinset.2 (hincl (List.mem_toFinset.1 hx))
  rw [← sum_sdiff hsub, ← sum_sdiff hsub (f := fun m => ‖g m‖), add_sub_cancel_right,
    add_sub_cancel_right]
  exact norm_sum_le _ _

/-- ORACLE: spectral-theory/CEulerProductConv.v : Cpsum_Cwsum. -/
theorem Cpsum_Cwsum (a : ℕ → ℂ) (N : ℕ) : Cpsum a N = Cwsum ((List.range (N + 1)).map a) := by
  rw [Cpsum_eq, Cwsum_eq_sum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- ORACLE: spectral-theory/CEulerProductConv.v : IZR_INR_Z2Nat. -/
theorem IZR_INR_Z2Nat (c : ℤ) (hc : 0 ≤ c) : (c : ℝ) = ((c.toNat : ℕ) : ℝ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hc]

/-- ORACLE: spectral-theory/CEulerProductConv.v : CUn_cv_bound.
A complex-limit sandwich: `‖u n − l‖ ≤ e n → 0` gives `u → l`. -/
theorem CUn_cv_bound (u : ℕ → ℂ) (l : ℂ) (e : ℕ → ℝ) (hb : ∀ n, ‖u n - l‖ ≤ e n)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto u atTop (𝓝 l) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hb he)

/-! ## The `s`-dependent argument -/

section Conv

variable (s : ℂ) (Hgt : 1 < s.re)

include Hgt in
/-- ORACLE: spectral-theory/CEulerProductConv.v : Hsig0. -/
theorem Hsig0 : 0 < s.re := by linarith

include Hgt in
/-- ORACLE: spectral-theory/CEulerProductConv.v : Hsig1. -/
theorem Hsig1 : s.re ≠ 1 := by linarith

include Hgt in
/-- ORACLE: spectral-theory/CEulerProductConv.v : Hsiggt. -/
theorem Hsiggt : 1 < s.re := Hgt

/-- ORACLE (definition): spectral-theory/CEulerProductConv.v : cEF.
The truncated complex Euler product `∏_{p ≤ N+1} Σ_{k ≤ N} (p^{−s})^k`. -/
noncomputable def cEF (N : ℕ) : ℂ :=
  Cwprod ((primes_upto (N + 1)).map fun p : ℤ => ∑ k ∈ range (N + 1), Cpw (p : ℝ) (-s) ^ k)

/-- ORACLE (definition): spectral-theory/CEulerProductConv.v : cg. `m ↦ m^{−s}`. -/
noncomputable def cg (m : ℕ) : ℂ := Cpw (m : ℝ) (-s)

/-- ORACLE: spectral-theory/CEulerProductConv.v : Cmod_cg. -/
theorem Cmod_cg (m : ℕ) (hm : 1 ≤ m) : ‖cg s m‖ = z s.re m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [cg, Cpw_mod, CoqReals.Rpower_eq_rpow hm0, z, if_neg (by omega), Complex.neg_re]

/-- The coded numbers `(code ps ks).toNat`, `ps = primes_upto (N+1)`, `ks ∈ gstates`. -/
def codes (N : ℕ) : List ℕ :=
  (gstates ((primes_upto (N + 1)).map fug) (N + 1)).map fun ks =>
    (code (primes_upto (N + 1)) ks).toNat

/-- ORACLE: spectral-theory/CEulerProductConv.v : cEF_reindex.
The truncated product is the sum of `cg` over the coded numbers. -/
theorem cEF_reindex (N : ℕ) : cEF s N = Cwsum ((codes N).map (cg s)) := by
  rw [cEF, CEulerFactorSmooth.Ceuler_reindex_fin s _ _ (primes_upto_Forall _), codes,
    List.map_map]
  congr 1
  refine List.map_congr_left fun ks _ => ?_
  simp only [Function.comp, cg]
  rw [IZR_INR_Z2Nat _ (by
    have := EulerProductZetaBound.code_pos (primes_upto (N + 1)) ks (primes_upto_Forall _)
    omega)]

/-- ORACLE: spectral-theory/CEulerProductConv.v : incl_seq_codes.
The coded numbers include every `n ∈ [1, N+1]` (factorization existence). -/
theorem incl_seq_codes (N : ℕ) : List.range' 1 (N + 1) ⊆ codes N := by
  intro m hm
  rw [List.mem_range'] at hm
  obtain ⟨i, hi, rfl⟩ := hm
  set ps := primes_upto (N + 1)
  have hpr := primes_upto_Forall (N + 1)
  have hpr2 : ∀ p ∈ ps, (2 : ℤ) ≤ p := fun p hp => by have := (hpr p hp).one_lt; omega
  have hsm : ∀ q, ZPrime q → q ∣ ((1 + i : ℕ) : ℤ) → q ∈ ps := fun q hq hd =>
    EulerProductZeta.small_smooth N (1 + i) (by omega) (by omega) q hq hd
  obtain ⟨ks, hlen, hcode⟩ := PrimeFactorizationExists.code_surj ps hpr
    (primes_upto_nodup _) ((1 + i : ℕ) : ℤ) (by omega) hsm
  refine List.mem_map.2 ⟨ks, ?_, by rw [hcode]; omega⟩
  refine EulerProductZeta.gstates_complete _ _ _ (by rw [List.length_map]; exact hlen.symm)
    fun e he => ?_
  have hpow := EulerProductZeta.entry_pow_le_code ps ks hpr2 hlen e he
  rw [hcode] at hpow
  have h2 : 2 ^ e ≤ 1 + i := by exact_mod_cast hpow
  have := EulerProductZeta.nat_lt_pow2 e
  omega

/-- ORACLE: spectral-theory/CEulerProductConv.v : Cpsum_cterm_seq.
`Σ_{n ≤ N+1} n^{−s}` as a sum over `[1, N+1]`. -/
theorem Cpsum_cterm_seq (N : ℕ) :
    Cpsum (cterm s) N = Cwsum ((List.range' 1 (N + 1)).map (cg s)) := by
  rw [Cpsum_Cwsum, List.range'_eq_map_range, List.map_map]
  congr 2
  funext n
  simp [cterm, cg, CZetaTerm.gC, add_comm]

include Hgt in
/-- ORACLE: spectral-theory/CEulerProductConv.v : cEF_diff_bound.
`‖cEF s N − Σ_{n ≤ N+1} n^{−s}‖ ≤ zeta_cont σ − Σ_{n ≤ N+1} n^{−σ}`, `σ = Re s`. -/
theorem cEF_diff_bound (N : ℕ) :
    ‖cEF s N - Cpsum (cterm s) N‖ ≤ zeta_cont s.re - diag_trace (z s.re) (N + 1) := by
  have hndc : (codes N).Nodup := EulerProductZetaBound.codes_nat_nodup _
    (primes_upto_Forall _) (primes_upto_nodup _) N
  have hposc : ∀ m ∈ codes N, 1 ≤ m :=
    EulerProductZetaBound.codes_nat_pos _ (primes_upto_Forall _) N
  have hposs : ∀ m ∈ List.range' 1 (N + 1), 1 ≤ m := fun m hm => by
    rw [List.mem_range'] at hm; omega
  rw [cEF_reindex, Cpsum_cterm_seq]
  refine (Cmod_Cwsum_incl_diff (cg s) _ _ hndc List.nodup_range' (incl_seq_codes N)).trans ?_
  rw [List.map_congr_left fun m hm => Cmod_cg s m (hposc m hm),
    List.map_congr_left fun m hm => Cmod_cg s m (hposs m hm)]
  have hup := EulerProductZetaCont.recip_s_nodup_bound s.re (Hsig0 s Hgt) (Hsig1 s Hgt) Hgt
    _ hndc hposc
  have hdt : Rlsum ((List.range' 1 (N + 1)).map (z s.re)) = diag_trace (z s.re) (N + 1) := by
    rw [diag_trace_eq, Rlsum_eq_sum, ← List.sum_toFinset _ List.nodup_range']
    rw [TDLean.Spectral.Totient.range'_toFinset]; rfl
  rw [hdt]; linarith

include Hgt in
/-- ORACLE: spectral-theory/CEulerProductConv.v : gap_cv0. The real gap tends to `0`. -/
theorem gap_cv0 :
    Tendsto (fun N => zeta_cont s.re - diag_trace (z s.re) (N + 1)) atTop (𝓝 0) := by
  have h := (operator_zeta_eq_cont s.re Hgt).comp (tendsto_add_atTop_nat 1)
  have := (tendsto_const_nhds (x := zeta_cont s.re)).sub h
  rwa [sub_self] at this

include Hgt in
/-- ORACLE: spectral-theory/CEulerProductConv.v : cEF_cv.
**The truncated complex Euler product converges to `zetaC s`** for `Re s > 1`. -/
theorem cEF_cv (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Tendsto (cEF s) atTop (𝓝 (zetaC s H0 H1)) := by
  have hD := (CSeries.Cseries_cv_iff _ _).1 (CDirichlet.zetaC_eq_dirichlet s H0 H1 Hgt)
  have hD' : Tendsto (fun N => Cpsum (cterm s) N) atTop (𝓝 (zetaC s H0 H1)) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 hD).congr fun N => ?_
    rw [Cpsum_eq]
  refine CUn_cv_bound _ _ (fun N => (zeta_cont s.re - diag_trace (z s.re) (N + 1))
    + ‖Cpsum (cterm s) N - zetaC s H0 H1‖) (fun N => ?_) ?_
  · calc ‖cEF s N - zetaC s H0 H1‖
        = ‖(cEF s N - Cpsum (cterm s) N) + (Cpsum (cterm s) N - zetaC s H0 H1)‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by have := cEF_diff_bound s Hgt N; simp only; linarith)
  · simpa using (gap_cv0 s Hgt).add (tendsto_iff_norm_sub_tendsto_zero.1 hD')

/-! ## Beyond Rocq: mathlib `cpow` and the repository's `ζ` -/

/-- `cEF s N` as a `Finset` product over the primes `≤ N+1`, with mathlib's `cpow`. -/
theorem cEF_eq_prod (N : ℕ) :
    cEF s N = ∏ p ∈ (range (N + 2)).filter Nat.Prime,
      ∑ k ∈ range (N + 1), ((p : ℂ) ^ (-s)) ^ k := by
  rw [cEF, Cwprod_eq_prod, primes_upto, List.map_map,
    ← List.prod_toFinset _ ((List.nodup_range).filter _), List.toFinset_filter,
    List.toFinset_range]
  refine prod_congr (by ext; simp; omega) fun p hp => ?_
  have hp' : p.Prime := (mem_filter.1 hp).2
  have hp0 : (0 : ℝ) < ((p : ℤ) : ℝ) := by exact_mod_cast hp'.pos
  simp only [Function.comp, Cpw_eq_cpow hp0]
  push_cast; rfl

include Hgt in
/-- **The truncated Euler product tends to `ζ(s)`** (`TDLean.Zeta.zetaSeries`) for
`Re s > 1`:
`∏_{p ≤ N+1} Σ_{k ≤ N} (p^{−s})^k → Σ' 1/n^s`. -/
theorem cEF_tendsto_zetaSeries :
    Tendsto (fun N => ∏ p ∈ (range (N + 2)).filter Nat.Prime,
      ∑ k ∈ range (N + 1), ((p : ℂ) ^ (-s)) ^ k) atTop (𝓝 (TDLean.Zeta.zetaSeries s)) := by
  have H0 : 0 < s.re := Hsig0 s Hgt
  have H1 : 1 - s ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [← CZeta.zetaC_eq_zetaSeries s H0 H1 Hgt]
  exact (cEF_cv s Hgt H0 H1).congr fun N => cEF_eq_prod s N

end Conv

end TDLean.Spectral.CEulerProductConv
