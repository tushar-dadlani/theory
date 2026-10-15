/-
  TDLean.Spectral.CTwistedSmooth

  ORACLE: spectral-theory/CTwistedSmooth.v

  WHAT IS PROVED. All nine Rocq results and the definition `cLF`. For `χ = dchar p g a`
  (`p` prime, `g` a primitive root) and `Re s > 1`, the truncated twisted Euler product
  `cLF N = ∏_{q ≤ N+1 prime} Σ_{k ≤ N} (χ(q) q^{−s})^k` converges to any limit `Lval` of the
  Dirichlet series `Σ χ(n) n^{−s}` (`cLF_cv`). Route as in Rocq (the twist of
  `CEulerProductConv`): `cLF` is the sum of `χ(m) m^{−s}` over the coded numbers
  (`cLF_reindex`, from `CEulerReindexGen.Ceuler_reindex_gen`), they contain `1, …, N+1`
  (`CEulerProductConv.incl_seq_codes`), the difference from the partial sum is bounded by the
  real gap `zeta_cont σ − Σ_{n ≤ N+1} n^{−σ}` (`cLF_diff_bound`, via the majorant form
  `Cmod_Cwsum_incl_diff_maj`), which tends to `0` (`gapL_cv0`). `HsA0`, `HsA1`, `HsAgt`,
  `Cpsum_Lterm_seq` are ported one by one.

  TRANSCRIPTION. As in `CEulerProductConv`: `Cwsum`/`Cwprod` (`DirichletLEuler`), `Rlsum`
  (`RecipSquareBound`), `Csum f K = Σ_{k < K}`, `Cpow` is `^`, `incl` is `⊆`,
  `prime (Z.of_nat p)` is `p.Prime`, `zeta_cont σ Hσ0 Hσ1` is `Ell2ZetaCont.zeta_cont σ`;
  `Fchi`, `Gchi`, `Lterm` are the ported ones (with mathlib `cpow`, equal to Rocq's `Cpw` forms
  by `CTwistedCoeff.Fchi_eq_coq`, `Gchi_eq_coq`); the code list is `CEulerProductConv.codes`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `cLF_tendsto_LC`: the honest unconditional form, `cLF → L(s, χ) = CLSeries.LC p g a s`
    (Rocq's `cLF_cv` assumes the series converges; it always does, `CLSeries.L_is_series`).
  * `cLF_eq_prod`, `euler_product_dcharMC`: with `χ = dcharMC … : DirichletCharacter ℂ p`,
    `∏_{q < N+2 prime} Σ_{k ≤ N} (χ(q) q^{−s})^k → Σ'_n χ(n)/n^s` (Euler product of `L(s, χ)`).

  FINDINGS. All true as stated, none vacuous. `cLF_cv`'s hypothesis `Cseries_cv Lterm Lval` is
  always satisfiable (`Lval = LC`), so the theorem is the Euler product of `L(s, χ)`.
  `Cmod_Cwsum_incl_diff_maj` is correct as the Rocq header explains (the equality form of
  `CEulerProductConv.Cmod_Cwsum_incl_diff` is not available for the twist). `p` prime and `g` a
  primitive root are used only for complete multiplicativity of `χ` in `cLF_reindex`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLSeries
import TDLean.Spectral.CEulerReindexGen
import TDLean.Spectral.CEulerProductConv

namespace TDLean.Spectral.CTwistedSmooth

open Complex Finset Filter Topology
open TDLean.Spectral.DirichletLEuler (Cwsum Cwprod Cwsum_eq_sum Cwprod_eq_prod)
open TDLean.Spectral.PrimonGas (gstates)
open TDLean.Spectral.PrimeFactorizationN (ZPrime code)
open TDLean.Spectral.EulerReindex (fug)
open TDLean.Spectral.RecipSquareBound (Rlsum Rlsum_eq_sum)
open TDLean.Spectral.CSeries (Cpsum Cpsum_eq Cseries_cv)
open TDLean.Spectral.EulerProductZeta (primes_upto primes_upto_Forall primes_upto_nodup)
open TDLean.Spectral.Ell2Zeta (z diag_trace diag_trace_eq)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)
open TDLean.Spectral.CTwistedCoeff (Gchi Fchi)
open TDLean.Spectral.CLSeries (Lterm LC)
open TDLean.Spectral.CEulerProductConv (codes)

/-- ORACLE: spectral-theory/CTwistedSmooth.v : Cmod_Cwsum_incl_diff_maj.
Over a duplicate-free superset, the missing part is bounded by the gap of any majorant. -/
theorem Cmod_Cwsum_incl_diff_maj (g : ℕ → ℂ) (h : ℕ → ℝ) (L S : List ℕ)
    (hmaj : ∀ m ∈ L, ‖g m‖ ≤ h m) (hL : L.Nodup) (hS : S.Nodup) (hincl : S ⊆ L) :
    ‖Cwsum (L.map g) - Cwsum (S.map g)‖ ≤ Rlsum (L.map h) - Rlsum (S.map h) := by
  rw [Cwsum_eq_sum, Cwsum_eq_sum, Rlsum_eq_sum, Rlsum_eq_sum, ← List.sum_toFinset _ hL,
    ← List.sum_toFinset _ hS, ← List.sum_toFinset _ hL, ← List.sum_toFinset _ hS]
  have hsub : S.toFinset ⊆ L.toFinset := fun x hx =>
    List.mem_toFinset.2 (hincl (List.mem_toFinset.1 hx))
  rw [← sum_sdiff hsub, ← sum_sdiff hsub (f := h), add_sub_cancel_right, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => hmaj m ?_)
  exact List.mem_toFinset.1 (mem_sdiff.1 hm).1

section TwSmooth

variable {p g : ℕ} (a : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
  (hord : ZmodOrder.ord p g = p - 1) (s : ℂ) (Hgt : 1 < s.re)

include Hgt in
/-- ORACLE: spectral-theory/CTwistedSmooth.v : HsA0. -/
theorem HsA0 : 0 < s.re := by linarith

include Hgt in
/-- ORACLE: spectral-theory/CTwistedSmooth.v : HsA1. -/
theorem HsA1 : s.re ≠ 1 := by linarith

include Hgt in
/-- ORACLE: spectral-theory/CTwistedSmooth.v : HsAgt. -/
theorem HsAgt : 1 < s.re := Hgt

variable (p g) in
/-- ORACLE: spectral-theory/CTwistedSmooth.v : cLF.
The truncated twisted Euler product `∏_{q ≤ N+1 prime} Σ_{k ≤ N} (χ(q) q^{−s})^k`. -/
noncomputable def cLF (N : ℕ) : ℂ :=
  Cwprod ((primes_upto (N + 1)).map fun q => ∑ k ∈ range (N + 1), Fchi p g a s q ^ k)

include hp hg hord in
/-- ORACLE: spectral-theory/CTwistedSmooth.v : cLF_reindex.
The truncated product is the sum of `χ(m) m^{−s}` over the coded numbers. -/
theorem cLF_reindex (N : ℕ) : cLF p g a s N = Cwsum ((codes N).map (Gchi p g a s)) := by
  rw [cLF, CEulerReindexGen.Ceuler_reindex_gen (Fchi p g a s)
    (CTwistedCoeff.Fchi_1 a s hp hg hord) (CTwistedCoeff.Fchi_mul a s hp hg hord)
    _ _ (primes_upto_Forall _), codes, List.map_map]
  congr 1
  refine List.map_congr_left fun ks _ => ?_
  have hc : 0 ≤ code (primes_upto (N + 1)) ks := by
    have := EulerProductZetaBound.code_pos (primes_upto (N + 1)) ks (primes_upto_Forall _)
    omega
  simp only [Function.comp]
  rw [← CTwistedCoeff.Fchi_nat, Int.toNat_of_nonneg hc]

variable (p g) in
/-- ORACLE: spectral-theory/CTwistedSmooth.v : Cpsum_Lterm_seq. -/
theorem Cpsum_Lterm_seq (N : ℕ) :
    Cpsum (Lterm p g a s) N = Cwsum ((List.range' 1 (N + 1)).map (Gchi p g a s)) := by
  rw [CEulerProductConv.Cpsum_Cwsum, List.range'_eq_map_range, List.map_map]
  congr 2
  funext n
  simp [Lterm, add_comm]

include hp hg hord Hgt in
/-- ORACLE: spectral-theory/CTwistedSmooth.v : cLF_diff_bound.
`‖cLF N − Σ_{n ≤ N+1} χ(n) n^{−s}‖ ≤ zeta_cont σ − Σ_{n ≤ N+1} n^{−σ}`, `σ = Re s`. -/
theorem cLF_diff_bound (N : ℕ) :
    ‖cLF p g a s N - Cpsum (Lterm p g a s) N‖ ≤ zeta_cont s.re - diag_trace (z s.re) (N + 1) := by
  have hndc : (codes N).Nodup := EulerProductZetaBound.codes_nat_nodup _
    (primes_upto_Forall _) (primes_upto_nodup _) N
  have hposc : ∀ m ∈ codes N, 1 ≤ m :=
    EulerProductZetaBound.codes_nat_pos _ (primes_upto_Forall _) N
  rw [cLF_reindex a hp hg hord, Cpsum_Lterm_seq]
  refine (Cmod_Cwsum_incl_diff_maj (Gchi p g a s) (z s.re) _ _
    (fun m _ => CTwistedCoeff.Gchi_mod_le a s m) hndc List.nodup_range'
    (CEulerProductConv.incl_seq_codes N)).trans ?_
  have hup := EulerProductZetaCont.recip_s_nodup_bound s.re (HsA0 s Hgt) (HsA1 s Hgt) Hgt
    _ hndc hposc
  have hdt : Rlsum ((List.range' 1 (N + 1)).map (z s.re)) = diag_trace (z s.re) (N + 1) := by
    rw [diag_trace_eq, Rlsum_eq_sum, ← List.sum_toFinset _ List.nodup_range']
    rw [TDLean.Spectral.Totient.range'_toFinset]; rfl
  rw [hdt]; linarith

include Hgt in
/-- ORACLE: spectral-theory/CTwistedSmooth.v : gapL_cv0. The real gap tends to `0`. -/
theorem gapL_cv0 :
    Tendsto (fun N => zeta_cont s.re - diag_trace (z s.re) (N + 1)) atTop (𝓝 0) :=
  CEulerProductConv.gap_cv0 s Hgt

include hp hg hord Hgt in
/-- ORACLE: spectral-theory/CTwistedSmooth.v : cLF_cv.
The truncated twisted Euler product converges to the sum of the `L`-series. -/
theorem cLF_cv (Lval : ℂ) (HL : Cseries_cv (Lterm p g a s) Lval) :
    Tendsto (cLF p g a s) atTop (𝓝 Lval) := by
  have hD := (CSeries.Cseries_cv_iff _ _).1 HL
  have hD' : Tendsto (fun N => Cpsum (Lterm p g a s) N) atTop (𝓝 Lval) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 hD).congr fun N => ?_
    rw [Cpsum_eq]
  refine CEulerProductConv.CUn_cv_bound _ _ (fun N => (zeta_cont s.re
    - diag_trace (z s.re) (N + 1)) + ‖Cpsum (Lterm p g a s) N - Lval‖) (fun N => ?_) ?_
  · calc ‖cLF p g a s N - Lval‖
        = ‖(cLF p g a s N - Cpsum (Lterm p g a s) N) + (Cpsum (Lterm p g a s) N - Lval)‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by
          have := cLF_diff_bound a hp hg hord s Hgt N; simp only; linarith)
  · simpa using (gapL_cv0 s Hgt).add (tendsto_iff_norm_sub_tendsto_zero.1 hD')

/-! ## Beyond Rocq -/

include hp hg hord Hgt in
/-- **`cLF → L(s, χ)`** unconditionally (`CLSeries.LC`), for `Re s > 1`. -/
theorem cLF_tendsto_LC : Tendsto (cLF p g a s) atTop (𝓝 (LC p g a s)) :=
  cLF_cv a hp hg hord s Hgt _ (CLSeries.L_is_series_coq p g a s Hgt)

/-- `cLF` as a `Finset` product over the primes `≤ N+1`, with the mathlib character. -/
theorem cLF_eq_prod (N : ℕ) :
    cLF p g a s N = ∏ q ∈ (range (N + 2)).filter Nat.Prime,
      ∑ k ∈ range (N + 1), (DirichletModP.dcharMC p g hp hg hord a q * (q : ℂ) ^ (-s)) ^ k := by
  rw [cLF, Cwprod_eq_prod, primes_upto, List.map_map,
    ← List.prod_toFinset _ ((List.nodup_range).filter _), List.toFinset_filter,
    List.toFinset_range]
  refine prod_congr (by ext; simp; omega) fun q _ => ?_
  simp only [Function.comp, Fchi, Int.toNat_natCast, DirichletModP.dchar_eq_dcharMC p g hp hg hord]
  push_cast; rfl

include Hgt in
/-- **The Euler product of `L(s, χ)`** for a mathlib Dirichlet character `χ = dcharMC` mod a
prime `p`: `∏_{q < N+2 prime} Σ_{k ≤ N} (χ(q) q^{−s})^k → Σ'_n χ(n)/n^s`, `Re s > 1`. -/
theorem euler_product_dcharMC :
    Tendsto (fun N => ∏ q ∈ (range (N + 2)).filter Nat.Prime,
      ∑ k ∈ range (N + 1), (DirichletModP.dcharMC p g hp hg hord a q * (q : ℂ) ^ (-s)) ^ k)
      atTop (𝓝 (∑' n : ℕ, DirichletModP.dcharMC p g hp hg hord a n / (n : ℂ) ^ s)) := by
  rw [← CLSeries.LC_eq_tsum_dcharMC p g a s hp hg hord Hgt]
  exact (cLF_tendsto_LC a hp hg hord s Hgt).congr fun N => cLF_eq_prod a hp hg hord s N

end TwSmooth

end TDLean.Spectral.CTwistedSmooth
