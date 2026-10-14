/-
  TDLean.Spectral.CEulerProductZeta

  ORACLE: spectral-theory/CEulerProductZeta.v

  WHAT IS PROVED. All 18 Rocq results. For `Re s > 1` the truncated complex Euler product
  `cEF s N = ∏_{p ≤ N+1} Σ_{k ≤ N} (p^{−s})^k` (`CEulerProductConv.cEF`) satisfies
  `(zeta_cont σ)⁻¹ ² ≤ ‖cEF s N‖` (`cEF_lower`, `σ = Re s`), from the per-factor bound
  `(1 − ‖x‖)² ≤ ‖Σ_{k ≤ N} x^k‖` (`cgeom_lower`) and the real Euler bound
  `Zfactor ≤ zeta_cont σ` (`EulerProductZetaCont.euler_factor_le_zeta_s`); passing to the limit
  (`CEulerProductConv.cEF_cv`) gives `zetaC s ≠ 0` (`zetaC_nonzero`). Helpers: `Cmod_Cpow`,
  `Cmod_Cwprod`, `pow_le1`, `Rprod_nonneg`, `Rprod_map_le`, `Rprod_sq`, `Zfactor_pos`,
  `Rprod_one_minus_inv_Zfactor`, `zeta_cont_ge1`, `CUn_cv_Cmod`, `Cmod_fug`, `fug_lt1` and the
  section facts `Hg0`, `Hg1`, `Hggt`.

  TRANSCRIPTION. `fold_right Rmult 1 (map f l)` is `(l.map f).prod`; `Cmod` is `‖·‖`; `Cpow`
  is `^`; `Csum f (S N)` is `∑ k ∈ range (N+1)`; `CUn_cv`/`Un_cv` are `Tendsto`; Rocq's
  `zeta_cont sig Hg0 Hg1` is `Ell2ZetaCont.zeta_cont sig`; `prime` on `ℤ` is `ZPrime`; Rocq's
  `Rpower` is `CoqReals.Rpower` (`= rpow` for a positive base).

  BEYOND ROCQ.
  * The square is an artifact of the crude bound `(1−t)²`: for `N ≥ 1` the partial geometric
    sum already satisfies `1 − ‖x‖ ≤ ‖Σ_{k ≤ N} x^k‖` (`cgeom_lower_sharp`), whence
    `(zeta_cont σ)⁻¹ ≤ ‖cEF s N‖` (`cEF_lower_sharp`) and the classical
    `1/ζ(σ) ≤ |ζ(s)|` (`zetaC_lower_sharp`, `zetaSeries_lower`).
  * Through `CZeta.zetaC_eq_zetaSeries` and `Ell2ZetaCont.zeta_cont_eq_zetaSeries` the result
    is about the repository's from-scratch Dirichlet series `TDLean.Zeta.zetaSeries`:
    `‖zetaSeries s‖ ≥ (Re zetaSeries σ)⁻¹` and `zetaSeries s ≠ 0` (`zetaSeries_ne_zero'`), an
    Euler-product proof independent of `TDLean.Zeta.zetaSeries_ne_zero`.

  FINDINGS. All true as stated, none vacuous. In `zetaC_nonzero` the hypotheses `0 < Re s`,
  `1 − s ≠ 0` only feed `zetaC`'s signature (both follow from `1 < Re s`). The hypothesis
  `x < 1` of `Rprod_one_minus_inv_Zfactor` is unnecessary in Lean (`0⁻¹ = 0`,
  `Rprod_one_minus_inv_Zfactor'`). The trailer's "nontrivial zeros of the operator zeta lie to
  the left of Re s = 1" means only: no zeros on `Re s > 1`; nothing about `Re s = 1` or the
  strip. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEulerProductConv
import TDLean.Spectral.CZeta

namespace TDLean.Spectral.CEulerProductZeta

open Complex Finset Filter Topology
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow Cpw_mod)
open TDLean.Spectral.DirichletLEuler (Cwprod Cwprod_eq_prod)
open TDLean.Spectral.PrimeFactorizationN (ZPrime)
open TDLean.Spectral.EulerProductR (Zfactor)
open TDLean.Spectral.CZeta (zetaC)
open TDLean.Spectral.CEulerProductConv (cEF cEF_cv)
open TDLean.Spectral.EulerProductZeta (primes_upto primes_upto_Forall primes_upto_nodup)
open TDLean.Spectral.Ell2Zeta (z)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-! ## 0. Complex product modulus and real-product helpers -/

/-- ORACLE: spectral-theory/CEulerProductZeta.v : Cmod_Cpow. -/
theorem Cmod_Cpow (a : ℂ) (k : ℕ) : ‖a ^ k‖ = ‖a‖ ^ k := norm_pow a k

/-- ORACLE: spectral-theory/CEulerProductZeta.v : Cmod_Cwprod. -/
theorem Cmod_Cwprod (l : List ℂ) : ‖Cwprod l‖ = (l.map fun x => ‖x‖).prod := by
  rw [Cwprod_eq_prod]
  induction l with
  | nil => simp
  | cons a l ih => rw [List.prod_cons, norm_mul, ih, List.map_cons, List.prod_cons]

/-- ORACLE: spectral-theory/CEulerProductZeta.v : pow_le1. -/
theorem pow_le1 (t : ℝ) (n : ℕ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ^ n ≤ 1 := pow_le_one₀ h0 h1

/-- ORACLE: spectral-theory/CEulerProductZeta.v : Rprod_nonneg. -/
theorem Rprod_nonneg (f : ℤ → ℝ) (ps : List ℤ) (h : ∀ p ∈ ps, 0 ≤ f p) :
    0 ≤ (ps.map f).prod :=
  List.prod_nonneg fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact h p hp

/-- ORACLE: spectral-theory/CEulerProductZeta.v : Rprod_map_le. -/
theorem Rprod_map_le (f g : ℤ → ℝ) (ps : List ℤ) (h : ∀ p ∈ ps, 0 ≤ f p ∧ f p ≤ g p) :
    (ps.map f).prod ≤ (ps.map g).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    have hp := h p (List.mem_cons_self ..)
    have ht : ∀ q ∈ ps, 0 ≤ f q ∧ f q ≤ g q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact mul_le_mul hp.2 (ih ht) (Rprod_nonneg f ps fun q hq => (ht q hq).1)
      (hp.1.trans hp.2)

/-- ORACLE: spectral-theory/CEulerProductZeta.v : Rprod_sq. -/
theorem Rprod_sq (f : ℤ → ℝ) (ps : List ℤ) :
    (ps.map fun p => f p ^ 2).prod = (ps.map f).prod ^ 2 := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.prod_cons, ih]; ring

/-- ORACLE: spectral-theory/CEulerProductZeta.v : Zfactor_pos. -/
theorem Zfactor_pos (xs : List ℝ) (h : ∀ x ∈ xs, x < 1) : 0 < Zfactor xs := by
  unfold Zfactor
  exact List.prod_pos fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact inv_pos.2 (by linarith [h x hx])

/-- `Rprod_one_minus_inv_Zfactor` with no hypothesis (`0⁻¹ = 0`). -/
theorem Rprod_one_minus_inv_Zfactor' (xs : List ℝ) :
    (xs.map fun x => 1 - x).prod = (Zfactor xs)⁻¹ := by
  unfold Zfactor
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.prod_cons, mul_inv, inv_inv, ih]

/-- ORACLE: spectral-theory/CEulerProductZeta.v : Rprod_one_minus_inv_Zfactor. -/
theorem Rprod_one_minus_inv_Zfactor (xs : List ℝ) (_h : ∀ x ∈ xs, x < 1) :
    (xs.map fun x => 1 - x).prod = (Zfactor xs)⁻¹ :=
  Rprod_one_minus_inv_Zfactor' xs

/-! ## 1. The per-factor geometric lower bound -/

/-- ORACLE: spectral-theory/CEulerProductZeta.v : cgeom_lower.
`(1 − ‖x‖)² ≤ ‖Σ_{k ≤ N} x^k‖` for `‖x‖ < 1`. -/
theorem cgeom_lower (x : ℂ) (N : ℕ) (hx : ‖x‖ < 1) :
    (1 - ‖x‖) ^ 2 ≤ ‖∑ k ∈ range (N + 1), x ^ k‖ := by
  have hx1 : x ≠ 1 := fun h => by rw [h, norm_one] at hx; exact lt_irrefl _ hx
  have hB : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hBpos : 0 < ‖x - 1‖ := norm_pos_iff.2 hB
  set t := ‖x‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg x
  have htn : t ^ (N + 1) ≤ t := by
    rw [pow_succ]; exact mul_le_of_le_one_left ht0 (pow_le_one₀ ht0 hx.le)
  have hA : 1 - t ≤ ‖x ^ (N + 1) - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (x ^ (N + 1))
    rw [norm_one, norm_pow, ← ht, ← norm_neg, neg_sub] at this; linarith
  have hBle : ‖x - 1‖ ≤ 1 + t := by
    have := norm_sub_le x 1; rw [norm_one] at this; linarith
  rw [RootsOfUnity.geom_sum_value x _ hx1, norm_div, le_div_iff₀ hBpos]
  have hm := mul_le_mul_of_nonneg_left hBle (sq_nonneg (1 - t))
  have hc : (1 - t) ^ 2 * (1 + t) ≤ 1 - t := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) (sq_nonneg t)]
  linarith

/-- **Sharper** (`N ≥ 1`): `1 − ‖x‖ ≤ ‖Σ_{k ≤ N} x^k‖`, since `1 − t^{N+1} ≥ 1 − t²`. -/
theorem cgeom_lower_sharp (x : ℂ) (N : ℕ) (hN : 1 ≤ N) (hx : ‖x‖ < 1) :
    1 - ‖x‖ ≤ ‖∑ k ∈ range (N + 1), x ^ k‖ := by
  have hx1 : x ≠ 1 := fun h => by rw [h, norm_one] at hx; exact lt_irrefl _ hx
  have hB : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hBpos : 0 < ‖x - 1‖ := norm_pos_iff.2 hB
  set t := ‖x‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg x
  have htn : t ^ (N + 1) ≤ t ^ 2 := pow_le_pow_of_le_one ht0 hx.le (by omega)
  have hA : 1 - t ^ (N + 1) ≤ ‖x ^ (N + 1) - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (x ^ (N + 1))
    rw [norm_one, norm_pow, ← ht, ← norm_neg, neg_sub] at this; linarith
  have hBle : ‖x - 1‖ ≤ 1 + t := by
    have := norm_sub_le x 1; rw [norm_one] at this; linarith
  rw [RootsOfUnity.geom_sum_value x _ hx1, norm_div, le_div_iff₀ hBpos]
  have hm := mul_le_mul_of_nonneg_left hBle (by linarith : (0 : ℝ) ≤ 1 - t)
  nlinarith

/-! ## 2. Positivity of `zeta_cont` on `σ > 1` -/

/-- ORACLE: spectral-theory/CEulerProductZeta.v : zeta_cont_ge1. -/
theorem zeta_cont_ge1 (sg : ℝ) (_Hs0 : 0 < sg) (_Hs1 : sg ≠ 1) (Hs : 1 < sg) :
    1 ≤ zeta_cont sg := by
  rw [← EulerProductZetaCont.tsum_z_eq_zeta_cont Hs]
  have h1 : z sg 1 = 1 := by simp [z]
  rw [← h1]
  exact ((Ell2ZetaConverge.summable_z_iff sg).2 Hs).le_tsum 1
    fun j _ => EulerProductZetaCont.z_nonneg sg j

/-- ORACLE: spectral-theory/CEulerProductZeta.v : CUn_cv_Cmod. -/
theorem CUn_cv_Cmod (u : ℕ → ℂ) (l : ℂ) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖l‖) := h.norm

/-! ## 3. The modulus lower bound on the truncated Euler product -/

section NonVanish

variable (s : ℂ) (Hgt : 1 < s.re)

include Hgt in
/-- ORACLE: spectral-theory/CEulerProductZeta.v : Hg0. -/
theorem Hg0 : 0 < s.re := by linarith

include Hgt in
/-- ORACLE: spectral-theory/CEulerProductZeta.v : Hg1. -/
theorem Hg1 : s.re ≠ 1 := by linarith

include Hgt in
/-- ORACLE: spectral-theory/CEulerProductZeta.v : Hggt. -/
theorem Hggt : 1 < s.re := Hgt

/-- ORACLE: spectral-theory/CEulerProductZeta.v : Cmod_fug. (All `p`, Rocq's `Rpower`.) -/
theorem Cmod_fug (p : ℤ) : ‖Cpw (p : ℝ) (-s)‖ = CoqReals.Rpower (p : ℝ) (-s.re) := by
  rw [Cpw_mod, Complex.neg_re]

/-- `Cmod_fug` with mathlib's `cpow`/`rpow`, for a positive base. -/
theorem Cmod_fug_rpow (p : ℤ) (hp : 0 < p) : ‖Cpw (p : ℝ) (-s)‖ = (p : ℝ) ^ (-s.re) := by
  rw [Cmod_fug, CoqReals.Rpower_eq_rpow (by exact_mod_cast hp)]

include Hgt in
/-- ORACLE: spectral-theory/CEulerProductZeta.v : fug_lt1. -/
theorem fug_lt1 (p : ℤ) (hp : ZPrime p) : CoqReals.Rpower (p : ℝ) (-s.re) < 1 := by
  rw [CoqReals.Rpower_eq_rpow (by exact_mod_cast hp.2)]
  exact (EulerProductZetaCont.fug_lt1_s s.re p (Hg0 s Hgt) hp).2

/-- The modulus of the truncated product, factor by factor. -/
theorem norm_cEF (N : ℕ) : ‖cEF s N‖ = ((primes_upto (N + 1)).map fun p : ℤ =>
    ‖∑ k ∈ range (N + 1), Cpw (p : ℝ) (-s) ^ k‖).prod := by
  rw [cEF, Cmod_Cwprod, List.map_map]; rfl

include Hgt in
/-- `0 ≤ p^{−σ} < 1` and `‖p^{−s}‖ = p^{−σ}` on the primes `≤ N+1`. -/
theorem fug_facts (N : ℕ) (p : ℤ) (hp : p ∈ primes_upto (N + 1)) :
    ‖Cpw (p : ℝ) (-s)‖ = (p : ℝ) ^ (-s.re) ∧ 0 ≤ (p : ℝ) ^ (-s.re) ∧ (p : ℝ) ^ (-s.re) < 1 :=
  ⟨Cmod_fug_rpow s p (primes_upto_Forall _ p hp).2,
    EulerProductZetaCont.fug_lt1_s s.re p (Hg0 s Hgt) (primes_upto_Forall _ p hp)⟩

include Hgt in
/-- `(zeta_cont σ)⁻¹ ≤ ∏_{p ≤ N+1} (1 − p^{−σ})`, and the right side is `> 0`. -/
theorem inv_zeta_cont_le_prod (N : ℕ) :
    (zeta_cont s.re)⁻¹ ≤ ((primes_upto (N + 1)).map fun p : ℤ => 1 - (p : ℝ) ^ (-s.re)).prod
    ∧ 0 < Zfactor ((primes_upto (N + 1)).map fun p : ℤ => (p : ℝ) ^ (-s.re)) := by
  set ps := primes_upto (N + 1)
  have hlt : ∀ x ∈ ps.map (fun p : ℤ => (p : ℝ) ^ (-s.re)), x < 1 := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact (fug_facts s Hgt N p hp).2.2
  have hZpos := Zfactor_pos _ hlt
  have hZle := EulerProductZetaCont.euler_factor_le_zeta_s s.re (Hg0 s Hgt) (Hg1 s Hgt) Hgt ps
    (primes_upto_Forall _) (primes_upto_nodup _)
  refine ⟨?_, hZpos⟩
  have he : (ps.map fun p : ℤ => 1 - (p : ℝ) ^ (-s.re))
      = (ps.map fun p : ℤ => (p : ℝ) ^ (-s.re)).map (fun x => 1 - x) := by
    rw [List.map_map]; rfl
  rw [he, Rprod_one_minus_inv_Zfactor _ hlt]
  exact inv_anti₀ hZpos hZle

include Hgt in
/-- ORACLE: spectral-theory/CEulerProductZeta.v : cEF_lower.
`(zeta_cont σ)⁻¹ ² ≤ ‖cEF s N‖` for every `N`. -/
theorem cEF_lower (N : ℕ) : (zeta_cont s.re)⁻¹ ^ 2 ≤ ‖cEF s N‖ := by
  have hzc : 0 < zeta_cont s.re := by
    linarith [zeta_cont_ge1 s.re (Hg0 s Hgt) (Hg1 s Hgt) Hgt]
  obtain ⟨hle, -⟩ := inv_zeta_cont_le_prod s Hgt N
  rw [norm_cEF]
  refine le_trans ?_ (Rprod_map_le (fun p : ℤ => (1 - (p : ℝ) ^ (-s.re)) ^ 2) _ _
    fun p hp => ⟨sq_nonneg _, ?_⟩)
  · rw [Rprod_sq]
    exact pow_le_pow_left₀ (inv_nonneg.2 hzc.le) hle 2
  · obtain ⟨h1, -, h3⟩ := fug_facts s Hgt N p hp
    beta_reduce; rw [← h1]; exact cgeom_lower _ N (h1 ▸ h3)

include Hgt in
/-- **Sharper** (`N ≥ 1`): `(zeta_cont σ)⁻¹ ≤ ‖cEF s N‖`. -/
theorem cEF_lower_sharp (N : ℕ) (hN : 1 ≤ N) : (zeta_cont s.re)⁻¹ ≤ ‖cEF s N‖ := by
  obtain ⟨hle, -⟩ := inv_zeta_cont_le_prod s Hgt N
  rw [norm_cEF]
  refine hle.trans (Rprod_map_le (fun p : ℤ => 1 - (p : ℝ) ^ (-s.re)) _ _
    fun p hp => ⟨?_, ?_⟩)
  · linarith [(fug_facts s Hgt N p hp).2.2]
  · obtain ⟨h1, -, h3⟩ := fug_facts s Hgt N p hp
    beta_reduce; rw [← h1]; exact cgeom_lower_sharp _ N hN (h1 ▸ h3)

/-! ## 4. `zetaC s ≠ 0` for `Re s > 1` -/

include Hgt in
/-- The Rocq proof's intermediate bound: `(zeta_cont σ)⁻¹ ² ≤ ‖zetaC s‖`. -/
theorem zetaC_lower (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    (zeta_cont s.re)⁻¹ ^ 2 ≤ ‖zetaC s H0 H1‖ :=
  ge_of_tendsto (CUn_cv_Cmod _ _ (cEF_cv s Hgt H0 H1))
    (Eventually.of_forall fun N => cEF_lower s Hgt N)

include Hgt in
/-- **Sharp form** `1/ζ(σ) ≤ |ζ(s)|`: `(zeta_cont σ)⁻¹ ≤ ‖zetaC s‖`. -/
theorem zetaC_lower_sharp (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    (zeta_cont s.re)⁻¹ ≤ ‖zetaC s H0 H1‖ :=
  ge_of_tendsto (CUn_cv_Cmod _ _ (cEF_cv s Hgt H0 H1))
    ((eventually_ge_atTop 1).mono fun N hN => cEF_lower_sharp s Hgt N hN)

include Hgt in
/-- ORACLE: spectral-theory/CEulerProductZeta.v : zetaC_nonzero.
**`zetaC s ≠ 0` for `Re s > 1`.** -/
theorem zetaC_nonzero (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) : zetaC s H0 H1 ≠ 0 := by
  have hzc : 0 < zeta_cont s.re := by
    linarith [zeta_cont_ge1 s.re (Hg0 s Hgt) (Hg1 s Hgt) Hgt]
  have hpos : 0 < (zeta_cont s.re)⁻¹ ^ 2 := pow_pos (inv_pos.2 hzc) 2
  intro hc
  have := zetaC_lower s Hgt H0 H1
  rw [hc, norm_zero] at this
  linarith

include Hgt in
/-- In terms of the repository's Dirichlet series: `(Re ζ(σ))⁻¹ ≤ ‖ζ(s)‖` for `Re s > 1`,
`ζ = TDLean.Zeta.zetaSeries`. -/
theorem zetaSeries_lower :
    ((TDLean.Zeta.zetaSeries (s.re : ℂ)).re)⁻¹ ≤ ‖TDLean.Zeta.zetaSeries s‖ := by
  have H0 : 0 < s.re := Hg0 s Hgt
  have H1 : 1 - s ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [← Ell2ZetaCont.zeta_cont_eq_zetaSeries Hgt, ← CZeta.zetaC_eq_zetaSeries s H0 H1 Hgt]
  exact zetaC_lower_sharp s Hgt H0 H1

include Hgt in
/-- `ζ(s) ≠ 0` for `Re s > 1` (`TDLean.Zeta.zetaSeries`), by the Euler-product route. -/
theorem zetaSeries_ne_zero' : TDLean.Zeta.zetaSeries s ≠ 0 := by
  have H0 : 0 < s.re := Hg0 s Hgt
  have H1 : 1 - s ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [← CZeta.zetaC_eq_zetaSeries s H0 H1 Hgt]
  exact zetaC_nonzero s Hgt H0 H1

end NonVanish

end TDLean.Spectral.CEulerProductZeta
