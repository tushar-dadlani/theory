/-
  TDLean.Spectral.CTwistedEuler

  ORACLE: spectral-theory/CTwistedEuler.v

  WHAT IS PROVED. All 19 Rocq results and the three definitions. For `χ = dchar p g a`
  (`p` prime, `g` a primitive root) and `Re s > 1`, the analytic Euler product
  `LF N = ∏_{q ≤ N+1 prime} (1 − χ(q) q^{−s})^{−1}` converges to any limit `Lval` of the
  Dirichlet series `Σ χ(n) n^{−s}` (`dirichlet_L_euler_product`). Route as in Rocq (the twist of
  `CEulerProductFull`): compare with the truncated product `CTwistedSmooth.cLF` (`cLF_eq`); the
  only place the coefficient is opened is `Fchi_q0` (`‖χ(q) q^{−s}‖ ≤ 2^{−σ}`); then the
  per-factor estimates `tden_low` … `tfactor_diff_le`, the telescoping bound `LF_cLF_diff`,
  `LF_cLF_maj ≤ M² (N+2) q^{N+1}` and `tmaj_cv0`. The constants `q0`, `M`, `q` are literally
  those of `CEulerProductFull` (Rocq: "verbatim from Section Full"), so `tq0_pos` … `tq_lt1`
  are `CEulerProductFull.q0_pos` … `q_lt1`.

  TRANSCRIPTION. `Un_cv`/`CUn_cv` are `Tendsto … atTop (𝓝 ·)`; `Cmod` is `‖·‖`; `Cinv` is `⁻¹`;
  `Csum f (S N)` is `Σ_{k ∈ range (N+1)}`; `Cpow` is `^`; `Cwprod`, `primes_upto` are the
  ported ones; `INR (S (S N))` is `((N + 2 : ℕ) : ℝ)`. Section hypotheses are explicit
  arguments of the lemmas that use them.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `LF_tendsto_LC`: unconditionally `LF → L(s, χ) = CLSeries.LC p g a s`.
  * `LF_eq_prod`, `euler_product_inv_dcharMC`: with `χ = dcharMC : DirichletCharacter ℂ p`,
    `∏_{q < N+2 prime} (1 − χ(q) q^{−s})⁻¹ → Σ'_n χ(n)/n^s`;
    `euler_product_dirichletCharacter`: the same for **every** `χ : DirichletCharacter ℂ p`.
  * `LC_ne_zero`, `tsum_dirichletCharacter_ne_zero`: **`L(s, χ) ≠ 0` for `Re s > 1`**, the
    statement the Rocq file's closing NOTE leaves out. Not through the infinite product but
    through the Dirichlet product with `Σ μ(n) χ(n) n^{−s}` (`LC_mul_moebius`: that product is
    `1`, by complete multiplicativity of `χ(n) n^{−s}` and `Σ_{d ∣ n} μ(d) = [n = 1]`).

  FINDINGS. All true as stated, none vacuous. `dirichlet_L_euler_product`'s hypothesis
  `Cseries_cv Lterm Lval` is always satisfiable (`Lval = LC`, `CLSeries.L_is_series_coq`), so
  the theorem is the Euler product of `L(s, χ)`. `p` prime and `g` a primitive root are used
  only through `CTwistedSmooth.cLF_cv`; the per-factor estimates hold for every `p, g, a`
  (`‖dchar‖ ≤ 1`). `Un_cv_ext_loc` is generic. The NOTE's claim that `L ≠ 0` needs
  infinite-product machinery is not so: see `LC_ne_zero`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CTwistedSmooth
import TDLean.Spectral.CEulerProductFull
import TDLean.Spectral.CDirichletProduct
import TDLean.Spectral.PrimitiveRoot

namespace TDLean.Spectral.CTwistedEuler

open Complex Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open TDLean.Spectral.DirichletLEuler (Cwprod Cwprod_eq_prod)
open TDLean.Spectral.EulerProductZeta (primes_upto)
open TDLean.Spectral.CSeries (Cseries_cv)
open TDLean.Spectral.CTwistedCoeff (Gchi Fchi)
open TDLean.Spectral.CLSeries (Lterm LC)
open TDLean.Spectral.CTwistedSmooth (cLF)
open TDLean.Spectral.CEulerProductFull (q0 M q)
open TDLean.Spectral.CoqReals (Rpower_eq_rpow)

/-- ORACLE: spectral-theory/CTwistedEuler.v : Un_cv_ext_loc. -/
theorem Un_cv_ext_loc (u v : ℕ → ℝ) (l : ℝ) (He : ∀ n, u n = v n)
    (Hu : Tendsto u atTop (𝓝 l)) : Tendsto v atTop (𝓝 l) :=
  Hu.congr He

section TwFull

variable (p g a : ℕ) (s : ℂ)

/-- ORACLE: spectral-theory/CTwistedEuler.v : efchi. The factor `(1 − χ(q) q^{−s})⁻¹`. -/
noncomputable def efchi (q : ℤ) : ℂ := (1 - Fchi p g a s q)⁻¹

/-- ORACLE: spectral-theory/CTwistedEuler.v : cfchi. Its truncation `Σ_{k ≤ N} (χ(q) q^{−s})^k`. -/
noncomputable def cfchi (N : ℕ) (q : ℤ) : ℂ := ∑ k ∈ range (N + 1), Fchi p g a s q ^ k

/-- ORACLE: spectral-theory/CTwistedEuler.v : LF.
The partial Euler product `∏_{q ≤ N+1 prime} (1 − χ(q) q^{−s})⁻¹`. -/
noncomputable def LF (N : ℕ) : ℂ := Cwprod ((primes_upto (N + 1)).map (efchi p g a s))

/-- ORACLE: spectral-theory/CTwistedEuler.v : tq0_pos. -/
theorem tq0_pos : 0 < q0 s := CEulerProductFull.q0_pos s

variable {s} (Hgt : 1 < s.re)

include Hgt

/-- ORACLE: spectral-theory/CTwistedEuler.v : tq0_half. -/
theorem tq0_half : q0 s < 2⁻¹ := CEulerProductFull.q0_half Hgt

/-- ORACLE: spectral-theory/CTwistedEuler.v : tMpos. -/
theorem tMpos : 0 < M s := CEulerProductFull.Mpos Hgt

/-- ORACLE: spectral-theory/CTwistedEuler.v : tM_def. -/
theorem tM_def : M s * (1 - q0 s) = 1 := CEulerProductFull.M_def Hgt

/-- ORACLE: spectral-theory/CTwistedEuler.v : tM_ge1. -/
theorem tM_ge1 : 1 ≤ M s := CEulerProductFull.M_ge1 Hgt

/-- ORACLE: spectral-theory/CTwistedEuler.v : tq_pos. -/
theorem tq_pos : 0 < q s := CEulerProductFull.q_pos Hgt

/-- ORACLE: spectral-theory/CTwistedEuler.v : tq_lt1. -/
theorem tq_lt1 : q s < 1 := CEulerProductFull.q_lt1 Hgt

/-- ORACLE: spectral-theory/CTwistedEuler.v : Fchi_q0.
`‖χ(q) q^{−s}‖ ≤ 2^{−Re s}` for `q ≥ 2` (no hypothesis on `p`, `g`). -/
theorem Fchi_q0 (q1 : ℤ) (Hq1 : 2 ≤ (q1 : ℝ)) : ‖Fchi p g a s q1‖ ≤ q0 s := by
  rw [q0, Rpower_eq_rpow two_pos]
  exact CTwistedCoeff.Fchi_mod_q0 a s (by linarith) q1 Hq1

/-- ORACLE: spectral-theory/CTwistedEuler.v : tden_low. -/
theorem tden_low (q1 : ℤ) (Hq1 : 2 ≤ (q1 : ℝ)) : 1 - q0 s ≤ ‖1 - Fchi p g a s q1‖ := by
  have HD := norm_sub_norm_le (1 : ℂ) (Fchi p g a s q1)
  rw [norm_one] at HD
  linarith [Fchi_q0 p g a Hgt q1 Hq1]

/-- ORACLE: spectral-theory/CTwistedEuler.v : tden_ne0. -/
theorem tden_ne0 (q1 : ℤ) (Hq1 : 2 ≤ (q1 : ℝ)) : 1 - Fchi p g a s q1 ≠ 0 := by
  intro He
  have Hl := tden_low p g a Hgt q1 Hq1
  rw [He, norm_zero] at Hl
  linarith [tq0_half Hgt]

/-- ORACLE: spectral-theory/CTwistedEuler.v : tefac_mod_le. -/
theorem tefac_mod_le (q1 : ℤ) (Hq1 : 2 ≤ (q1 : ℝ)) : ‖efchi p g a s q1‖ ≤ M s := by
  rw [efchi, norm_inv, M]
  exact inv_anti₀ (by linarith [tq0_half Hgt]) (tden_low p g a Hgt q1 Hq1)

/-- ORACLE: spectral-theory/CTwistedEuler.v : tcfac_mod_le. -/
theorem tcfac_mod_le (N : ℕ) (q1 : ℤ) (Hq1 : 2 ≤ (q1 : ℝ)) : ‖cfchi p g a s N q1‖ ≤ M s := by
  set t := ‖Fchi p g a s q1‖ with ht
  have Ht0 : 0 ≤ t := norm_nonneg _
  have Htq : t ≤ q0 s := Fchi_q0 p g a Hgt q1 Hq1
  have Hh := tq0_half Hgt
  have h1 : ‖cfchi p g a s N q1‖ ≤ ∑ k ∈ range (N + 1), t ^ k := by
    rw [cfchi]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_pow, ht]
  have h2 : (∑ k ∈ range (N + 1), t ^ k) * (1 - t) = 1 - t ^ (N + 1) := geom_sum_mul_neg t _
  have h3 : ∑ k ∈ range (N + 1), t ^ k ≤ (1 - t)⁻¹ := by
    have hne : (1 - t) ≠ 0 := by linarith
    calc ∑ k ∈ range (N + 1), t ^ k
        = ((∑ k ∈ range (N + 1), t ^ k) * (1 - t)) * (1 - t)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
      _ ≤ 1 * (1 - t)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (by linarith))
          rw [h2]; linarith [pow_nonneg Ht0 (N + 1)]
      _ = (1 - t)⁻¹ := one_mul _
  exact h1.trans (h3.trans (inv_anti₀ (by linarith) (by linarith)))

/-- ORACLE: spectral-theory/CTwistedEuler.v : tfactor_diff_le.
`‖(1 − x)⁻¹ − Σ_{k ≤ N} xᵏ‖ ≤ q0^{N+1} M` for `x = χ(q) q^{−s}`. -/
theorem tfactor_diff_le (N : ℕ) (q1 : ℤ) (Hq1 : 2 ≤ (q1 : ℝ)) :
    ‖efchi p g a s q1 - cfchi p g a s N q1‖ ≤ q0 s ^ (N + 1) * M s := by
  rw [efchi, cfchi, CEulerProductFull.geom_tail_id _ _ (tden_ne0 p g a Hgt q1 Hq1), norm_mul,
    norm_pow, norm_inv]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (Fchi_q0 p g a Hgt q1 Hq1) _) ?_
    (inv_nonneg.2 (norm_nonneg _)) (pow_nonneg (tq0_pos s).le _)
  rw [M]
  exact inv_anti₀ (by linarith [tq0_half Hgt]) (tden_low p g a Hgt q1 Hq1)

omit Hgt in
/-- ORACLE: spectral-theory/CTwistedEuler.v : cLF_eq. -/
theorem cLF_eq (N : ℕ) : cLF p g a s N = Cwprod ((primes_upto (N + 1)).map (cfchi p g a s N)) :=
  rfl

/-- ORACLE: spectral-theory/CTwistedEuler.v : LF_cLF_diff. -/
theorem LF_cLF_diff (N : ℕ) :
    ‖LF p g a s N - cLF p g a s N‖ ≤ ((primes_upto (N + 1)).length : ℝ)
      * M s ^ (primes_upto (N + 1)).length * (q0 s ^ (N + 1) * M s) := by
  rw [LF, cLF_eq]
  have Hp2 := CEulerProductFull.two_le_of_mem (N + 1)
  exact CEulerProductFull.Cwprod_diff_bound _ _ _ _ _ (tM_ge1 Hgt)
    (mul_nonneg (pow_nonneg (tq0_pos s).le _) (tMpos Hgt).le)
    (fun q1 h => tefac_mod_le p g a Hgt q1 (Hp2 q1 h))
    (fun q1 h => tcfac_mod_le p g a Hgt N q1 (Hp2 q1 h))
    (fun q1 h => tfactor_diff_le p g a Hgt N q1 (Hp2 q1 h))

omit p g a in
/-- ORACLE: spectral-theory/CTwistedEuler.v : tmaj_cv0. -/
theorem tmaj_cv0 :
    Tendsto (fun N : ℕ => M s ^ 2 * (((N + 2 : ℕ) : ℝ) * q s ^ (N + 1))) atTop (𝓝 0) :=
  CEulerProductFull.maj_cv0 Hgt

/-- ORACLE: spectral-theory/CTwistedEuler.v : LF_cLF_maj. -/
theorem LF_cLF_maj (N : ℕ) :
    ‖LF p g a s N - cLF p g a s N‖ ≤ M s ^ 2 * (((N + 2 : ℕ) : ℝ) * q s ^ (N + 1)) := by
  refine (LF_cLF_diff p g a Hgt N).trans ?_
  set len := (primes_upto (N + 1)).length
  have Hlen : len ≤ N + 2 := CEulerProductFull.primes_upto_len (N + 1)
  have HM1 := tM_ge1 Hgt
  have Hq00 := (tq0_pos s).le
  have HM0 := (tMpos Hgt).le
  have HpowB : M s ^ len ≤ M s ^ (N + 1) * M s := by
    rw [← pow_succ]; exact pow_le_pow_right₀ HM1 Hlen
  have HlenN : (len : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Hlen
  have HqB : q s ^ (N + 1) = M s ^ (N + 1) * q0 s ^ (N + 1) := by rw [q, mul_pow]
  calc (len : ℝ) * M s ^ len * (q0 s ^ (N + 1) * M s)
      ≤ ((N + 2 : ℕ) : ℝ) * (M s ^ (N + 1) * M s) * (q0 s ^ (N + 1) * M s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul HlenN HpowB (pow_nonneg HM0 _) (by positivity))
          (mul_nonneg (pow_nonneg Hq00 _) HM0)
    _ = M s ^ 2 * (((N + 2 : ℕ) : ℝ) * q s ^ (N + 1)) := by rw [HqB]; ring

omit Hgt in
variable {p g} in
/-- ORACLE: spectral-theory/CTwistedEuler.v : dirichlet_L_euler_product.
**The analytic Euler product**: `∏_{q ≤ N+1 prime} (1 − χ(q) q^{−s})⁻¹ → Lval` whenever
`Σ χ(n) n^{−s}` converges to `Lval`, `Re s > 1`. -/
theorem dirichlet_L_euler_product (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (Hgt : 1 < s.re) (Lval : ℂ)
    (HL : Cseries_cv (Lterm p g a s) Lval) : Tendsto (LF p g a s) atTop (𝓝 Lval) := by
  refine CEulerProductConv.CUn_cv_bound _ _ (fun N => M s ^ 2 * (((N + 2 : ℕ) : ℝ)
    * q s ^ (N + 1)) + ‖cLF p g a s N - Lval‖) (fun N => ?_) ?_
  · calc ‖LF p g a s N - Lval‖
        = ‖(LF p g a s N - cLF p g a s N) + (cLF p g a s N - Lval)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by
          have := LF_cLF_maj p g a Hgt N; simp only; linarith)
  · simpa using (tmaj_cv0 Hgt).add (CEulerProductFull.CUn_cv_mod0 _ _
      (CTwistedSmooth.cLF_cv a hp hg hord s Hgt Lval HL))

end TwFull

/-! ## Beyond Rocq -/

section Beyond

variable {p g : ℕ} (a : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
  (hord : ZmodOrder.ord p g = p - 1) {s : ℂ} (Hgt : 1 < s.re)

include hp hg hord Hgt in
/-- **`LF → L(s, χ)`** unconditionally (`CLSeries.LC`), for `Re s > 1`. -/
theorem LF_tendsto_LC : Tendsto (LF p g a s) atTop (𝓝 (LC p g a s)) :=
  dirichlet_L_euler_product a hp hg hord Hgt _ (CLSeries.L_is_series_coq p g a s Hgt)

/-- `LF` as a `Finset` product over the primes `≤ N+1`, with the mathlib character. -/
theorem LF_eq_prod (N : ℕ) :
    LF p g a s N = ∏ q ∈ (range (N + 2)).filter Nat.Prime,
      (1 - DirichletModP.dcharMC p g hp hg hord a q * (q : ℂ) ^ (-s))⁻¹ := by
  rw [LF, Cwprod_eq_prod, primes_upto, List.map_map,
    ← List.prod_toFinset _ ((List.nodup_range).filter _), List.toFinset_filter,
    List.toFinset_range]
  refine prod_congr (by ext; simp; omega) fun q _ => ?_
  simp only [Function.comp, efchi, Fchi, Int.toNat_natCast,
    DirichletModP.dchar_eq_dcharMC p g hp hg hord]
  push_cast; rfl

include Hgt in
/-- **The Euler product of `L(s, χ)`**, `χ = dcharMC` mod a prime `p`, `Re s > 1`:
`∏_{q < N+2 prime} (1 − χ(q) q^{−s})⁻¹ → Σ'_n χ(n)/n^s`. -/
theorem euler_product_inv_dcharMC :
    Tendsto (fun N => ∏ q ∈ (range (N + 2)).filter Nat.Prime,
      (1 - DirichletModP.dcharMC p g hp hg hord a q * (q : ℂ) ^ (-s))⁻¹)
      atTop (𝓝 (∑' n : ℕ, DirichletModP.dcharMC p g hp hg hord a n / (n : ℂ) ^ s)) := by
  rw [← CLSeries.LC_eq_tsum_dcharMC p g a s hp hg hord Hgt]
  exact (LF_tendsto_LC a hp hg hord Hgt).congr fun N => LF_eq_prod a hp hg hord N

/-- Partial sums over `Icc 1 N` of a series whose `0`-th term vanishes. -/
theorem tendsto_Icc_of_hasSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ → E} {S : E} (h : HasSum f S) (h0 : f 0 = 0) :
    Tendsto (fun N => ∑ n ∈ Icc 1 N, f n) atTop (𝓝 S) := by
  refine (h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
  simp only [Function.comp]
  refine (sum_subset (fun x hx => by simp at hx ⊢; omega) fun x hx hx' => ?_).symm
  have : x = 0 := by simp at hx hx'; omega
  rw [this, h0]

omit hp hg hord in
theorem Gchi_zero : Gchi p g a s 0 = 0 := by
  simp [Gchi, DirichletModP.dchar_zero p g a 0 (dvd_zero p)]

include hp hg hord Hgt in
/-- `L(s, χ) · Σ_n μ(n) χ(n) n^{−s} = 1` for `Re s > 1` (Dirichlet product). -/
theorem LC_mul_moebius :
    (∑' n, (μ n : ℂ) * Gchi p g a s n) * LC p g a s = 1 := by
  set G := Gchi p g a s
  have hG : Summable fun n => ‖G n‖ := CTwistedCoeff.summable_Gchi a s Hgt
  have hA : Summable fun n => ‖(μ n : ℂ) * G n‖ := hG.of_nonneg_of_le (fun _ => norm_nonneg _)
    fun n => by
      rw [norm_mul, Complex.norm_intCast]
      exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast abs_moebius_le_one)
  have G0 : G 0 = 0 := Gchi_zero a
  have hLC : LC p g a s = ∑' n, G n := by
    rw [hG.of_norm.tsum_eq_zero_add, G0, zero_add]; rfl
  have H := CDirichletProduct.cdirichlet_product_finset (fun n => (μ n : ℂ) * G n) G _ _ _ _
    (tendsto_Icc_of_hasSum hA.of_norm.hasSum (by simp))
    (tendsto_Icc_of_hasSum hG.of_norm.hasSum G0)
    (tendsto_Icc_of_hasSum hA.hasSum (by simp)) (tendsto_Icc_of_hasSum hG.hasSum (by simp [G0]))
  have hconv : ∀ n, 1 ≤ n → ∑ d ∈ n.divisors, (μ d : ℂ) * G d * G (n / d)
      = if n = 1 then 1 else 0 := by
    intro n hn
    have hmu : ∑ d ∈ n.divisors, (μ d : ℂ) = if n = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℂ)) moebius_mul_coe_zeta
      simp only [coe_mul_zeta_apply, Int.cast_sum, one_apply] at h
      rw [h]; split_ifs <;> simp
    calc ∑ d ∈ n.divisors, (μ d : ℂ) * G d * G (n / d)
        = ∑ d ∈ n.divisors, (μ d : ℂ) * G n := sum_congr rfl fun d hd => by
          rw [mul_assoc, ← CTwistedCoeff.Gchi_mul a s hp hg hord,
            Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      _ = (∑ d ∈ n.divisors, (μ d : ℂ)) * G n := by rw [sum_mul]
      _ = if n = 1 then 1 else 0 := by
          rw [hmu]; split_ifs with h
          · subst h; rw [one_mul, show G 1 = Gchi p g a s 1 from rfl,
              ← CTwistedCoeff.Fchi_nat, Nat.cast_one,
              CTwistedCoeff.Fchi_1 a s hp hg hord]
          · rw [zero_mul]
  have H1 : Tendsto (fun N => ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (μ d : ℂ) * G d * G (n / d))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [sum_congr rfl fun n hn => hconv n (mem_Icc.1 hn).1, sum_ite_eq' (Icc 1 N) 1]
    simp [hN]
  rw [hLC]
  exact tendsto_nhds_unique H H1

include hp hg hord Hgt in
/-- **`L(s, χ) ≠ 0` for `Re s > 1`** (`χ = dchar p g a`). -/
theorem LC_ne_zero : LC p g a s ≠ 0 := fun h => by
  have := LC_mul_moebius a hp hg hord Hgt
  rw [h, mul_zero] at this
  exact zero_ne_one this

end Beyond

/-- **The Euler product of `L(s, χ)` for every Dirichlet character mod a prime**:
`∏_{q < N+2 prime} (1 − χ(q) q^{−s})⁻¹ → Σ'_n χ(n)/n^s`, `Re s > 1`. -/
theorem euler_product_dirichletCharacter (p : ℕ) (hp : p.Prime) (χ : DirichletCharacter ℂ p)
    {s : ℂ} (Hgt : 1 < s.re) :
    Tendsto (fun N => ∏ q ∈ (range (N + 2)).filter Nat.Prime, (1 - χ q * (q : ℂ) ^ (-s))⁻¹)
      atTop (𝓝 (∑' n : ℕ, χ n / (n : ℂ) ^ s)) := by
  obtain ⟨g, hg, hord⟩ := PrimitiveRoot.units_cyclic p hp
  obtain ⟨a, -, rfl⟩ := DirichletModP.exists_dcharMC_eq p g hp hg hord χ
  exact euler_product_inv_dcharMC a hp hg hord Hgt

/-- **`L(s, χ) = Σ'_n χ(n)/n^s ≠ 0` for `Re s > 1`**, every Dirichlet character mod a prime. -/
theorem tsum_dirichletCharacter_ne_zero (p : ℕ) (hp : p.Prime) (χ : DirichletCharacter ℂ p)
    {s : ℂ} (Hgt : 1 < s.re) : ∑' n : ℕ, χ n / (n : ℂ) ^ s ≠ 0 := by
  obtain ⟨g, hg, hord⟩ := PrimitiveRoot.units_cyclic p hp
  obtain ⟨a, -, rfl⟩ := DirichletModP.exists_dcharMC_eq p g hp hg hord χ
  rw [← CLSeries.LC_eq_tsum_dcharMC p g a s hp hg hord Hgt]
  exact LC_ne_zero a hp hg hord Hgt

end TDLean.Spectral.CTwistedEuler
