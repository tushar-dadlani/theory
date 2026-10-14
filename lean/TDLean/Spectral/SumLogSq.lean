/-
  TDLean.Spectral.SumLogSq

  ORACLE: spectral-theory/SumLogSq.v

  WHAT IS PROVED. The asymptotic of `S(y) = Σ_{m≤y} log² m` (`SelbergSum.Slog2`) at integers,
  with an explicit two-sided bracket. With `A(x) = x log² x − 2x log x + 2x` (`Alsq`, so
  `A' = log²`, `dAlsq`):
  * `Slog2_bracket`: for every integer `y ≥ 1`,
    `A(y) − 2 ≤ S(y) ≤ A(y) − 2 + log² y`;
  * hence (`Slog2_sub_Alsq_abs`) `|S(y) − (y log² y − 2y log y + 2y)| ≤ 2 + log² y`, i.e.
    `S(y) = y log² y − 2y log y + 2y + O(log² y)` with the error in `[−2, log² y − 2]`.
  Proof (as in Rocq): the mean value theorem on each `[m, m+1]` (`A(m+1) − A(m) = log² ξ`)
  and monotonicity of `log²` on `[1, ∞)` (`lnsq_mono`), telescoped by induction. No integrals.
  All 5 Rocq results ported (`Alsq` is a definition).

  MATHLIB IDENTIFICATIONS. `derivable_pt_lim` = `HasDerivAt` (`CoqReals.derivable_pt_lim_iff`),
  `MVT_cor2` = `exists_hasDerivAt_eq_slope`; `Slog2 y = ∑ m ∈ Icc 1 y, log m ^ 2`
  (`SelbergSum.Slog2_eq`).

  BEYOND ROCQ: SELBERG'S SYMMETRY FORMULA, PROVED (`selberg_symmetry_formula`).
  `SelbergRForm.SelbergSummatory` — `|Σ_{n≤N} (Λ(n) log n + Σ_{d∣n} Λ(d)Λ(n/d)) − 2N log N|
  ≤ C·N` for some `C` and all `N ≥ 1` — is now a theorem, hence also its ψ-form
  (`selberg_psi_form`) and the unconditional R-form `|R(N) log N + Σ_{d≤N} Λ(d) R(N/d)| = O(N)`,
  `R = ψ − id` (`selberg_R_form_bound`). The ported files alone did not give it: the bracket
  above plus `selberg_sum_eq` reduce it to three Möbius-sum estimates, proved here:
  * (a) `|Σ_{d≤N} μ(d)/d| ≤ 2` (`abs_sum_moebius_div_le`, from `Σ μ(d)⌊N/d⌋ = 1`);
  * (b) `|Σ_{d≤N} μ(d)/d · log(N/d)| ≤ 7` (`abs_sum_moebius_log_le`), from
    `Σ_{d≤N} μ(d)/d · H(⌊N/d⌋) = 1` and `H(M) = log M + γ + O(1/M)` (mathlib's γ bounds);
  * (c) `Σ_{d≤N} μ(d)/d · log²(N/d) = 2 log N + O(1)` (`sum_moebius_logsq_asymp`), from
    `Σ_{d≤N} μ(d)/d · K(⌊N/d⌋) = Σ_{n≤N} Λ(n)/n` (`Λ = μ * log`), Mertens
    (`MertensVonMangoldt.mertens_vonMangoldt`), and `K(M) = Σ_{m≤M} log m/m =
    ½ log² M + c₁ + O((1 + log M)/M)` (`Ksum_asymp`; `c₁ = cK` is defined as an infimum of a
    decreasing sequence, squeezed by an increasing one — no limits taken);
  plus `Σ_{d≤N} log²(N/d) ≤ 6N` (`sum_log_div_sq_le`, from this file's bracket and
  `log N! ≥ N log N − N`) and `|S(⌊x⌋) − A(x)| ≤ 2 + 2 log² x` (`Slog2_floor`). Then
  `Σ_{n≤N} Lam2 n = Σ_d μ(d) S(⌊N/d⌋) = N[(c) − 2(b) + 2(a)] + O(N)`. The constant is
  explicit up to `c₁` and the constant of `Ksum_asymp`. This is Selberg's 1949 formula; the
  repository's PNT still comes from Newman's route — the Erdős–Selberg derivation of the PNT
  from this formula is not formalised.

  FINDINGS. True as stated, nothing vacuous. The hypothesis `1 ≤ y` of `Slog2_bracket` is
  needed only for the upper bound (at `y = 0`, `0 ≤ −2` fails); the lower bound holds for
  every `y` (`Slog2_lower`). Rocq "Axiom-clean"; Lean `[propext, Classical.choice,
  Quot.sound]`, including `selberg_symmetry_formula`.
-/
import TDLean.Spectral.SelbergSum
import TDLean.Spectral.SelbergRForm
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.LogHarmonic
import TDLean.Spectral.ChebyshevBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds

namespace TDLean.Spectral.SumLogSq

open Finset Real
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.SelbergSum (Slog2 Slog2_eq)

/-- Rocq `Alsq x = x ln² x − 2 x ln x + 2 x`. -/
noncomputable def Alsq (x : ℝ) : ℝ :=
  x * (Real.log x * Real.log x) - 2 * (x * Real.log x) + 2 * x

/-- ORACLE: spectral-theory/SumLogSq.v : dAlsq. `A'(x) = log² x` for `x > 0`. -/
theorem dAlsq (x : ℝ) (hx : 0 < x) : HasDerivAt Alsq (Real.log x * Real.log x) x := by
  have hl := Real.hasDerivAt_log hx.ne'
  have hid := hasDerivAt_id x
  have h := ((hid.mul (hl.mul hl)).sub ((hid.mul hl).const_mul 2)).add (hid.const_mul 2)
  convert h using 1
  simp only [id, Pi.mul_apply]
  field_simp
  ring

/-- ORACLE: spectral-theory/SumLogSq.v : lnsq_mono. `log²` is nondecreasing on `[1, ∞)`. -/
theorem lnsq_mono (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log a * Real.log a ≤ Real.log b * Real.log b := by
  have h0 : 0 ≤ Real.log a := Real.log_nonneg ha
  have h1 : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  nlinarith

/-- ORACLE: spectral-theory/SumLogSq.v : Rls_nil. -/
theorem Rls_nil {A : Type*} (f : A → ℝ) : Rls [] f = 0 := rfl

/-- ORACLE: spectral-theory/SumLogSq.v : Slog2_succ. -/
theorem Slog2_succ (y : ℕ) : Slog2 (y + 1) = Slog2 y + Real.log ((y + 1 : ℕ) : ℝ) ^ 2 := by
  rw [Slog2_eq, Slog2_eq, sum_Icc_succ_top (by omega)]

/-- ORACLE: spectral-theory/SumLogSq.v : Slog2_bracket.
    `A(y) − 2 ≤ Σ_{m≤y} log² m ≤ A(y) − 2 + log² y` for integers `y ≥ 1`. -/
theorem Slog2_bracket (y : ℕ) (hy : 1 ≤ y) :
    Alsq y - 2 ≤ Slog2 y ∧ Slog2 y ≤ Alsq y - 2 + Real.log y * Real.log y := by
  induction y, hy using Nat.le_induction with
  | base => simp [Slog2_eq, Alsq]
  | succ y hy ih =>
    obtain ⟨ihlo, ihhi⟩ := ih
    have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy
    obtain ⟨ξ, ⟨h1, h2⟩, hξ⟩ := exists_hasDerivAt_eq_slope Alsq
      (fun t => Real.log t * Real.log t) (by linarith : (y : ℝ) < y + 1)
      (fun t ht => (dAlsq t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => dAlsq t (by linarith [ht.1]))
    have hb1 := lnsq_mono y ξ hyR h1.le
    have hb2 := lnsq_mono ξ (y + 1) (by linarith) h2.le
    rw [Slog2_succ]
    push_cast
    have hs : Alsq (y + 1) - Alsq y = Real.log ξ * Real.log ξ := by
      rw [hξ, show (y : ℝ) + 1 - y = 1 by ring, div_one]
    constructor <;> nlinarith

/-- The lower bound holds at `y = 0` too. -/
theorem Slog2_lower (y : ℕ) : Alsq y - 2 ≤ Slog2 y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [Slog2_eq, Alsq]
  · exact (Slog2_bracket y hy).1

/-- `Σ_{m≤y} log² m = y log² y − 2y log y + 2y + O(log² y)`: the error lies in
`[−2, log² y − 2]`, so its absolute value is at most `2 + log² y`. -/
theorem Slog2_sub_Alsq_abs (y : ℕ) (hy : 1 ≤ y) :
    |Slog2 y - (y * Real.log y ^ 2 - 2 * y * Real.log y + 2 * y)| ≤ 2 + Real.log y ^ 2 := by
  obtain ⟨h1, h2⟩ := Slog2_bracket y hy
  unfold Alsq at h1 h2
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Real.log y)]

/-! ## Beyond Rocq: Selberg's symmetry formula

The Rocq development stops at the exact identity `Σ_{n≤N} Lam2 n = Σ_{d≤N} μ(d) S(⌊N/d⌋)`
(`SelbergSum.selberg_sum_eq`) and the bracket above. What it lacks are the Möbius-sum bounds;
they are proved here, and with them the summatory formula. -/

section Selberg

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open TDLean.Spectral.LogHarmonic (Alh Alh_step lnx_dec)


theorem abs_moebius_real (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  have := (abs_moebius_le_one : |μ n| ≤ 1)
  exact_mod_cast this

/-- Floor facts for `M = ⌊N/d⌋`. -/
theorem floor_facts (N d : ℕ) (hd : 1 ≤ d) (hdN : d ≤ N) :
    1 ≤ N / d ∧ ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d ∧
      (N : ℝ) / d < (N / d : ℕ) + 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := Nat.div_add_mod N d
  have h2 := Nat.mod_lt N (show d > 0 by omega)
  have h1' : (N : ℝ) = d * (N / d : ℕ) + (N % d : ℕ) := by exact_mod_cast h1.symm
  have h2' : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast h2
  have h3 : (0 : ℝ) ≤ (N % d : ℕ) := Nat.cast_nonneg _
  refine ⟨Nat.div_pos hdN hd, ?_, ?_⟩
  · rw [le_div_iff₀ hd0]; nlinarith
  · rw [div_lt_iff₀ hd0]; nlinarith

/-- `|Σ_{d≤N} μ(d)/d| ≤ 2`. -/
theorem abs_sum_moebius_div_le (N : ℕ) : |∑ d ∈ Icc 1 N, (μ d : ℝ) / d| ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hkey := TDLean.Spectral.SelbergSum.sum_moebius_mul_div N hN
  -- N Σ μ/d - 1 = Σ μ(d) (N/d - ⌊N/d⌋)
  have hdiff : (N : ℝ) * ∑ d ∈ Icc 1 N, (μ d : ℝ) / d - 1
      = ∑ d ∈ Icc 1 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by
    rw [← hkey, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    ring
  have hbd : |∑ d ∈ Icc 1 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| ≤ N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∑ d ∈ Icc 1 N, |(μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))|
        ≤ ∑ d ∈ Icc 1 N, (1 : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      rw [mem_Icc] at hd
      obtain ⟨-, h1, h2⟩ := floor_facts N d hd.1 hd.2
      rw [abs_mul]
      have hm := abs_moebius_real d
      have : |(N : ℝ) / d - ((N / d : ℕ) : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg ((μ d : ℝ)), abs_nonneg ((N : ℝ) / d - ((N / d : ℕ) : ℝ))]
    simpa using this
  rw [← hdiff] at hbd
  have hS := abs_le.1 hbd
  rw [abs_le]
  constructor
  · by_contra h; push_neg at h; nlinarith
  · by_contra h; push_neg at h; nlinarith

/-- The Möbius–hyperbola swap:
`Σ_{d≤N} μ(d)/d Σ_{m≤N/d} f(m)/m = Σ_{n≤N} (Σ_{d∣n} μ(d) f(n/d)) / n`. -/
theorem moebius_div_swap (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * ∑ m ∈ Icc 1 (N / d), f m / m
      = ∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, (μ d : ℝ) * f (n / d)) / n := by
  simp only [mul_sum]
  rw [← SelbergSymmetry.sum_Icc_divisors (fun d m => (μ d : ℝ) / d * (f m / m)) N]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
  have hdn := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hq : ((n / d : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
  have hprod : (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdn]
  rw [← hprod]
  field_simp

open TDLean.Spectral.LogHarmonic (Alh Alh_step lnx_dec)

theorem log_succ_sub_le (M : ℕ) (hM : 1 ≤ M) :
    0 ≤ Real.log ((M : ℝ) + 1) - Real.log M ∧
      Real.log ((M : ℝ) + 1) - Real.log M ≤ 1 / M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← Real.log_div (by positivity) hM0.ne']
  constructor
  · exact Real.log_nonneg (by rw [le_div_iff₀ hM0]; linarith)
  · have := Real.log_le_sub_one_of_pos (show 0 < ((M : ℝ) + 1) / M by positivity)
    have e : ((M : ℝ) + 1) / M - 1 = 1 / M := by field_simp; ring
    linarith

/-- `|Σ_{m≤M} 1/m − log M − γ| ≤ 1/M` for `M ≥ 1`. -/
theorem harmonic_asymp (M : ℕ) (hM : 1 ≤ M) :
    |∑ m ∈ Icc 1 M, (1 : ℝ) / m - Real.log M - Real.eulerMascheroniConstant| ≤ 1 / M := by
  have hH : ∑ m ∈ Icc 1 M, (1 : ℝ) / m = (harmonic M : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant M
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' M
  rw [Real.eulerMascheroniSeq] at h1
  rw [Real.eulerMascheroniSeq', if_neg (by omega)] at h2
  obtain ⟨-, h3⟩ := log_succ_sub_le M hM
  rw [hH, abs_le]; constructor <;> linarith

/-- `K(M) = Σ_{m≤M} log m / m`; `a M = K M − ½ log² M`, `b M = K M − ½ log² (M+1)`. -/
noncomputable def Ksum (M : ℕ) : ℝ := ∑ m ∈ Icc 1 M, Real.log m / m

theorem Ksum_succ (M : ℕ) :
    Ksum (M + 1) = Ksum M + Real.log ((M : ℝ) + 1) / ((M : ℝ) + 1) := by
  rw [Ksum, Ksum, sum_Icc_succ_top (by omega)]; push_cast; ring

noncomputable def aK (M : ℕ) : ℝ := Ksum M - Alh M
noncomputable def bK (M : ℕ) : ℝ := Ksum M - Alh ((M : ℝ) + 1)

theorem aK_succ_le (M : ℕ) (hM : 3 ≤ M) : aK (M + 1) ≤ aK M := by
  have h3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨ξ, h1, h2, hξ⟩ := Alh_step M (by linarith)
  have hdec := lnx_dec ξ ((M : ℝ) + 1) (by linarith) h2.le
  rw [aK, aK, Ksum_succ]; push_cast; linarith

theorem bK_le_succ (M : ℕ) (hM : 2 ≤ M) : bK M ≤ bK (M + 1) := by
  have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h3 : (3 : ℝ) ≤ (M : ℝ) + 1 := by linarith
  obtain ⟨ξ, h1, h2, hξ⟩ := Alh_step ((M : ℝ) + 1) (by linarith)
  have hdec := lnx_dec ((M : ℝ) + 1) ξ h3 h1.le
  rw [bK, bK, Ksum_succ]; push_cast; linarith

theorem bK_le_aK (M : ℕ) (hM : 1 ≤ M) : bK M ≤ aK M := by
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have := TDLean.Spectral.SumLogSq.lnsq_mono M ((M : ℝ) + 1) hM0 (by linarith)
  rw [bK, aK, Alh, Alh]; linarith

theorem aK_anti (M K : ℕ) (hM : 3 ≤ M) (hK : M ≤ K) : aK K ≤ aK M := by
  induction K, hK using Nat.le_induction with
  | base => exact le_rfl
  | succ K hK ih => exact (aK_succ_le K (by omega)).trans ih

theorem bK_mono (M K : ℕ) (hM : 2 ≤ M) (hK : M ≤ K) : bK M ≤ bK K := by
  induction K, hK using Nat.le_induction with
  | base => exact le_rfl
  | succ K hK ih => exact ih.trans (bK_le_succ K (by omega))

theorem bK_le_aK_all (M K : ℕ) (hM : 3 ≤ M) (hK : 3 ≤ K) : bK M ≤ aK K := by
  rcases le_total M K with h | h
  · exact (bK_mono M K (by omega) h).trans (bK_le_aK K (by omega))
  · exact (bK_le_aK M (by omega)).trans (aK_anti K M hK h)

/-- The constant `c₁ = lim (Σ_{m≤M} log m/m − ½ log² M)`, as an infimum. -/
noncomputable def cK : ℝ := ⨅ k : ℕ, aK (k + 3)

theorem cK_bracket (M : ℕ) (hM : 3 ≤ M) : bK M ≤ cK ∧ cK ≤ aK M := by
  have hbdd : BddBelow (Set.range fun k : ℕ => aK (k + 3)) :=
    ⟨bK 3, by rintro _ ⟨k, rfl⟩; exact bK_le_aK_all 3 (k + 3) le_rfl (by omega)⟩
  constructor
  · exact le_ciInf fun k => bK_le_aK_all M (k + 3) hM (by omega)
  · have := ciInf_le hbdd (M - 3)
    simp only at this
    rwa [show M - 3 + 3 = M by omega] at this

/-- `|Σ_{m≤M} log m/m − ½ log² M − c₁| ≤ C (1 + log M)/M` for all `M ≥ 1`. -/
theorem Ksum_asymp : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
    |Ksum M - Alh M - cK| ≤ C * (1 + Real.log M) / M := by
  set D := |aK 1 - cK| + |aK 2 - cK|
  refine ⟨1 + 2 * D, by positivity, fun M hM => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  rw [le_div_iff₀ hM0]
  rcases lt_or_ge M 3 with h3 | h3
  · -- M = 1 or 2
    have hDM : |aK M - cK| ≤ D := by
      interval_cases M
      · simp only [D]; linarith [abs_nonneg (aK 2 - cK)]
      · simp only [D]; linarith [abs_nonneg (aK 1 - cK)]
    have hM2 : (M : ℝ) ≤ 2 := by exact_mod_cast (by omega : M ≤ 2)
    have hD : 0 ≤ D := by positivity
    change |aK M - cK| * M ≤ _
    nlinarith [abs_nonneg (aK M - cK)]
  · obtain ⟨hb, ha⟩ := cK_bracket M h3
    have hab : |aK M - cK| ≤ aK M - bK M := by
      rw [abs_le]; constructor <;> linarith
    obtain ⟨h0, h1⟩ := log_succ_sub_le M (by omega)
    have hgap : (aK M - bK M) * M ≤ 1 + Real.log M := by
      rw [aK, bK, Alh, Alh]
      have e : (Ksum M - 2⁻¹ * (Real.log M * Real.log M) -
          (Ksum M - 2⁻¹ * (Real.log ((M : ℝ) + 1) * Real.log ((M : ℝ) + 1))))
          = 2⁻¹ * (Real.log ((M : ℝ) + 1) - Real.log M)
              * (Real.log ((M : ℝ) + 1) + Real.log M) := by ring
      rw [e]
      have h1' : (Real.log ((M : ℝ) + 1) - Real.log M) * M ≤ 1 := by
        rw [le_div_iff₀ hM0] at h1; linarith
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have : Real.log ((M : ℝ) + 1) + Real.log M ≤ 2 * Real.log M + 1 := by
        have : (Real.log ((M : ℝ) + 1) - Real.log M) ≤ 1 := by
          have : 1 / (M : ℝ) ≤ 1 := by rw [div_le_one hM0]; exact hM1
          linarith
        linarith
      nlinarith
    change |aK M - cK| * M ≤ _
    have hD : 0 ≤ D := by positivity
    nlinarith [abs_nonneg (aK M - cK)]


/-! ## Assembly -/


theorem conv_facts (x : ℝ) (M : ℕ) (hM : 1 ≤ M) (h1 : (M : ℝ) ≤ x) (h2 : x < M + 1) :
    0 ≤ Real.log M ∧ Real.log M ≤ Real.log x ∧ Real.log x - Real.log M ≤ 1 / M ∧
      1 / (M : ℝ) ≤ 2 / x := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hx0 : 0 < x := by linarith
  refine ⟨Real.log_nonneg hM1, Real.log_le_log (by linarith) h1, ?_, ?_⟩
  · have := (log_succ_sub_le M hM).2
    have : Real.log x ≤ Real.log ((M : ℝ) + 1) := Real.log_le_log hx0 h2.le
    linarith
  · rw [div_le_div_iff₀ (by linarith) hx0]; linarith

/-- `Σ_{d≤N} (μ(d)/d) H(⌊N/d⌋) = 1`. -/
theorem moebius_harmonic (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * ∑ m ∈ Icc 1 (N / d), (1 : ℝ) / m = 1 := by
  rw [moebius_div_swap (fun _ => 1) N]
  simp only [mul_one]
  have h2 : ∀ n ∈ Icc 1 N, (∑ d ∈ n.divisors, (μ d : ℝ)) / n = if n = 1 then 1 else 0 :=
    fun n _ => by rw [TDLean.Spectral.RealMobius.sum_moebius_divisors_real n]; split_ifs with h
                  · subst h; simp
                  · simp
  rw [sum_congr rfl h2, sum_ite_eq' (Icc 1 N) 1 (fun _ => (1 : ℝ))]
  simp [mem_Icc, hN]

/-- `Σ_{d≤N} (μ(d)/d) K(⌊N/d⌋) = Σ_{n≤N} Λ(n)/n`. -/
theorem moebius_Ksum (N : ℕ) :
    ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * Ksum (N / d) = ∑ n ∈ Icc 1 N, Λ n / n := by
  rw [show (fun d => (μ d : ℝ) / d * Ksum (N / d)) = fun d =>
    (μ d : ℝ) / d * ∑ m ∈ Icc 1 (N / d), (fun m : ℕ => Real.log m) m / m from rfl,
    moebius_div_swap (fun m : ℕ => Real.log m) N]
  refine sum_congr rfl fun n _ => ?_
  rw [TDLean.Spectral.MuLog.vonMangoldt_eq_sum_moebius_log]

/-- `Σ_{d≤N} log(N/d) ≤ N`. -/
theorem sum_log_div_le (N : ℕ) :
    0 ≤ ∑ d ∈ Icc 1 N, Real.log ((N : ℝ) / d) ∧
      ∑ d ∈ Icc 1 N, Real.log ((N : ℝ) / d) ≤ N := by
  have hsplit : ∑ d ∈ Icc 1 N, Real.log ((N : ℝ) / d)
      = N * Real.log N - TDLean.Spectral.Chebyshev.Tlog N := by
    rw [TDLean.Spectral.Chebyshev.Tlog]
    have : ∀ d ∈ Icc 1 N, Real.log ((N : ℝ) / d) = Real.log N - Real.log d := fun d hd => by
      rw [mem_Icc] at hd
      have : (0 : ℝ) < d := by exact_mod_cast hd.1
      have : (0 : ℝ) < N := by exact_mod_cast (hd.1.trans hd.2)
      exact Real.log_div (by positivity) (by positivity)
    rw [sum_congr rfl this, sum_sub_distrib]; simp
  constructor
  · refine sum_nonneg fun d hd => Real.log_nonneg ?_
    rw [mem_Icc] at hd
    have : (0 : ℝ) < d := by exact_mod_cast hd.1
    rw [le_div_iff₀ this]; simpa using (by exact_mod_cast hd.2 : (d : ℝ) ≤ N)
  · rw [hsplit]
    have := TDLean.Spectral.MertensVonMangoldt.Tlog_lower' N
    linarith

/-- (b) `|Σ_{d≤N} μ(d)/d · log(N/d)| ≤ 7`. -/
theorem abs_sum_moebius_log_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Icc 1 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d)| ≤ 7 := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = Real.eulerMascheroniConstant := ⟨_, rfl⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  -- error terms
  set e : ℕ → ℝ := fun d =>
    ∑ m ∈ Icc 1 (N / d), (1 : ℝ) / m - Real.log ((N : ℝ) / d) - γ
  have he : ∀ d ∈ Icc 1 N, |(μ d : ℝ) / d * e d| ≤ 4 / N := fun d hd => by
    rw [mem_Icc] at hd
    obtain ⟨hM, h1, h2⟩ := floor_facts N d hd.1 hd.2
    obtain ⟨-, h5, h3, h4⟩ := conv_facts _ _ hM h1 h2
    have hH := harmonic_asymp (N / d) hM
    rw [← hγ] at hH
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have hle : |e d| ≤ 4 * d / N := by
      have : 2 / ((N : ℝ) / d) = 2 * d / N := by field_simp
      rw [this] at h4
      obtain ⟨hH1, hH2⟩ := abs_le.1 hH
      have hdN : 0 ≤ 2 * (d : ℝ) / N := by positivity
      simp only [e]; rw [abs_le, show 4 * (d : ℝ) / N = 2 * (2 * d / N) by ring]
      generalize (∑ m ∈ Icc 1 (N / d), (1:ℝ) / m) = H at hH1 hH2 ⊢
      generalize Real.log ((N:ℝ) / d) = L at h5 h3 ⊢
      generalize Real.log ((N / d : ℕ) : ℝ) = L' at h5 h3 hH1 hH2 ⊢
      generalize (1:ℝ) / ((N / d : ℕ) : ℝ) = u at h3 h4 hH1 hH2 ⊢
      generalize 2 * (d : ℝ) / N = v at h4 hdN ⊢
      constructor <;> linarith
    rw [abs_mul, abs_div, abs_of_pos hd0]
    have hm := abs_moebius_real d
    calc |(μ d : ℝ)| / d * |e d| ≤ 1 / d * (4 * d / N) := by
          gcongr
      _ = 4 / N := by field_simp
  have hsum := moebius_harmonic N hN
  have hdecomp : ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d)
      = 1 - γ * ∑ d ∈ Icc 1 N, (μ d : ℝ) / d
        - ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * e d := by
    rw [← hsum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    simp only [e]; ring
  have hE : |∑ d ∈ Icc 1 N, (μ d : ℝ) / d * e d| ≤ 4 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
    simp; field_simp; rfl
  have hA := abs_sum_moebius_div_le N
  have hγ0 : 0 < γ := hγ ▸ lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  have hγ1 : γ < 2 / 3 := hγ ▸ Real.eulerMascheroniConstant_lt_two_thirds
  rw [hdecomp]
  have hγA : |γ * ∑ d ∈ Icc 1 N, (μ d : ℝ) / d| ≤ 2 := by
    rw [abs_mul, abs_of_pos hγ0]; nlinarith [abs_nonneg (∑ d ∈ Icc 1 N, (μ d : ℝ) / d)]
  calc _ ≤ |1 - γ * ∑ d ∈ Icc 1 N, (μ d : ℝ) / d|
        + |∑ d ∈ Icc 1 N, (μ d : ℝ) / d * e d| :=
        abs_sub _ _
    _ ≤ (|(1 : ℝ)| + |γ * ∑ d ∈ Icc 1 N, (μ d : ℝ) / d|) + 4 := by
        gcongr; exact abs_sub _ _
    _ ≤ 7 := by rw [abs_one]; linarith


/-- (c) `Σ_{d≤N} μ(d)/d · log²(N/d) = 2 log N + O(1)`. -/
theorem sum_moebius_logsq_asymp : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |∑ d ∈ Icc 1 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d) ^ 2 - 2 * Real.log N|
      ≤ C := by
  obtain ⟨C, hC0, hC⟩ := Ksum_asymp
  refine ⟨2 * ((2 * Real.log 2 + 2) + 2 * |cK| + 4 * (C + 1)), fun N hN => ?_⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set e : ℕ → ℝ := fun d => Ksum (N / d) - Alh ((N : ℝ) / d) - cK
  have he : ∀ d ∈ Icc 1 N,
      |(μ d : ℝ) / d * e d| ≤ 2 * (C + 1) * (1 + Real.log ((N : ℝ) / d)) / N :=
      fun d hd => by
    rw [mem_Icc] at hd
    obtain ⟨hM, h1, h2⟩ := floor_facts N d hd.1 hd.2
    obtain ⟨hL'0, h5, h3, h4⟩ := conv_facts _ _ hM h1 h2
    have hM0 : (0 : ℝ) < (N / d : ℕ) := by exact_mod_cast hM
    have hK := hC (N / d) hM
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have h2d : 2 / ((N : ℝ) / d) = 2 * d / N := by field_simp
    rw [h2d] at h4
    have hle : |e d| ≤ (C + 1) * (1 + Real.log ((N : ℝ) / d)) * (2 * d / N) := by
      obtain ⟨hK1, hK2⟩ := abs_le.1 hK
      have hdiv : C * (1 + Real.log ((N / d : ℕ) : ℝ)) / ((N / d : ℕ) : ℝ)
          = C * (1 + Real.log ((N / d : ℕ) : ℝ)) * (1 / ((N / d : ℕ) : ℝ)) := by ring
      rw [hdiv, Alh] at hK1 hK2
      simp only [e, Alh]
      generalize Real.log ((N : ℝ) / d) = L at h5 h3 ⊢
      generalize Real.log ((N / d : ℕ) : ℝ) = L' at h5 h3 hK1 hK2 hL'0 ⊢
      generalize (1 : ℝ) / ((N / d : ℕ) : ℝ) = u at h3 h4 hK1 hK2
      generalize 2 * (d : ℝ) / N = v at h4 ⊢
      generalize Ksum (N / d) = K at hK1 hK2 ⊢
      have hu0 : 0 ≤ u := by
        rw [← sub_nonneg] at h5; linarith
      have hCu : C * (1 + L') * u ≤ C * (1 + L) * v := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC0) h4 hu0
        exact mul_nonneg hC0 (by linarith)
      have hdiff : 0 ≤ 2⁻¹ * (L * L) - 2⁻¹ * (L' * L') ∧
          2⁻¹ * (L * L) - 2⁻¹ * (L' * L') ≤ L * v := by
        constructor
        · nlinarith
        · have e2 : 2⁻¹ * (L * L) - 2⁻¹ * (L' * L') = 2⁻¹ * (L - L') * (L + L') := by ring
          rw [e2]
          have : (L - L') * (L + L') ≤ u * (2 * L) :=
            mul_le_mul h3 (by linarith) (by linarith) hu0
          nlinarith
      obtain ⟨hd1, hd2⟩ := hdiff
      have hv : 0 ≤ v := hu0.trans h4
      have hL0 : 0 ≤ L := hL'0.trans h5
      have hLv : 0 ≤ (1 + L) * v := mul_nonneg (by linarith) hv
      have hLv' : 0 ≤ L * v := mul_nonneg hL0 hv
      have e3 : (C + 1) * (1 + L) * v = C * (1 + L) * v + (1 + L) * v := by ring
      rw [e3, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_div, abs_of_pos hd0]
    have hm := abs_moebius_real d
    calc |(μ d : ℝ)| / d * |e d|
        ≤ 1 / d * ((C + 1) * (1 + Real.log ((N : ℝ) / d)) * (2 * d / N)) := by
          gcongr
      _ = 2 * (C + 1) * (1 + Real.log ((N : ℝ) / d)) / N := by field_simp
  have hsum := moebius_Ksum N
  have hdecomp : ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d) ^ 2
      = 2 * (∑ n ∈ Icc 1 N, Λ n / n - cK * ∑ d ∈ Icc 1 N, (μ d : ℝ) / d
          - ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * e d) := by
    rw [← hsum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    simp only [e, Alh]; ring
  have hE : |∑ d ∈ Icc 1 N, (μ d : ℝ) / d * e d| ≤ 4 * (C + 1) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
    rw [← sum_div, ← mul_sum, sum_add_distrib]
    obtain ⟨-, hL⟩ := sum_log_div_le N
    rw [div_le_iff₀ hNR]
    simp only [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    nlinarith
  have hA := abs_sum_moebius_div_le N
  have hcA : |cK * ∑ d ∈ Icc 1 N, (μ d : ℝ) / d| ≤ 2 * |cK| := by
    rw [abs_mul, mul_comm 2]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  have hMert := TDLean.Spectral.MertensVonMangoldt.mertens_vonMangoldt N
  rw [hdecomp]
  generalize ∑ n ∈ Icc 1 N, Λ n / n = P at hMert ⊢
  generalize cK * ∑ d ∈ Icc 1 N, (μ d : ℝ) / d = Q at hcA ⊢
  generalize ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * e d = R at hE ⊢
  obtain ⟨h1, h2⟩ := abs_le.1 hMert
  obtain ⟨h3, h4⟩ := abs_le.1 hcA
  obtain ⟨h5, h6⟩ := abs_le.1 hE
  rw [abs_le]; constructor <;> linarith

/-- `Σ_{d≤N} log²(N/d) ≤ 6N`. -/
theorem sum_log_div_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Icc 1 N, Real.log ((N : ℝ) / d) ^ 2 ≤ 6 * N := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hexp : ∑ d ∈ Icc 1 N, Real.log ((N : ℝ) / d) ^ 2
      = N * Real.log N ^ 2 - 2 * Real.log N * TDLean.Spectral.Chebyshev.Tlog N
        + ∑ d ∈ Icc 1 N, Real.log d ^ 2 := by
    rw [TDLean.Spectral.Chebyshev.Tlog, mul_sum]
    have : ∀ d ∈ Icc 1 N, Real.log ((N : ℝ) / d) ^ 2
        = Real.log N ^ 2 - 2 * Real.log N * Real.log d + Real.log d ^ 2 := fun d hd => by
      rw [mem_Icc] at hd
      have : (0 : ℝ) < d := by exact_mod_cast hd.1
      rw [Real.log_div (by positivity) (by positivity)]; ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib]
    simp
  have hT := TDLean.Spectral.MertensVonMangoldt.Tlog_lower' N
  have hS := (Slog2_bracket N hN).2
  rw [Slog2_eq] at hS
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hNR
  have hsq : Real.log N ≤ 2 * Real.sqrt N := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < N))
    rw [Real.log_sqrt (by linarith)] at h1
    linarith
  have hsq2 : Real.log N ^ 2 ≤ 4 * N := by
    have := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ N)
    nlinarith
  rw [hexp]
  unfold Alsq at hS
  nlinarith

/-- `|Σ_{m≤⌊x⌋} log² m − A(x)| ≤ 2 + 2 log² x`, `x = N/d`. -/
theorem Slog2_floor (N d : ℕ) (hd : 1 ≤ d) (hdN : d ≤ N) :
    |∑ m ∈ Icc 1 (N / d), Real.log m ^ 2 - Alsq ((N : ℝ) / d)|
      ≤ 2 + 2 * Real.log ((N : ℝ) / d) ^ 2 := by
  obtain ⟨hM, h1, h2⟩ := floor_facts N d hd hdN
  have hM1 : (1 : ℝ) ≤ (N / d : ℕ) := by exact_mod_cast hM
  obtain ⟨hlo, hhi⟩ := Slog2_bracket (N / d) hM
  rw [Slog2_eq] at hlo hhi
  have hA : 0 ≤ Alsq ((N : ℝ) / d) - Alsq (N / d : ℕ) ∧
      Alsq ((N : ℝ) / d) - Alsq (N / d : ℕ) ≤ Real.log ((N : ℝ) / d) ^ 2 := by
    rcases h1.lt_or_eq with hlt | heq
    · obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξ⟩ := exists_hasDerivAt_eq_slope Alsq
        (fun t => Real.log t * Real.log t) hlt
        (fun t ht => (dAlsq t (by linarith [ht.1])).continuousAt.continuousWithinAt)
        (fun t ht => dAlsq t (by linarith [ht.1]))
      have hpos : 0 < (N : ℝ) / d - (N / d : ℕ) := by linarith
      have hlt1 : (N : ℝ) / d - (N / d : ℕ) < 1 := by linarith
      rw [eq_div_iff hpos.ne'] at hξ
      have hb1 := lnsq_mono 1 ξ le_rfl (by linarith)
      rw [Real.log_one, mul_zero] at hb1
      have hb2 := lnsq_mono ξ ((N : ℝ) / d) (by linarith) hξ2.le
      rw [← hξ, sq]
      constructor
      · positivity
      · nlinarith
    · rw [← heq, sub_self]; exact ⟨le_rfl, sq_nonneg _⟩
  have hLL := lnsq_mono _ _ hM1 h1
  rw [abs_le]; constructor <;> nlinarith

/-- **Selberg's symmetry formula** (summatory form), proved:
`Σ_{n≤N} Λ(n) log n + Σ_{mn≤N} Λ(m)Λ(n) = 2N log N + O(N)`. -/
theorem selberg_symmetry_formula : SelbergRForm.SelbergSummatory := by
  obtain ⟨C3, hC3⟩ := sum_moebius_logsq_asymp
  refine ⟨C3 + 32, fun N hN => ?_⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← TDLean.Spectral.SelbergRForm.sum_Lam2_eq,
    TDLean.Spectral.SelbergSymmetry.selberg_summatory]
  set r : ℕ → ℝ := fun d => ∑ m ∈ Icc 1 (N / d), Real.log m ^ 2 - Alsq ((N : ℝ) / d)
  have hsplit : ∑ d ∈ Icc 1 N, (μ d : ℝ) * ∑ m ∈ Icc 1 (N / d), Real.log m ^ 2
      = N * ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d) ^ 2
        - 2 * N * ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d)
        + 2 * N * ∑ d ∈ Icc 1 N, (μ d : ℝ) / d
        + ∑ d ∈ Icc 1 N, (μ d : ℝ) * r d := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    simp only [r, Alsq]; ring
  have hR : |∑ d ∈ Icc 1 N, (μ d : ℝ) * r d| ≤ 14 * N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∑ d ∈ Icc 1 N, |(μ d : ℝ) * r d|
        ≤ ∑ d ∈ Icc 1 N, (2 + 2 * Real.log ((N : ℝ) / d) ^ 2) := by
      refine sum_le_sum fun d hd => ?_
      rw [mem_Icc] at hd
      rw [abs_mul]
      have h := Slog2_floor N d hd.1 hd.2
      have hm := abs_moebius_real d
      calc |(μ d : ℝ)| * |r d| ≤ 1 * (2 + 2 * Real.log ((N : ℝ) / d) ^ 2) := by
            gcongr
        _ = _ := one_mul _
    refine this.trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have := sum_log_div_sq_le N hN
    simp only [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    linarith
  have h2 := hC3 N hN
  have h1 := abs_sum_moebius_log_le N hN
  have h0 := abs_sum_moebius_div_le N
  rw [hsplit]
  generalize ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d) ^ 2 = A2 at h2 ⊢
  generalize ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d) = A1 at h1 ⊢
  generalize ∑ d ∈ Icc 1 N, (μ d : ℝ) / d = A0 at h0 ⊢
  generalize ∑ d ∈ Icc 1 N, (μ d : ℝ) * r d = R at hR ⊢
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  obtain ⟨b1, b2⟩ := abs_le.1 h1
  obtain ⟨c1, c2⟩ := abs_le.1 h0
  obtain ⟨d1, d2⟩ := abs_le.1 hR
  rw [abs_le]; constructor <;> nlinarith


/-- Selberg's formula in ψ-form: `ψ(N) log N + Σ_{d≤N} Λ(d) ψ(N/d) = 2N log N + O(N)`. -/
theorem selberg_psi_form : SelbergRForm.SelbergPsiForm :=
  SelbergRForm.selberg_forms_iff.1 selberg_symmetry_formula

/-- The R-form, now unconditional: `R(N) log N + Σ_{d≤N} Λ(d) R(N/d) = O(N)`,
`R = ψ − id`. -/
theorem selberg_R_form_bound :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → |SelbergRForm.Rform N| ≤ C * N := by
  obtain ⟨C, hC⟩ := selberg_symmetry_formula
  exact ⟨C + ChebyshevBound.Kup + 1, SelbergRForm.selberg_R_form_of_summatory C hC⟩

end Selberg

end TDLean.Spectral.SumLogSq
