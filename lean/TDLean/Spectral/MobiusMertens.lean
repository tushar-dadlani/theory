/-
  TDLean.Spectral.MobiusMertens

  ORACLE: spectral-theory/MobiusMertens.v

  WHAT IS PROVED. Two exact finite identities; no bounds, no asymptotics.
  * `conv_swap`: for every `g : ℕ → ℝ` and every `N`, with `G_g(y) = Σ_{m≤y} g(m)/m` (`Ginv`),
    `Σ_{d≤N} (μ(d)/d)·G_g(⌊N/d⌋) = Σ_{n≤N} (1/n)·Σ_{d∣n} μ(d) g(n/d)` — the hyperbola swap
    (`SelbergSum.hyperbola_swap`) applied to `F(d, m) = μ(d) g(m)/(dm)`.
  * `mob_mertens_one`: the instance `g = 1`: `Σ_{d≤N} (μ(d)/d)·H(⌊N/d⌋) = 1` for `N ≥ 1`,
    `H` the harmonic number (`μ * 1 = [n = 1]`).
  Both Rocq results ported, plus the definition `Ginv`.

  MATHLIB IDENTIFICATIONS.
  * Rocq `mu` = `ArithmeticFunction.moebius` (`DirichletConv.mu_eq_moebius`), `Rls (seq 1 N)` =
    `∑ n ∈ Icc 1 N` (`SelbergSum.Rls_seq`), `Rls (divisors n)` = `∑ d ∈ n.divisors`
    (`RealMobius.Rls_divisors`), `Harm N = harmonic N` (`HarmonicSum.Harm_eq_harmonic`).
  * `conv_swap_arith`: for `g : ArithmeticFunction ℝ`,
    `Σ_{d≤N} μ(d)/d · Σ_{m≤N/d} g(m)/m = Σ_{n≤N} ((μ : ArithmeticFunction ℝ) * g)(n)/n`,
    `*` the Dirichlet convolution.
  * `sum_moebius_div_mul_harmonic`: `Σ_{d≤N} μ(d)/d · harmonic ⌊N/d⌋ = 1` (`N ≥ 1`).
  * Beyond Rocq (the header's `g = log` bullet, not proved in the Rocq file):
    `sum_moebius_div_mul_logsum`: `Σ_{d≤N} μ(d)/d · Σ_{m≤N/d} log m / m = Σ_{n≤N} Λ(n)/n`,
    from `μ * log = Λ` (`ArithmeticFunction.moebius_mul_log_eq_vonMangoldt`).

  WHAT IS NOT PROVED. The header calls this "Step 2d" of a Selberg route. Nothing here is a
  bound: in particular not `|Σ_{d≤N} μ(d)/d| ≤ 1`, nor any `O(·)` estimate of a Möbius-weighted
  sum, which is what turning `SelbergSum.selberg_sum_eq` (`Σ_{d≤N} μ(d) S(N/d)`) into
  `2N log N + O(N)` would need. Those bounds, and Selberg's summatory formula
  (`SelbergRForm.SelbergSummatory`), are proved downstream in `SumLogSq`; not in Rocq. The
  `g = 1` identity is exact and is the kind of input that argument uses (with the
  `harmonic = log + γ + O(1/y)` expansion it gives `Σ μ(d)/d · (log(N/d) + γ) = 1 + O(1)`-type
  statements), but that step is not taken.

  FINDINGS. True as stated, nothing vacuous. `mob_mertens_one` needs `1 ≤ N` (at `N = 0` the
  sum is `0`); `conv_swap` holds for every `N` and every `g` (the value `g 0` never enters).
  The name "Mertens" refers to the `g = log` instance `Σ Λ(n)/n`, which the Rocq file only
  mentions; it is proved here. Rocq "Axiom-clean"; Lean `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.SelbergSum
import TDLean.Spectral.HarmonicSum
import TDLean.Spectral.MuLog

namespace TDLean.Spectral.MobiusMertens

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open TDLean.Spectral.RealMobius (Rls Rls_ext Rls_scal Rls_divisors)
open TDLean.Spectral.VonMangoldtGlobal (divisors)
open TDLean.Spectral.DirichletConv (mu mu_eq_moebius)
open TDLean.Spectral.SelbergSum (Rls_seq)
open TDLean.Spectral.SelbergSymmetry (sum_Icc_divisors)
open TDLean.Spectral.HarmonicSum (Harm Harm_eq_harmonic)

/-- Rocq `Ginv g y = Σ_{m≤y} g(m)/m`. -/
noncomputable def Ginv (g : ℕ → ℝ) (y : ℕ) : ℝ :=
  Rls (List.range' 1 y) (fun m => g m / (m : ℝ))

theorem Ginv_eq (g : ℕ → ℝ) (y : ℕ) : Ginv g y = ∑ m ∈ Icc 1 y, g m / (m : ℝ) := Rls_seq _ _

/-- `conv_swap` over `Finset`s and mathlib's `μ`. -/
theorem conv_swap_finset (g : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * ∑ m ∈ Icc 1 (N / d), g m / (m : ℝ)
      = ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ * ∑ d ∈ n.divisors, (μ d : ℝ) * g (n / d) := by
  have h1 : ∀ d ∈ Icc 1 N, (μ d : ℝ) / d * ∑ m ∈ Icc 1 (N / d), g m / (m : ℝ)
      = ∑ m ∈ Icc 1 (N / d), (fun d m => (μ d : ℝ) * g m / ((d : ℝ) * m)) d m := by
    intro d _
    rw [mul_sum]; refine sum_congr rfl fun m _ => ?_
    simp only; rw [div_mul_div_comm]
  rw [sum_congr rfl h1, ← sum_Icc_divisors]
  refine sum_congr rfl fun n hn => ?_
  rw [mul_sum]; refine sum_congr rfl fun d hd => ?_
  have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hprod : ((d : ℝ) * ((n / d : ℕ) : ℝ)) = n := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdn]
  simp only [hprod]; rw [div_eq_mul_inv]; ring

/-- ORACLE: spectral-theory/MobiusMertens.v : conv_swap.
    `Σ_{d≤N} (μ(d)/d) G_g(⌊N/d⌋) = Σ_{n≤N} (1/n) Σ_{d∣n} μ(d) g(n/d)`, every `g`, every `N`. -/
theorem conv_swap (g : ℕ → ℝ) (N : ℕ) :
    Rls (List.range' 1 N) (fun d => (mu d : ℝ) / (d : ℝ) * Ginv g (N / d))
      = Rls (List.range' 1 N)
          (fun n => (n : ℝ)⁻¹ * Rls (divisors n) (fun d => (mu d : ℝ) * g (n / d))) := by
  simp only [Rls_seq, Rls_divisors, Ginv_eq, mu_eq_moebius]
  exact conv_swap_finset g N

/-- mathlib form of `conv_swap`: for `g : ArithmeticFunction ℝ`,
    `Σ_{d≤N} μ(d)/d · Σ_{m≤N/d} g(m)/m = Σ_{n≤N} (μ * g)(n)/n` (Dirichlet convolution). -/
theorem conv_swap_arith (g : ArithmeticFunction ℝ) (N : ℕ) :
    ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * ∑ m ∈ Icc 1 (N / d), g m / (m : ℝ)
      = ∑ n ∈ Icc 1 N, (((μ : ArithmeticFunction ℝ) * g) n) / n := by
  rw [conv_swap_finset]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => ((μ : ArithmeticFunction ℝ) a) * g b),
    div_eq_mul_inv, mul_comm]
  simp [intCoe_apply]

/-- mathlib form of `mob_mertens_one`: `Σ_{d≤N} μ(d)/d · harmonic ⌊N/d⌋ = 1` for `N ≥ 1`. -/
theorem sum_moebius_div_mul_harmonic (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * (harmonic (N / d) : ℝ) = 1 := by
  have hH : ∀ y : ℕ, (harmonic y : ℝ) = ∑ m ∈ Icc 1 y, (fun _ => (1 : ℝ)) m / (m : ℝ) := by
    intro y
    rw [← Harm_eq_harmonic, HarmonicSum.Harm, Rls_seq]
    simp [one_div]
  simp only [hH]
  rw [conv_swap_finset]
  have h2 : ∀ n ∈ Icc 1 N, (n : ℝ)⁻¹ * ∑ d ∈ n.divisors, (μ d : ℝ) * (fun _ => (1 : ℝ)) (n / d)
      = if n = 1 then 1 else 0 := by
    intro n _
    simp only [mul_one, RealMobius.sum_moebius_divisors_real]
    split_ifs with h <;> simp [h]
  rw [sum_congr rfl h2, sum_ite_eq' (Icc 1 N) 1 (fun _ => (1 : ℝ))]
  simp [mem_Icc, hN]

/-- ORACLE: spectral-theory/MobiusMertens.v : mob_mertens_one.
    `Σ_{d≤N} (μ(d)/d) H(⌊N/d⌋) = 1` for `N ≥ 1`. -/
theorem mob_mertens_one (N : ℕ) (hN : 1 ≤ N) :
    Rls (List.range' 1 N) (fun d => (mu d : ℝ) / (d : ℝ) * Harm (N / d)) = 1 := by
  simp only [Rls_seq, Harm_eq_harmonic, mu_eq_moebius]
  exact sum_moebius_div_mul_harmonic N hN

/-- Beyond Rocq (the header's `g = log` instance): `Σ_{d≤N} μ(d)/d · Σ_{m≤N/d} log m / m
    = Σ_{n≤N} Λ(n)/n`, from `μ * log = Λ`. Every `N`. -/
theorem sum_moebius_div_mul_logsum (N : ℕ) :
    ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * ∑ m ∈ Icc 1 (N / d), Real.log m / (m : ℝ)
      = ∑ n ∈ Icc 1 N, Λ n / n := by
  have h := conv_swap_arith ArithmeticFunction.log N
  simp only [log_apply, moebius_mul_log_eq_vonMangoldt] at h
  exact h

end TDLean.Spectral.MobiusMertens
