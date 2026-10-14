/-
  TDLean.Spectral.SelbergSymmetry

  ORACLE: spectral-theory/SelbergSymmetry.v

  WHAT IS PROVED. Selberg's POINTWISE identity, not his symmetry formula. With
  `Lam2 n = Λ(n) log n + Σ_{d∣n} Λ(d) Λ(n/d)`:
  * `selberg_symmetry`: `Lam2 n = Σ_{d∣n} μ(d) log²(n/d)` for `n ≥ 1`, i.e.
    `Λ·log + Λ * Λ = μ * log²` as arithmetic functions;
  * from `logsq_dsum`: `Σ_{d∣n} Lam2 d = log² n` (`n ≥ 1`), and general real Möbius inversion
    (`rmobius`), with the divisor swap `Σ_{d∣n} Σ_{e∣d} G e (d/e) = Σ_{e∣n} Σ_{f∣n/e} G e f`
    (`dconv_dsum`) and `Rls_add`.
  All 5 Rocq results are ported with their names.

  Not proved in this file (nor in Rocq): the summatory Selberg symmetry formula
  `Σ_{n≤x} Λ(n) log n + Σ_{mn≤x} Λ(m)Λ(n) = 2x log x + O(x)`. Its analytic half — bounds on
  `Σ_{d≤x} μ(d)/d` and `Σ_{d≤x} μ(d) log(x/d)/d` — is supplied later, in
  `SumLogSq`, which proves the formula (`SumLogSq.selberg_symmetry_formula`). What this module
  adds toward it is the exact combinatorial first step (`selberg_summatory`, `sum_Lam2_eq_psi`):
  `Σ_{n≤N} Lam2 n = Σ_{d≤N} μ(d) Σ_{m≤N/d} log² m`, and its left side equals
  `Σ_{n≤N} Λ(n) log n + Σ_{d≤N} Λ(d) ψ(N/d)` with the repository's `ψ = TDLean.PNT.psi`.
  Wave 4's `SelbergEndgame` (the `ψ(N) − N` setup), `MertensVonMangoldt` (`|Σ Λ(d)/d − log N|
  ≤ 2 log 2 + 2`) and `MuLog` (`Λ = μ * log`, of which this is the `log²` analogue) are the
  neighbouring pieces; none of them contains the asymptotic formula either.

  MATHLIB IDENTIFICATIONS.
  * Rocq `Lam` = `ArithmeticFunction.vonMangoldt` (`VonMangoldtGlobal.Lam_eq_vonMangoldt`),
    `mu` = `ArithmeticFunction.moebius` (`DirichletConv.mu_eq_moebius`), `Rls (divisors n)` =
    `∑ d ∈ n.divisors` (`RealMobius.Rls_divisors`).
  * `Lam2 n = (Λ.pmul log + Λ * Λ) n` (`Lam2_eq_arith`) and the identity is
    `Λ.pmul log + Λ * Λ = μ * log.pmul log` in `ArithmeticFunction ℝ` (`selberg_symmetry_arith`).
  * `rmobius` is `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq` (→ direction).
  * `logsq_dsum` is `(Λ.pmul log + Λ * Λ) * ζ = log.pmul log` (`logsq_dsum_arith`): `log` is a
    derivation of the Dirichlet ring, and `Λ * ζ = log`.

  FINDINGS. All true as stated; nothing vacuous. The hypothesis `1 ≤ n` is unnecessary in
  `dconv_dsum`, `logsq_dsum` and `selberg_symmetry` (at `n = 0` the divisor lists are empty,
  `log 0 = 0`, `Λ 0 = 0`): `logsq_dsum'`, `selberg_symmetry'`. The name says "symmetry
  formula"; the content is the pointwise identity Selberg's formula is derived from.
  Rocq "Axiom-clean"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MuLog
import TDLean.PNT.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.Floor.Semifield

namespace TDLean.Spectral.SelbergSymmetry

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open TDLean.Spectral.RealMobius (Rls Rls_divisors)
open TDLean.Spectral.VonMangoldtGlobal (divisors Lam Lam_eq_vonMangoldt)
open TDLean.Spectral.DirichletConv (mu mu_eq_moebius)

/-! ## A. General real Möbius inversion -/

/-- ORACLE: spectral-theory/SelbergSymmetry.v : rmobius.
(mathlib's `sum_eq_iff_sum_mul_moebius_eq`.) -/
theorem rmobius (F G : ℕ → ℝ) (hG : ∀ m, 1 ≤ m → G m = Rls (divisors m) F) (n : ℕ)
    (hn : 1 ≤ n) : Rls (divisors n) (fun d => (mu d : ℝ) * G (n / d)) = F n := by
  rw [Rls_divisors]
  simp only [mu_eq_moebius]
  have h := (sum_eq_iff_sum_mul_moebius_eq (f := F) (g := G)).mp
    (fun m hm => by rw [hG m hm, Rls_divisors]) n hn
  rw [← h, Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℝ) * G b)]

/-! ## B. The second divisor swap -/

/-- mathlib form of `dconv_dsum`, every `n`. -/
theorem dconv_dsum_finset (G : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, G e (d / e)
      = ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, G e f := by
  rw [← Nat.sum_div_divisors n (fun d => ∑ e ∈ d.divisors, G e (d / e))]
  rw [TDLean.Spectral.MuLog.div_swap_finset (fun k e => G e (n / k / e)) n]
  refine sum_congr rfl fun e _ => ?_
  rw [← Nat.sum_div_divisors (n / e) (fun f => G e f)]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- ORACLE: spectral-theory/SelbergSymmetry.v : dconv_dsum. -/
theorem dconv_dsum (G : ℕ → ℕ → ℝ) (n : ℕ) (_hn : 1 ≤ n) :
    Rls (divisors n) (fun d => Rls (divisors d) (fun e => G e (d / e)))
      = Rls (divisors n) (fun e => Rls (divisors (n / e)) (fun f => G e f)) := by
  simp only [Rls_divisors]
  exact dconv_dsum_finset G n

/-! ## C. `Σ_{d∣n} Lam2 d = log² n`, hence `Lam2 = μ * log²` -/

/-- ORACLE: spectral-theory/SelbergSymmetry.v : Rls_add. -/
theorem Rls_add {A : Type*} (f g : A → ℝ) (l : List A) :
    Rls l (fun x => f x + g x) = Rls l f + Rls l g := by
  simp [Rls, List.sum_map_add]

/-- Rocq `Lam2 n = Lam n · ln n + Σ_{d∣n} Lam d · Lam (n/d)`. -/
noncomputable def Lam2 (n : ℕ) : ℝ :=
  Lam n * Real.log n + Rls (divisors n) (fun d => Lam d * Lam (n / d))

/-- `Lam2` in mathlib's terms: `Λ(n) log n + Σ_{d∣n} Λ(d) Λ(n/d)`. -/
theorem Lam2_eq (n : ℕ) :
    Lam2 n = Λ n * Real.log n + ∑ d ∈ n.divisors, Λ d * Λ (n / d) := by
  simp only [Lam2, Rls_divisors, Lam_eq_vonMangoldt]

/-- `Lam2 = Λ·log + Λ * Λ` as an arithmetic function over `ℝ`. -/
theorem Lam2_eq_arith (n : ℕ) :
    Lam2 n = (pmul (Λ : ArithmeticFunction ℝ) log + (Λ : ArithmeticFunction ℝ) * Λ) n := by
  rw [Lam2_eq, add_apply, pmul_apply, log_apply, mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => Λ a * Λ b)]

/-- mathlib form of `logsq_dsum`, every `n`. -/
theorem logsq_dsum' (n : ℕ) : ∑ d ∈ n.divisors, Lam2 d = Real.log n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  simp only [Lam2_eq, sum_add_distrib]
  rw [dconv_dsum_finset (fun e f => Λ e * Λ f) n]
  have h1 : ∀ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, Λ e * Λ f = Λ e * Real.log (n / e : ℕ) :=
    fun e _ => by rw [← mul_sum, vonMangoldt_sum]
  rw [sum_congr rfl h1, ← sum_add_distrib]
  have h2 : ∀ d ∈ n.divisors, Λ d * Real.log d + Λ d * Real.log (n / d : ℕ)
      = Real.log n * Λ d := fun d hd => by
    have hd' := Nat.mem_divisors.mp hd
    have hdpos : (d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    have hq : ((n / d : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
    rw [← mul_add, ← Real.log_mul hdpos hq, ← Nat.cast_mul, Nat.mul_div_cancel' hd'.1, mul_comm]
  rw [sum_congr rfl h2, ← mul_sum, vonMangoldt_sum, sq]

/-- ORACLE: spectral-theory/SelbergSymmetry.v : logsq_dsum. `Σ_{d∣n} Lam2 d = log² n`. -/
theorem logsq_dsum (n : ℕ) (_hn : 1 ≤ n) : Rls (divisors n) Lam2 = Real.log n ^ 2 := by
  rw [Rls_divisors]; exact logsq_dsum' n

/-- `logsq_dsum` in the Dirichlet ring: `(Λ·log + Λ * Λ) * ζ = log·log`. -/
theorem logsq_dsum_arith :
    (pmul (Λ : ArithmeticFunction ℝ) log + (Λ : ArithmeticFunction ℝ) * Λ)
        * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) = pmul log log := by
  ext n
  rw [coe_mul_zeta_apply, pmul_apply, log_apply]
  simp only [← Lam2_eq_arith]
  rw [logsq_dsum', sq]

/-- ORACLE: spectral-theory/SelbergSymmetry.v : selberg_symmetry.
Selberg's identity `Λ(n) log n + Σ_{d∣n} Λ(d)Λ(n/d) = Σ_{d∣n} μ(d) log²(n/d)`, `n ≥ 1`. -/
theorem selberg_symmetry (n : ℕ) (hn : 1 ≤ n) :
    Lam2 n = Rls (divisors n) (fun d => (mu d : ℝ) * Real.log ((n / d : ℕ) : ℝ) ^ 2) := by
  symm
  exact rmobius Lam2 (fun m => Real.log m ^ 2) (fun m hm => (logsq_dsum m hm).symm) n hn

/-- `selberg_symmetry` in mathlib's terms, every `n`. -/
theorem selberg_symmetry' (n : ℕ) :
    Λ n * Real.log n + ∑ d ∈ n.divisors, Λ d * Λ (n / d)
      = ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← Lam2_eq, selberg_symmetry n hn, Rls_divisors]
  simp only [mu_eq_moebius]

/-- Selberg's identity in the Dirichlet ring `ArithmeticFunction ℝ`:
`Λ·log + Λ * Λ = μ * log·log`. -/
theorem selberg_symmetry_arith :
    pmul (Λ : ArithmeticFunction ℝ) log + (Λ : ArithmeticFunction ℝ) * Λ
      = (μ : ArithmeticFunction ℝ) * pmul log log := by
  rw [← logsq_dsum_arith, mul_comm (μ : ArithmeticFunction ℝ), mul_assoc,
    coe_zeta_mul_coe_moebius, mul_one]

/-! ## Toward the summatory formula: the exact combinatorial step -/

/-- The hyperbola reindexing `Σ_{n≤N} Σ_{d∣n} g d (n/d) = Σ_{d≤N} Σ_{m≤N/d} g d m`. -/
theorem sum_Icc_divisors (g : ℕ → ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, g d (n / d)
      = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), g d m := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2, x.1 / x.2⟩) (fun y _ => ⟨y.1 * y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hx
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hx ⊢
    obtain ⟨⟨hn1, hnN⟩, hdn, -⟩ := hx
    have hd := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hdle := Nat.le_of_dvd (by omega) hdn
    refine ⟨⟨hd, hdle.trans hnN⟩, Nat.div_pos hdle hd, Nat.div_le_div_right hnN⟩
  · rintro ⟨d, m⟩ hy
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hy ⊢
    obtain ⟨⟨hd1, hdN⟩, hm1, hmN⟩ := hy
    have h1 : d * m ≤ d * (N / d) := Nat.mul_le_mul_left d hmN
    have h2 : d * (N / d) ≤ N := Nat.mul_div_le N d
    refine ⟨⟨Nat.mul_pos (by omega) (by omega), h1.trans h2⟩, Dvd.intro m rfl, ?_⟩
    exact (Nat.mul_pos (by omega) (by omega)).ne'
  · rintro ⟨n, d⟩ hx
    simp only [mem_sigma, Nat.mem_divisors] at hx
    simp only [Nat.mul_div_cancel' hx.2.1]
  · rintro ⟨d, m⟩ hy
    simp only [mem_sigma, mem_Icc] at hy
    simp only [Nat.mul_div_cancel_left m (show 0 < d by omega)]
  · intro x _; rfl

/-- Summing `selberg_symmetry`: `Σ_{n≤N} Lam2 n = Σ_{d≤N} μ(d) Σ_{m≤N/d} log² m`. -/
theorem selberg_summatory (N : ℕ) :
    ∑ n ∈ Icc 1 N, Lam2 n
      = ∑ d ∈ Icc 1 N, (μ d : ℝ) * ∑ m ∈ Icc 1 (N / d), Real.log m ^ 2 := by
  have h : ∀ n ∈ Icc 1 N, Lam2 n
      = ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) ^ 2 := fun n hn => by
    rw [Lam2_eq]; exact selberg_symmetry' n
  rw [sum_congr rfl h, sum_Icc_divisors (fun d m => (μ d : ℝ) * Real.log (m : ℝ) ^ 2)]
  simp only [mul_sum]

/-- The summatory `Λ * Λ` through the repository's `ψ = TDLean.PNT.psi`:
`Σ_{mn≤N} Λ(m)Λ(n) = Σ_{d≤N} Λ(d) ψ(N/d)`. -/
theorem sum_vonMangoldt_conv_eq_psi (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, Λ d * Λ (n / d)
      = ∑ d ∈ Icc 1 N, Λ d * TDLean.PNT.psi ((N : ℝ) / d) := by
  rw [sum_Icc_divisors (fun d m => Λ d * Λ m)]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sum, TDLean.PNT.psi, Nat.floor_div_natCast, Nat.floor_natCast]
  have hr : ∀ M : ℕ, range (M + 1) = insert 0 (Icc 1 M) := fun M => by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hr (N / d), sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]

/-- The left side of Selberg's formula, exactly:
`Σ_{n≤N} Lam2 n = Σ_{n≤N} Λ(n) log n + Σ_{d≤N} Λ(d) ψ(N/d)`. -/
theorem sum_Lam2_eq_psi (N : ℕ) :
    ∑ n ∈ Icc 1 N, Lam2 n
      = ∑ n ∈ Icc 1 N, Λ n * Real.log n + ∑ d ∈ Icc 1 N, Λ d * TDLean.PNT.psi ((N : ℝ) / d) := by
  simp only [Lam2_eq, sum_add_distrib, sum_vonMangoldt_conv_eq_psi]

end TDLean.Spectral.SelbergSymmetry
