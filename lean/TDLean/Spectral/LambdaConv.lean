/-
  TDLean.Spectral.LambdaConv

  ORACLE: spectral-theory/LambdaConv.v

  WHAT IS PROVED. For every `G : ℕ → ℂ` that is completely multiplicative on `ℕ_{≥1}`
  (`G(de) = G(d)G(e)` for `d, e ≥ 1`) and every `n ≥ 1`:
  `Σ_{d ∣ n} (Λ(d) G(d)) · G(n/d) = log n · G(n)` (`lambda_conv`). Helpers: `Rsl = Rls`
  (`Rsl_Rls`), `Σ_{d ∣ n} Λ(d) = log n` in `Rls` form (`vonmangoldt_Rls`), and pulling a
  constant out of a complex list sum (`Cls_scal_r`). All 4 Rocq results are ported.

  The Rocq header's application — with `G(n) = χ(n) n^{−s}` this is the coefficient identity
  behind `Φ(s, χ)·L(s, χ) = −L'(s, χ)` — is a header comment: the Rocq file forms no Dirichlet
  series, no `L(s, χ)` and no derivative. Here the instance `G(n) = χ(n) n^{−s}` for a mathlib
  `DirichletCharacter` is proved completely multiplicative and the pointwise identity is
  stated for it (`lambda_conv_dirichletCharacter`); still no `L`-series (mathlib's are in the
  banned `LSeries` tree).

  TRANSCRIPTION. Rocq `C`, `Cmul`, `RtoC` are `ℂ`, `*`, the cast `ℝ → ℂ` (`ComplexField`
  bridge); `Cls` is `CListSum.Cls`, `Rls` is `RealMobius.Rls`, `Rsl` is `VonMangoldtReal.Rsl`,
  `divisors` is `Totient.divisors`, `Lam` is `VonMangoldtReal.Lam` (`ln ∘ vexp`), Rocq `ln` of
  a positive natural is `Real.log`.

  MATHLIB IDENTIFICATIONS. `Lam = ArithmeticFunction.vonMangoldt`
  (`VonMangoldtReal.Lam_eq_vonMangoldt`) — and `= VonMangoldtGlobal.Lam`
  (`VonMangoldtReal.Lam_eq_global`), the re-proof against the global `Λ` that the Rocq header
  asks for (`lambda_conv_global`). `vonmangoldt_Rls` is mathlib's `vonMangoldt_sum`;
  `lambda_conv_mathlib` is the identity as a `Finset` sum over `Nat.divisors` with mathlib's
  `Λ`, and `lambda_conv_antidiagonal` is the same as the Dirichlet-convolution coefficient
  `Σ_{de = n} Λ(d)G(d)·G(e)` over `Nat.divisorsAntidiagonal`.

  FINDINGS. True as stated. As the Rocq header says, the file is REDUNDANT with
  `CVonMangoldtZeta.conv_term_eq` (not yet ported) except for the generality in `G`;
  `Cls_scal_r` also exists in `CVonMangoldtZeta.v` (for `f : A → C`; here `f : ℕ → ℝ`).
  Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.VonMangoldtReal
import TDLean.Spectral.RealMobius
import TDLean.Spectral.CListSum
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace TDLean.Spectral.LambdaConv

open ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls Rls_cons Rls_divisors)
open TDLean.Spectral.CListSum (Cls Cls_cons Cls_ext Cls_eq_finset_sum)
open TDLean.Spectral.VonMangoldtReal (Rsl Lam Lam_eq_vonMangoldt Lam_eq_global)
open TDLean.Spectral.Totient (divisors divisors_nodup divisors_toFinset mem_divisors)

/-- ORACLE: spectral-theory/LambdaConv.v : Rsl_Rls. -/
theorem Rsl_Rls (f : ℕ → ℝ) (l : List ℕ) : Rsl f l = Rls l f := by
  rw [VonMangoldtReal.Rsl_eq]; rfl

/-- ORACLE: spectral-theory/LambdaConv.v : vonmangoldt_Rls. `Σ_{d ∣ n} Λ(d) = log n`. -/
theorem vonmangoldt_Rls (n : ℕ) (_hn : 1 ≤ n) : Rls (divisors n) Lam = Real.log n := by
  rw [← VonMangoldtGlobal.divisors_eq_totient_divisors, Rls_divisors]
  exact VonMangoldtReal.vonmangoldt_R_mathlib n

/-- ORACLE: spectral-theory/LambdaConv.v : Cls_scal_r. `Σ (f d)·c = (Σ f d)·c`. -/
theorem Cls_scal_r (l : List ℕ) (f : ℕ → ℝ) (c : ℂ) :
    Cls l (fun d => (f d : ℂ) * c) = (Rls l f : ℂ) * c := by
  induction l with
  | nil => simp [Cls, Rls]
  | cons a l ih => rw [Cls_cons, ih, Rls_cons]; push_cast; ring

/-- ORACLE: spectral-theory/LambdaConv.v : lambda_conv.
For `G` completely multiplicative on `n ≥ 1`: `Σ_{d ∣ n} Λ(d)G(d)·G(n/d) = log n · G(n)`. -/
theorem lambda_conv (G : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hmul : ∀ d e, 1 ≤ d → 1 ≤ e → G (d * e) = G d * G e) :
    Cls (divisors n) (fun d => (Lam d : ℂ) * G d * G (n / d)) = (Real.log n : ℂ) * G n := by
  rw [← vonmangoldt_Rls n hn, ← Cls_scal_r]
  refine Cls_ext _ _ _ fun d hd => ?_
  obtain ⟨hdn, -⟩ := mem_divisors.1 hd
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
  have he1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd1
  rw [mul_assoc, ← hmul d (n / d) hd1 he1, Nat.mul_div_cancel' hdn]

/-- `lambda_conv` with mathlib's `Λ` and `Nat.divisors`. -/
theorem lambda_conv_mathlib (G : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hmul : ∀ d e, 1 ≤ d → 1 ≤ e → G (d * e) = G d * G e) :
    ∑ d ∈ n.divisors, (Λ d : ℂ) * G d * G (n / d) = (Real.log n : ℂ) * G n := by
  rw [← lambda_conv G n hn hmul, Cls_eq_finset_sum _ (divisors_nodup n), divisors_toFinset]
  simp only [Lam_eq_vonMangoldt]

/-- The same as a Dirichlet-convolution coefficient: `((Λ·G) ∗ G)(n) = log n · G(n)`. -/
theorem lambda_conv_antidiagonal (G : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hmul : ∀ d e, 1 ≤ d → 1 ≤ e → G (d * e) = G d * G e) :
    ∑ x ∈ n.divisorsAntidiagonal, (Λ x.1 : ℂ) * G x.1 * G x.2 = (Real.log n : ℂ) * G n := by
  rw [← lambda_conv_mathlib G n hn hmul,
    Nat.sum_divisorsAntidiagonal (fun a b => (Λ a : ℂ) * G a * G b)]

/-- `lambda_conv` against `VonMangoldtGlobal.Lam` (the Rocq header's request). -/
theorem lambda_conv_global (G : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hmul : ∀ d e, 1 ≤ d → 1 ≤ e → G (d * e) = G d * G e) :
    Cls (divisors n) (fun d => (VonMangoldtGlobal.Lam d : ℂ) * G d * G (n / d))
      = (Real.log n : ℂ) * G n := by
  simp only [← Lam_eq_global]; exact lambda_conv G n hn hmul

/-! ## The twisted instance `G(n) = χ(n) n^{−s}` -/

/-- `n ↦ χ(n) n^{−s}` is completely multiplicative, for a Dirichlet character `χ`. -/
theorem chi_cpow_mul {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) (d e : ℕ) :
    χ ((d * e : ℕ) : ZMod N) * ((d * e : ℕ) : ℂ) ^ (-s)
      = (χ d * (d : ℂ) ^ (-s)) * (χ e * (e : ℂ) ^ (-s)) := by
  have hc : ((d * e : ℕ) : ℂ) ^ (-s) = (d : ℂ) ^ (-s) * (e : ℂ) ^ (-s) := by
    have := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      (Nat.cast_nonneg e : (0 : ℝ) ≤ e) (-s)
    push_cast at this ⊢
    exact this
  rw [hc, Nat.cast_mul, map_mul]; ring

/-- `Σ_{d ∣ n} Λ(d)χ(d)d^{−s} · χ(n/d)(n/d)^{−s} = log n · χ(n) n^{−s}` (`n ≥ 1`): the
coefficient identity behind `Φ(s, χ) L(s, χ) = −L'(s, χ)`; no series is formed. -/
theorem lambda_conv_dirichletCharacter {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) (n : ℕ)
    (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (Λ d : ℂ) * (χ d * (d : ℂ) ^ (-s)) * (χ ↑(n / d) * ((n / d : ℕ) : ℂ) ^ (-s))
      = (Real.log n : ℂ) * (χ n * (n : ℂ) ^ (-s)) :=
  lambda_conv_mathlib (fun k => χ k * (k : ℂ) ^ (-s)) n hn fun d e _ _ => by
    have := chi_cpow_mul χ s d e
    push_cast at this ⊢
    exact this

end TDLean.Spectral.LambdaConv
