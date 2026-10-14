/-
  TDLean.Spectral.DirichletMaster

  ORACLE: spectral-theory/DirichletMaster.v

  WHAT IS PROVED. One theorem, `dirichlet_theory`: a 27-fold conjunction of results already
  proved in the Dirichlet thread (DirichletConv, DirichletMult, DirichletDivisor,
  DirichletPPow, DirichletPeel, DirichletVexpSem, DirichletVexpCoprime,
  DirichletVonMangoldtGen): the ring laws of `dconv` and its divisor form; `μ ∗ 1 = ε`, Möbius
  inversion, `φ = id ∗ μ`, `φ ∗ 1 = id`; multiplicativity of `∗`, `μ`, `φ`, `τ`, `σ`, `σ_k`;
  the prime-power values of `μ`, `φ`, `τ` and the divisor-sum forms of `τ`, `σ`; the
  prime-power induction `mult_ind`; and the exponential von Mangoldt facts
  `vexp(p^v) = p`, `vexp(ab) = 1` (coprime `a, b ≥ 2`), `∏_{d ∣ n} vexp d = n`. The Lean
  proof is the same bundling of the ported conjuncts. Nothing new is proved in the Rocq file.

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `ZPrime (p : ℤ)` (`= Nat.Prime p` by
  `EuclidPrimes.zprime_natCast_iff`); `Z.of_nat` is the cast `ℕ → ℤ`; `length` is
  `List.length`, `S k` is `k + 1`.

  MATHLIB IDENTIFICATIONS. `dirichlet_theory_mathlib` collects the bridges under which every
  conjunct is a mathlib statement about `ArithmeticFunction`: `toAF (dconv f g) =
  toAF f * toAF g`, `toAF mu = μ`, `toAF done = ζ`, `toAF deps = 1`, `dtau = σ 0`,
  `dsigma = σ 1`, `dsigmak k = σ k`, `dphi = φ` (`Nat.totient`), `multiplicative f ↔
  (toAF f).IsMultiplicative`, `vexp n = exp (Λ n)`.

  FINDINGS. All 27 conjuncts are true as stated (several hypotheses `1 ≤ n` are unnecessary;
  see the individual modules). An umbrella only. Rocq "AXIOM-FREE"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletPPow
import TDLean.Spectral.DirichletPeel
import TDLean.Spectral.DirichletVexpSem
import TDLean.Spectral.DirichletVexpCoprime
import TDLean.Spectral.DirichletVonMangoldtGen

namespace TDLean.Spectral.DirichletMaster

open ArithmeticFunction
open scoped ArithmeticFunction.sigma ArithmeticFunction.Moebius
open TDLean.Spectral.HopfGroupTensor (sumf)
open TDLean.Spectral.Totient (divisors)
open TDLean.Spectral.PrimeFactorizationN (ZPrime)
open TDLean.Spectral.DirichletConv
open TDLean.Spectral.DirichletMult
open TDLean.Spectral.DirichletDivisor
open TDLean.Spectral.DirichletPPow (mu_p mu_ppow_ge2 phi_ppow tau_ppow)
open TDLean.Spectral.DirichletPeel (mult_ind zprime_natCast_iff)
open TDLean.Spectral.DirichletVonMangoldt (vexp vmprod)

/-- ORACLE: spectral-theory/DirichletMaster.v : dirichlet_theory.
The umbrella conjunction of the Dirichlet-convolution thread (ring laws, Möbius, φ,
multiplicativity, prime-power values, prime-power induction, exponential von Mangoldt). -/
theorem dirichlet_theory :
    -- I. the convolution ring
    (∀ f g n, dconv f g n = dconv g f n) ∧
    (∀ f g h n, 1 ≤ n → dconv (dconv f g) h n = dconv f (dconv g h) n) ∧
    (∀ f n, 1 ≤ n → dconv deps f n = f n) ∧
    (∀ f n, 1 ≤ n → dconv f deps n = f n) ∧
    (∀ f g h n, dconv f (fun k => g k + h k) n = dconv f g n + dconv f h n) ∧
    (∀ f g h n, dconv (fun k => f k + g k) h n = dconv f h n + dconv g h n) ∧
    (∀ f g n, 1 ≤ n → dconv f g n = sumf (divisors n) (fun d => f d * g (n / d))) ∧
    -- II. Möbius
    (∀ n, 1 ≤ n → dconv mu done n = deps n) ∧
    (∀ f g : ℕ → ℤ, (∀ n, 1 ≤ n → g n = dconv f done n) →
      ∀ n, 1 ≤ n → f n = dconv g mu n) ∧
    (∀ n, 1 ≤ n → dphi n = dconv did mu n) ∧
    (∀ n, 1 ≤ n → dconv dphi done n = did n) ∧
    -- III. multiplicativity
    (∀ f g, multiplicative f → multiplicative g → multiplicative (dconv f g)) ∧
    multiplicative mu ∧ multiplicative dphi ∧ multiplicative dtau ∧ multiplicative dsigma ∧
    (∀ k, multiplicative (dsigmak k)) ∧
    -- IV. prime-power values
    (∀ p : ℕ, ZPrime (p : ℤ) → mu p = -1) ∧
    (∀ p k : ℕ, ZPrime (p : ℤ) → 2 ≤ k → mu (p ^ k) = 0) ∧
    (∀ p k : ℕ, ZPrime (p : ℤ) → 1 ≤ k →
      dphi (p ^ k) = ((p ^ k : ℕ) : ℤ) - ((p ^ (k - 1) : ℕ) : ℤ)) ∧
    (∀ p k : ℕ, ZPrime (p : ℤ) → dtau (p ^ k) = ((k + 1 : ℕ) : ℤ)) ∧
    (∀ n, 1 ≤ n → dtau n = ((divisors n).length : ℤ)) ∧
    (∀ n, 1 ≤ n → dsigma n = sumf (divisors n) (fun d => (d : ℤ))) ∧
    -- V. reduce-to-prime-powers induction
    (∀ P : ℕ → Prop, P 1 →
      (∀ p v m : ℕ, ZPrime (p : ℤ) → ¬ p ∣ m → 1 ≤ v → 1 ≤ m → P m → P (p ^ v * m)) →
      ∀ n, 1 ≤ n → P n) ∧
    -- VI. von Mangoldt (exp form)
    (∀ p v : ℕ, ZPrime (p : ℤ) → 1 ≤ v → vexp (p ^ v) = p) ∧
    (∀ a b : ℕ, Nat.gcd a b = 1 → 2 ≤ a → 2 ≤ b → vexp (a * b) = 1) ∧
    (∀ n, 1 ≤ n → vmprod n = n) := by
  refine ⟨dconv_comm, fun f g h n _ => dconv_assoc f g h n, dconv_eps_l, dconv_eps_r,
    dconv_distrib_l, dconv_distrib_r, fun f g n _ => dconv_as_div f g n, mu_one,
    mobius_inversion, phi_mobius, fun n _ => phi_done_eq_id n, dconv_mult, mu_mult, phi_mult,
    dtau_mult, dsigma_mult, dsigmak_mult, fun p hp => mu_p p ((zprime_natCast_iff p).1 hp),
    fun p k hp => mu_ppow_ge2 p k ((zprime_natCast_iff p).1 hp),
    fun p k hp => phi_ppow p k ((zprime_natCast_iff p).1 hp),
    fun p k hp => tau_ppow p k ((zprime_natCast_iff p).1 hp), dtau_as_div, dsigma_as_div,
    mult_ind, DirichletVexpSem.vexp_ppow, DirichletVexpCoprime.vexp_coprime,
    DirichletVonMangoldtGen.vonmangoldt⟩

/-- The bridges under which every conjunct of `dirichlet_theory` is a statement about
mathlib's `ArithmeticFunction`: `dconv` is `*`, `mu = μ`, `done = ζ`, `deps = 1`,
`dtau = σ 0`, `dsigma = σ 1`, `dsigmak k = σ k`, `dphi = φ`, Rocq `multiplicative` is
`IsMultiplicative`, and `vexp = exp ∘ Λ`. -/
theorem dirichlet_theory_mathlib :
    (∀ f g, toAF (dconv f g) = toAF f * toAF g) ∧
    toAF mu = μ ∧ toAF done = (zeta : ArithmeticFunction ℤ) ∧ toAF deps = 1 ∧
    (∀ n, dtau n = (σ 0 n : ℤ)) ∧ (∀ n, dsigma n = (σ 1 n : ℤ)) ∧
    (∀ k n, dsigmak k n = (σ k n : ℤ)) ∧ (∀ n, dphi n = (n.totient : ℤ)) ∧
    (∀ f, multiplicative f ↔ (toAF f).IsMultiplicative) ∧
    (∀ n, (vexp n : ℝ) = Real.exp (Λ n)) :=
  ⟨toAF_dconv, toAF_mu, toAF_done, toAF_deps, dtau_eq_sigma_zero, dsigma_eq_sigma_one,
    dsigmak_eq_sigma, fun n => by simp [dphi, Totient.phi_eq_totient],
    multiplicative_iff_isMultiplicative, DirichletVonMangoldt.vexp_eq_exp_vonMangoldt⟩

end TDLean.Spectral.DirichletMaster
