/-
  TDLean.Spectral.DirichletZetaSquare

  ORACLE: spectral-theory/DirichletZetaSquare.v

  WHAT IS PROVED. Coefficient identities for Dirichlet series, with series represented by
  their coefficient sequences under `dconv`:
  * Part A, `ζ² ↔ τ`: `done ∗ done = dtau` (by definition), `dtau` multiplicative,
    `τ(p^k) = k + 1`, `τ(n) = #divisors` — restatements of DirichletDivisor/DirichletPPow.
  * Parts B–D, `ζ(s)²/ζ(2s) ↔ 2^ω`: `musq = |μ|` is multiplicative with `|μ|(p) = 1`,
    `|μ|(p^k) = 0` (`k ≥ 2`); `two_om = |μ| ∗ 1` is multiplicative, `= 2` on prime powers, and
    `two_om n = 2^ω(n)` for `n ≥ 1` (`two_om_eq`): the number of squarefree divisors of `n` is
    `2^ω(n)`. Here `omega n` counts the prime divisors via the decidable test `primeb`.
  * Part E: the finite check `zsq_check 100 = true` and the umbrella `zeta_square`.
  All 17 Rocq results and the definitions `musq`, `two_om`, `primeb`, `omega`, `zsq_check` are
  ported.

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `ZPrime (p : ℤ)` (`= Nat.Prime p`); `seq 2 (n−2)`
  is `List.range' 2 (n − 2)`; `forallb` is `List.all`; `S k` is `k + 1`.

  MATHLIB IDENTIFICATIONS.
  * `primeb_iff : primeb n = true ↔ n.Prime`; `omega_eq_cardDistinctFactors : omega n = ω n`
    (mathlib `ArithmeticFunction.cardDistinctFactors`, every `n`); `musq_eq : musq n =
    if Squarefree n then 1 else 0` (`ArithmeticFunction.abs_moebius`).
  * `two_om_eq_mathlib : ∑ d ∈ n.divisors, |μ d| = 2 ^ ω n` (`n ≠ 0`), i.e.
    `#{d ∣ n : Squarefree d} = 2^ω(n)` (`card_squarefree_divisors`).
  * The analytic side of Part A, beyond the Rocq coefficient level: `ζ(s)² = Σ τ(n) n^{−s}` for
    `Re s > 1` (`hasSum_dtau_cpow`, wave 13's `ZetaSquareAnalytic.hasSum_sigma_zero_cpow`
    through `DirichletDivisor.dtau_eq_sigma_zero`). The series identity for `ζ(s)²/ζ(2s)` is not
    proved here (nor in Rocq): only its coefficients.
  * `zsq_check N = true` for EVERY `N` (`zsq_check_all`), from `two_om_eq`; Rocq's
    `zsq_upto` (`N = 100`, `vm_compute`) is its instance.

  FINDINGS. Everything is true as stated; the "dictionary" of the header (ζ ↔ 1, 1/ζ ↔ μ, …)
  is a coefficient-level reading only — no Dirichlet series is formed in the Rocq file.
  Rocq "AXIOM-FREE"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletPPow
import TDLean.Spectral.DirichletPeel
import TDLean.Spectral.DirichletVexpCoprime
import TDLean.Spectral.DirichletVonMangoldtGen
import TDLean.Spectral.ZetaSquareAnalytic
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace TDLean.Spectral.DirichletZetaSquare

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega ArithmeticFunction.sigma
open TDLean.Spectral.Totient (divisors divisors_nodup mem_divisors divisors_toFinset)
open TDLean.Spectral.PrimeFactorizationN (ZPrime)
open TDLean.Spectral.DirichletPeel (zprime_natCast_iff mult_ind)
open TDLean.Spectral.DirichletConv (dconv done mu mu_eq_moebius dconv_eq_sum_divisors)
open TDLean.Spectral.DirichletMult (multiplicative mu_mult mu_1 dconv_mult done_mult)
open TDLean.Spectral.DirichletDivisor (dtau dtau_mult dtau_as_div dtau_eq_sigma_zero)

/-! ## Part A — the ζ² ↔ τ dictionary -/

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : zeta_sq_is_tau. -/
theorem zeta_sq_is_tau (n : ℕ) : dconv done done n = dtau n := rfl

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : zeta_sq_mult. -/
theorem zeta_sq_mult : multiplicative dtau := dtau_mult

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : zeta_sq_ppow. -/
theorem zeta_sq_ppow (p k : ℕ) (hp : ZPrime (p : ℤ)) : dtau (p ^ k) = ((k + 1 : ℕ) : ℤ) :=
  DirichletPPow.tau_ppow p k ((zprime_natCast_iff p).1 hp)

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : zeta_sq_as_div. -/
theorem zeta_sq_as_div (n : ℕ) (hn : 1 ≤ n) : dtau n = ((divisors n).length : ℤ) :=
  dtau_as_div n hn

/-- The analytic form (beyond Rocq): `ζ(s)² = Σ τ(n) n^{−s}` for `Re s > 1`, with the
repository's `zetaSeries`. -/
theorem hasSum_dtau_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (dtau n : ℂ) / (n : ℂ) ^ s) (TDLean.Zeta.zetaSeries s ^ 2) := by
  have h := ZetaSquareAnalytic.hasSum_sigma_zero_cpow hs
  refine h.congr_fun fun n => ?_
  rw [dtau_eq_sigma_zero]; push_cast; rfl

/-! ## Part B — `|μ|` -/

/-- ORACLE (definition): spectral-theory/DirichletZetaSquare.v : musq. `|μ(n)|`. -/
def musq (n : ℕ) : ℤ := |mu n|

/-- IDENTIFICATION: `|μ|` is the squarefree indicator (mathlib `abs_moebius`). -/
theorem musq_eq (n : ℕ) : musq n = if Squarefree n then 1 else 0 := by
  rw [musq, mu_eq_moebius, abs_moebius]

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : musq_1. -/
theorem musq_1 : musq 1 = 1 := by simp [musq, mu_1]

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : musq_mult. -/
theorem musq_mult : multiplicative musq :=
  ⟨musq_1, fun m n hm hn hg => by simp only [musq, mu_mult.2 m n hm hn hg, abs_mul]⟩

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : musq_p. -/
theorem musq_p (p : ℕ) (hp : ZPrime (p : ℤ)) : musq p = 1 := by
  simp [musq, DirichletPPow.mu_p p ((zprime_natCast_iff p).1 hp)]

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : musq_ppow_ge2. -/
theorem musq_ppow_ge2 (p k : ℕ) (hp : ZPrime (p : ℤ)) (hk : 2 ≤ k) : musq (p ^ k) = 0 := by
  simp [musq, DirichletPPow.mu_ppow_ge2 p k ((zprime_natCast_iff p).1 hp) hk]

/-! ## Part C — `two_om = |μ| ∗ 1` -/

/-- ORACLE (definition): spectral-theory/DirichletZetaSquare.v : two_om. `|μ| ∗ 1`. -/
def two_om : ℕ → ℤ := dconv musq done

theorem two_om_eq_sum (n : ℕ) : two_om n = ∑ d ∈ n.divisors, |μ d| := by
  rw [two_om, dconv_eq_sum_divisors]
  simp [musq, done, mu_eq_moebius]

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : two_om_mult. -/
theorem two_om_mult : multiplicative two_om := dconv_mult _ _ musq_mult done_mult

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : two_om_ppow. `(|μ| ∗ 1)(p^k) = 2`. -/
theorem two_om_ppow (p k : ℕ) (hp : ZPrime (p : ℤ)) (hk : 1 ≤ k) : two_om (p ^ k) = 2 := by
  have hp' := (zprime_natCast_iff p).1 hp
  rw [two_om_eq_sum, Nat.sum_divisors_prime_pow hp']
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∀ i ∈ Finset.range j, |μ (p ^ (i + 1 + 1))| = 0 := fun i _ => by
    rw [← mu_eq_moebius]; exact musq_ppow_ge2 p _ hp (by omega)
  rw [Finset.sum_congr rfl hz]
  simp [moebius_apply_prime hp']

/-! ## Part D — `ω` and `two_om = 2^ω` -/

/-- ORACLE (definition): spectral-theory/DirichletZetaSquare.v : primeb. Trial division. -/
def primeb (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n - 2)).all fun d => !(n % d == 0)

/-- IDENTIFICATION: `primeb` decides `Nat.Prime`. -/
theorem primeb_iff (n : ℕ) : primeb n = true ↔ n.Prime := by
  rw [Nat.prime_def_lt']
  simp only [primeb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range']
  constructor
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun m hm hmn hdvd => ?_⟩
    have := hall m ⟨m - 2, by omega, by omega⟩
    simp [Nat.mod_eq_zero_of_dvd hdvd] at this
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun d ⟨i, hi, hd⟩ => ?_⟩
    have := hall d (by omega) (by omega)
    simpa [Nat.dvd_iff_mod_eq_zero] using this

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : primeb_prime. -/
theorem primeb_prime (n : ℕ) : primeb n = true ↔ ZPrime (n : ℤ) :=
  (primeb_iff n).trans (zprime_natCast_iff n).symm

/-- ORACLE (definition): spectral-theory/DirichletZetaSquare.v : omega.
The number of prime divisors of `n`. -/
def omega (n : ℕ) : ℕ := ((divisors n).filter primeb).length

/-- IDENTIFICATION: `omega n = ω n` (mathlib `cardDistinctFactors`), every `n`. -/
theorem omega_eq_cardDistinctFactors (n : ℕ) : omega n = ω n := by
  have hnd : ((divisors n).filter primeb).Nodup := (divisors_nodup n).filter _
  rw [omega, ← List.toFinset_card_of_nodup hnd, cardDistinctFactors_apply,
    ← List.card_toFinset, Nat.toFinset_factors]
  congr 1
  ext p
  simp [mem_divisors, primeb_iff, Nat.mem_primeFactors, and_comm,
    and_left_comm]

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : omega_1. -/
theorem omega_1 : omega 1 = 0 := by decide

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : prime_dvd_prime_eq.
A divisor `x ≥ 2` of a prime `p` is `p`. -/
theorem prime_dvd_prime_eq (x p : ℕ) (hp : ZPrime (p : ℤ)) (hx : 2 ≤ x) (hd : x ∣ p) :
    x = p :=
  (((zprime_natCast_iff p).1 hp).eq_one_or_self_of_dvd x hd).resolve_left (by omega)

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : omega_step.
`ω(p^v · m) = ω(m) + 1` for a prime `p ∤ m`, `v ≥ 1`. -/
theorem omega_step (p v m : ℕ) (hp : ZPrime (p : ℤ)) (hpm : ¬ p ∣ m) (hv : 1 ≤ v)
    (_hm : 1 ≤ m) : omega (p ^ v * m) = omega m + 1 := by
  have hp' := (zprime_natCast_iff p).1 hp
  have hcop : Nat.Coprime (p ^ v) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp').2 hpm)
  rw [omega_eq_cardDistinctFactors, omega_eq_cardDistinctFactors, cardDistinctFactors_mul hcop,
    cardDistinctFactors_apply_prime_pow hp' (by omega), add_comm]

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : two_om_eq.
**`(|μ| ∗ 1)(n) = 2^ω(n)`** for `n ≥ 1`: `n` has `2^ω(n)` squarefree divisors. -/
theorem two_om_eq (n : ℕ) (hn : 1 ≤ n) : two_om n = ((2 ^ omega n : ℕ) : ℤ) := by
  refine mult_ind (fun n => two_om n = ((2 ^ omega n : ℕ) : ℤ)) (by simp [omega_1, two_om_eq_sum])
    ?_ n hn
  intro p v m hp hpm hv hm IH
  have hp' := (zprime_natCast_iff p).1 hp
  have hcop : Nat.gcd (p ^ v) m = 1 :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp').2 hpm)
  rw [two_om_mult.2 _ _ (Nat.one_le_pow _ _ hp'.pos) hm hcop, two_om_ppow p v hp hv, IH,
    omega_step p v m hp hpm hv hm, pow_succ]
  push_cast; ring

/-- mathlib form: `∑_{d ∣ n} |μ(d)| = 2^ω(n)` for `n ≠ 0`. -/
theorem two_om_eq_mathlib (n : ℕ) (hn : n ≠ 0) : ∑ d ∈ n.divisors, |μ d| = 2 ^ ω n := by
  have h := two_om_eq n (Nat.one_le_iff_ne_zero.2 hn)
  rw [two_om_eq_sum, omega_eq_cardDistinctFactors] at h
  rw [h]; push_cast; rfl

/-- The number of squarefree divisors of `n ≠ 0` is `2^ω(n)`. -/
theorem card_squarefree_divisors (n : ℕ) (hn : n ≠ 0) :
    ((n.divisors.filter Squarefree).card : ℤ) = 2 ^ ω n := by
  rw [← two_om_eq_mathlib n hn, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [abs_moebius]; split_ifs <;> simp

/-! ## Part E — the finite check and the umbrella -/

/-- ORACLE (definition): spectral-theory/DirichletZetaSquare.v : zsq_check. -/
def zsq_check (N : ℕ) : Bool :=
  (List.range' 1 N).all fun n => two_om n == ((2 ^ omega n : ℕ) : ℤ)

/-- `zsq_check N = true` for every `N` (from `two_om_eq`). -/
theorem zsq_check_all (N : ℕ) : zsq_check N = true := by
  simp only [zsq_check, List.all_eq_true, List.mem_range', beq_iff_eq]
  rintro n ⟨i, -, rfl⟩
  exact two_om_eq _ (by omega)

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : zsq_upto. (Rocq: `vm_compute`; here the
instance `N = 100` of `zsq_check_all`.) -/
theorem zsq_upto : zsq_check 100 = true := zsq_check_all 100

/-- ORACLE: spectral-theory/DirichletZetaSquare.v : zeta_square. The umbrella. -/
theorem zeta_square :
    (∀ n, dconv done done n = dtau n) ∧
    multiplicative dtau ∧
    (∀ p k : ℕ, ZPrime (p : ℤ) → dtau (p ^ k) = ((k + 1 : ℕ) : ℤ)) ∧
    (∀ n, 1 ≤ n → dtau n = ((divisors n).length : ℤ)) ∧
    multiplicative musq ∧
    multiplicative two_om ∧
    (∀ p k : ℕ, ZPrime (p : ℤ) → 1 ≤ k → two_om (p ^ k) = 2) ∧
    (∀ n, 1 ≤ n → two_om n = ((2 ^ omega n : ℕ) : ℤ)) ∧
    zsq_check 100 = true :=
  ⟨zeta_sq_is_tau, zeta_sq_mult, zeta_sq_ppow, zeta_sq_as_div, musq_mult, two_om_mult,
    two_om_ppow, two_om_eq, zsq_upto⟩

end TDLean.Spectral.DirichletZetaSquare
