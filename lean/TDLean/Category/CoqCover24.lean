/-
  TDLean.Category.CoqCover24 -- the unnamed results of
  `category-topos/TriadicToposArithmetic.v` (phase 2 of the Coq migration).

  The file's "topos arithmetic" is a table of literal facts: `2, 3, 5` are prime, products and
  `3² + 4² = 5²` of literals, the values of `rat_phase` at five denominators, `gcd`s with
  `30`, and the four entries of `solution_axis`. They are checked here as one table, using
  `Lawvere.Omega3`, `Lawvere.omNot`, `Lawvere.ratPhase` (verbatim ports). Notes:
  `totient_factorization` is the literal `1 * 2 * 4 = 8`; the totients themselves are
  checked here (`φ 2 · φ 3 · φ 5 = 8`) and `φ 30 = 8` is `Lawvere.wheel_thirty`. Rocq's
  `is_prime n := n ≥ 2 ∧ ∀ a b, n = a * b → a = 1 ∨ b = 1` is implied by `Nat.Prime n`
  (`isPrime_of_prime`). The "topos" reading is refuted in `Lawvere.om_not_not_heyting`.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `CategoryWave1`.
-/
import TDLean.Category.Lawvere

namespace TDLean.Category.CoqCover24

open TDLean.Category.Lawvere (Omega3 omNot ratPhase)

/-- `TriadicToposArithmetic.v : is_prime`. -/
def IsPrime (n : ℕ) : Prop := n ≥ 2 ∧ ∀ a b : ℕ, n = a * b → a = 1 ∨ b = 1

theorem isPrime_of_prime {n : ℕ} (hp : n.Prime) : IsPrime n := by
  refine ⟨hp.two_le, fun a b h => ?_⟩
  have hp' : (a * b).Prime := h ▸ hp
  rcases Nat.prime_mul_iff.1 hp' with ⟨-, hb⟩ | ⟨-, ha⟩
  · exact Or.inr hb
  · exact Or.inl ha

/-- `TriadicToposArithmetic.v : ProblemPhase`. -/
inductive ProblemPhase | phI | phN | phF | phMix

/-- `TriadicToposArithmetic.v : solution_axis`. -/
def solutionAxis : ProblemPhase → ℕ
  | .phI => 0 | .phN => 90 | .phF => 45 | .phMix => 45

/-- `TriadicToposArithmetic.v : proj_to_0deg ∘ q_phase` (on the denominator). -/
def projTo0deg (den : ℕ) : Omega3 :=
  match ratPhase den with
  | .omTrue => .omTrue | .omFixed => .omTrue | .omFalse => .omFalse

/-- The literal table of `TriadicToposArithmetic.v`.
  ORACLE: category-topos/TriadicToposArithmetic.v : p_diag_prime p_prim_prime p_ring_prime primorial_235 pythagorean_from_primes three_truth_values half_is_fixed third_is_N_phase fifth_is_I_phase sixth_is_N_phase tenth_is_I_phase one_half_self_dual totient_factorization wheel_elements seven_in_wheel I_phase_survives_projection I_phase_on_0deg N_phase_on_90deg F_phase_on_45deg mix_via_diagonal -/
theorem triadic_table :
    IsPrime 2 ∧ IsPrime 3 ∧ IsPrime 5 ∧ 2 * 3 * 5 = 30 ∧ 3 * 3 + 2 * 2 * (2 * 2) = 5 * 5 ∧
    (Omega3.omTrue ≠ .omFalse ∧ Omega3.omFalse ≠ .omFixed ∧ Omega3.omTrue ≠ .omFixed) ∧
    ratPhase 2 = .omFixed ∧ ratPhase 3 = .omFalse ∧ ratPhase 5 = .omTrue ∧
    ratPhase 6 = .omFalse ∧ ratPhase 10 = .omTrue ∧ omNot .omFixed = .omFixed ∧
    1 * 2 * 4 = 8 ∧ Nat.totient 2 * Nat.totient 3 * Nat.totient 5 = 8 ∧
    (Nat.gcd 1 30 = 1 ∧ Nat.gcd 7 30 = 1 ∧ Nat.gcd 11 30 = 1 ∧ Nat.gcd 13 30 = 1 ∧
      Nat.gcd 17 30 = 1 ∧ Nat.gcd 19 30 = 1 ∧ Nat.gcd 23 30 = 1 ∧ Nat.gcd 29 30 = 1) ∧
    7 % 30 = 7 ∧
    (∀ den, ratPhase den = .omTrue → projTo0deg den = .omTrue) ∧
    solutionAxis .phI = 0 ∧ solutionAxis .phN = 90 ∧ solutionAxis .phF = 45 ∧
    solutionAxis .phMix = 45 := by
  refine ⟨isPrime_of_prime Nat.prime_two, isPrime_of_prime Nat.prime_three,
    isPrime_of_prime Nat.prime_five, rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, by decide, rfl, fun den h => by simp only [projTo0deg, h], rfl, rfl, rfl, rfl⟩
  rw [Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three,
    Nat.totient_prime Nat.prime_five]

end TDLean.Category.CoqCover24
