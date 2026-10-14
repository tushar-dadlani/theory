/-
  TDLean.Spectral.CLFamily

  ORACLE: spectral-theory/CLFamily.v

  WHAT IS PROVED. All four Rocq results. `w_N^k ≠ 0` (`Cpow_w_ne0`, every `N`); the powers
  `w_N^u`, `u < N`, are distinct (`Cpow_w_inj`); for a prime `p` with primitive root `g`, the
  `p − 1` characters `DirichletModP.dchar p g a`, `a < p − 1`, take pairwise distinct values at
  `g = g^1 mod p` (`dchar_distinct`); and there are primes beyond every bound
  (`infinitely_many_moduli`, via `DirichletAP.dirichlet_primes_1_mod_n` at `n = 1`, as in Rocq).

  MATHLIB IDENTIFICATIONS (beyond Rocq). `w N` is a primitive `N`-th root of unity
  (`w_isPrimitiveRoot`, from `Complex.isPrimitiveRoot_exp`), and `Cpow_w_inj` is
  `IsPrimitiveRoot.pow_inj`. The coefficient sequences `n ↦ χ_a(n)` are pairwise distinct
  functions (`dchar_injOn`); there are exactly `p − 1` complex Dirichlet characters mod `p`
  (`card_dirichletCharacter`, mathlib's `card_eq_totient_of_hasEnoughRootsOfUnity`), and the
  `dchar p g a` are all of them (`DirichletModP.exists_dchar_eq`). The set of moduli is
  infinite: `{q | q.Prime}.Infinite` (`moduli_infinite`, `Nat.infinite_setOf_prime`).

  FINDINGS. All true as stated, none vacuous. Rocq's header speaks of "infinitely many
  L-functions"; what is proved is exactly: for each prime `p`, `p − 1` distinct coefficient
  sequences, and infinitely many primes. No `L`-series is formed or evaluated here, and
  `infinitely_many_moduli` is Euclid's theorem (the `≡ 1 mod 1` case of `DirichletAP`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CharModulus
import TDLean.Spectral.DirichletAP
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace TDLean.Spectral.CLFamily

open Complex
open TDLean.Spectral.RootsOfUnity (w w_eq_exp)
open TDLean.Spectral.ZmodOrder (pw ord)
open TDLean.Spectral.DirichletModP (dchar dchar_on_power dcharMC)

/-- ORACLE: spectral-theory/CLFamily.v : Cpow_w_ne0. Every `N`, including `N = 0`. -/
theorem Cpow_w_ne0 (N k : ℕ) : w N ^ k ≠ 0 := by
  refine pow_ne_zero k fun h => ?_
  have := CharModulus.Cmod_w N
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- `w N` is a primitive `N`-th root of unity (`N ≥ 1`). -/
theorem w_isPrimitiveRoot (N : ℕ) (hN : 1 ≤ N) : IsPrimitiveRoot (w N) N := by
  rw [w_eq_exp]
  exact Complex.isPrimitiveRoot_exp N (by omega)

/-- ORACLE: spectral-theory/CLFamily.v : Cpow_w_inj.
The powers of `w N` below `N` are distinct (`IsPrimitiveRoot.pow_inj`). -/
theorem Cpow_w_inj (N u v : ℕ) (hu : u < N) (hv : v < N) (h : w N ^ u = w N ^ v) : u = v :=
  (w_isPrimitiveRoot N (by omega)).pow_inj hu hv h

/-- ORACLE: spectral-theory/CLFamily.v : dchar_distinct.
The `p − 1` characters mod `p` take distinct values at the primitive root. -/
theorem dchar_distinct (p g u v : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hu : u < p - 1) (hv : v < p - 1) (huv : u ≠ v) :
    dchar p g u (pw p g 1) ≠ dchar p g v (pw p g 1) := by
  intro h
  rw [dchar_on_power p g u 1 hp hg hord (by omega), dchar_on_power p g v 1 hp hg hord (by omega),
    CharactersModN.chi, CharactersModN.chi, mul_one, mul_one] at h
  exact huv (Cpow_w_inj (p - 1) u v hu hv h)

/-- The coefficient sequences `n ↦ χ_a(n)`, `a < p − 1`, are pairwise distinct functions. -/
theorem dchar_injOn (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) : Set.InjOn (fun a => dchar p g a) {a | a < p - 1} := by
  intro u hu v hv h
  by_contra huv
  exact dchar_distinct p g u v hp hg hord hu hv huv (congrFun h (pw p g 1))

/-- There are exactly `p − 1` complex Dirichlet characters mod a prime `p`. -/
theorem card_dirichletCharacter (p : ℕ) (hp : p.Prime) :
    Nat.card (DirichletCharacter ℂ p) = p - 1 := by
  haveI := Fact.mk hp
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, Nat.totient_prime hp]

/-- ORACLE: spectral-theory/CLFamily.v : infinitely_many_moduli. -/
theorem infinitely_many_moduli (B : ℕ) : ∃ q : ℕ, q.Prime ∧ B < q := by
  obtain ⟨q, hq, hB, _⟩ := DirichletAP.dirichlet_primes_1_mod_n' 1 le_rfl B
  exact ⟨q, hq, hB⟩

/-- The set of moduli is infinite (mathlib's `Nat.infinite_setOf_prime`). -/
theorem moduli_infinite : {q : ℕ | q.Prime}.Infinite := Nat.infinite_setOf_prime

end TDLean.Spectral.CLFamily
