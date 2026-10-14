/-
  TDLean.Spectral.CharOrthogonality

  ORACLE: spectral-theory/CharOrthogonality.v

  WHAT IS PROVED. All three Rocq results. For a prime `p` and a primitive root `g`
  (`ord p g = p − 1`), the orthogonality of the characters `DirichletModP.dchar p g a` in the
  CHARACTER variable: `Σ_{a<p−1} χ_a(n) = (p − 1)·[n ≡ 1 (mod p)]` (`char_orthogonality`), and
  the paired form `Σ_{a<p−1} χ_a(n) χ_a(m) = (p − 1)·[nm ≡ 1 (mod p)]`
  (`char_orthogonality_pair`). Helper: `Csum_C0` (`Σ_{k<N} 0 = 0`).

  TRANSCRIPTION. Rocq `Csum f (p−1)` is `∑ a ∈ range (p − 1), f a` (`RootsOfUnity.Csum_eq`),
  `n mod p =? 1` is `n % p = 1`, `RtoC (INR (p − 1))` is `((p − 1 : ℕ) : ℂ)`.

  MATHLIB IDENTIFICATION (beyond Rocq). The sum over `a < p − 1` is the sum over ALL complex
  Dirichlet characters mod `p` (`sum_dchar_eq_sum_characters`, through the bijection
  `a ↦ DirichletModP.dcharMC p g a`), so `char_orthogonality` is mathlib's
  `DirichletCharacter.sum_characters_eq` at modulus `p` (the proof here goes that way; Rocq
  goes through `dft_orthogonality_delta` at `j = dlog n`). The residue-class selector
  `Σ_χ conj χ(r) χ(n) = (p − 1)·[n ≡ r]` for `p ∤ r` (`char_select`) is mathlib's
  `DirichletCharacter.sum_char_inv_mul_char_eq`.

  FINDINGS. All true as stated; none vacuous. Nothing here concerns primes in progressions or
  `L(1, χ)`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletLEuler
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

namespace TDLean.Spectral.CharOrthogonality

open Complex Finset
open TDLean.Spectral.ZmodOrder (ord)
open TDLean.Spectral.DirichletModP (dchar dcharMC dchar_eq_dcharMC dcharMC_injective
  exists_dcharMC_eq dchar_mul neZero_pred)

/-- ORACLE: spectral-theory/CharOrthogonality.v : Csum_C0. -/
theorem Csum_C0 (N : ℕ) : RootsOfUnity.Csum (fun _ => (0 : ℂ)) N = 0 := by
  rw [RootsOfUnity.Csum_eq, sum_const_zero]

/-- **The sum over `a < p − 1` of `χ_a(n)` is the sum over all Dirichlet characters mod `p`.** -/
theorem sum_dchar_eq_sum_characters (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (n : ℕ) :
    ∑ a ∈ range (p - 1), dchar p g a n
      = ∑ χ : DirichletCharacter ℂ p, χ (n : ZMod p) := by
  haveI := Fact.mk hp
  let F : Fin (p - 1) → DirichletCharacter ℂ p := fun a => dcharMC p g hp hg hord a
  have hinj : Function.Injective F := fun a b h =>
    Fin.ext (dcharMC_injective p g hp hg hord a b a.2 b.2 h)
  have hsurj : Function.Surjective F := fun χ => by
    obtain ⟨a, ha, h⟩ := exists_dcharMC_eq p g hp hg hord χ
    exact ⟨⟨a, ha⟩, h⟩
  rw [← Fin.sum_univ_eq_sum_range (fun a => dchar p g a n)]
  exact Fintype.sum_bijective F ⟨hinj, hsurj⟩ _ _ fun a => dchar_eq_dcharMC p g hp hg hord a n

/-- `(n : ZMod p) = 1 ↔ n % p = 1` for `p ≥ 2`. -/
theorem natCast_eq_one_iff (p n : ℕ) (hp : 2 ≤ p) : (n : ZMod p) = 1 ↔ n % p = 1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.2 (by omega)]

/-- ORACLE: spectral-theory/CharOrthogonality.v : char_orthogonality.
`Σ_{a<p−1} χ_a(n) = (p − 1)·[n ≡ 1 (mod p)]`. -/
theorem char_orthogonality (p g n : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) :
    ∑ a ∈ range (p - 1), dchar p g a n = if n % p = 1 then ((p - 1 : ℕ) : ℂ) else 0 := by
  haveI := Fact.mk hp
  rw [sum_dchar_eq_sum_characters p g hp hg hord, DirichletCharacter.sum_characters_eq,
    Nat.totient_prime hp]
  exact if_congr (natCast_eq_one_iff p n hp.two_le) rfl rfl

/-- The Rocq statement with Rocq's `Csum`. -/
theorem char_orthogonality_Csum (p g n : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) :
    RootsOfUnity.Csum (fun a => dchar p g a n) (p - 1)
      = if n % p = 1 then ((p - 1 : ℕ) : ℂ) else 0 := by
  rw [RootsOfUnity.Csum_eq, char_orthogonality p g n hp hg hord]

/-- ORACLE: spectral-theory/CharOrthogonality.v : char_orthogonality_pair.
`Σ_{a<p−1} χ_a(n) χ_a(m) = (p − 1)·[nm ≡ 1 (mod p)]`. -/
theorem char_orthogonality_pair (p g n m : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) :
    ∑ a ∈ range (p - 1), dchar p g a n * dchar p g a m
      = if n * m % p = 1 then ((p - 1 : ℕ) : ℂ) else 0 := by
  rw [← char_orthogonality p g (n * m) hp hg hord]
  exact sum_congr rfl fun a _ => (dchar_mul p g hp hg hord a n m).symm

/-- **The residue-class selector** (beyond Rocq): for `p ∤ r`,
`Σ_{a<p−1} conj χ_a(r) χ_a(n) = (p − 1)·[n ≡ r (mod p)]`; mathlib's
`DirichletCharacter.sum_char_inv_mul_char_eq`. -/
theorem char_select (p g r n : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hr : ¬ p ∣ r) :
    ∑ a ∈ range (p - 1), starRingEnd ℂ (dchar p g a r) * dchar p g a n
      = if n % p = r % p then ((p - 1 : ℕ) : ℂ) else 0 := by
  haveI := Fact.mk hp
  have hu : IsUnit (r : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]; exact hr
  let F : Fin (p - 1) → DirichletCharacter ℂ p := fun a => dcharMC p g hp hg hord a
  have hinj : Function.Injective F := fun a b h =>
    Fin.ext (dcharMC_injective p g hp hg hord a b a.2 b.2 h)
  have hsurj : Function.Surjective F := fun χ => by
    obtain ⟨a, ha, h⟩ := exists_dcharMC_eq p g hp hg hord χ
    exact ⟨⟨a, ha⟩, h⟩
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n : ZMod p)
  rw [Nat.totient_prime hp] at h
  rw [← Fin.sum_univ_eq_sum_range (fun a => starRingEnd ℂ (dchar p g a r) * dchar p g a n),
    Fintype.sum_bijective F ⟨hinj, hsurj⟩ _ (fun χ => χ (r : ZMod p)⁻¹ * χ n) fun a => ?_, h]
  · exact if_congr (by rw [ZMod.natCast_eq_natCast_iff', eq_comm]) rfl rfl
  · rw [dchar_eq_dcharMC p g hp hg hord, dchar_eq_dcharMC p g hp hg hord, starRingEnd_apply,
      MulChar.star_apply', MulChar.inv_apply']

end TDLean.Spectral.CharOrthogonality
