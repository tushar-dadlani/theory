/-
  TDLean.Spectral.CEisensteinRamified

  ORACLE: spectral-theory/CEisensteinRamified.v

  What the Rocq file proves. For `λ = 1 − ω` in `ℤ[ω]` (`CEisenstein.Eis`):
  `N(λ) = 3` (`enorm_elam`), `λ² = −3ω` (`elam_sq`), `3 = −ω²λ²` (`three_factor`),
  `λ̄ = −ω²λ` (`econj_elam`), `λλ̄ = 3` (`elam_conj_prod`), `λ ≠ 0`, `λ` irreducible
  (`elam_irred`), `λ ∣ 3` and `λ² ∣ 3`; a `π` with `N(π) = p ≥ 7` does not divide `λ`
  (`pi_ndvd_elam`); and for primary `z = a + bω` (`a ≡ 2`, `b ≡ 0 mod 3`),
  `4N(z) = L² + 27M²` with `L = 2a − b`, `M = b/3` (`four_p_form_M`, `four_p_form`).

  mathlib identifications (`toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`).
  * `toQA elam = 1 − ω` (`toQA_elam`); `elam_irred` is `Prime (1 − ω)`
    (`CEisensteinInert.one_sub_omega_prime`, via `eirred_iff_prime`).
  * Ramification: `Associated 3 ((1 − ω)²)` (`associated_three`), the ideal identity
    `(3) = (1 − ω)²` (`span_three_eq`), and `3` is not squarefree in `ℤ[ω]`
    (`not_squarefree_three`) — the only rational prime that ramifies (with
    `CEisensteinSplit`/`CEisensteinInert` for the others).
  * `three_factor` is the wave-7 `CEisensteinInert.three_eq` transported along `toQA`.

  Findings. All statements true as stated, none vacuous. `pi_ndvd_elam` holds for `4 ≤ p`
  (`N(π) ∣ 3`); `7 ≤ p` is the Rocq hypothesis. Rocq's `Z.div`/`mod` by `3` are Lean's
  `Int.ediv`/`emod` (they agree for positive divisors).

  AXIOMS: `[propext, Classical.choice, Quot.sound]` (the ring identities use fewer).
-/
import TDLean.Spectral.CEisensteinFermat
import TDLean.Spectral.CEisensteinPrimary

namespace TDLean.Spectral.CEisensteinRamified

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinPrimary
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd econj edvd_norm)

/-! ## A. the element, its norm, and its square -/

/-- ORACLE: spectral-theory/CEisensteinRamified.v : elam. `λ = 1 − ω`. -/
def elam : Eis := esub eone eom

/-- ORACLE: spectral-theory/CEisensteinRamified.v : elam_val. -/
theorem elam_val : elam = ⟨1, -1⟩ := rfl

/-- ORACLE: spectral-theory/CEisensteinRamified.v : enorm_elam. -/
theorem enorm_elam : enorm elam = 3 := by decide

/-- ORACLE: spectral-theory/CEisensteinRamified.v : elam_sq. `λ² = −3ω`. -/
theorem elam_sq : emul elam elam = eopp (emul (eZ 3) eom) := by decide

/-- ORACLE: spectral-theory/CEisensteinRamified.v : three_factor. `3 = −ω²λ²`. -/
theorem three_factor : eZ 3 = emul (eopp (emul eom eom)) (emul elam elam) := by decide

/-- ORACLE: spectral-theory/CEisensteinRamified.v : econj_elam. `λ̄ = −ω²λ`. -/
theorem econj_elam : econj elam = emul (eopp (emul eom eom)) elam := by decide

/-- ORACLE: spectral-theory/CEisensteinRamified.v : elam_conj_prod. `λλ̄ = 3`. -/
theorem elam_conj_prod : emul elam (econj elam) = eZ 3 := by decide

/-- ORACLE: spectral-theory/CEisensteinRamified.v : elam_ne0. -/
theorem elam_ne0 : elam ≠ ezero := by decide

/-! ## B. irreducibility, and divisibility of 3 -/

/-- ORACLE: spectral-theory/CEisensteinRamified.v : elam_irred. -/
theorem elam_irred : eirred elam :=
  norm_prime_eirred elam 3 ⟨Int.prime_three, by norm_num⟩ enorm_elam

/-- ORACLE: spectral-theory/CEisensteinRamified.v : elam_dvd_three. -/
theorem elam_dvd_three : edvd elam (eZ 3) := ⟨econj elam, by decide⟩

/-- ORACLE: spectral-theory/CEisensteinRamified.v : elam_sq_dvd_three. -/
theorem elam_sq_dvd_three : edvd (emul elam elam) (eZ 3) :=
  ⟨eopp (emul eom eom), by decide⟩

/-! ## C. a prime of norm `p ≥ 7` misses `λ` -/

/-- ORACLE: spectral-theory/CEisensteinRamified.v : pi_ndvd_elam. (`4 ≤ p` suffices.) -/
theorem pi_ndvd_elam (π : Eis) (p : ℤ) (hn : enorm π = p) (hp : 7 ≤ p) : ¬ edvd π elam := by
  intro h
  have := edvd_norm _ _ h
  rw [hn, enorm_elam] at this
  have := Int.le_of_dvd (by norm_num) this
  omega

/-! ## D. `4p = L² + 27M²` -/

/-- ORACLE: spectral-theory/CEisensteinRamified.v : four_p_form_M. -/
theorem four_p_form_M (z : Eis) (hz : primary z) :
    4 * enorm z = (2 * z.ea - z.eb) * (2 * z.ea - z.eb) + 27 * ((z.eb / 3) * (z.eb / 3)) := by
  obtain ⟨-, hb⟩ := hz
  have h4 := enorm_four z
  obtain ⟨M, hM⟩ : ∃ M, z.eb = 3 * M := ⟨z.eb / 3, by omega⟩
  have hd : z.eb / 3 = M := by omega
  rw [hd]; rw [hM] at h4 ⊢
  linarith

/-- ORACLE: spectral-theory/CEisensteinRamified.v : four_p_form. -/
theorem four_p_form (z : Eis) (hz : primary z) :
    ∃ L M, z.eb = 3 * M ∧ L = 2 * z.ea - z.eb ∧ 4 * enorm z = L * L + 27 * (M * M) :=
  ⟨2 * z.ea - z.eb, z.eb / 3, by have := hz.2; omega, rfl, four_p_form_M z hz⟩

/-! ## mathlib form: `3` ramifies in `ℤ[ω]` -/

theorem toQA_elam : toQA elam = 1 - QuadraticAlgebra.omega := by
  rw [elam, toQA_esub, toQA_eone, toQA_eom]

/-- `elam_irred` in mathlib's language: `1 − ω` is a prime element. -/
theorem elam_prime : Prime (toQA elam) := (eirred_iff_prime elam).1 elam_irred

/-- `3` is associated to `(1 − ω)²` (the unit is `−ω²`). -/
theorem associated_three :
    Associated (3 : EisQA) ((1 - QuadraticAlgebra.omega) ^ 2) := by
  have hu : IsUnit (-QuadraticAlgebra.omega : EisQA) :=
    (IsUnit.of_pow_eq_one omega_pow_three (by norm_num)).neg
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, CEisensteinInert.three_eq]
  linear_combination (1 - QuadraticAlgebra.omega) ^ 2 * omega_pow_three

/-- The ideal `(3)` is the square of the prime ideal `(1 − ω)`: `3` ramifies. -/
theorem span_three_eq :
    Ideal.span {(3 : EisQA)} = Ideal.span {1 - QuadraticAlgebra.omega} ^ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton]
  exact associated_three

/-- `3` is not squarefree in `ℤ[ω]` (unlike in `ℤ`). -/
theorem not_squarefree_three : ¬ Squarefree (3 : EisQA) := by
  intro h
  have := h (1 - QuadraticAlgebra.omega) (by simpa [sq] using associated_three.symm.dvd)
  rw [← toQA_elam] at this
  exact elam_prime.not_unit this

end TDLean.Spectral.CEisensteinRamified
