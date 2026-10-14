/-
  TDLean.Spectral.CEisensteinCubicSupp

  ORACLE: spectral-theory/CEisensteinCubicSupp.v

  WHAT THE ROCQ FILE PROVES. In `ℤ[ω]` (`CEisenstein.Eis`):
  * `epow_eone`, `epow_om_3`, `epow_om_mod3`, `epow_om_cuberoot`: `1ⁿ = 1`, `ω³ = 1`,
    `ωⁿ = ω^{n mod 3}`, every `ωⁿ` is a cube root of unity;
  * `pi_ndvd_unit`, `pi_ndvd_omega`: an irreducible divides no unit, in particular not `ω`;
  * `cubic_symbol_omega` (the "first supplementary law"): for `N(π) = p ≥ 7`, the cube root
    `w` congruent to `ω^{(p−1)/3}` is `ω^{((p−1)/3) mod 3}`;
  * `cubic_symbol_cube`: `π ∤ β ⟹ (β³)^{(p−1)/3} ≡ 1 (mod π)` (`3 ∣ p − 1`, `π ∣ t − ω`);
  * `cubic_symbol_one`: `1^k ≡ 1`.
  The second supplementary law (`χ_π(1 − ω)`) is, as the Rocq header says, not in the file.

  TRANSCRIPTION. `epow`, `econg`, `eZ` are `CEisensteinResidue`'s; `cuberoot` is
  `CEisensteinCubicMul.cuberoot`; `eirred`, `eunit`, `edvd` are `CEisensteinGcd`/`Units`';
  Rocq's `prime (Z.of_nat p)` is `Nat.Prime p`, `Nat.divide` is `∣`.

  MATHLIB IDENTIFICATIONS. Through `toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`: `epow_om_mod3`
  is `pow_eq_pow_mod` for an element of order dividing `3`; `pi_ndvd_unit` is
  `Irreducible.not_isUnit` + `isUnit_of_dvd_unit`. For the wave-9 monoid hom
  `CEisensteinFermat.cubicSymbol : (ℤ[ω] ⧸ (π))ˣ →* rootsOfUnity 3`:
  * `cubicSymbol_omega`: `χ_π(ω̄) = ω̄^{((p−1)/3) mod 3}` (the class `ω̄` as a unit, `omUnit`);
  * `cubicSymbol_cube`: `χ_π(u³) = 1` (`map_pow` and `μ₃`'s exponent);
  * `exponent_mod_three`: for `p ≡ 1 (mod 3)`, `((p−1)/3) mod 3 = ((p mod 9) − 1)/3`, so the
    value depends only on `p mod 9` (the form the header quotes; not proved in Rocq).

  FINDINGS. All true as stated, none vacuous. `cubic_symbol_omega` uses only `N(π) = p ≥ 7`
  and the two hypotheses on `w` (`prime p` is unused); `cubic_symbol_one` uses neither `p` nor
  `π` (it is `1^k = 1` plus reflexivity); `cubic_symbol_cube` needs `7 ≤ p` only through
  `efermat`, where it is redundant. Axioms: `[propext, Classical.choice, Quot.sound]` (some
  results use fewer).
-/
import TDLean.Spectral.CEisensteinCubicMul
import TDLean.Spectral.CEisensteinUnique

namespace TDLean.Spectral.CEisensteinCubicSupp

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinCubicMul
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd eunit eunit_iff eom_unit)

/-! ## A. powers of `ω` -/

/-- ORACLE: spectral-theory/CEisensteinCubicSupp.v : epow_eone. -/
theorem epow_eone (n : ℕ) : epow eone n = eone :=
  toQA_injective (by rw [toQA_epow, toQA_eone, one_pow])

/-- ORACLE: spectral-theory/CEisensteinCubicSupp.v : epow_om_3. -/
theorem epow_om_3 : epow eom 3 = eone := by decide

/-- ORACLE: spectral-theory/CEisensteinCubicSupp.v : epow_om_mod3. -/
theorem epow_om_mod3 (n : ℕ) : epow eom n = epow eom (n % 3) := by
  apply toQA_injective
  rw [toQA_epow, toQA_epow, toQA_eom]
  exact pow_eq_pow_mod _ omega_pow_three

/-- ORACLE: spectral-theory/CEisensteinCubicSupp.v : epow_om_cuberoot. -/
theorem epow_om_cuberoot (n : ℕ) : cuberoot (epow eom n) := by
  rw [epow_om_mod3]
  have : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases (n % 3) <;> unfold cuberoot <;> decide

/-! ## B. an irreducible divides no unit -/

/-- ORACLE: spectral-theory/CEisensteinCubicSupp.v : pi_ndvd_unit. -/
theorem pi_ndvd_unit (π u : Eis) (hirr : eirred π) (hu : eunit u) : ¬ edvd π u :=
  fun hd => hirr.1 (CEisensteinUnique.edvd_unit_unit π u hu hd)

/-- ORACLE: spectral-theory/CEisensteinCubicSupp.v : pi_ndvd_omega. -/
theorem pi_ndvd_omega (π : Eis) (hirr : eirred π) : ¬ edvd π eom :=
  pi_ndvd_unit π eom hirr eom_unit

/-! ## C. the first supplementary law -/

/-- ORACLE: spectral-theory/CEisensteinCubicSupp.v : cubic_symbol_omega.
`χ_π(ω) = ω^{((p−1)/3) mod 3}`. (`prime p` is not used.) -/
theorem cubic_symbol_omega (p : ℕ) (π w : Eis) (_hp : p.Prime) (hp7 : 7 ≤ p)
    (hn : enorm π = p) (hw : cuberoot w) (hc : econg π (epow eom ((p - 1) / 3)) w) :
    w = epow eom (((p - 1) / 3) % 3) :=
  cuberoot_unique π p (epow eom ((p - 1) / 3)) w (epow eom (((p - 1) / 3) % 3)) hn
    (by exact_mod_cast hp7) hw (epow_om_cuberoot _) hc
    (by rw [← epow_om_mod3]; exact econg_refl π _)

/-! ## D. cubes have symbol `1` -/

/-- ORACLE: spectral-theory/CEisensteinCubicSupp.v : cubic_symbol_cube.
The easy half of Euler's criterion: `(β³)^{(p−1)/3} ≡ 1 (mod π)` for `π ∤ β`. -/
theorem cubic_symbol_cube (p : ℕ) (π : Eis) (t : ℤ) (β : Eis) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hd : 3 ∣ p - 1) (hn : enorm π = p) (ht : edvd π (esub (eZ t) eom)) (hb : ¬ edvd π β) :
    econg π (epow (epow β 3) ((p - 1) / 3)) eone := by
  obtain ⟨k, hk⟩ := hd
  have hk3 : (p - 1) / 3 = k := by omega
  rw [hk3, ← CEisensteinFermat.epow_mul, ← hk]
  exact efermat p π t β hp (by omega) hn ht hb

/-- ORACLE: spectral-theory/CEisensteinCubicSupp.v : cubic_symbol_one.
(`p` and `π` play no role.) -/
theorem cubic_symbol_one (_p : ℕ) (π : Eis) (k : ℕ) : econg π (epow eone k) eone := by
  rw [epow_eone]; exact econg_refl π eone

/-! ## mathlib form, for the monoid hom `cubicSymbol` -/

/-- `omBar π ^ 3 = 1`. -/
theorem omBar_pow_three (π : Eis) : omBar π ^ 3 = 1 := by
  rw [← map_pow, omega_pow_three, map_one]

/-- The class `ω̄` as a unit of `ℤ[ω] ⧸ (π)` (inverse `ω̄²`). -/
noncomputable def omUnit (π : Eis) : (Res π)ˣ where
  val := omBar π
  inv := omBar π ^ 2
  val_inv := by rw [← pow_succ', omBar_pow_three]; rfl
  inv_val := by rw [← pow_succ, omBar_pow_three]; rfl

/-- The first supplementary law for `cubicSymbol`: `χ_π(ω̄) = ω̄^{((p−1)/3) mod 3}`. -/
theorem cubicSymbol_omega (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hn : enorm π = p)
    (ht : edvd π (esub (eZ t) eom)) (hd : 3 ∣ p - 1) :
    ((cubicSymbol π p t hp hn ht hd (omUnit π) : (Res π)ˣ) : Res π) =
      omBar π ^ (((p - 1) / 3) % 3) := by
  rw [cubicSymbol_coe]
  change omBar π ^ ((p - 1) / 3) = _
  exact pow_eq_pow_mod _ (omBar_pow_three π)

/-- Cubes have symbol `1`: `χ_π(u³) = 1`. -/
theorem cubicSymbol_cube (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hn : enorm π = p)
    (ht : edvd π (esub (eZ t) eom)) (hd : 3 ∣ p - 1) (u : (Res π)ˣ) :
    cubicSymbol π p t hp hn ht hd (u ^ 3) = 1 := by
  rw [map_pow]
  exact Subtype.ext ((mem_rootsOfUnity 3 _).1 (cubicSymbol π p t hp hn ht hd u).2)

/-- For `p ≡ 1 (mod 3)` the exponent `((p−1)/3) mod 3` is `((p mod 9) − 1)/3`: the value of
`χ_π(ω)` depends only on `p mod 9`. -/
theorem exponent_mod_three (p : ℕ) (hp : p % 3 = 1) : ((p - 1) / 3) % 3 = (p % 9 - 1) / 3 := by
  omega

/-- Non-vacuity: `p = 7 = N(3 + ω)`; `(7−1)/3 = 2`, so `χ_π(ω) = ω²`, i.e. `ω²` is the cube
root congruent to `ω²`. -/
theorem cubic_symbol_omega_example :
    CEisenstein.enorm ⟨3, 1⟩ = 7 ∧ epow eom (((7 - 1) / 3) % 3) = emul eom eom := by decide

end TDLean.Spectral.CEisensteinCubicSupp
