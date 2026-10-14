/-
  TDLean.Spectral.CEisensteinFermat

  ORACLE: spectral-theory/CEisensteinFermat.v

  What the Rocq file proves. In `ℤ[ω]` (`CEisenstein.Eis`, with `econg`, `eZ`, `epow` from
  `CEisensteinResidue`):
  * `epow_add`, `epow_mul`: the exponent laws; `eZ_sub`, `eZ_mul`, `eZ_one`, `epow_eZ`:
    `m ↦ m + 0ω` is a ring map `ℤ → ℤ[ω]`;
  * `pi_dvd_p`: `N(π) = p → π ∣ p` (`p = π π̄`); `norm_prime_eirred`: a prime norm makes `π`
    irreducible;
  * `efermat`: for `N(π) = p` prime, `π ∣ t − ω` and `π ∤ α`, `α^{p−1} ≡ 1 (mod π)`;
  * `cubic_symbol`: if moreover `3 ∣ p − 1` (and `7 ≤ p`), `α^{(p−1)/3}` is congruent to
    exactly one of `1, ω, ω²`.

  Transcription. Rocq's `prime (Z.of_nat p)` is `Nat.Prime p` (as in `ZmodPStar`;
  `EuclidPrimes.zprime_natCast_iff`); for an integer `p`, `prime p` is
  `PrimeFactorizationN.ZPrime p`.

  mathlib identifications (`toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`).
  * `epow` is `^` (`CEisensteinResidue.toQA_epow`), so `epow_add`/`epow_mul` are `pow_add`,
    `pow_mul`; `eZ` is `Int.castRingHom` (`toQA_eZ_eq_castRingHom`), so `eZ_sub`, `eZ_mul`,
    `epow_eZ` are `map_sub`, `map_mul`, `map_pow`.
  * `pi_dvd_p` is `π ∣ π · star π = N(π)`; `norm_prime_eirred` is
    `CEisensteinUnits.irreducible_of_norm_prime`.
  * `efermat` is `ZMod.pow_card_sub_one_eq_one` transported along the residue field
    `CEisensteinResidue.residueEquiv : ZMod p ≃+* ℤ[ω] ⧸ (π)` (it is the wave-8
    `efermat_beyond`, here with Rocq's hypotheses).
  * The cubic residue symbol is a monoid hom `cubicSymbol : (ℤ[ω] ⧸ (π))ˣ →* rootsOfUnity 3`,
    `u ↦ u^{(p−1)/3}`; `rootsOfUnity 3 (ℤ[ω] ⧸ (π))` is exactly `{1, ω, ω²}` with the three
    distinct (`mem_rootsOfUnity_three_iff`), and `cubicSymbol_value` is `cubic_symbol` read
    in the quotient: the class of `α^{(p−1)/3}` is `ω^k` for a unique `k : Fin 3`.

  Findings. All true as stated, not vacuous. Redundant hypotheses: `2 ≤ p` in `efermat`
  (`p` prime), and `7 ≤ p` in `cubic_symbol` (prime with `3 ∣ p − 1` forces it,
  `CEisensteinSplit.seven_le`); the `cubic_symbol_beyond` form drops it. Axioms: Rocq closed;
  Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinResidue
import TDLean.Spectral.ZmodOrder
import TDLean.Spectral.PrimitiveRoot
import Mathlib.RingTheory.RootsOfUnity.Basic

namespace TDLean.Spectral.CEisensteinFermat

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinResidue
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd econj emul_econj)

theorem toQA_injective : Function.Injective toQA := toQA.injective

/-! ## A. exponent laws, and `ℤ → ℤ[ω]` as a ring map -/

/-- ORACLE: spectral-theory/CEisensteinFermat.v : epow_add. (`pow_add`.) -/
theorem epow_add (z : Eis) (m n : ℕ) : epow z (m + n) = emul (epow z m) (epow z n) :=
  toQA_injective (by rw [toQA_epow, toQA_emul, toQA_epow, toQA_epow, pow_add])

/-- ORACLE: spectral-theory/CEisensteinFermat.v : epow_mul. (`pow_mul`.) -/
theorem epow_mul (z : Eis) (m n : ℕ) : epow z (m * n) = epow (epow z m) n :=
  toQA_injective (by rw [toQA_epow, toQA_epow, toQA_epow, pow_mul])

/-- `eZ` is the ring hom `Int.castRingHom` into `ℤ[ω]`. -/
theorem toQA_eZ_eq_castRingHom (m : ℤ) : toQA (eZ m) = Int.castRingHom EisQA m := toQA_eZ m

/-- ORACLE: spectral-theory/CEisensteinFermat.v : eZ_sub. (`map_sub`.) -/
theorem eZ_sub (x y : ℤ) : eZ (x - y) = esub (eZ x) (eZ y) :=
  toQA_injective (by rw [toQA_esub, toQA_eZ_eq_castRingHom, toQA_eZ_eq_castRingHom,
    toQA_eZ_eq_castRingHom, map_sub])

/-- ORACLE: spectral-theory/CEisensteinFermat.v : eZ_mul. (`map_mul`.) -/
theorem eZ_mul (x y : ℤ) : eZ (x * y) = emul (eZ x) (eZ y) :=
  toQA_injective (by rw [toQA_emul, toQA_eZ_eq_castRingHom, toQA_eZ_eq_castRingHom,
    toQA_eZ_eq_castRingHom, map_mul])

/-- ORACLE: spectral-theory/CEisensteinFermat.v : eZ_one. -/
theorem eZ_one : eZ 1 = eone := rfl

/-- ORACLE: spectral-theory/CEisensteinFermat.v : epow_eZ. (`map_pow`.) -/
theorem epow_eZ (m : ℤ) (n : ℕ) : epow (eZ m) n = eZ (m ^ n) :=
  toQA_injective (by rw [toQA_epow, toQA_eZ_eq_castRingHom, toQA_eZ_eq_castRingHom, map_pow])

/-! ## B. `π ∣ p`, and a prime norm forces irreducibility -/

/-- ORACLE: spectral-theory/CEisensteinFermat.v : pi_dvd_p. -/
theorem pi_dvd_p (π : Eis) (p : ℤ) (hn : enorm π = p) : edvd π (eZ p) :=
  hn ▸ edvd_norm_self π

/-- mathlib form of `pi_dvd_p`: `π ∣ N(π)` in `ℤ[ω]`. -/
theorem dvd_norm_cast (x : EisQA) : x ∣ ((QuadraticAlgebra.norm x : ℤ) : EisQA) := by
  have := (edvd_iff_dvd _ _).1 (pi_dvd_p (toQA.symm x) _ rfl)
  rwa [RingEquiv.apply_symm_apply, toQA_eZ, enorm_eq_norm, RingEquiv.apply_symm_apply] at this

/-- ORACLE: spectral-theory/CEisensteinFermat.v : norm_prime_eirred.
Rocq's `prime p` (`p : ℤ`) is `ZPrime p`. -/
theorem norm_prime_eirred (π : Eis) (p : ℤ) (hp : PrimeFactorizationN.ZPrime p)
    (hn : enorm π = p) : eirred π := by
  rw [eirred_iff_irreducible]
  exact CEisensteinUnits.irreducible_of_norm_prime _ (by rw [← enorm_eq_norm, hn]; exact hp.1)

/-! ## C. Fermat mod `π` -/

/-- ORACLE: spectral-theory/CEisensteinFermat.v : efermat.
`N(π) = p` prime, `π ∣ t − ω`, `π ∤ α` ⟹ `α^{p−1} ≡ 1 (mod π)`. (`2 ≤ p` is redundant.) -/
theorem efermat (p : ℕ) (π : Eis) (t : ℤ) (α : Eis) (hp : p.Prime) (_hp2 : 2 ≤ p)
    (hn : enorm π = p) (ht : edvd π (esub (eZ t) eom)) (hα : ¬ edvd π α) :
    econg π (epow α (p - 1)) eone :=
  efermat_beyond π p t hp hn ht α hα

/-! ## D. the cubic residue symbol -/

/-- ORACLE: spectral-theory/CEisensteinFermat.v : cubic_symbol.
(`7 ≤ p` is redundant: `cubic_symbol_value_beyond` drops it.) -/
theorem cubic_symbol (p : ℕ) (π : Eis) (t : ℤ) (α : Eis) (hp : p.Prime) (_hp7 : 7 ≤ p)
    (hd : 3 ∣ p - 1) (hn : enorm π = p) (ht : edvd π (esub (eZ t) eom)) (hα : ¬ edvd π α) :
    let x := epow α ((p - 1) / 3)
    (econg π x eone ∧ ¬ econg π x eom ∧ ¬ econg π x (emul eom eom)) ∨
      (econg π x eom ∧ ¬ econg π x eone ∧ ¬ econg π x (emul eom eom)) ∨
      (econg π x (emul eom eom) ∧ ¬ econg π x eone ∧ ¬ econg π x eom) :=
  cubic_symbol_value_beyond π p t hp hd hn ht α hα

/-! ## mathlib form: the symbol as a monoid hom to the cube roots of unity -/

/-- The residue ring `ℤ[ω] ⧸ (π)`. -/
abbrev Res (π : Eis) := EisQA ⧸ piIdeal π

/-- The class of `ω`. -/
noncomputable abbrev omBar (π : Eis) : Res π := Ideal.Quotient.mk _ QuadraticAlgebra.omega

theorem omega_pow_three : (QuadraticAlgebra.omega : EisQA) ^ 3 = 1 := by
  rw [← toQA_eom, ← toQA_epow, ← toQA_eone]; congr 1

/-- Fermat for the units of the residue field. -/
theorem units_pow_sub_one (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hn : enorm π = p)
    (ht : edvd π (esub (eZ t) eom)) (u : (Res π)ˣ) : u ^ (p - 1) = 1 := by
  haveI := Fact.mk hp
  set e := residueEquiv π p t hp hn ht
  have h := ZMod.units_pow_card_sub_one_eq_one p (Units.map e.symm.toMonoidHom u)
  ext
  have h' := congrArg (fun v : (ZMod p)ˣ => e (v : ZMod p)) h
  simpa using h'

/-- The cubic residue symbol `χ_π : (ℤ[ω] ⧸ (π))ˣ →* μ₃`, `u ↦ u^{(p−1)/3}`. -/
noncomputable def cubicSymbol (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hn : enorm π = p)
    (ht : edvd π (esub (eZ t) eom)) (hd : 3 ∣ p - 1) : (Res π)ˣ →* rootsOfUnity 3 (Res π) :=
  (powMonoidHom ((p - 1) / 3)).codRestrict (rootsOfUnity 3 (Res π)) fun u => by
    rw [mem_rootsOfUnity, powMonoidHom_apply, ← pow_mul, Nat.div_mul_cancel hd]
    exact units_pow_sub_one π p t hp hn ht u

theorem cubicSymbol_coe (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hn : enorm π = p)
    (ht : edvd π (esub (eZ t) eom)) (hd : 3 ∣ p - 1) (u : (Res π)ˣ) :
    ((cubicSymbol π p t hp hn ht hd u : (Res π)ˣ) : Res π) = (u : Res π) ^ ((p - 1) / 3) := by
  simp [cubicSymbol]

/-- The cube roots of unity mod `π` are exactly the classes of `1, ω, ω²`. -/
theorem cube_root_iff (π : Eis) (p : ℕ) (hp : p.Prime) (hn : enorm π = p) (x : Res π) :
    x ^ 3 = 1 ↔ x = 1 ∨ x = omBar π ∨ x = omBar π ^ 2 := by
  have hirr : eirred π := norm_prime_eirred π p ((EuclidPrimes.zprime_natCast_iff p).2 hp) hn
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  have key := cube_root_trichotomy π (toQA.symm q) hirr
  simp only [econg_iff_mk, toQA_epow, RingEquiv.apply_symm_apply, map_pow, toQA_eone,
    map_one, toQA_emul, toQA_eom, map_mul] at key
  constructor
  · intro h; simpa [sq] using key h
  · rintro (h | h | h) <;> rw [h]
    · exact one_pow 3
    · rw [← map_pow, omega_pow_three, map_one]
    · rw [← pow_mul, ← map_pow, show 2 * 3 = 3 * 2 by rfl, pow_mul,
        omega_pow_three, one_pow, map_one]

/-- `1, ω, ω²` are pairwise distinct mod `π` (`N(π) = p ≥ 7`). -/
theorem cube_roots_ne (π : Eis) (p : ℕ) (hn : enorm π = p) (hp : 7 ≤ p) :
    omBar π ≠ 1 ∧ omBar π ^ 2 ≠ 1 ∧ omBar π ^ 2 ≠ omBar π := by
  obtain ⟨D1, D2, D3⟩ := cube_roots_distinct π p hn (by exact_mod_cast hp)
  simp only [econg_iff_mk, toQA_emul, toQA_eom, toQA_eone, map_mul, map_one] at D1 D2 D3
  exact ⟨D1, by simpa [sq] using D2, by simpa [sq] using D3⟩

/-- `μ₃(ℤ[ω] ⧸ (π)) = {1, ω, ω²}`. -/
theorem mem_rootsOfUnity_three_iff (π : Eis) (p : ℕ) (hp : p.Prime) (hn : enorm π = p)
    (u : (Res π)ˣ) :
    u ∈ rootsOfUnity 3 (Res π) ↔
      (u : Res π) = 1 ∨ (u : Res π) = omBar π ∨ (u : Res π) = omBar π ^ 2 := by
  rw [mem_rootsOfUnity, ← cube_root_iff π p hp hn, ← Units.val_pow_eq_pow_val]
  exact ⟨fun h => (congrArg Units.val h).trans (by rfl), fun h => Units.ext (by simpa using h)⟩

/-- `cubic_symbol` in the quotient: the class of `α^{(p−1)/3}` is `ω^k` for exactly one
`k : Fin 3`. -/
theorem cubicSymbol_value (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hd : 3 ∣ p - 1)
    (hn : enorm π = p) (ht : edvd π (esub (eZ t) eom)) (α : Eis) (hα : ¬ edvd π α) :
    ∃! k : Fin 3, Ideal.Quotient.mk (piIdeal π) (toQA α) ^ ((p - 1) / 3) = omBar π ^ (k : ℕ) := by
  have h7 := CEisensteinSplit.seven_le p hp hd
  obtain ⟨D1, D2, D3⟩ := cube_roots_ne π p hn h7
  have hc := cubic_symbol p π t α hp h7 hd hn ht hα
  simp only [econg_iff_mk, toQA_epow, map_pow, toQA_eone, map_one, toQA_emul, toQA_eom,
    map_mul] at hc
  have h2 : omBar π * omBar π = omBar π ^ 2 := (sq _).symm
  rw [h2] at hc
  have uniq : ∀ j : Fin 3, ∀ k : Fin 3, omBar π ^ (j : ℕ) = omBar π ^ (k : ℕ) → k = j := by
    intro j k h
    fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, pow_zero, pow_one, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] at h ⊢ <;>
      first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
  rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨0, by rw [h]; simp; rfl, fun k hk => uniq 0 k (by rw [← hk, h]; simp; rfl)⟩
  · exact ⟨1, by rw [h]; simp, fun k hk => uniq 1 k (by rw [← hk, h]; simp)⟩
  · exact ⟨2, by rw [h]; simp, fun k hk => uniq 2 k (by rw [← hk, h]; simp)⟩

end TDLean.Spectral.CEisensteinFermat
