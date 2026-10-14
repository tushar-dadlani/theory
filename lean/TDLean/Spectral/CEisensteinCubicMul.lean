/-
  TDLean.Spectral.CEisensteinCubicMul

  ORACLE: spectral-theory/CEisensteinCubicMul.v

  What the Rocq file proves. In `ℤ[ω]` (`CEisenstein.Eis`), with `cuberoot z` meaning
  `z ∈ {1, ω, ω²}`:
  * `cuberoot_mul`: `{1, ω, ω²}` is closed under multiplication;
  * `epow_mul_dist`: `(ab)^n = aⁿbⁿ`;
  * `cuberoot_unique`: for `N(π) = p ≥ 7`, two cube roots congruent to the same `x` mod `π`
    are equal (so the cubic residue symbol is a value);
  * `pi_ndvd_mul`: an irreducible `π` dividing neither factor does not divide the product;
  * `cubic_symbol_mul_cong`, `cubic_symbol_mul`, `cubic_symbol_mul_exists`: if
    `α^{(p−1)/3} ≡ u`, `β^{(p−1)/3} ≡ v` with `u, v` cube roots, then `(αβ)^{(p−1)/3} ≡ uv`,
    `uv` is a cube root, and it is the only cube root congruent to `(αβ)^{(p−1)/3}`.

  mathlib identifications (`toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`).
  * `cuberoot z ↔ toQA z ^ 3 = 1` (`cuberoot_iff_pow_three`): in `ℤ[ω]` the cube roots of
    unity are exactly `1, ω, ω²`; so `cuberoot_mul` is closure of the cube roots of unity.
  * `epow_mul_dist` is `mul_pow`; `pi_ndvd_mul` is `Prime.dvd_or_dvd` (via
    `CEisensteinGcd.eirred_iff_prime`).
  * Multiplicativity is `map_mul` of the wave-9 monoid hom
    `CEisensteinFermat.cubicSymbol : (ℤ[ω] ⧸ (π))ˣ →* rootsOfUnity 3` (`cubicSymbol_mul`);
    `econg_iff_cubicSymbol` identifies the Rocq relation `α^{(p−1)/3} ≡ u (mod π)` with
    `χ_π(ᾱ) = ū`, and `isUnit_mk_of_not_edvd` says `π ∤ α` makes `ᾱ` a unit of the residue
    field, so the symbol of every such `α` is defined.

  Transcription. Rocq's `prime (Z.of_nat p)` is `Nat.Prime p`; `Nat.divide` is `∣`.

  Findings. All statements are true as stated, none vacuous. In `cubic_symbol_mul` and
  `cubic_symbol_mul_exists`, the hypotheses `prime p`, `3 ∣ p − 1`, `π ∣ t − ω`, `π ∤ α`,
  `π ∤ β` (and in `cubic_symbol_mul_exists` also `N(π) = p`, `7 ≤ p`) are not used: the
  conclusion only needs `N(π) ≥ 7` (for uniqueness) and the two congruences. Rocq's
  `pi_ndvd_mul` is the only place irreducibility enters.

  AXIOMS: `[propext, Classical.choice, Quot.sound]` (some results use fewer).
-/
import TDLean.Spectral.CEisensteinFermat
import TDLean.Spectral.CEisensteinUFD
import TDLean.Spectral.CEisensteinSplit
import TDLean.Spectral.ZmodPStar

namespace TDLean.Spectral.CEisensteinCubicMul

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd eunit eunit_iff eunit_iff_mem)

/-- ORACLE: spectral-theory/CEisensteinCubicMul.v : cuberoot. `z ∈ {1, ω, ω²}`. -/
def cuberoot (z : Eis) : Prop :=
  z = eone ∨ z = eom ∨ z = emul eom eom

/-! ## A. `μ₃` is closed under multiplication -/

/-- ORACLE: spectral-theory/CEisensteinCubicMul.v : cuberoot_mul. -/
theorem cuberoot_mul (u v : Eis) (hu : cuberoot u) (hv : cuberoot v) :
    cuberoot (emul u v) := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> unfold cuberoot <;>
    decide

/-- `cuberoot` is "cube root of unity": in `ℤ[ω]` these are exactly `1, ω, ω²`. -/
theorem cuberoot_iff_epow (z : Eis) : cuberoot z ↔ epow z 3 = eone := by
  constructor
  · rintro (rfl | rfl | rfl) <;> decide
  · intro h
    have hn : enorm z ^ 3 = 1 := by
      have := congrArg enorm h
      simp only [epow, enorm_mul] at this
      rw [show enorm eone = 1 by decide] at this
      linarith
    have h0 := enorm_nonneg z
    have h1 : enorm z = 1 := by
      rcases (pow_eq_one_iff_of_nonneg h0 (by norm_num)).1 hn with h; exact h
    have hm := (eunit_iff_mem z).1 ((eunit_iff z).2 h1)
    simp only [CEisensteinUnits.sixUnits, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> revert h <;> unfold cuberoot <;> decide

/-- mathlib form: `cuberoot z ↔ (toQA z)³ = 1` in `QuadraticAlgebra ℤ (-1) (-1)`. -/
theorem cuberoot_iff_pow_three (z : Eis) : cuberoot z ↔ toQA z ^ 3 = 1 := by
  rw [cuberoot_iff_epow, ← toQA_epow, ← toQA_eone, toQA_injective.eq_iff]

/-! ## B. powers distribute -/

/-- ORACLE: spectral-theory/CEisensteinCubicMul.v : epow_mul_dist. (`mul_pow`.) -/
theorem epow_mul_dist (a b : Eis) (n : ℕ) : epow (emul a b) n = emul (epow a n) (epow b n) :=
  toQA_injective (by rw [toQA_epow, toQA_emul, toQA_emul, toQA_epow, toQA_epow, mul_pow])

/-! ## C. the symbol is a well-defined value -/

/-- ORACLE: spectral-theory/CEisensteinCubicMul.v : cuberoot_unique. -/
theorem cuberoot_unique (π : Eis) (p : ℤ) (x u u' : Eis) (hn : enorm π = p) (hp : 7 ≤ p)
    (hu : cuberoot u) (hu' : cuberoot u') (hxu : econg π x u) (hxu' : econg π x u') :
    u = u' := by
  obtain ⟨D1, D2, D3⟩ := cube_roots_distinct π p hn hp
  have huu' : econg π u u' := econg_trans π u x u' (econg_sym π x u hxu) hxu'
  rcases hu with rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl
  all_goals first
    | rfl
    | exact absurd (econg_sym _ _ _ huu') ‹_›
    | exact absurd huu' ‹_›

/-! ## D. the product of two nondivisibles is a nondivisible -/

/-- ORACLE: spectral-theory/CEisensteinCubicMul.v : pi_ndvd_mul. -/
theorem pi_ndvd_mul (π α β : Eis) (hirr : eirred π) (ha : ¬ edvd π α) (hb : ¬ edvd π β) :
    ¬ edvd π (emul α β) := fun h => (irred_prime π α β hirr h).elim ha hb

/-! ## E. multiplicativity -/

/-- ORACLE: spectral-theory/CEisensteinCubicMul.v : cubic_symbol_mul_cong. -/
theorem cubic_symbol_mul_cong (π α β : Eis) (n : ℕ) (u v : Eis)
    (ha : econg π (epow α n) u) (hb : econg π (epow β n) v) :
    econg π (epow (emul α β) n) (emul u v) := by
  rw [epow_mul_dist]; exact econg_mul π _ _ _ _ ha hb

/-- ORACLE: spectral-theory/CEisensteinCubicMul.v : cubic_symbol_mul.
`χ(αβ) = χ(α)χ(β)` for the symbol as a value in `{1, ω, ω²}`. Only `N(π) = p ≥ 7` and the
three congruences are used. -/
theorem cubic_symbol_mul (p : ℕ) (π : Eis) (t : ℤ) (α β u v w : Eis) (_hp : p.Prime)
    (hp7 : 7 ≤ p) (_hd : 3 ∣ p - 1) (hn : enorm π = p) (_ht : edvd π (esub (eZ t) eom))
    (_ha : ¬ edvd π α) (_hb : ¬ edvd π β) (hu : cuberoot u) (hv : cuberoot v) (hw : cuberoot w)
    (hca : econg π (epow α ((p - 1) / 3)) u) (hcb : econg π (epow β ((p - 1) / 3)) v)
    (hcw : econg π (epow (emul α β) ((p - 1) / 3)) w) : w = emul u v :=
  cuberoot_unique π p _ w (emul u v) hn (by exact_mod_cast hp7) hw (cuberoot_mul u v hu hv) hcw
    (cubic_symbol_mul_cong π α β _ u v hca hcb)

/-- ORACLE: spectral-theory/CEisensteinCubicMul.v : cubic_symbol_mul_exists.
(Only the two congruences are used.) -/
theorem cubic_symbol_mul_exists (p : ℕ) (π : Eis) (t : ℤ) (α β u v : Eis) (_hp : p.Prime)
    (_hp7 : 7 ≤ p) (_hd : 3 ∣ p - 1) (_hn : enorm π = p) (_ht : edvd π (esub (eZ t) eom))
    (_ha : ¬ edvd π α) (_hb : ¬ edvd π β) (hu : cuberoot u) (hv : cuberoot v)
    (hca : econg π (epow α ((p - 1) / 3)) u) (hcb : econg π (epow β ((p - 1) / 3)) v) :
    cuberoot (emul u v) ∧ econg π (epow (emul α β) ((p - 1) / 3)) (emul u v) :=
  ⟨cuberoot_mul u v hu hv, cubic_symbol_mul_cong π α β _ u v hca hcb⟩

/-! ## mathlib form: the symbol is a hom -/

/-- Multiplicativity of the cubic residue symbol is `map_mul` of the monoid hom
`CEisensteinFermat.cubicSymbol : (ℤ[ω] ⧸ (π))ˣ →* rootsOfUnity 3`. -/
theorem cubicSymbol_mul (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hn : enorm π = p)
    (ht : edvd π (esub (eZ t) eom)) (hd : 3 ∣ p - 1) (a b : (Res π)ˣ) :
    cubicSymbol π p t hp hn ht hd (a * b) =
      cubicSymbol π p t hp hn ht hd a * cubicSymbol π p t hp hn ht hd b :=
  map_mul _ a b

/-- `π ∤ α` makes the class of `α` a unit of the residue field `ℤ[ω] ⧸ (π) ≃ ZMod p`. -/
theorem isUnit_mk_of_not_edvd (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hn : enorm π = p)
    (ht : edvd π (esub (eZ t) eom)) (α : Eis) (hα : ¬ edvd π α) :
    IsUnit (Ideal.Quotient.mk (piIdeal π) (toQA α)) := by
  haveI := Fact.mk hp
  set e := residueEquiv π p t hp hn ht
  have hne : Ideal.Quotient.mk (piIdeal π) (toQA α) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← edvd_iff_dvd]
    exact hα
  have h1 : e.symm (Ideal.Quotient.mk (piIdeal π) (toQA α)) ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ e.symm.injective]
  have := (Ne.isUnit h1).map e
  rwa [RingEquiv.apply_symm_apply] at this

/-- The Rocq relation `α^{(p−1)/3} ≡ u (mod π)` is `χ_π(ᾱ) = ū` for the hom `cubicSymbol`. -/
theorem econg_iff_cubicSymbol (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hn : enorm π = p)
    (ht : edvd π (esub (eZ t) eom)) (hd : 3 ∣ p - 1) (α u : Eis) (a : (Res π)ˣ)
    (ha : (a : Res π) = Ideal.Quotient.mk (piIdeal π) (toQA α)) :
    econg π (epow α ((p - 1) / 3)) u ↔
      ((cubicSymbol π p t hp hn ht hd a : (Res π)ˣ) : Res π) =
        Ideal.Quotient.mk (piIdeal π) (toQA u) := by
  rw [econg_iff_mk, cubicSymbol_coe, ha, toQA_epow, map_pow]

end TDLean.Spectral.CEisensteinCubicMul
