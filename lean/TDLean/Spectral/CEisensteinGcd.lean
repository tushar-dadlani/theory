/-
  TDLean.Spectral.CEisensteinGcd

  ORACLE: spectral-theory/CEisensteinGcd.v

  WHAT THE ROCQ FILE PROVES. In `ℤ[ω]` (CEisenstein's `Eis`): equality is decidable
  (`Eis_dec`); divisibility `edvd` is closed under `0`, `+`, `−` and right multiplication
  (`emul_0`, `edvd_zero`, `edvd_add`, `edvd_sub`, `edvd_mul_r`); Bézout in existential form,
  `Bez z d := ∃ g u v, g ∣ z ∧ g ∣ d ∧ g = u z + v d ∧ (every common divisor divides g)`,
  for every `z, d` (`ebezout`, by induction on a bound for `N d` in `ebezout_aux`, base case
  `Bez_zero_r`); and Euclid's lemma: an irreducible element (`eirred`: not a unit, nonzero,
  every factorisation has a unit factor) is prime (`irred_prime`).

  MATHLIB IDENTIFICATIONS (through `CEisenstein.toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`
  and wave 5's `CEisensteinDiv.instEuclideanDomain`).
  * The Bézout witness can be taken to be mathlib's `EuclideanDomain.gcd` with coefficients
    `gcdA`, `gcdB` (`ebezout_mathlib`), and every `Bez` witness is `Associated` to it
    (`Bez_associated_gcd`): Rocq's `g` is the gcd up to units.
  * `eirred π ↔ Irreducible (toQA π)` (`eirred_iff_irreducible`) and, since `ℤ[ω]` is a UFD,
    `↔ Prime (toQA π)` (`eirred_iff_prime`); `irred_prime` is `Prime.dvd_or_dvd` there.
  * The divisibility lemmas are mathlib's `dvd_zero`, `dvd_add`, `dvd_sub`, `Dvd.dvd.mul_right`
    through `CEisensteinUnits.edvd_iff_dvd`.

  FINDINGS. All true as stated, nothing vacuous. `ebezout_aux`'s bound hypothesis
  `N d ≤ k` is only the induction device; in Lean the conclusion is proved for every `k`
  from `ebezout` (the Rocq proof by norm induction is the Euclidean algorithm mathlib's `gcd`
  runs). The header's "a gcd function would need well-founded recursion" is exactly what
  mathlib's `EuclideanDomain.gcd` supplies, so the gcd is now also computed as a function.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinDiv
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

namespace TDLean.Spectral.CEisensteinGcd

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinUnits
  TDLean.Spectral.CEisensteinDiv

/-! ## A. divisibility closure properties -/

/-- ORACLE: spectral-theory/CEisensteinGcd.v : Eis_dec. Equality in `ℤ[ω]` is decidable. -/
def Eis_dec (z w : Eis) : Decidable (z = w) := inferInstance

/-- ORACLE: spectral-theory/CEisensteinGcd.v : emul_0. -/
theorem emul_0 (z : Eis) : emul z ezero = ezero := by
  ext <;> simp [emul, ezero]

/-- ORACLE: spectral-theory/CEisensteinGcd.v : edvd_zero. (mathlib: `dvd_zero`.) -/
theorem edvd_zero (c : Eis) : edvd c ezero := ⟨ezero, (emul_0 c).symm⟩

/-- ORACLE: spectral-theory/CEisensteinGcd.v : edvd_add. (mathlib: `dvd_add`.) -/
theorem edvd_add (c x y : Eis) (hx : edvd c x) (hy : edvd c y) : edvd c (eadd x y) := by
  rw [edvd_iff_dvd] at *
  rw [toQA_eadd]; exact dvd_add hx hy

/-- ORACLE: spectral-theory/CEisensteinGcd.v : edvd_sub. (mathlib: `dvd_sub`.) -/
theorem edvd_sub (c x y : Eis) (hx : edvd c x) (hy : edvd c y) : edvd c (esub x y) := by
  rw [edvd_iff_dvd] at *
  rw [toQA_esub]; exact dvd_sub hx hy

/-- ORACLE: spectral-theory/CEisensteinGcd.v : edvd_mul_r. (mathlib: `Dvd.dvd.mul_right`.) -/
theorem edvd_mul_r (c x y : Eis) (hx : edvd c x) : edvd c (emul x y) := by
  rw [edvd_iff_dvd] at *
  rw [toQA_emul]; exact hx.mul_right _

/-! ## B. Bézout -/

/-- Transcription of `Bez`. -/
def Bez (z d : Eis) : Prop :=
  ∃ g u v, edvd g z ∧ edvd g d ∧ g = eadd (emul u z) (emul v d) ∧
    ∀ c, edvd c z → edvd c d → edvd c g

/-- ORACLE: spectral-theory/CEisensteinGcd.v : Bez_zero_r. -/
theorem Bez_zero_r (z : Eis) : Bez z ezero := by
  refine ⟨z, eone, ezero, edvd_refl z, edvd_zero z, ?_, fun c hc _ => hc⟩
  ext <;> simp [eadd, emul, eone, ezero]

/-- Bézout with mathlib's Euclidean gcd: `g = gcd`, `u = gcdA`, `v = gcdB` (transported back
along `toQA`) witness `Bez z d`. -/
theorem ebezout_mathlib (z d : Eis) :
    let g := toQA.symm (EuclideanDomain.gcd (toQA z) (toQA d))
    let u := toQA.symm (EuclideanDomain.gcdA (toQA z) (toQA d))
    let v := toQA.symm (EuclideanDomain.gcdB (toQA z) (toQA d))
    edvd g z ∧ edvd g d ∧ g = eadd (emul u z) (emul v d) ∧
      ∀ c, edvd c z → edvd c d → edvd c g := by
  intro g u v
  simp only [g, u, v, edvd_iff_dvd, RingEquiv.apply_symm_apply]
  refine ⟨EuclideanDomain.gcd_dvd_left _ _, EuclideanDomain.gcd_dvd_right _ _, ?_,
    fun c hz hd => EuclideanDomain.dvd_gcd hz hd⟩
  apply toQA.injective
  rw [toQA_eadd, toQA_emul, toQA_emul]
  simp only [RingEquiv.apply_symm_apply]
  rw [EuclideanDomain.gcd_eq_gcd_ab]; ring

/-- ORACLE: spectral-theory/CEisensteinGcd.v : ebezout. Every pair has a Bézout gcd. -/
theorem ebezout (z d : Eis) : Bez z d := ⟨_, _, _, ebezout_mathlib z d⟩

/-- ORACLE: spectral-theory/CEisensteinGcd.v : ebezout_aux. The bound `N d ≤ k` is only the
Rocq induction device; the conclusion holds outright (`ebezout`). -/
theorem ebezout_aux (k : ℕ) (z d : Eis) (_hk : (enorm d).toNat ≤ k) : Bez z d := ebezout z d

/-- Every `Bez` witness is mathlib's `EuclideanDomain.gcd` up to a unit. -/
theorem Bez_associated_gcd (z d g : Eis) (hz : edvd g z) (hd : edvd g d)
    (hc : ∀ c, edvd c z → edvd c d → edvd c g) :
    Associated (toQA g) (EuclideanDomain.gcd (toQA z) (toQA d)) := by
  apply associated_of_dvd_dvd
  · rw [edvd_iff_dvd] at hz hd
    exact EuclideanDomain.dvd_gcd hz hd
  · have h := (ebezout_mathlib z d)
    have := hc _ h.1 h.2.1
    rwa [edvd_iff_dvd, RingEquiv.apply_symm_apply] at this

/-! ## C. irreducible implies prime -/

/-- Transcription of `eirred`. -/
def eirred (π : Eis) : Prop :=
  ¬ eunit π ∧ π ≠ ezero ∧ ∀ d q, π = emul d q → eunit d ∨ eunit q

/-- `eirred` is mathlib's `Irreducible` in `QuadraticAlgebra ℤ (-1) (-1)`. -/
theorem eirred_iff_irreducible (π : Eis) : eirred π ↔ Irreducible (toQA π) := by
  rw [irreducible_iff]
  constructor
  · rintro ⟨hu, -, h⟩
    refine ⟨fun h' => hu ((eunit_iff_isUnit _).2 h'), fun a b hab => ?_⟩
    have := h (toQA.symm a) (toQA.symm b) (toQA.injective (by simp [toQA_emul, hab]))
    simpa [eunit_iff_isUnit] using this
  · rintro ⟨hu, h⟩
    refine ⟨fun h' => hu ((eunit_iff_isUnit _).1 h'), ?_, fun d q hdq => ?_⟩
    · rintro rfl
      have hh := @h 0 0 (by simp [show toQA ezero = 0 from rfl])
      simp at hh
    · have := @h (toQA d) (toQA q) (by rw [hdq, toQA_emul])
      simpa [eunit_iff_isUnit] using this

/-- `eirred ↔ Prime` in `ℤ[ω]` (a UFD, via `CEisensteinDiv.instEuclideanDomain`). -/
theorem eirred_iff_prime (π : Eis) : eirred π ↔ Prime (toQA π) := by
  rw [eirred_iff_irreducible, UniqueFactorizationMonoid.irreducible_iff_prime]

/-- ORACLE: spectral-theory/CEisensteinGcd.v : irred_prime. Euclid's lemma in `ℤ[ω]`. -/
theorem irred_prime (π x y : Eis) (hπ : eirred π) (h : edvd π (emul x y)) :
    edvd π x ∨ edvd π y := by
  rw [edvd_iff_dvd, toQA_emul] at h
  simpa [edvd_iff_dvd] using ((eirred_iff_prime π).1 hπ).dvd_or_dvd h

end TDLean.Spectral.CEisensteinGcd
