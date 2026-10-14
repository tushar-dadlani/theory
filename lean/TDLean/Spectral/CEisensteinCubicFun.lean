/-
  TDLean.Spectral.CEisensteinCubicFun

  ORACLE: spectral-theory/CEisensteinCubicFun.v

  What the Rocq file proves. The cubic residue symbol of `ℤ[ω]` as a FUNCTION with values in
  `{0, 1, ω, ω²}` rather than a relation:
  * divisibility is decidable by Euclidean division: for `d ≠ 0`, `d ∣ z ↔ erem z d = 0`
    (`edvd_rem`, using `enorm_pos`); a Boolean test `edvdb` (via the executable equality test
    `eeqb`, `eeqb_true_iff`, `eeqb_false_iff`) reflects it (`edvdb_true`, `edvdb_false`,
    `edvdb_of_edvd`, `edvdb_of_ndvd`);
  * `chiv p π a` is `0` if `π ∣ a`, else the first of `1, ω, ω²` congruent to `a^{(p−1)/3}`;
    for `N(π) = p` prime, `3 ∣ p − 1`, `π ∣ t − ω`: `chiv` is `0` on multiples of `π`
    (`chiv_zero`), congruent to `a^{(p−1)/3}` otherwise (`chiv_cong`), a cube root of unity
    (`chiv_cuberoot`, `chiv_ne0`), completely multiplicative with no hypothesis on `a, b`
    (`chiv_mul`), and `χ(1) = 1`, `χ(ω) = ω^{((p−1)/3) mod 3}`, `χ(β³) = 1` for `π ∤ β`
    (`chiv_one`, `chiv_omega`, `chiv_cube`); `π` is irreducible and nonzero (`pi_irred`,
    `pi_ne0`) and does not divide `1` (`pi_ndvd_eone`).

  mathlib identifications (`toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`).
  * `edvd_rem` is `EuclideanDomain.mod_eq_zero` for the Euclidean structure whose `%` is
    `erem` (`CEisensteinDiv.toQA_erem`); `eeqb` is `decide (z = w)` (`eeqb_eq_decide`).
  * On units, `chiv` is the wave-9 monoid hom `CEisensteinFermat.cubicSymbol :
    (ℤ[ω] ⧸ (π))ˣ →* rootsOfUnity 3` (`chiv_eq_cubicSymbol`): the class of `chiv p π α` is
    `χ_π(ᾱ)`. `chiv_mul` is then `map_mul` plus the convention `χ(0) = 0`.

  Findings. All true as stated. `edvd_rem` holds without `d ≠ 0` (`edvd_rem_all`: `0 ∣ z ↔
  z = 0 = erem z 0`). `chiv` is genuinely executable: `chiv 7 (3 + ω) 2 = ω`, `chiv 7 (3 + ω) 3 =
  ω²`, `chiv 7 (3 + ω) 6 = 1` are kernel-checked by `decide` (`chiv_example_*`; `N(3 + ω) =
  7`, `3 + ω ∣ 4 − ω`). In the section, `7 ≤ p` is implied by the other hypotheses
  (`CEisensteinSplit.seven_le`). Nothing about cubic reciprocity or Jacobi sums is proved in
  the Rocq file — it builds the character the header says reciprocity would need.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`; the `decide` evaluations
  `chiv_example_two/three/six` use no axioms at all.
-/
import TDLean.Spectral.CEisensteinCubicSupp

namespace TDLean.Spectral.CEisensteinCubicFun

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinCubicMul TDLean.Spectral.CEisensteinCubicSupp
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd eunit edvd_eone)

/-! ## A. divisibility is decidable -/

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : enorm_pos. -/
theorem enorm_pos (z : Eis) (hz : z ≠ ezero) : 1 ≤ enorm z := by
  have h0 := enorm_nonneg z
  have : enorm z ≠ 0 := fun h => hz ((enorm_zero z).1 h)
  omega

/-- `d ∣ z ↔ erem z d = 0` for every `d` (mathlib's `EuclideanDomain.mod_eq_zero`). -/
theorem edvd_rem_all (d z : Eis) : edvd d z ↔ erem z d = ezero := by
  rw [edvd_iff_dvd, ← EuclideanDomain.mod_eq_zero, ← toQA_erem, ← toQA_ezero,
    toQA.injective.eq_iff]

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : edvd_rem. (`d ≠ 0` is unnecessary.) -/
theorem edvd_rem (d z : Eis) (_hd : d ≠ ezero) : edvd d z ↔ erem z d = ezero :=
  edvd_rem_all d z

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : eeqb. Coordinatewise equality test. -/
def eeqb (z w : Eis) : Bool := decide (z.ea = w.ea) && decide (z.eb = w.eb)

/-- `eeqb` is the decision procedure for `=`. -/
theorem eeqb_eq_decide (z w : Eis) : eeqb z w = decide (z = w) := by
  cases z; cases w; simp [eeqb, Eis.mk.injEq]

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : eeqb_true_iff. -/
theorem eeqb_true_iff (z w : Eis) : eeqb z w = true ↔ z = w := by
  rw [eeqb_eq_decide, decide_eq_true_iff]

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : eeqb_false_iff. -/
theorem eeqb_false_iff (z w : Eis) : eeqb z w = false ↔ z ≠ w := by
  rw [eeqb_eq_decide, decide_eq_false_iff_not]

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : edvdb. -/
def edvdb (d z : Eis) : Bool := eeqb (erem z d) ezero

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : edvdb_true. -/
theorem edvdb_true (d z : Eis) (hd : d ≠ ezero) (h : edvdb d z = true) : edvd d z :=
  (edvd_rem d z hd).2 ((eeqb_true_iff _ _).1 h)

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : edvdb_false. -/
theorem edvdb_false (d z : Eis) (hd : d ≠ ezero) (h : edvdb d z = false) : ¬ edvd d z :=
  fun hc => (eeqb_false_iff _ _).1 h ((edvd_rem d z hd).1 hc)

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : edvdb_of_edvd. -/
theorem edvdb_of_edvd (d z : Eis) (hd : d ≠ ezero) (h : edvd d z) : edvdb d z = true :=
  (eeqb_true_iff _ _).2 ((edvd_rem d z hd).1 h)

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : edvdb_of_ndvd. -/
theorem edvdb_of_ndvd (d z : Eis) (hd : d ≠ ezero) (h : ¬ edvd d z) : edvdb d z = false :=
  (eeqb_false_iff _ _).2 fun hc => h ((edvd_rem d z hd).2 hc)

/-- `edvdb` decides `edvd` (for every `d`). -/
theorem edvdb_iff (d z : Eis) : edvdb d z = true ↔ edvd d z := by
  rw [edvdb, eeqb_true_iff, edvd_rem_all]

/-! ## B. the character -/

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : chiv. The cubic residue symbol as a value
in `{0, 1, ω, ω²}`. -/
def chiv (p : ℕ) (π a : Eis) : Eis :=
  if edvdb π a then ezero
  else if edvdb π (esub (epow a ((p - 1) / 3)) eone) then eone
  else if edvdb π (esub (epow a ((p - 1) / 3)) eom) then eom
  else emul eom eom

/-- Kernel-checked: `chiv 7 (3 + ω) 2 = ω` (`N(3 + ω) = 7`). -/
theorem chiv_example_two : chiv 7 ⟨3, 1⟩ ⟨2, 0⟩ = eom := by decide

/-- Kernel-checked: `chiv 7 (3 + ω) 3 = ω²`. -/
theorem chiv_example_three : chiv 7 ⟨3, 1⟩ ⟨3, 0⟩ = emul eom eom := by decide

/-- Kernel-checked: `chiv 7 (3 + ω) 6 = 1` (`6 ≡ −1` is a cube). -/
theorem chiv_example_six : chiv 7 ⟨3, 1⟩ ⟨6, 0⟩ = eone := by decide

/-- `3 + ω` has norm `7` and divides `4 − ω` (the section hypotheses with `t = 4`). -/
theorem chiv_example_hyps :
    CEisenstein.enorm (⟨3, 1⟩ : Eis) = 7 ∧ edvd ⟨3, 1⟩ (esub (eZ 4) eom) :=
  ⟨by decide, (edvdb_iff _ _).1 (by decide)⟩

section Character

variable {p : ℕ} {π : Eis} {t : ℤ}

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : pi_irred. -/
theorem pi_irred (Hp : p.Prime) (Hn : enorm π = p) : eirred π :=
  norm_prime_eirred π p ((EuclidPrimes.zprime_natCast_iff p).2 Hp) Hn

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : pi_ne0. -/
theorem pi_ne0 (Hp : p.Prime) (Hn : enorm π = p) : π ≠ ezero := (pi_irred Hp Hn).2.1

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : chiv_zero. -/
theorem chiv_zero (Hp : p.Prime) (Hn : enorm π = p) (a : Eis) (ha : edvd π a) :
    chiv p π a = ezero := by
  unfold chiv; rw [edvdb_of_edvd π a (pi_ne0 Hp Hn) ha]; rfl

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : chiv_cong. The defining property. -/
theorem chiv_cong (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) (a : Eis) (ha : ¬ edvd π a) :
    econg π (epow a ((p - 1) / 3)) (chiv p π a) := by
  have hne := pi_ne0 Hp Hn
  have Hsym := cubic_symbol p π t a Hp Hp7 Hdiv Hn Ht ha
  unfold chiv; rw [edvdb_of_ndvd π a hne ha]
  simp only [Bool.false_eq_true, if_false]
  split_ifs with E1 E2
  · exact edvdb_true _ _ hne E1
  · exact edvdb_true _ _ hne E2
  · have N1 : ¬ econg π (epow a ((p - 1) / 3)) eone := edvdb_false _ _ hne (by simpa using E1)
    have N2 : ¬ econg π (epow a ((p - 1) / 3)) eom := edvdb_false _ _ hne (by simpa using E2)
    rcases Hsym with ⟨H, -⟩ | ⟨H, -⟩ | ⟨H, -⟩
    · exact absurd H N1
    · exact absurd H N2
    · exact H

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : chiv_cuberoot. -/
theorem chiv_cuberoot (Hp : p.Prime) (Hn : enorm π = p) (a : Eis) (ha : ¬ edvd π a) :
    cuberoot (chiv p π a) := by
  unfold chiv cuberoot; rw [edvdb_of_ndvd π a (pi_ne0 Hp Hn) ha]
  simp only [Bool.false_eq_true, if_false]
  split_ifs <;> simp

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : chiv_ne0. -/
theorem chiv_ne0 (Hp : p.Prime) (Hn : enorm π = p) (a : Eis) (ha : ¬ edvd π a) :
    chiv p π a ≠ ezero := by
  rcases chiv_cuberoot Hp Hn a ha with h | h | h <;> rw [h] <;> decide

/-! ## C. multiplicativity, with no hypothesis on `a, b` -/

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : chiv_mul. -/
theorem chiv_mul (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) (a b : Eis) :
    chiv p π (emul a b) = emul (chiv p π a) (chiv p π b) := by
  by_cases Ha : edvd π a
  · obtain ⟨q, hq⟩ := Ha
    rw [chiv_zero Hp Hn a ⟨q, hq⟩, chiv_zero Hp Hn (emul a b) ⟨emul q b, by
      rw [hq, emul_assoc]⟩]
    ext <;> simp [emul, ezero]
  by_cases Hb : edvd π b
  · obtain ⟨q, hq⟩ := Hb
    rw [chiv_zero Hp Hn b ⟨q, hq⟩, chiv_zero Hp Hn (emul a b) ⟨emul q a, by
      rw [hq, emul_comm a, emul_assoc]⟩]
    ext <;> simp [emul, ezero]
  have Hab : ¬ edvd π (emul a b) := pi_ndvd_mul π a b (pi_irred Hp Hn) Ha Hb
  have Hprod : econg π (epow (emul a b) ((p - 1) / 3)) (emul (chiv p π a) (chiv p π b)) := by
    rw [epow_mul_dist]
    exact econg_mul π _ _ _ _ (chiv_cong Hp Hp7 Hdiv Hn Ht a Ha) (chiv_cong Hp Hp7 Hdiv Hn Ht b Hb)
  exact cuberoot_unique π p (epow (emul a b) ((p - 1) / 3)) _ _ Hn (by exact_mod_cast Hp7)
    (chiv_cuberoot Hp Hn _ Hab)
    (cuberoot_mul _ _ (chiv_cuberoot Hp Hn a Ha) (chiv_cuberoot Hp Hn b Hb))
    (chiv_cong Hp Hp7 Hdiv Hn Ht _ Hab) Hprod

/-! ## D. the values already known, now as equations -/

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : pi_ndvd_eone. -/
theorem pi_ndvd_eone (Hp : p.Prime) (Hn : enorm π = p) : ¬ edvd π eone :=
  fun hc => (pi_irred Hp Hn).1 ((edvd_eone π).1 hc)

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : chiv_one. -/
theorem chiv_one (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) : chiv p π eone = eone := by
  have h1 := pi_ndvd_eone Hp Hn
  refine cuberoot_unique π p eone _ _ Hn (by exact_mod_cast Hp7) (chiv_cuberoot Hp Hn _ h1)
    (Or.inl rfl) ?_ (econg_refl π eone)
  have := chiv_cong Hp Hp7 Hdiv Hn Ht eone h1
  rwa [epow_eone] at this

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : chiv_omega. -/
theorem chiv_omega (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) : chiv p π eom = epow eom (((p - 1) / 3) % 3) := by
  have h := pi_ndvd_omega π (pi_irred Hp Hn)
  exact cubic_symbol_omega p π _ Hp Hp7 Hn (chiv_cuberoot Hp Hn _ h)
    (chiv_cong Hp Hp7 Hdiv Hn Ht _ h)

/-- ORACLE: spectral-theory/CEisensteinCubicFun.v : chiv_cube. -/
theorem chiv_cube (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) (β : Eis) (hb : ¬ edvd π β) :
    chiv p π (epow β 3) = eone := by
  have hirr := pi_irred Hp Hn
  have hcb : ¬ edvd π (epow β 3) := by
    have e : epow β 3 = emul β (emul β β) := by
      apply toQA_injective; simp only [toQA_epow, toQA_emul]; ring
    rw [e]; exact pi_ndvd_mul π _ _ hirr hb (pi_ndvd_mul π _ _ hirr hb hb)
  exact cuberoot_unique π p (epow (epow β 3) ((p - 1) / 3)) _ _ Hn (by exact_mod_cast Hp7)
    (chiv_cuberoot Hp Hn _ hcb) (Or.inl rfl) (chiv_cong Hp Hp7 Hdiv Hn Ht _ hcb)
    (cubic_symbol_cube p π t β Hp Hp7 Hdiv Hn Ht hb)

/-! ## mathlib form: `chiv` is the monoid hom `cubicSymbol` on units -/

/-- The class of `chiv p π α` is `χ_π(ᾱ)` for the wave-9 hom
`cubicSymbol : (ℤ[ω] ⧸ (π))ˣ →* rootsOfUnity 3`. -/
theorem chiv_eq_cubicSymbol (Hp : p.Prime) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) (α : Eis) (hα : ¬ edvd π α) (a : (Res π)ˣ)
    (ha : (a : Res π) = Ideal.Quotient.mk (piIdeal π) (toQA α)) :
    ((cubicSymbol π p t Hp Hn Ht Hdiv a : (Res π)ˣ) : Res π) =
      Ideal.Quotient.mk (piIdeal π) (toQA (chiv p π α)) :=
  (econg_iff_cubicSymbol π p t Hp Hn Ht Hdiv α _ a ha).1
    (chiv_cong Hp (CEisensteinSplit.seven_le p Hp Hdiv) Hdiv Hn Ht α hα)

end Character

end TDLean.Spectral.CEisensteinCubicFun
