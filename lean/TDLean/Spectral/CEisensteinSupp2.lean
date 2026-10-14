/-
  TDLean.Spectral.CEisensteinSupp2

  ORACLE: spectral-theory/CEisensteinSupp2.v

  WHAT IS PROVED. The second supplementary law of cubic reciprocity is NOT proved (neither in
  Rocq nor here). What is proved is that its two classical forms are equivalent: for `p ≥ 7`
  prime, `3 ∣ p − 1`, `N(π) = p`, `π ∣ t − ω`, `π = a + bω` primary (`a ≡ 2`, `b ≡ 0 mod 3`),
  with `a = 3U − 1`, `b = 3V`, `p − 1 = 3W` and `χ = chiv p π`,
    `supp2_iff : χ(1 − ω) = ω^{2U}  ↔  χ(3) = ω^{2V}`.
  Ingredients: `ompow k = ω^{k mod 3}` (`ompow_add`, `ompow_cong`, …), `χ(−1) = 1`
  (`chiv_minus_one`), the single equation at the ramified prime
  `χ(3) = χ(ω)² χ(1 − ω)²` (`chiv_three`, from `3 = −ω²(1 − ω)²`), its consequences
  `χ(λ)² = χ(3)χ(ω)` and `χ(λ) = conj(χ(3)χ(ω))` (`chiv_lam_sq`, `chiv_lam_solve`), and the
  arithmetic identity `U ≡ 2V + W (mod 3)` (`primary_exp_id`, `exp_id`). All 22 Rocq results
  are ported, with the Rocq names.

  BEYOND ROCQ.
  * `ompow_eq_iff`: `ompow j = ompow k ↔ j ≡ k (mod 3)` (the converse of `ompow_cong`).
  * `toQA_ompow`: `toQA (ompow k) = ω ^ (k mod 3)` in mathlib's
    `QuadraticAlgebra ℤ (-1) (-1)`; `ompowHom : Multiplicative (ZMod 3) →* EisQA`,
    `ω^·` as a monoid hom, with `ompowHom_ofAdd : ompowHom (ofAdd k) = toQA (ompow k)`.
  * `supp2_example_7/13/19/31`: both forms of the law hold, kernel-checked by `decide`, for
    the primary primes `2 + 3ω`, `−1 + 3ω`, `5 + 3ω`, `5 + 6ω` of norms 7, 13, 19, 31.

  FINDINGS. All true as stated, none vacuous (the section hypotheses are met, e.g. by
  `π = 2 + 3ω`, `p = 7`, `t = 4`: `supp2_hyps_example`). `pi_ndvd_lam` uses only `p ≥ 4`.
  Axioms: `[propext, Classical.choice, Quot.sound]`; the `decide` examples use none.
-/
import TDLean.Spectral.CEisensteinNormJ
import TDLean.Spectral.CEisensteinRamified

namespace TDLean.Spectral.CEisensteinSupp2

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinCubicMul TDLean.Spectral.CEisensteinCubicSupp
  TDLean.Spectral.CEisensteinPrimary TDLean.Spectral.CEisensteinCubicFun
  TDLean.Spectral.CEisensteinRamified
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd econj toQA_econj)
open TDLean.Spectral.CEisensteinNormJ (cuberoot_sq)

/-! ## A. `μ₃` written additively -/

/-- ORACLE (definition): spectral-theory/CEisensteinSupp2.v : ompow. `ω^{k mod 3}`. -/
def ompow (k : ℤ) : Eis :=
  if k % 3 = 0 then eone else if k % 3 = 1 then eom else emul eom eom

theorem ompow_cases (k : ℤ) :
    (k % 3 = 0 ∧ ompow k = eone) ∨ (k % 3 = 1 ∧ ompow k = eom) ∨
      (k % 3 = 2 ∧ ompow k = emul eom eom) := by
  unfold ompow
  have h0 := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 3)
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> simp [h]

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : ompow_mod. -/
theorem ompow_mod (k : ℤ) : ompow (k % 3) = ompow k := by
  unfold ompow; rw [Int.emod_emod_of_dvd _ (dvd_refl _)]

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : ompow_cong. -/
theorem ompow_cong (j k : ℤ) (H : (j - k) % 3 = 0) : ompow j = ompow k := by
  have E : j % 3 = k % 3 := by omega
  unfold ompow; rw [E]

/-- Beyond Rocq: `ompow` is injective modulo `3`. -/
theorem ompow_eq_iff (j k : ℤ) : ompow j = ompow k ↔ j % 3 = k % 3 := by
  refine ⟨fun h => ?_, fun h => ompow_cong j k (by omega)⟩
  rcases ompow_cases j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨hj, ej⟩ <;>
    rcases ompow_cases k with ⟨hk, ek⟩ | ⟨hk, ek⟩ | ⟨hk, ek⟩ <;>
    rw [ej, ek] at h <;> first | omega | exact absurd h (by decide)

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : ompow_add. -/
theorem ompow_add (j k : ℤ) : ompow (j + k) = emul (ompow j) (ompow k) := by
  rcases ompow_cases j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨hj, ej⟩ <;>
    rcases ompow_cases k with ⟨hk, ek⟩ | ⟨hk, ek⟩ | ⟨hk, ek⟩ <;>
    rcases ompow_cases (j + k) with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;>
    rw [ej, ek, e] <;> first | omega | decide

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : ompow_cuberoot. -/
theorem ompow_cuberoot (k : ℤ) : cuberoot (ompow k) := by
  rcases ompow_cases k with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> unfold cuberoot <;> simp

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : ompow_nat.
The bridge to the `ℕ`-exponent form `ω^{n mod 3}` of `chiv_omega`. -/
theorem ompow_nat (n : ℕ) : ompow (n : ℤ) = epow eom (n % 3) := by
  have hm : (n : ℤ) % 3 = ((n % 3 : ℕ) : ℤ) := by push_cast; rfl
  have hlt := Nat.mod_lt n (by norm_num : 3 > 0)
  rw [← ompow_mod, hm]
  interval_cases (n % 3) <;> decide

/-! ### mathlib form -/

/-- Beyond Rocq: `toQA (ompow k) = ω ^ (k mod 3)` in `QuadraticAlgebra ℤ (-1) (-1)`. -/
theorem toQA_ompow (k : ℤ) : toQA (ompow k) = QuadraticAlgebra.omega ^ (k % 3).toNat := by
  rcases ompow_cases k with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e, h]
  · rfl
  · simp [toQA_eom]
  · rw [toQA_emul, toQA_eom]; simp [sq]

theorem omega_pow_mod (n : ℕ) :
    (QuadraticAlgebra.omega : EisQA) ^ n = QuadraticAlgebra.omega ^ (n % 3) := by
  nth_rewrite 1 [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, omega_pow_three, one_pow, one_mul]

/-- Beyond Rocq: `k ↦ ω^k` as a monoid hom `Multiplicative (ZMod 3) →* EisQA`. -/
def ompowHom : Multiplicative (ZMod 3) →* EisQA where
  toFun x := QuadraticAlgebra.omega ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    rw [← pow_add, omega_pow_mod ((Multiplicative.toAdd x).val + _), toAdd_mul,
      ZMod.val_add]

/-- Beyond Rocq: `ompow` is `ompowHom` on the class of `k` mod 3. -/
theorem ompowHom_ofAdd (k : ℤ) :
    ompowHom (Multiplicative.ofAdd (k : ZMod 3)) = toQA (ompow k) := by
  rw [toQA_ompow]
  change (QuadraticAlgebra.omega : EisQA) ^ (k : ZMod 3).val = _
  congr 1
  have := ZMod.val_intCast (n := 3) k
  omega

/-! ## B. cube roots of unity -/

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : cuberoot_cube_eq. -/
theorem cuberoot_cube_eq (z : Eis) (H : cuberoot z) : emul z (emul z z) = eone := by
  rcases H with rfl | rfl | rfl <;> decide

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : cuberoot_pow4. -/
theorem cuberoot_pow4 (z : Eis) (H : cuberoot z) : emul (emul z z) (emul z z) = z := by
  rcases H with rfl | rfl | rfl <;> decide

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : econj_invol. -/
theorem econj_invol (z : Eis) : econj (econj z) = z := by
  cases z; simp [econj]

theorem cuberoot_iff_ompow (z : Eis) : cuberoot z ↔ ∃ l : ℤ, z = ompow l := by
  refine ⟨fun H => ?_, fun ⟨l, hl⟩ => hl ▸ ompow_cuberoot l⟩
  rcases H with rfl | rfl | rfl
  exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]

/-! ## C. the arithmetic identity -/

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : primary_exp_id.
`a = 3u − 1`, `b = 3v`, `N − 1 = 3w` ⟹ `u − (2v + w) = 3(u − v − u² + uv − v²)`. -/
theorem primary_exp_id (u v w : ℤ)
    (H : (3 * u - 1) * (3 * u - 1) - (3 * u - 1) * (3 * v) + (3 * v) * (3 * v) - 1 = 3 * w) :
    u - (2 * v + w) = 3 * (u - v - u * u + u * v - v * v) := by
  have h3 : 3 * (u - (2 * v + w)) = 3 * (3 * (u - v - u * u + u * v - v * v)) := by
    linear_combination H
  omega

/-! ## D. the law, both ways round -/

section Supp2

variable {p : ℕ} {π : Eis} {t : ℤ}

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : pi_irred2. -/
theorem pi_irred2 (Hp : p.Prime) (Hn : enorm π = p) : eirred π := pi_irred Hp Hn

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : pi_ndvd_lam. -/
theorem pi_ndvd_lam (Hp7 : 7 ≤ p) (Hn : enorm π = p) : ¬ edvd π elam :=
  pi_ndvd_elam π p Hn (by exact_mod_cast Hp7)

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : pi_ndvd_mone. -/
theorem pi_ndvd_mone (Hp : p.Prime) (Hn : enorm π = p) : ¬ edvd π (eopp eone) := by
  intro h
  apply pi_ndvd_eone Hp Hn
  rw [edvd_iff_dvd] at h ⊢
  rw [CEisensteinNormJ.toQA_eopp, dvd_neg] at h
  exact h

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : chiv_minus_one. `χ(−1) = 1`. -/
theorem chiv_minus_one (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) : chiv p π (eopp eone) = eone := by
  have H := chiv_cube Hp Hp7 Hdiv Hn Ht (eopp eone) (pi_ndvd_mone Hp Hn)
  rwa [show epow (eopp eone) 3 = eopp eone by decide] at H

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : chiv_three.
The one equation at the ramified prime: `χ(3) = χ(ω)² χ(1 − ω)²`. -/
theorem chiv_three (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) :
    chiv p π (eZ 3)
      = emul (emul (chiv p π eom) (chiv p π eom)) (emul (chiv p π elam) (chiv p π elam)) := by
  have CM := chiv_mul Hp Hp7 Hdiv Hn Ht
  rw [show eZ 3 = emul (eopp eone) (emul (emul eom eom) (emul elam elam)) by decide, CM, CM,
    CM, CM, chiv_minus_one Hp Hp7 Hdiv Hn Ht, emul_1]

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : chiv_lam_sq. `χ(λ)² = χ(3) χ(ω)`. -/
theorem chiv_lam_sq (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) :
    emul (chiv p π elam) (chiv p π elam) = emul (chiv p π (eZ 3)) (chiv p π eom) := by
  have HW := chiv_cuberoot Hp Hn _ (pi_ndvd_omega π (pi_irred2 Hp Hn))
  have HL := chiv_cuberoot Hp Hn _ (pi_ndvd_lam Hp7 Hn)
  rw [chiv_three Hp Hp7 Hdiv Hn Ht]
  generalize chiv p π eom = W at HW ⊢
  generalize chiv p π elam = L at HL ⊢
  rcases HW with rfl | rfl | rfl <;> rcases HL with rfl | rfl | rfl <;> decide

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : chiv_lam_solve.
`χ(1 − ω) = conj(χ(3) χ(ω))`. -/
theorem chiv_lam_solve (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) :
    chiv p π elam = econj (emul (chiv p π (eZ 3)) (chiv p π eom)) := by
  have HL := chiv_cuberoot Hp Hn _ (pi_ndvd_lam Hp7 Hn)
  rw [← chiv_lam_sq Hp Hp7 Hdiv Hn Ht, cuberoot_sq _ HL, econj_invol]

/-! ## E. the equivalence -/

/-- ORACLE (definition): spectral-theory/CEisensteinSupp2.v : UU. `U = (a + 1)/3`. -/
def UU (π : Eis) : ℤ := (π.ea + 1) / 3

/-- ORACLE (definition): spectral-theory/CEisensteinSupp2.v : VV. `V = b/3`. -/
def VV (π : Eis) : ℤ := π.eb / 3

/-- ORACLE (definition): spectral-theory/CEisensteinSupp2.v : WW. `W = (p − 1)/3`. -/
def WW (p : ℕ) : ℤ := ((p - 1) / 3 : ℕ)

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : ea_form. -/
theorem ea_form (Hpr : primary π) : π.ea = 3 * UU π - 1 := by
  have := Hpr.1; unfold UU; omega

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : eb_form. -/
theorem eb_form (Hpr : primary π) : π.eb = 3 * VV π := by
  have := Hpr.2; unfold VV; omega

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : norm_form. -/
theorem norm_form (Hp : p.Prime) (Hdiv : 3 ∣ p - 1) : (p : ℤ) - 1 = 3 * WW p := by
  have := Hp.one_lt
  obtain ⟨c, hc⟩ := Hdiv
  unfold WW; omega

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : exp_id. `U − (2V + W) ≡ 0 (mod 3)`. -/
theorem exp_id (Hp : p.Prime) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p) (Hpr : primary π) :
    UU π - (2 * VV π + WW p)
      = 3 * (UU π - VV π - UU π * UU π + UU π * VV π - VV π * VV π) := by
  apply primary_exp_id
  have HN := norm_form Hp Hdiv
  have HE : enorm π = π.ea * π.ea - π.ea * π.eb + π.eb * π.eb := rfl
  rw [ea_form Hpr, eb_form Hpr, Hn] at HE
  linarith

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : chiv_om_ompow. `χ(ω) = ω^W`. -/
theorem chiv_om_ompow (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) : chiv p π eom = ompow (WW p) := by
  rw [chiv_omega Hp Hp7 Hdiv Hn Ht, WW, ompow_nat]

/-- ORACLE (definition): spectral-theory/CEisensteinSupp2.v : SL2_lam.
The law in the form `χ(1 − ω) = ω^{2U}`. -/
def SL2_lam (p : ℕ) (π : Eis) : Prop := chiv p π elam = ompow (2 * UU π)

/-- ORACLE (definition): spectral-theory/CEisensteinSupp2.v : SL2_three.
The law in the form `χ(3) = ω^{2V}`. -/
def SL2_three (p : ℕ) (π : Eis) : Prop := chiv p π (eZ 3) = ompow (2 * VV π)

/-- ORACLE: spectral-theory/CEisensteinSupp2.v : supp2_iff.
The two forms of the second supplementary law are equivalent (neither is proved). -/
theorem supp2_iff (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) (Hpr : primary π) : SL2_lam p π ↔ SL2_three p π := by
  obtain ⟨c, hc⟩ : (3 : ℤ) ∣ UU π - (2 * VV π + WW p) := ⟨_, exp_id Hp Hdiv Hn Hpr⟩
  obtain ⟨l, hl⟩ := (cuberoot_iff_ompow _).1 (chiv_cuberoot Hp Hn _ (pi_ndvd_lam Hp7 Hn))
  have H3 : chiv p π (eZ 3) = ompow (2 * WW p + 2 * l) := by
    rw [chiv_three Hp Hp7 Hdiv Hn Ht, chiv_om_ompow Hp Hp7 Hdiv Hn Ht, hl, ← ompow_add,
      ← ompow_add, ← ompow_add]
    ring_nf
  unfold SL2_lam SL2_three
  rw [hl, H3, ompow_eq_iff, ompow_eq_iff]
  omega

end Supp2

/-! ## Kernel-checked instances of the law (beyond Rocq) -/

/-- The section hypotheses are satisfiable: `π = 2 + 3ω` is primary of norm `7`, `π ∣ 4 − ω`. -/
theorem supp2_hyps_example :
    primary ⟨2, 3⟩ ∧ CEisenstein.enorm ⟨2, 3⟩ = 7 ∧ edvd ⟨2, 3⟩ (esub (eZ 4) eom) :=
  ⟨by unfold primary; decide, by decide, (edvdb_iff _ _).1 (by decide)⟩

/-- Both forms of the law hold for `π = 2 + 3ω`, `N(π) = 7`. -/
theorem supp2_example_7 : SL2_lam 7 ⟨2, 3⟩ ∧ SL2_three 7 ⟨2, 3⟩ := by
  unfold SL2_lam SL2_three; decide

/-- Both forms of the law hold for `π = −1 + 3ω`, `N(π) = 13`. -/
theorem supp2_example_13 : SL2_lam 13 ⟨-1, 3⟩ ∧ SL2_three 13 ⟨-1, 3⟩ := by
  unfold SL2_lam SL2_three; decide

/-- Both forms of the law hold for `π = 5 + 3ω`, `N(π) = 19`. -/
theorem supp2_example_19 : SL2_lam 19 ⟨5, 3⟩ ∧ SL2_three 19 ⟨5, 3⟩ := by
  unfold SL2_lam SL2_three; decide

/-- Both forms of the law hold for `π = 5 + 6ω`, `N(π) = 31`. -/
theorem supp2_example_31 : SL2_lam 31 ⟨5, 6⟩ ∧ SL2_three 31 ⟨5, 6⟩ := by
  unfold SL2_lam SL2_three; decide

end TDLean.Spectral.CEisensteinSupp2
