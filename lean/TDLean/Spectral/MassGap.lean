/-
  TDLean.Spectral.MassGap

  ORACLE: spectral-theory/MassGap.v

  What the Rocq file proves. For the lazy bit-flip walk on `𝔽₂³` (`HeatFlow`), with
  `weight y` the Hamming weight of a Walsh mode `y`:
  * `mu y = 1 − weight y / 3` for all eight modes (`mu_energy`); `mu 0 = 1` with weight `0`
    (`heat_ground`); `mu e0 = 2/3` with weight `1` (`heat_lightest`); `mu y ≤ 2/3` for
    `y ≠ 0` (`heat_all_decay`).
  * `cube_energy p` is the popcount of the low three bits of `p : ℕ`; the `EigenSystem`
    `CubeEigen` with this spectrum (kernel = popcount `0`) has `spectral_gap 1`
    (`cube_spectral_gap`): smallest positive value `1`, attained.
  * `excite : ℕ → ℕ` is a hard-coded list `1,1,1,2,2,2,3` padded by `1` for `n ≥ 7`, and
    `has_mass_gap excite 1` (`cube_mass_gap`).
  * `rest_mass E := E` ("E = mc² with c = 1"); `energy_mass_identification` and the
    conjunction `gap_is_mass_gap` collect the above. All 8 results ported with their names.

  What "mass gap" means here. A finite Markov kernel on 8 states: its Laplacian `1 − step`
  has eigenvalue `weight y / 3` on the Walsh character `χ_y` (`laplacian_hasEigenvector`),
  so the Laplacian's spectral gap is `1/3`; "energy" is the Hamming weight, and its smallest
  positive value is `1`. No quantum field, Hamiltonian, Lorentz symmetry or continuum limit
  is present; nothing here concerns the Yang–Mills mass gap problem.

  Findings (honest versions proved alongside).
  * `excite` is not computed from the cube: it is a typed-in list. It is a permutation of
    the weights of the seven non-zero modes (`excite_perm_weights`), padded by `1` for
    `n ≥ 7` (`excite_ge_seven`); `cube_mass_gap` is a fact about that padded list. Its exact
    content is `has_mass_gap excite κ ↔ κ = 1` (`has_mass_gap_excite_iff`), and the honest
    statement is `nonzero_weight_min`: every non-zero mode has weight `≥ 1`, attained at `e0`.
  * `rest_mass` is the identity and `c_light` is unused, so the "E = mc²" conjuncts are
    `rfl`; "the spectral gap = the mass gap = the rest mass" is `1 = 1 = 1`.
  * `cube_energy` depends only on `p mod 8` (`cube_energy_mod`), and `CubeEigen`'s kernel is
    `{p | 8 ∣ p}` (`cube_energy_eq_zero_iff`); `cube_energy p = weight (bits p)`
    (`cube_energy_eq_weight`).
  * The Laplacian gap is `1/3`, not `1` (`laplacian_gap`); the "one number 1" is the weight
    unit, proportional (factor 3) to the decay rate.
  Axioms: the standard three (through `ℝ`); the `ℕ` statements need fewer.
-/
import TDLean.Spectral.HeatFlow
import TDLean.Spectral.EigenSystem
import TDLean.Spectral.TowerConstruction
import TDLean.Spectral.four_fundamental_forces

namespace TDLean.Spectral.MassGap

open TDLean.Spectral.WalshHadamard TDLean.Spectral.HeatFlow TDLean.Spectral.EigenSystem
open TDLean.Spectral.four_fundamental_forces (has_mass_gap)

/-! ## Section 1: energy = Hamming weight -/

/-- ORACLE (definition): spectral-theory/MassGap.v : weight. The Hamming weight of a mode. -/
def weight (y : P3) : ℕ :=
  (if y.c0 then 1 else 0) + (if y.c1 then 1 else 0) + (if y.c2 then 1 else 0)

/-! ## Section 2: the diffusion eigenvalue vs the weight -/

/-- ORACLE: spectral-theory/MassGap.v : mu_energy. `mu y = 1 − weight y / 3`. -/
theorem mu_energy (y : P3) : mu y = 1 - (weight y : ℝ) / 3 := by
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;> simp [mu, chr, dot, e0, e1, e2, weight] <;> norm_num

/-- ORACLE: spectral-theory/MassGap.v : heat_ground. -/
theorem heat_ground : weight zero3 = 0 ∧ mu zero3 = 1 := ⟨rfl, mu_zero⟩

/-- ORACLE: spectral-theory/MassGap.v : heat_lightest. -/
theorem heat_lightest : weight e0 = 1 ∧ mu e0 = 2 / 3 :=
  ⟨rfl, by rw [mu_energy]; norm_num [weight, e0]⟩

/-- ORACLE: spectral-theory/MassGap.v : heat_all_decay. -/
theorem heat_all_decay (y : P3) (H : y ≠ zero3) : mu y ≤ 2 / 3 := (mu_bound y H).2

/-! ## Section 3: the energy spectrum as an `EigenSystem` -/

/-- ORACLE (definition): spectral-theory/MassGap.v : cube_energy. Popcount of `p mod 8`. -/
def cube_energy (p : ℕ) : ℕ := p % 2 + p / 2 % 2 + p / 4 % 2

/-- ORACLE (definition): spectral-theory/MassGap.v : E_base. Domain everything, kernel the
popcount-`0` indices. -/
def E_base : FormalSystem := ⟨fun _ => True, fun p => cube_energy p = 0, fun _ _ => trivial⟩

/-- ORACLE (definition): spectral-theory/MassGap.v : CubeEigen. -/
def CubeEigen : EigenSystem := ⟨E_base, cube_energy, fun _ H => H, fun _ _ => trivial⟩

/-- ORACLE: spectral-theory/MassGap.v : cube_spectral_gap. -/
theorem cube_spectral_gap : spectral_gap CubeEigen 1 :=
  ⟨Nat.one_pos, fun _ h => h, 1, rfl⟩

/-! ## Section 4: the excitation list -/

/-- ORACLE (definition): spectral-theory/MassGap.v : excite. A typed-in list `1,1,1,2,2,2,3`,
padded by `1`. -/
def excite (n : ℕ) : ℕ :=
  if n < 3 then 1 else if n < 6 then 2 else if n = 6 then 3 else 1

/-- ORACLE: spectral-theory/MassGap.v : cube_mass_gap. -/
theorem cube_mass_gap : has_mass_gap excite 1 := by
  refine ⟨Nat.one_pos, fun n => ?_⟩
  unfold excite; split_ifs <;> omega

/-! ## Section 5: "E = mc²" -/

/-- ORACLE (definition): spectral-theory/MassGap.v : c_light. (Unused.) -/
def c_light : ℕ := 1

/-- ORACLE (definition): spectral-theory/MassGap.v : rest_mass. The identity on `ℕ`. -/
def rest_mass (E : ℕ) : ℕ := E

/-- ORACLE: spectral-theory/MassGap.v : energy_mass_identification. (Definitional.) -/
theorem energy_mass_identification :
    rest_mass (cube_energy 0) = 0 ∧ rest_mass (excite 0) = 1 ∧
      rest_mass (excite 0) = weight e0 :=
  ⟨rfl, rfl, rfl⟩

/-- ORACLE: spectral-theory/MassGap.v : gap_is_mass_gap. The conjunction of the above. -/
theorem gap_is_mass_gap :
    spectral_gap CubeEigen 1 ∧ has_mass_gap excite 1 ∧ rest_mass 1 = 1 ∧ weight e0 = 1 ∧
      mu e0 = 2 / 3 ∧ (∀ y, y ≠ zero3 → mu y ≤ 2 / 3) :=
  ⟨cube_spectral_gap, cube_mass_gap, rfl, heat_lightest.1, heat_lightest.2, heat_all_decay⟩

/-! ## Honest versions and identifications -/

/-- `rest_mass` is the identity. -/
theorem rest_mass_eq_id : rest_mass = id := rfl

/-- `excite` is `1` from `n = 7` on (padding). -/
theorem excite_ge_seven (n : ℕ) (h : 7 ≤ n) : excite n = 1 := by
  unfold excite; split_ifs <;> omega

/-- The first seven values of `excite` are a permutation of the weights of the seven non-zero
modes of `𝔽₂³`. -/
theorem excite_perm_weights :
    ((List.range 7).map excite).Perm ((allP.filter (· ≠ zero3)).map weight) := by
  show [1, 1, 1, 2, 2, 2, 3].Perm [1, 1, 2, 1, 2, 2, 3]
  exact List.Perm.cons 1 (List.Perm.cons 1 (List.Perm.swap 2 1 [2, 2, 3]))

/-- The exact content of `cube_mass_gap`: `1` is the only `κ` with `has_mass_gap excite κ`. -/
theorem has_mass_gap_excite_iff (κ : ℕ) : has_mass_gap excite κ ↔ κ = 1 := by
  constructor
  · rintro ⟨h0, h⟩
    exact Nat.le_antisymm (h 0) h0
  · rintro rfl; exact cube_mass_gap

/-- The honest "mass gap" of the cube: every non-zero mode has weight `≥ 1`, attained. -/
theorem nonzero_weight_min : (∀ y : P3, y ≠ zero3 → 1 ≤ weight y) ∧ weight e0 = 1 := by
  refine ⟨fun y hy => ?_, rfl⟩
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all [weight, zero3]

/-- The three bits of `p` as a mode. -/
def bits (p : ℕ) : P3 := ⟨p % 2 = 1, p / 2 % 2 = 1, p / 4 % 2 = 1⟩

/-- `cube_energy p` is the Hamming weight of the low three bits of `p`. -/
theorem cube_energy_eq_weight (p : ℕ) : cube_energy p = weight (bits p) := by
  simp only [cube_energy, weight, bits, decide_eq_true_eq]
  have h1 := Nat.mod_two_eq_zero_or_one p
  have h2 := Nat.mod_two_eq_zero_or_one (p / 2)
  have h3 := Nat.mod_two_eq_zero_or_one (p / 4)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp [h1, h2, h3]

/-- `cube_energy` depends only on `p mod 8`. -/
theorem cube_energy_mod (p : ℕ) : cube_energy (p % 8) = cube_energy p := by
  unfold cube_energy; omega

/-- `CubeEigen`'s kernel is `{p | 8 ∣ p}`. -/
theorem cube_energy_eq_zero_iff (p : ℕ) : cube_energy p = 0 ↔ 8 ∣ p := by
  unfold cube_energy; omega

/-- The Laplacian `1 − step` has eigenvalue `weight y / 3` on the Walsh character `χ_y`. -/
theorem laplacian_hasEigenvector (y : P3) :
    Module.End.HasEigenvector (1 - stepLin) ((weight y : ℝ) / 3) (fun x => chr x y) := by
  obtain ⟨hmem, hne⟩ := Module.End.hasEigenvector_iff.mp (hasEigenvector_chr y)
  refine Module.End.hasEigenvector_iff.mpr ⟨?_, hne⟩
  rw [Module.End.mem_eigenspace_iff] at hmem ⊢
  rw [LinearMap.sub_apply, hmem, Module.End.one_apply, mu_energy]
  funext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The Laplacian gap is `1/3`: the eigenvalue of `1 − step` on `χ_y` is `0` at `y = 0`, at
least `1/3` for `y ≠ 0`, and `1/3` at `e0`. -/
theorem laplacian_gap :
    1 - mu zero3 = 0 ∧ (∀ y, y ≠ zero3 → 1 / 3 ≤ 1 - mu y) ∧ 1 - mu e0 = 1 / 3 := by
  refine ⟨by rw [mu_zero]; norm_num, fun y hy => by linarith [heat_all_decay y hy], ?_⟩
  rw [heat_lightest.2]; norm_num

end TDLean.Spectral.MassGap
