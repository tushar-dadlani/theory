/-
  TDLean.Audit.RVZInert2 -- **the `√−3` action on the `p`-torsion of `℘_O`** (Classical, Audit only).

  For `O = ℤ[ω]` (`hexPair`, `g₂ = 0`):

  * `hex_lin_mem`: `(a + bω) l ∈ O` for `l ∈ O`; `three_mul_mem_of`: `(ω − 1) z ∈ O ⇒ 3z ∈ O`;
  * **`wp_ne_zero`**: `℘(z) ≠ 0` if `z ∉ O` and `3z ∉ O` (else `℘(ωz) = ℘(z)` forces `(ω ∓ 1) z ∈ O`);
  * **`wp_sqrt3`**: `℘((1 + 2ω) z) = −(℘(z)³ − g₃)/(3℘(z)²)` (addition theorem at `ωz` and `−ω²z`);
  * `dwp_ne_zero`: `℘'(z) ≠ 0` if `2z ∉ O`;
  * in the normalisation `X = u² ℘/3` (`u⁶ g₃ = 1728`, so `Y² = X³ − 16` up to scaling): **`Xs_phi`**:
    `X((1 + 2ω)z) = −(X(z)³ − 64)/(3X(z)²)`, `Xs_ne_zero`, `Xs_cube_ne` (`X(z)³ ≠ 16`), `Xs_omega`
    (`X(ωz) = ωX(z)`).
-/
import TDLean.Audit.RVZInert1

open ComplexConjugate Finset

noncomputable section

namespace RVZInert

open PeriodPair RVZRed
open TDLean.Audit.RVZGal (weierstrassP_hex_mul_omega derivWeierstrassP_hex_mul_omega)

set_option linter.style.longLine false

theorem hex_lin_mem (a b : ℤ) {l : ℂ} (hl : l ∈ hexPair.lattice) :
    ((a : ℂ) + b * omegaHex) * l ∈ hexPair.lattice := by
  rw [add_mul, mul_assoc]
  refine add_mem ?_ ?_
  · have := zsmul_mem hl a; rwa [zsmul_eq_mul] at this
  · have := zsmul_mem (omegaHex_mul_mem hl) b; rwa [zsmul_eq_mul] at this

theorem omega_mul_notMem {z : ℂ} (hz : z ∉ hexPair.lattice) : omegaHex * z ∉ hexPair.lattice := fun h => hz (by
  have := omegaHex_inv_mul_mem h
  rwa [← mul_assoc, inv_mul_cancel₀ omegaHex_ne_zero, one_mul] at this)

theorem neg_notMem' {z : ℂ} (hz : z ∉ hexPair.lattice) : -z ∉ hexPair.lattice := fun h => hz (by
  simpa using neg_mem h)

/-- `ω³ = 1`, `ω² = −1 − ω`. -/
theorem omega_sq' : omegaHex ^ 2 = -1 - omegaHex := omegaHex_sq

section Tors

variable {z : ℂ} (hz : z ∉ hexPair.lattice) (h3 : 3 * z ∉ hexPair.lattice)
include hz h3

/-- **`℘(z) ≠ 0`** for `z ∉ O`, `3z ∉ O`. -/
theorem wp_ne_zero : hexPair.weierstrassP z ≠ 0 := fun h0 => by
  have e : hexPair.weierstrassP (omegaHex * z) = hexPair.weierstrassP z := by
    rw [weierstrassP_hex_mul_omega, h0, mul_zero]
  rcases hexPair.weierstrassP_eq_imp (omega_mul_notMem hz) hz e with h | h
  · -- `(ω − 1) z ∈ O ⇒ 3z = (ω² − 1)(ω − 1) z ∈ O`
    have := hex_lin_mem (-2) (-1) h
    refine h3 ?_
    convert this using 1
    push_cast
    linear_combination z * omega_sq'
  · -- `(ω + 1) z ∈ O ⇒ z = −ω (ω + 1) z ∈ O`
    have := hex_lin_mem 0 (-1) h
    refine hz ?_
    convert this using 1
    push_cast
    linear_combination z * omega_sq'

/-- `(1 + 2ω) z ∉ O`. -/
theorem sqrt3_notMem : (1 + 2 * omegaHex) * z ∉ hexPair.lattice := fun h => h3 (by
  have := hex_lin_mem (-1) (-2) h
  convert this using 1
  push_cast
  linear_combination (4 * z) * omega_sq')

/-- **The endomorphism `√−3 = 1 + 2ω`**: `℘((1 + 2ω) z) = −(℘(z)³ − g₃)/(3℘(z)²)`. -/
theorem wp_sqrt3 : hexPair.weierstrassP ((1 + 2 * omegaHex) * z) =
    -(hexPair.weierstrassP z ^ 3 - hexPair.g₃) / (3 * hexPair.weierstrassP z ^ 2) := by
  have hP := wp_ne_zero hz h3
  set a := omegaHex * z with ha
  set b := -(omegaHex * (omegaHex * z)) with hb
  have haL : a ∉ hexPair.lattice := omega_mul_notMem hz
  have hbL : b ∉ hexPair.lattice := neg_notMem' (omega_mul_notMem (omega_mul_notMem hz))
  have hab : a + b = (1 + 2 * omegaHex) * z := by rw [ha, hb]; linear_combination (-z) * omega_sq'
  have habL : a + b ∉ hexPair.lattice := by rw [hab]; exact sqrt3_notMem hz h3
  have wa : hexPair.weierstrassP a = omegaHex * hexPair.weierstrassP z := weierstrassP_hex_mul_omega z
  have wb : hexPair.weierstrassP b = omegaHex ^ 2 * hexPair.weierstrassP z := by
    rw [hb, hexPair.weierstrassP_neg, weierstrassP_hex_mul_omega, weierstrassP_hex_mul_omega]; ring
  have da : hexPair.derivWeierstrassP a = hexPair.derivWeierstrassP z := derivWeierstrassP_hex_mul_omega z
  have db : hexPair.derivWeierstrassP b = -hexPair.derivWeierstrassP z := by
    rw [hb, hexPair.derivWeierstrassP_neg, derivWeierstrassP_hex_mul_omega, derivWeierstrassP_hex_mul_omega]
  have hne : hexPair.weierstrassP a ≠ hexPair.weierstrassP b := by
    rw [wa, wb]
    intro h
    have : (omegaHex - omegaHex ^ 2) * hexPair.weierstrassP z = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · rw [omega_sq'] at h'
      have : (2 * omegaHex + 1) = 0 := by linear_combination h'
      have hre := congrArg Complex.im this
      norm_num [omegaHex] at hre
    · exact hP h'
  have F := hexPair.weierstrassP_add_formula haL hbL habL hne
  rw [hab] at F
  rw [F, wa, wb, da, db]
  have hsq := hexPair.derivWeierstrassP_sq z hz
  rw [hex_g₂] at hsq
  have hw2 : (omegaHex - omegaHex ^ 2) ^ 2 = -3 := by
    rw [omega_sq']; linear_combination 4 * omega_sq'
  have key : ((hexPair.derivWeierstrassP z - -hexPair.derivWeierstrassP z) /
      (omegaHex * hexPair.weierstrassP z - omegaHex ^ 2 * hexPair.weierstrassP z)) ^ 2 =
      -(4 * (4 * hexPair.weierstrassP z ^ 3 - 0 * hexPair.weierstrassP z - hexPair.g₃)) /
        (3 * hexPair.weierstrassP z ^ 2) := by
    rw [show omegaHex * hexPair.weierstrassP z - omegaHex ^ 2 * hexPair.weierstrassP z =
      (omegaHex - omegaHex ^ 2) * hexPair.weierstrassP z by ring, div_pow, mul_pow, hw2,
      show (hexPair.derivWeierstrassP z - -hexPair.derivWeierstrassP z) ^ 2 =
        4 * hexPair.derivWeierstrassP z ^ 2 by ring, hsq]
    field_simp
  rw [key, omega_sq']
  field_simp
  ring

end Tors

/-- **`℘'(z) ≠ 0`** for `z ∉ O`, `2z ∉ O`. -/
theorem dwp_ne_zero {z : ℂ} (hz : z ∉ hexPair.lattice) (h2 : 2 * z ∉ hexPair.lattice) :
    hexPair.derivWeierstrassP z ≠ 0 := fun h0 =>
  h2 (by rw [two_mul]; exact hexPair.add_self_mem_of_derivWeierstrassP_eq_zero hz h0)

/-! ## The normalisation `X = u² ℘/3` -/

/-- `X(z) = u² ℘(z)/3`. -/
def Xs (u z : ℂ) : ℂ := u ^ 2 * hexPair.weierstrassP z / 3

theorem Xs_omega (u z : ℂ) : Xs u (omegaHex * z) = omegaHex * Xs u z := by
  unfold Xs; rw [weierstrassP_hex_mul_omega]; ring

section Norm

variable {u : ℂ} (hu6 : u ^ 6 * hexPair.g₃ = 1728) {z : ℂ} (hz : z ∉ hexPair.lattice) (h3 : 3 * z ∉ hexPair.lattice)
include hu6 hz h3

theorem Xs_ne_zero : Xs u z ≠ 0 := by
  unfold Xs
  have hu := hex_scale_ne_zero hu6
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) (wp_ne_zero hz h3)) (by norm_num)

/-- **`X((1 + 2ω) z) = −(X(z)³ − 64)/(3X(z)²)`**. -/
theorem Xs_phi : Xs u ((1 + 2 * omegaHex) * z) = -(Xs u z ^ 3 - 64) / (3 * Xs u z ^ 2) := by
  have hX := Xs_ne_zero hu6 hz h3
  have hP := wp_ne_zero hz h3
  have hu := hex_scale_ne_zero hu6
  have hg : hexPair.g₃ = 1728 / u ^ 6 := by
    field_simp; linear_combination hu6
  unfold Xs
  rw [wp_sqrt3 hz h3, hg]
  field_simp
  ring

theorem Xs_cube_ne (h2 : 2 * z ∉ hexPair.lattice) : Xs u z ^ 3 ≠ 16 := fun h => by
  have hd := dwp_ne_zero hz h2
  have hu := hex_scale_ne_zero hu6
  have hsq := hexPair.derivWeierstrassP_sq z hz
  rw [hex_g₂] at hsq
  unfold Xs at h
  have : (u ^ 3 * hexPair.derivWeierstrassP z) ^ 2 = 0 := by
    linear_combination u ^ 6 * hsq + (108 : ℂ) * h - hu6
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  exact hd ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 3 hu))

end Norm

end RVZInert

/-- info: 'RVZInert.wp_sqrt3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.wp_sqrt3

/-- info: 'RVZInert.Xs_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.Xs_phi

/-- info: 'RVZInert.Xs_cube_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.Xs_cube_ne
