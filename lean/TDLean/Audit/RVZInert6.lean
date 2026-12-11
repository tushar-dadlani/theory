/-
  TDLean.Audit.RVZInert6 -- **route T at an inert prime: `Λ_p(1)` as a multiple of `T_p`, every prime
  `p ≡ 2 (mod 9)`, `p ≠ 2`** (Classical, Audit only).

  The `p ≡ 2 (mod 9)` analogue of `RVZInert1`. The weight is `λ = lamC p = conj χ_p(uβ) u` (`BSDCubeTable`,
  `u = uW (kP β)`); on the primary classes `−p + 3y` it is again the inert cubic symbol, so the generic
  `(H) ⇒ (T)` reduction `RVZInert1.red_main2` applies verbatim, with `Σ χ = 0` now from `χ(ω) = ω ≠ 1`:

  * `chiC_omega2` (`χ(ω) = ω` for `p ≡ 2 (mod 9)`, `BSDCube2Gauss1.chiI_uWkK`), **`chiC_sum2`** (`Σ χ = 0`);
  * `cube_weightH2` (`lamC = lamG chiI`: periodic mod `3p`, unit equivariant, `0` on `κ`-classes),
    `cube_prim2`: `conj λ(−p + 3y) = χ(y)`;
  * `red_cube2`, **`red_cube2_ecal`**: the Hecke sum of `BSDCube2Hecke.hecke_trick_cube2_aN` is
    `(3/2) · u² ℘'(1/3) T_p` (real; the reality lemmas `RVZInert1.Tp_conj5`, `c_real5` need only `p ≡ 2 mod 3`);
  * **`lam_cube2_Tp`**: `Λ_p(1) = ((3/2) x)/(6π)`, `x = u² ℘'(1/3) T_p` real (factor `1` in place of `√3`:
    conductor `9p²`, `BSDRVZG1.t1bTarget_proved`), `Λ_p = LamPE (scK p) 1 aₙ(y² + y = x³ + k)`;
  * **`lam_cube2_ne`**: `T_p ≠ 0 ⇒ Λ_p(1) ≠ 0`.
-/
import TDLean.Audit.RVZInert5
import TDLean.Millennium.BSDCube2Hecke

open ComplexConjugate Finset

noncomputable section

namespace RVZInert

open PeriodPair RVZRed TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

section Inert2

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2)
include hp hp9 hp2

theorem p_ge5_2 : 5 ≤ p := p_ge5K hp hp9 hp2

/-- **`χ(ω) = ω`** for `p ≡ 2 (mod 9)`. -/
theorem chiC_omega2 : toCW (chiL p (uW 2)) = omegaHex := by
  have : chiL p (uW 2) = uW 2 := by
    unfold chiL
    rw [if_neg (by omega), if_pos (by omega), chiI_uWkK hp hp9 hp2 (by norm_num)]
  rw [this, toCW_uW2]

/-- **`Σ_{(ℤ/p)²} χ = 0`** (`p ≡ 2 mod 9`: reindex by `ω`, `χ(ω) = ω ≠ 1`). -/
theorem chiC_sum2 : sq2 p (RVZRed.chiC p) = 0 := by
  have h5 := p_ge5_2 hp hp9 hp2
  have h3 := p_ne3' hp h5
  have hp0 : 0 < p := by omega
  have key := sq2_mulW' hp0 (RVZRed.chiC p) (chiC_per2 hp h5) (uW 2) (uW 4) 0
    (by rw [show (uW 4 * uW 2).re = 1 by decide]; simp) (by rw [show (uW 4 * uW 2).im = 0 by decide]; simp)
  have pt : ∀ a b : ℤ, RVZRed.chiC p (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im = omegaHex * RVZRed.chiC p a b :=
    fun a b => by
      unfold RVZRed.chiC
      rw [add_zero, show (⟨(uW 2 * ⟨a, b⟩).re, (uW 2 * ⟨a, b⟩).im⟩ : ZW) = uW 2 * ⟨a, b⟩ from rfl,
        chiL_mul hp h3, toCW_mul, chiC_omega2 hp hp9 hp2]
  rw [sq2_ext pt, sq2_mul_left] at key
  have : (omegaHex - 1) * sq2 p (RVZRed.chiC p) = 0 := by linear_combination key
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) omega_ne_one
  · exact h

theorem cube_weightH2 : WeightH (p * 3) (CS.lamC p) where
  per z := TDLean.Millennium.BSD.RVZ.cube2_lam_per hp hp9 hp2 z
  unit j hj z := AD.lamG_uEq (chiI p) j z hj
  kP6 z h := by unfold CS.lamC; rw [h]; exact mul_zero _

/-- **The primary values at an inert prime `p ≡ 2 (mod 9)`**: `conj λ(−p + 3y) = χ(y)`. -/
theorem cube_prim2 (c d : ℤ) :
    conj (toCW (CS.lamC p ⟨-(p : ℤ) + 3 * c, 3 * d⟩)) = RVZRed.chiC p c d := by
  set x : ZW := ⟨-(p : ℤ) + 3 * c, 3 * d⟩ with hx
  have h5 := p_ge5_2 hp hp9 hp2
  have h3 := p_ne3' hp h5
  have hprim : Prim x := ⟨by simp only [hx]; omega, by simp only [hx]; omega⟩
  have hkP : kP x = 0 := kP_unique (k := 0) (by norm_num) (by
    show (uW 0 * x).re % 3 = 1 ∧ (uW 0 * x).im % 3 = 0
    rw [show uW 0 = 1 from rfl, one_mul]
    exact hprim)
  rw [← toCW_cjW]
  unfold RVZRed.chiC
  congr 1
  unfold CS.lamC
  rw [hkP, show uW 0 = 1 from rfl, mul_one, one_mul, cjW_cjW]
  have hIL : chiI p x = chiL p x := by unfold chiL; rw [if_neg (by omega), if_pos (by omega)]
  rw [hIL]
  rw [chiL_congr hp h3 (z' := ((3 : ℤ) : ZW) * ⟨c, d⟩) (wdvd_iff.2 ⟨⟨-1, ?_⟩, ⟨0, ?_⟩⟩)]
  rotate_left
  · simp only [hx, ZW.re_sub, ZW.re_mul, ZW.re_intCast, ZW.im_intCast]; ring
  · simp only [hx, ZW.im_sub, ZW.im_mul, ZW.re_intCast, ZW.im_intCast]; ring
  rw [chiL_mul hp h3, chiL_int hp h3 (p_ndvd_small hp h5 (by norm_num) (by norm_num)), one_mul]

/-- **(H) ⇒ (T) for `x³ + y³ = p`, `p ≡ 2 (mod 9)`**. -/
theorem red_cube2 {u : ℂ} (hu : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
        ((CS.lamC p ⟨a, b⟩).re : ℝ) * (E1h (zC a b / ((p * 3 : ℕ) : ℂ))).re =
      (-(kappa * u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p)).re := by
  have h5 := p_ge5_2 hp hp9 hp2
  have hp3' : p % 3 = 2 := by omega
  have hp0 : 0 < p := by omega
  have hp3 : ¬ (3 : ℤ) ∣ (p : ℤ) := fun ⟨q, hq⟩ => by omega
  rw [red_main2 hp3' (cube_weightH2 hp hp9 hp2) (RVZRed.chiC p) (cube_prim2 hp hp9 hp2) (chiC_per2 hp h5)
    (chiC_even hp h5) (chiC_zero hp h5) (chiC_sum2 hp hp9 hp2),
    sq2_wp_eq_Tp hp0 hp3 hu _ (chiC_zero hp h5 0 0 (dvd_zero _) (dvd_zero _))]
  congr 1
  ring

/-- **The Hecke sum of `hecke_trick_cube2_aN`** (any `IsEcal` table `E`):
`Σ_{a,b<3p} (λ(a+bω)).re · Re(toC E_ab) = (3/2) · u² ℘'(1/3) T_p` (real), `p ≡ 2 (mod 9)`. -/
theorem red_cube2_ecal {u : ℂ} (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) (E : ℕ → ℕ → TDLean.Constructive.Cx)
    (hE : ∀ a b, a < p * 3 → b < p * 3 → CS.lamC p ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
      TDLean.Millennium.BSD.RVZ.IsEcal (p * 3) a b (E a b)) :
    ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
        ((CS.lamC p ⟨a, b⟩).re : ℝ) * (TDLean.Audit.BridgeCx.toC (E a b)).re =
      (3 / 2) * (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p).re := by
  have h5 := p_ge5_2 hp hp9 hp2
  have hS := red_cube2 hp hp9 hp2 hu12
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p with hx
  have hreal : x = (x.re : ℂ) := (Complex.conj_eq_iff_re.1 (c_real5 hp h5 hu12)).symm
  rw [show -(kappa * u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p) = -(kappa * x) by rw [hx]; ring,
    hreal, Complex.neg_re, re_kappa_mul] at hS
  rw [show (3 / 2 : ℝ) * x.re = -(-(3 / 2) * x.re) by ring, ← hS]
  have hQ : 0 < p * 3 := by omega
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  by_cases hl : CS.lamC p ⟨(a : ℤ), (b : ℤ)⟩ = 0
  · rw [hl]; simp [ZW.re_zero]
  · congr 1
    have hEc := hE a b ha' hb' hl
    rw [TDLean.Audit.RVZT1b.toC_isEcal hQ hb' hEc, ← E1h_eq]
    have hnm := TDLean.Audit.RVZT1b.isEcal_notMem hQ hb' hEc
    have hrep : ∀ x : ℕ, ∃ m : ℤ, (x : ℂ) / ((p * 3 : ℕ) : ℂ) =
        ((TDLean.Millennium.BSD.RVZ.repZ (p * 3) x : ℝ) / ((p * 3 : ℕ) : ℝ) : ℝ) + m := fun x => by
      have hQc : ((p * 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      unfold TDLean.Millennium.BSD.RVZ.repZ
      split_ifs
      · exact ⟨0, by push_cast; ring⟩
      · exact ⟨1, by push_cast; field_simp; ring⟩
    obtain ⟨m, hm⟩ := hrep a
    obtain ⟨n, hn⟩ := hrep b
    have e : zC a b / ((p * 3 : ℕ) : ℂ) =
        TDLean.Audit.BridgeCx.toC (TDLean.Millennium.BSD.RVZ.zAB (p * 3) a b) + zC m n := by
      rw [TDLean.Audit.RVZT1b.toC_zAB hQ]
      simp only [zC]
      rw [add_div, mul_div_right_comm, show ((a : ℤ) : ℂ) = (a : ℂ) by simp,
        show ((b : ℤ) : ℂ) = (b : ℂ) by simp, hm, hn]
      ring
    rw [e, E1h_add_mem hnm (hex_int_mem m n)]

end Inert2

/-! ## `Λ_p(1)` as a multiple of `T_p` -/

open TDLean.Audit TDLean.Constructive TDLean.Audit.BridgeCx TDLean.Audit.RVZT1b RVZFinal RVZGap
open TDLean.Millennium.BSD

/-- `Λ_p = LamPE (scK p) 1 aₙ(y² + y = x³ + k)` (conductor `9p²`). -/
abbrev LamK2 (p : ℕ) (h5 : 5 ≤ p) (k : ℤ) : Cx :=
  MCx.LamPE (SX.CS.scK p h5) 1 (CF.aN (SX.WXc k)) (AD.a_kX_bd k) MCx.oneB

section Lam

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2) {k : ℤ} (hk : 4 * k + 1 = SX.CS.Ec p)
include hp hp9 hp2 hk

/-- **The inert route-T identity at `p ≡ 2 (mod 9)`**: for a hexagonal `u` (`u² ℘(1/3) = 12`, `u⁶ g₃ = 1728`) and
`x = u² ℘'(1/3) T_p` (real), `Λ_p(1) = ((3/2) x)/(6π)`. -/
theorem lam_cube2_Tp : ∃ u : ℂ, u ^ 2 * hexPair.weierstrassP (1 / 3) = 12 ∧ u ^ 6 * hexPair.g₃ = 1728 ∧
    (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p) =
      (((u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p).re : ℝ) : ℂ) ∧
    toC (LamK2 p (SX.CS.p_ge5K hp hp9 hp2) k) =
      ((((3 / 2) * (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p).re) /
        (6 * Real.pi) : ℝ) : ℂ) := by
  have h5 := p_ge5_2 hp hp9 hp2
  obtain ⟨E, hE, hH⟩ := RVZ.hecke_trick_cube2_aN hp hp9 hp2 hk (AD.a_kX_bd k)
  obtain ⟨u, hu12, hu6⟩ := exists_hex_u
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p with hx
  have hxr : x = (x.re : ℂ) := (Complex.conj_eq_iff_re.1 (c_real5 hp h5 hu12)).symm
  refine ⟨u, hu12, hu6, hxr, ?_⟩
  have hS := red_cube2_ecal hp hp9 hp2 hu12 E hE
  have hC := cx_eqv_iff.1 hH
  rw [toC_mul, toC_mul, toC_piC, toC_ofZ_fin, toC_mul, toC_ofR, toC_bsum] at hC
  simp only [toC_mul, toC_ofZ_fin, toC_ofR] at hC
  have hsum : (∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
      ((CS.lamC p ⟨(a : ℤ), (b : ℤ)⟩).re : ℂ) * (toReal (E a b).re : ℂ)) =
      (((3 / 2) * x.re : ℝ) : ℂ) := by
    rw [← hS]; push_cast; rfl
  rw [hsum] at hC
  have h1 : toReal (R.ofQ 1) = 1 := by rw [toReal_ofQ]; show ((1 : Int) : ℝ) / ((1 : Nat) : ℝ) = 1; simp
  rw [h1] at hC
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast at hC
  have h6 : (6 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hpi
  push_cast
  rw [eq_div_iff h6]
  linear_combination hC

/-- **`T_p ≠ 0 ⇒ Λ_p(1) ≠ 0`** for every prime `p ≡ 2 (mod 9)`, `p ≠ 2`, any hexagonal `u`. -/
theorem lam_cube2_ne (hT : ∀ u : ℂ, u ^ 2 * hexPair.weierstrassP (1 / 3) = 12 → u ^ 6 * hexPair.g₃ = 1728 →
    Tp u (RVZRed.chiC p) p ≠ 0) : toC (LamK2 p (SX.CS.p_ge5K hp hp9 hp2) k) ≠ 0 := by
  obtain ⟨u, hu12, hu6, hxr, hΛ⟩ := lam_cube2_Tp hp hp9 hp2 hk
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p with hx
  have hd : u ^ 2 * hexPair.derivWeierstrassP (1 / 3) ≠ 0 := fun h => by
    have := u2dwp_sq hu12
    rw [h] at this
    exact wp_third_ne_zero (by linear_combination -this / 432)
  have hx0 : x ≠ 0 := mul_ne_zero hd (hT u hu12 hu6)
  have hxre : x.re ≠ 0 := fun h => hx0 (by rw [hxr, h]; simp)
  rw [hΛ]
  have hpi : (6 * Real.pi : ℝ) ≠ 0 := by positivity
  exact Complex.ofReal_ne_zero.2 (div_ne_zero (mul_ne_zero (by norm_num) hxre) hpi)

end Lam

end RVZInert

/-- info: 'RVZInert.chiC_sum2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.chiC_sum2

/-- info: 'RVZInert.cube_prim2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.cube_prim2

/-- info: 'RVZInert.red_cube2_ecal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.red_cube2_ecal

/-- info: 'RVZInert.lam_cube2_Tp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.lam_cube2_Tp

/-- info: 'RVZInert.lam_cube2_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.lam_cube2_ne
