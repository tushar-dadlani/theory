/-
  TDLean.Audit.RVZGap -- **route T: a uniform gap for `Λ_p(1)`, every prime `p ≡ 1 (mod 9)`** (Classical, Audit only).

  For `x³ + y³ = p`, `p ≥ 5` prime, `p ≡ 1 (mod 9)`, `4k + 1 = −27p²` and
  `Λ_p = LamPE (scC p) 1 aₙ(y² + y = x³ + k) (a_kX_bd k)` (the completed `L`-function of `RVZFinal2.LZero_cube_of_U`):

  * `lamX_zero_cube`: `λ̃(0) = 0` for every such `p` (so the per-prime kernel check `lam0F<p>` is no longer needed);
  * `LZero_cube_iff`: `LZero (WX k) ↔ Λ_p(1) = 0` (the converse of `BridgeBSDRVZT.LZero_cube1`, from `FEe`);
  * **`lam_cube_Tp`**: the identity behind `LZero_cube_of_U`, extracted: `Λ_p(1) = s · (−3/2) · x / (6π)` with
    `s² = 3` and `x = u² ℘'(1/3) T_p` real (Hecke's trick + `red_cube_ecal` + `c_real`);
  * `zetaAdd_third_norm_ge4`, `wp_third_norm_ge16`: `‖℘_O(1/3)‖ ≥ 16/3` (truth `9.3630`; `RVZFinal1` had `≥ 1`);
  * **`lam_cube_gap`**: `Λ_p(1) = 0` or `|Λ_p(1)| ≥ 3/8`; `Λ_p(1)` is real (`lam_cube_real`);
  * **`LZero_cube_iff_lt`** (corollary (a)): `LZero (WX k) ↔ |Re Λ_p(1)| < 3/8`;
  * **`cube1_dichotomy`** (corollary (b)): for every such `p`, either `L(E_p, 1) = 0` and `Λ_p(1) = 0`, or
    `L(E_p, 1) ≠ 0` and `|Λ_p(1)| ≥ 3/8`.

  The constant: `|Λ| = √3 |x| / (4π)`, `|x|² = 432 ‖℘(1/3)‖ ‖T_p‖²`, `5184 ‖T_p‖³ ≥ 1` (`RVZGal5`), so
  `|Λ| ≥ √3 · √(432 · 16/3) · 5184^{−1/3} / (4π) = 0.3822 ≥ 3/8`; with the true `℘(1/3) = 9.363` it would be
  `0.5065` (`docs/bsd_cube_frontier_model.md` §1).
-/
import TDLean.Audit.RVZFinal2

open Complex PeriodPair Finset

noncomputable section

namespace RVZGap

open TDLean.Audit TDLean.Constructive TDLean.Audit.BridgeCx TDLean.Audit.RVZT1b RVZRed RVZFinal
open TDLean.Millennium.BSD TDLean.Millennium.BSD.SX.CS
open TDLean.Audit.BSDHyp TDLean.Audit.BridgeBSDSexticFE TDLean.Audit.BridgeBSDCubeR2An TDLean.Audit.BridgeBSDCubeRank
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

/-! ## 1. `λ̃(0) = 0` -/

theorem qX_zero_of {E : ℤ} (hE : 2 ≤ E.natAbs) : SX.qX E 0 = 0 := by
  unfold SX.qX
  obtain ⟨f, hf⟩ : ∃ f, E.natAbs = f + 1 := ⟨E.natAbs - 1, by omega⟩
  rw [hf, SX.pf, if_pos (by omega),
    CF.leg_dvd (TDLean.Factor.EuclidLoop.lf_prime (by omega)) (dvd_zero _), zero_mul]

theorem lamX_zero_of {E : ℤ} (hE : 2 ≤ E.natAbs) : AD.lamX E 0 = 0 := by
  unfold AD.lamX SX.chiX
  rw [mul_zero, show SX.nW 0 = 0 from rfl, qX_zero_of hE]
  simp only [Int.cast_zero, zero_mul]
  rw [show SX.cjW 0 = 0 from rfl, zero_mul]

/-- **`λ̃(0) = 0`** for `x³ + y³ = p` (every `p ≥ 1`). -/
theorem lamX_zero_cube {p : ℕ} (h1 : 1 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p) : AD.lamX (4 * k + 1) 0 = 0 := by
  refine lamX_zero_of ?_
  rw [hk, Ec_natAbs]
  have := Nat.mul_le_mul h1 h1
  omega


/-! ## 2. `LZero ↔ Λ_p(1) = 0` -/

section Cube

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p) (h9 : p % 9 = 1)

/-- `Λ_p` at `s = 1`, the `Λ` of `RVZFinal2.LZero_cube_of_U`. -/
abbrev LamC (p : ℕ) (h5 : 5 ≤ p) (k : ℤ) : Cx :=
  MCx.LamPE (scC p h5) 1 (CF.aN (SX.WXc k)) (AD.a_kX_bd k) MCx.oneB

include hp hk h9 in
/-- **`L(E_p, 1) = 0 ⇒ Λ_p(1) = 0`**: `FEe` is an entire continuation, and `FEe(1) = Λ_p(1) e^κ`. -/
theorem lam_zero_of_LZero (hL : LZero (BSDSMinimal.WX k)) : toC (LamC p h5 k) = 0 := by
  have hb := AD.a_kX_bd k
  have F := theta_cube1 hp h5 hk h9 hb
  have hcont := MCx.LamP_continuationE (scC p h5) 1 (CF.aN (SX.WXc k)) hb rfl F
  have hC : ContEe (scC p h5) 1 (CF.aN (SX.WXc k)) hb (BSDSMinimal.WX k) :=
    ⟨fun _ => rfl, hcont.1, fun hσ hS => hcont.2.2 hσ hS⟩
  have h1 := hL _ (differentiable_FEe _ 1 hb hC) (fun s hs => FEe_eq_L _ 1 hb hC hs)
  unfold FEe at h1
  rw [Complex.Gamma_one, inv_one, mul_one] at h1
  have hL1 := (mul_eq_zero.1 h1).resolve_right (Complex.exp_ne_zero _)
  have e : Lcl (scC p h5) 1 hb 1 = toC (MCx.LamPE (scC p h5) 1 (CF.aN (SX.WXc k)) hb (ofC 1)) := rfl
  rw [e, toC_respects (LamEe_respects _ 1 hb _ _ ofC_one_eqv)] at hL1
  exact hL1

include hp hk h9 in
/-- **`LZero (WX k) ↔ Λ_p(1) = 0`** for every prime `p ≡ 1 (mod 9)`. -/
theorem LZero_cube_iff : LZero (BSDSMinimal.WX k) ↔ toC (LamC p h5 k) = 0 := by
  refine ⟨lam_zero_of_LZero hp h5 hk h9, fun h => ?_⟩
  refine TDLean.Audit.BridgeBSDRVZT.LZero_cube1 hp h5 hk h9 (AD.a_kX_bd k) ?_
  rw [cx_eqv_iff, h, toC_zero]

/-! ## 3. The identity `Λ_p(1) = s · (−3/2) x / (6π)` -/

include hp hk h9 in
/-- **The route-T identity**, extracted from `LZero_cube_of_U`: for a hexagonal `u` (`u² ℘(1/3) = 12`,
`u⁶ g₃ = 1728`) and `x = u² ℘'(1/3) T_p` (real), `Λ_p(1) = s · (−(3/2) x) / (6π)` with `s² = 3`. -/
theorem lam_cube_Tp : ∃ u : ℂ, u ^ 2 * hexPair.weierstrassP (1 / 3) = 12 ∧ u ^ 6 * hexPair.g₃ = 1728 ∧
    (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p) =
      (((u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p).re : ℝ) : ℂ) ∧
    ∃ s : ℝ, s ^ 2 = 3 ∧ toC (LamC p h5 k) =
      ((s * (-(3 / 2) * (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p).re) /
        (6 * Real.pi) : ℝ) : ℂ) := by
  have h0 := lamX_zero_cube (by omega : 1 ≤ p) hk
  obtain ⟨E, hE, hH⟩ := RVZ.hecke_trick_cube_aN hp h5 hk h9 h0 (AD.a_kX_bd k)
  obtain ⟨u, hu12, hu6⟩ := exists_hex_u
  have hp1 : p % 3 = 1 := by omega
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p with hx
  have hxr : x = (x.re : ℂ) := (Complex.conj_eq_iff_re.1 (c_real hp h5 hp1 hu12)).symm
  refine ⟨u, hu12, hu6, hxr, ?_⟩
  have hS := red_cube_ecal hp h5 hk h9 hu12 E hE
  rw [show kappa * u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p =
    kappa * x by rw [hx]; ring, hxr, re_kappa_mul] at hS
  have hC := cx_eqv_iff.1 hH
  rw [toC_mul, toC_mul, toC_piC, toC_ofZ_fin, toC_mul, toC_ofR, toC_bsum] at hC
  simp only [toC_mul, toC_ofZ_fin, toC_ofR] at hC
  have hsum : (∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
      ((AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩).re : ℂ) * (toReal (E a b).re : ℂ)) =
      ((-(3 / 2) * x.re : ℝ) : ℂ) := by
    rw [← hS]; push_cast; rfl
  rw [hsum] at hC
  refine ⟨toReal RVZ.s3, toReal_s3_sq, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast at hC
  have h6 : (6 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hpi
  push_cast
  rw [eq_div_iff h6]
  linear_combination hC

/-! ## 4. `‖℘_O(1/3)‖ ≥ 16/3` -/

/-- **`‖ζ(2/3) − 2ζ(1/3)‖ ≥ 4`** (truth: `5.2999`; `RVZFinal1.zetaAdd_third_norm_ge` has `2`). -/
theorem zetaAdd_third_norm_ge4 : 4 ≤ ‖hexPair.zetaAdd (1 / 3) (1 / 3)‖ := by
  have hy : ∀ x : ℝ, |((x : ℂ)).im| < Real.sqrt 3 / 2 := fun x => by
    rw [Complex.ofReal_im, abs_zero]; positivity
  have e1 := zeta_hex_qseries (hy (1 / 3)) (by push_cast; exact notMem_one_third)
  have e2 := zeta_hex_qseries (hy (2 / 3)) (by push_cast; rw [show (2 / 3 : ℂ) = 1 / 3 + 1 / 3 by ring]; exact notMem_two_third)
  have t1 := tail_le (1 / 3)
  have t2 := tail_le (2 / 3)
  push_cast at e1 e2 t1 t2
  rw [cot_third] at e1
  rw [cot_two_third] at e2
  set T1 := ∑' n : ℕ, qH ^ (n + 1) / (1 - qH ^ (n + 1)) * Complex.sin (2 * Real.pi * (n + 1) * (1 / 3 : ℂ))
  set T2 := ∑' n : ℕ, qH ^ (n + 1) / (1 - qH ^ (n + 1)) * Complex.sin (2 * Real.pi * (n + 1) * (2 / 3 : ℂ))
  have hA : hexPair.zetaAdd (1 / 3) (1 / 3) = -((Real.sqrt 3 * Real.pi : ℝ) : ℂ) + 4 * Real.pi * (T2 - 2 * T1) := by
    unfold zetaAdd
    rw [show (1 / 3 : ℂ) + 1 / 3 = 2 / 3 by ring, e1, e2]
    have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt 3 ≠ 0 by positivity)
    have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    push_cast
    field_simp
    linear_combination 3 * hs
  have hpi : (314 / 100 : ℝ) < Real.pi := lt_of_le_of_lt (by norm_num) Real.pi_gt_d2
  have hpi4 : Real.pi < 315 / 100 := lt_of_lt_of_le Real.pi_lt_d2 (by norm_num)
  have hs3 : (173 / 100 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hprod : (173 / 100 : ℝ) * (314 / 100) ≤ Real.sqrt 3 * Real.pi :=
    mul_le_mul hs3 hpi.le (by norm_num) (by positivity)
  have hT : ‖4 * (Real.pi : ℂ) * (T2 - 2 * T1)‖ ≤ 4 * Real.pi * (3 * (32 / 961)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    gcongr
    calc ‖T2 - 2 * T1‖ ≤ ‖T2‖ + ‖2 * T1‖ := norm_sub_le _ _
      _ = ‖T2‖ + 2 * ‖T1‖ := by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      _ ≤ 32 / 961 + 2 * (32 / 961) := by linarith
      _ = 3 * (32 / 961) := by ring
  have hM : ‖((Real.sqrt 3 * Real.pi : ℝ) : ℂ)‖ = Real.sqrt 3 * Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hA]
  have := norm_sub_norm_le (-((Real.sqrt 3 * Real.pi : ℝ) : ℂ)) (-(4 * Real.pi * (T2 - 2 * T1)))
  rw [sub_neg_eq_add, norm_neg, norm_neg, hM] at this
  linarith

/-- **`‖℘_O(1/3)‖ ≥ 16/3`** (truth: `9.3630`). -/
theorem wp_third_norm_ge16 : 16 / 3 ≤ ‖hexPair.weierstrassP (1 / 3)‖ := by
  have h := congrArg norm zetaAdd_third_sq
  rw [norm_mul, norm_pow, show ‖(3 : ℂ)‖ = 3 by norm_num] at h
  have := zetaAdd_third_norm_ge4
  nlinarith

/-! ## 5. The gap -/

include hp hk h9 in
/-- **`Λ_p(1)` is real.** -/
theorem lam_cube_real : toC (LamC p h5 k) = ((toReal (LamC p h5 k).re : ℝ) : ℂ) := by
  obtain ⟨u, -, -, -, s, -, h⟩ := lam_cube_Tp hp h5 hk h9
  have hre : toReal (LamC p h5 k).re = _ := congrArg Complex.re h
  rw [Complex.ofReal_re] at hre
  rw [h, hre]

include hp hk h9 in
/-- **The uniform gap**: for every prime `p ≡ 1 (mod 9)`, `Λ_p(1) = 0` or `|Λ_p(1)| ≥ 3/8`. -/
theorem lam_cube_gap : toC (LamC p h5 k) = 0 ∨ 3 / 8 ≤ |toReal (LamC p h5 k).re| := by
  obtain ⟨u, hu12, hu6, hxr, s, hs2, hΛ⟩ := lam_cube_Tp hp h5 hk h9
  set T := TDLean.Audit.RVZGal.Tp u (chiC p) p with hTd
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * T with hx
  by_cases hT : T = 0
  · left
    have hx0 : x.re = 0 := by rw [hx, hT, mul_zero, Complex.zero_re]
    rw [hΛ, hx0]; simp
  right
  have hp1 : p % 3 = 1 := by omega
  have hp2 : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h
      have h4 : 4 * k + 1 = -(108 * ((m : ℤ) * m)) := by rw [hk, hm]; unfold Ec; push_cast; ring
      omega
    · exact h
  have hp3 : p % 3 ≠ 0 := by omega
  have hb := TDLean.Audit.RVZGal.Tp_norm_bound hu6 hp2 hp3 (isChi_chiC hp h5 hp1) hT
  set t := ‖T‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  -- `t ≥ 0.0577`
  have htl : (577 / 10000 : ℝ) ≤ t := by
    by_contra hlt
    push_neg at hlt
    have : t ^ 3 < (577 / 10000) ^ 3 := pow_lt_pow_left₀ hlt ht0 (by norm_num)
    norm_num at this
    linarith
  -- `‖x‖² ≥ 2304 t²`
  have hn : ‖u ^ 2 * hexPair.derivWeierstrassP (1 / 3)‖ ^ 2 = 432 * ‖hexPair.weierstrassP (1 / 3)‖ := by
    rw [← norm_pow, u2dwp_sq hu12, norm_mul]; norm_num
  have hw := wp_third_norm_ge16
  have hxx : x.re ^ 2 = ‖u ^ 2 * hexPair.derivWeierstrassP (1 / 3)‖ ^ 2 * t ^ 2 := by
    have : ‖x‖ = ‖u ^ 2 * hexPair.derivWeierstrassP (1 / 3)‖ * t := by rw [hx, norm_mul]
    rw [← mul_pow, ← this, hxr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp
  have hx2 : 2304 * t ^ 2 ≤ x.re ^ 2 := by
    rw [hxx, hn]
    have : (0 : ℝ) ≤ t ^ 2 := by positivity
    nlinarith
  have ht2 : (577 / 10000 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) htl 2
  -- `Re Λ`
  have hy : toReal (LamC p h5 k).re = s * (-(3 / 2) * x.re) / (6 * Real.pi) := by
    have := congrArg Complex.re hΛ
    rwa [Complex.ofReal_re] at this
  set y := toReal (LamC p h5 k).re
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 315 / 100 := lt_of_lt_of_le Real.pi_lt_d2 (by norm_num)
  have hy6 : y * (6 * Real.pi) = s * (-(3 / 2) * x.re) := by
    rw [hy]; field_simp
  have hsq : 36 * Real.pi ^ 2 * y ^ 2 = 27 / 4 * x.re ^ 2 := by
    have := congrArg (· ^ 2) hy6
    simp only at this
    rw [mul_pow, mul_pow, mul_pow, hs2] at this
    linear_combination this
  have hpi2 : Real.pi ^ 2 ≤ (315 / 100) ^ 2 := pow_le_pow_left₀ hpi0.le hpi4.le 2
  have hy2 : 9 / 64 ≤ y ^ 2 := by
    by_contra hlt
    push_neg at hlt
    have hp2' : 0 < Real.pi ^ 2 := by positivity
    have : 36 * Real.pi ^ 2 * y ^ 2 < 36 * Real.pi ^ 2 * (9 / 64) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    nlinarith
  by_contra hlt
  push_neg at hlt
  have := abs_nonneg y
  nlinarith [sq_abs y]

include hp hk h9 in
/-- **`‖Λ_p(1)‖ = |Re Λ_p(1)|`.** -/
theorem norm_lam_cube : ‖toC (LamC p h5 k)‖ = |toReal (LamC p h5 k).re| := by
  rw [lam_cube_real hp h5 hk h9, Complex.norm_real, Real.norm_eq_abs]

include hp hk h9 in
/-- **Corollary (a)**: `L(E_p, 1) = 0 ⟺ |Re Λ_p(1)| < 3/8`, for every prime `p ≡ 1 (mod 9)`. -/
theorem LZero_cube_iff_lt : LZero (BSDSMinimal.WX k) ↔ |toReal (LamC p h5 k).re| < 3 / 8 := by
  rw [LZero_cube_iff hp h5 hk h9]
  constructor
  · intro h
    have : toReal (LamC p h5 k).re = 0 := by
      have := congrArg Complex.re h; simpa using this
    rw [this, abs_zero]; norm_num
  · intro h
    rcases lam_cube_gap hp h5 hk h9 with h0 | hg
    · exact h0
    · exact absurd hg (not_le.2 h)

include hp hk h9 in
/-- The same in norm form: `L(E_p, 1) = 0 ⟺ ‖Λ_p(1)‖ < 3/8`. -/
theorem LZero_cube_iff_norm_lt : LZero (BSDSMinimal.WX k) ↔ ‖toC (LamC p h5 k)‖ < 3 / 8 := by
  rw [norm_lam_cube hp h5 hk h9]; exact LZero_cube_iff_lt hp h5 hk h9

end Cube

/-- **Corollary (b), the dichotomy**: for every prime `p ≡ 1 (mod 9)` (`4k + 1 = −27p²`), either
`L(E_p, 1) = 0` and `Λ_p(1) = 0`, or `L(E_p, 1) ≠ 0` and `|Λ_p(1)| ≥ 3/8` (`Λ_p(1)` real). -/
theorem cube1_dichotomy : ∀ p : ℕ, IsPrime p → ∀ h5 : 5 ≤ p, p % 9 = 1 → ∀ k : ℤ, 4 * k + 1 = Ec p →
    (LZero (BSDSMinimal.WX k) ∧ toC (LamC p h5 k) = 0) ∨
    (¬ LZero (BSDSMinimal.WX k) ∧ 3 / 8 ≤ ‖toC (LamC p h5 k)‖ ∧
      toC (LamC p h5 k) = ((toReal (LamC p h5 k).re : ℝ) : ℂ)) := by
  intro p hp h5 h9 k hk
  by_cases hL : LZero (BSDSMinimal.WX k)
  · exact Or.inl ⟨hL, (LZero_cube_iff hp h5 hk h9).1 hL⟩
  · right
    refine ⟨hL, ?_, lam_cube_real hp h5 hk h9⟩
    rw [norm_lam_cube hp h5 hk h9]
    exact not_lt.1 fun h => hL ((LZero_cube_iff_lt hp h5 hk h9).2 h)

end RVZGap

/-- info: 'RVZGap.lamX_zero_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZGap.lamX_zero_cube

/-- info: 'RVZGap.LZero_cube_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZGap.LZero_cube_iff

/-- info: 'RVZGap.lam_cube_Tp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZGap.lam_cube_Tp

/-- info: 'RVZGap.wp_third_norm_ge16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZGap.wp_third_norm_ge16

/-- info: 'RVZGap.lam_cube_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZGap.lam_cube_real

/-- info: 'RVZGap.lam_cube_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZGap.lam_cube_gap

/-- info: 'RVZGap.LZero_cube_iff_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZGap.LZero_cube_iff_lt

/-- info: 'RVZGap.LZero_cube_iff_norm_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZGap.LZero_cube_iff_norm_lt

/-- info: 'RVZGap.cube1_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZGap.cube1_dichotomy
