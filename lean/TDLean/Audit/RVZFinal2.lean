/-
  TDLean.Audit.RVZFinal2 -- **route T, final assembly, piece 2: `|Re Λ_p(1)| ≤ 1/20 ⇒ Λ_p(1) = 0 ⇒ L(E_p, 1) = 0`**
  (Classical, Audit only).

  For `x³ + y³ = p`, `p ≡ 1 (mod 9)` prime, `4k + 1 = −27p²`, `λ(0) = 0`, `Λ = LamPE (scC p) 1 aₙ (a_kX_bd k)`:

  * Hecke's trick (`BSDRVZH2.hecke_trick_cube_aN`) through `toC`: `6π Λ = s₃ · Σ_{a,b<3p} Re λ · Re 𝓔`, `s₃² = 3`;
  * the reduction (`RVZRed6.red_cube_ecal`, `RVZRed7.c_real`): `Σ = −(3/2) x` with `x = u² ℘'(1/3) T_p` real;
    so `Λ` is real and `x² = 16π² Λ² / 3`;
  * `RVZFinal1.u2dwp_norm_sq_ge`: `‖x‖² ≥ 432 ‖T_p‖²`; `RVZGal5.Tp_norm_bound`: `T_p ≠ 0 ⇒ 5184 ‖T_p‖³ ≥ 1`;
  * so `|Re Λ| ≤ 1/20` (`BSDRVZU<p>`) forces `T_p = 0`, hence `x = 0`, hence `Λ = 0`, hence `LZero`
    (`BridgeBSDRVZT.LZero_cube1`).

  **`LZero_cube_of_U`** is the generic statement.
-/
import TDLean.Audit.RVZFinal1
import TDLean.Audit.BridgeBSDRVZT
import TDLean.Millennium.BSDRVZH2

open Complex PeriodPair Finset

noncomputable section

namespace RVZFinal

open TDLean.Audit TDLean.Constructive TDLean.Audit.BridgeCx TDLean.Audit.RVZT1b RVZRed
open TDLean.Millennium.BSD TDLean.Millennium.BSD.SX.CS
open TDLean.Audit.BSDHyp TDLean.Audit.BridgeBSDSexticFE TDLean.Audit.BridgeBSDCubeR2An TDLean.Audit.BridgeBSDCubeRank
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

lemma toC_ofZ_fin (a : ℤ) : toC (Cx.ofZ a) = (a : ℂ) := by
  show toC (Cx.ofR (R.ofQ (Q.ofInt a))) = _
  rw [toC_ofR, toReal_ofQ, qR_ofInt]; push_cast; rfl

lemma toC_bsum (M : ℕ) (F : ℕ → ℕ → Cx) :
    toC (QG.bsum M F) = ∑ a ∈ range M, ∑ b ∈ range M, toC (F a b) := by
  unfold QG.bsum
  rw [toC_esum]
  exact Finset.sum_congr rfl fun a _ => toC_esum _ _

lemma toReal_s3_sq : toReal RVZ.s3 ^ 2 = 3 := by
  have h := (eqv_iff.1 RVZ.s3_sq)
  rw [toReal_mul, toReal_ofQ, qR_mq] at h
  rw [sq, h]; norm_num

lemma qR_twentieth : qR (⟨1, 20, by decide⟩ : TDLean.Constructive.Q) = 1 / 20 := by
  show ((1 : Int) : ℝ) / ((20 : Nat) : ℝ) = 1 / 20; norm_num

/-- **`|Re Λ_p(1)| ≤ 1/20 ⇒ L(E_p, 1) = 0`** for `x³ + y³ = p`, `p ≡ 1 (mod 9)`. -/
theorem LZero_cube_of_U {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p) (h9 : p % 9 = 1)
    (h0 : AD.lamX (4 * k + 1) 0 = 0)
    (hU : R.Le (R.abs (MCx.LamPE (scC p h5) 1 (CF.aN (SX.WXc k)) (AD.a_kX_bd k) MCx.oneB).re)
      (R.ofQ ⟨1, 20, by decide⟩)) :
    LZero (BSDSMinimal.WX k) := by
  obtain ⟨E, hE, hH⟩ := RVZ.hecke_trick_cube_aN hp h5 hk h9 h0 (AD.a_kX_bd k)
  obtain ⟨u, hu12, hu6⟩ := exists_hex_u
  have hp1 : p % 3 = 1 := by omega
  set Λ := MCx.LamPE (scC p h5) 1 (CF.aN (SX.WXc k)) (AD.a_kX_bd k) MCx.oneB with hΛ
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p with hx
  have hxr : x = (x.re : ℂ) := (Complex.conj_eq_iff_re.1 (c_real hp h5 hp1 hu12)).symm
  have hS := red_cube_ecal hp h5 hk h9 hu12 E hE
  rw [show kappa * u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p =
    kappa * x by rw [hx]; ring, hxr, re_kappa_mul] at hS
  -- `toC` of the Hecke identity
  have hC := cx_eqv_iff.1 hH
  rw [toC_mul, toC_mul, toC_piC, toC_ofZ_fin, toC_mul, toC_ofR, toC_bsum] at hC
  simp only [toC_mul, toC_ofZ_fin, toC_ofR] at hC
  have hsum : (∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
      ((AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩).re : ℂ) * (toReal (E a b).re : ℂ)) =
      ((-(3 / 2) * x.re : ℝ) : ℂ) := by
    rw [← hS]; push_cast; rfl
  rw [hsum] at hC
  set s := toReal RVZ.s3 with hs
  have hs2 := toReal_s3_sq
  rw [← hs] at hs2
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- `Λ` is real
  push_cast at hC
  have hΛc : toC Λ = ((s * (-(3 / 2) * x.re) / (6 * Real.pi) : ℝ) : ℂ) := by
    have h6 : (6 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hpi
    push_cast
    rw [eq_div_iff h6]
    linear_combination hC
  have hy : toReal Λ.re = s * (-(3 / 2) * x.re) / (6 * Real.pi) := by
    have := congrArg Complex.re hΛc
    rwa [Complex.ofReal_re] at this
  have hUr := le_iff.1 hU
  rw [toReal_abs, toReal_ofQ, qR_twentieth, hy] at hUr
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  -- `x.re² ≤ 2/15`
  have hx2 : x.re ^ 2 ≤ 2 / 15 := by
    have h6 : 0 < 6 * Real.pi := by positivity
    rw [abs_le, div_le_iff₀ h6, le_div_iff₀ h6] at hUr
    have hb : (s * (-(3 / 2) * x.re)) ^ 2 ≤ (1 / 20 * (6 * Real.pi)) ^ 2 := by
      exact sq_le_sq' (by linarith [hUr.1]) (by linarith [hUr.2])
    have : (s * (-(3 / 2) * x.re)) ^ 2 = 27 / 4 * x.re ^ 2 := by
      rw [mul_pow, hs2]; ring
    nlinarith
  -- `T_p = 0`
  have hT : TDLean.Audit.RVZGal.Tp u (chiC p) p = 0 := by
    by_contra hT0
    have hp2 : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h
        have h4 : 4 * k + 1 = -(108 * ((m : ℤ) * m)) := by rw [hk, hm]; unfold Ec; push_cast; ring
        omega
      · exact h
    have hp3 : p % 3 ≠ 0 := by omega
    have hb := TDLean.Audit.RVZGal.Tp_norm_bound hu6 hp2 hp3 (isChi_chiC hp h5 hp1) hT0
    have hn := u2dwp_norm_sq_ge hu12
    set t := ‖TDLean.Audit.RVZGal.Tp u (chiC p) p‖
    have ht0 : 0 ≤ t := norm_nonneg _
    have hxn : ‖x‖ = ‖u ^ 2 * hexPair.derivWeierstrassP (1 / 3)‖ * t := by rw [hx, norm_mul]
    have hxx : ‖x‖ ^ 2 = x.re ^ 2 := by
      rw [hxr, Complex.norm_real, Real.norm_eq_abs, sq_abs]; simp
    have h432 : 432 * t ^ 2 ≤ 2 / 15 := by
      have : 432 * t ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hxn, mul_pow]; exact mul_le_mul_of_nonneg_right hn (by positivity)
      linarith
    have ht : t ≤ 1 / 50 := by nlinarith
    have : t ^ 3 ≤ 1 / 50 * (1 / 2500) := by
      rw [pow_succ, mul_comm]; exact mul_le_mul ht (by nlinarith) (by positivity) (by norm_num)
    linarith
  have hx0 : x.re = 0 := by
    have : x = 0 := by rw [hx, hT, mul_zero]
    rw [this, Complex.zero_re]
  have hz : Cx.Eqv Λ (Cx.ofR (R.ofQ 0)) := by
    rw [cx_eqv_iff, hΛc, hx0, toC_zero]; simp
  exact TDLean.Audit.BridgeBSDRVZT.LZero_cube1 hp h5 hk h9 (AD.a_kX_bd k) hz

end RVZFinal

/-- info: 'RVZFinal.LZero_cube_of_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZFinal.LZero_cube_of_U
