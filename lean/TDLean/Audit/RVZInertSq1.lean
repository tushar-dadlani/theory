/-
  TDLean.Audit.RVZInertSq1 -- **route T for `x³ + y³ = p²`: `Λ(1)` as a multiple of `T(χ̄)`, and `T(χ̄) ≠ 0`, every
  prime `p ≡ 2, 5 (mod 9)`** (Classical, Audit only).

  For `E = −27p⁴` the Hecke character on the primary classes is `χ̃_E = conj χ_p` (`CS.chiX_cubeSq`), so the weight
  `λ = lamX E` satisfies `conj λ(−p + 3y) = χ̄(y)` with `χ̄ := conj χ_p = χ_p²` (`chiCb`). Then:

  * `chiCb_*`: `χ̄` is periodic, even, `0` on `p ∣ y`, Frobenius-real, `Σ χ̄ = 0`, values in `{1, ω, ω²}`;
    `χ̄(ω) = ω²` for `p ≡ 2 (mod 9)` and `ω` for `p ≡ 5 (mod 9)` (the classes swap relative to `χ_p`);
  * `sq_prim`, `red_sq` (`RVZInert1.red_main2` with `χ = χ̄`), `Tp_conjCb` (reality), `red_sq_ecal`;
  * **`lam_sq2_Tp`** (`p ≡ 2`, conductor `27p²`, scale `scC p`, factor `√3`) and **`lam_sq5_Tp`** (`p ≡ 5`,
    conductor `9p²`, scale `scK p`, factor `1`): `Λ(1) = s · ((3/2) x)/(6π)`, `x = u² ℘'(1/3) T(χ̄)` real;
  * **`Tp_ne_zeroSq2`** (`RVZCollapse.Tp_ne_zeroG2`, `χ̄(ω) = ω²`) and **`Tp_ne_zeroSq5`** (`Tp_ne_zeroG1`,
    `χ̄(ω) = ω`): `T(χ̄) ≠ 0`;
  * **`lam_sq2_ne`**, **`lam_sq5_ne`**: `Λ(1) ≠ 0`, unconditionally.
-/
import TDLean.Audit.RVZCollapse
import TDLean.Millennium.BSDCubeSqHecke

open ComplexConjugate Finset

noncomputable section

namespace RVZInert

open PeriodPair RVZRed TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-- **`χ̄_p = conj χ_p = χ_p²`**, the character of `x³ + y³ = p²`. -/
def chiCb (p : ℕ) (c d : ℤ) : ℂ := conj (RVZRed.chiC p c d)

theorem conj_omegaHex' : conj omegaHex = omegaHex ^ 2 := by rw [conj_omegaHex, omega_sq']

theorem conj_omegaHex_sq : conj (omegaHex ^ 2) = omegaHex := by rw [map_pow, conj_omega_sq]

/-! ## 1. The character `χ̄` -/

section Bar

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p)
include hp h5

theorem chiCb_per2 : Per2 p (chiCb p) := fun c d => by unfold chiCb; rw [chiC_per2 hp h5 c d]

theorem chiCb_even (c d : ℤ) : chiCb p (-c) (-d) = chiCb p c d := by unfold chiCb; rw [chiC_even hp h5]

theorem chiCb_zero (c d : ℤ) (hc : (p : ℤ) ∣ c) (hd : (p : ℤ) ∣ d) : chiCb p c d = 0 := by
  unfold chiCb; rw [chiC_zero hp h5 c d hc hd, map_zero]

omit h5 in
theorem chiCb_conj (c d : ℤ) : chiCb p (c - d) (-d) = conj (chiCb p c d) := by unfold chiCb; rw [chiC_conj hp]

omit hp h5 in
theorem chiCb_sum (hs : sq2 p (RVZRed.chiC p) = 0) : sq2 p (chiCb p) = 0 := by
  have : sq2 p (chiCb p) = conj (sq2 p (RVZRed.chiC p)) := by unfold sq2 chiCb; simp only [map_sum]
  rw [this, hs, map_zero]

omit hp h5 in
theorem chiCb_vals (hv : ∀ a b : ℤ, ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) →
      RVZRed.chiC p a b = 1 ∨ RVZRed.chiC p a b = omegaHex ∨ RVZRed.chiC p a b = omegaHex ^ 2) :
    ∀ a b : ℤ, ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) →
      chiCb p a b = 1 ∨ chiCb p a b = omegaHex ∨ chiCb p a b = omegaHex ^ 2 := fun a b hd => by
  unfold chiCb
  rcases hv a b hd with h | h | h <;> rw [h]
  · exact Or.inl (map_one _)
  · exact Or.inr (Or.inr conj_omegaHex')
  · exact Or.inr (Or.inl conj_omegaHex_sq)

end Bar

/-- **`χ̄(ω y) = ω² χ̄(y)`** for `p ≡ 2 (mod 9)` (`χ_p(ω) = ω`). -/
theorem chiCb_tw2 {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2) (a b : ℤ) :
    chiCb p (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im = omegaHex ^ 2 * chiCb p a b := by
  unfold chiCb; rw [chi_tw2 hp hp9 hp2, map_mul, conj_omegaHex']

/-- **`χ̄(ω y) = ω χ̄(y)`** for `p ≡ 5 (mod 9)` (`χ_p(ω) = ω²`). -/
theorem chiCb_tw5 {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (h9 : p % 9 = 5) (a b : ℤ) :
    chiCb p (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im = omegaHex ^ 1 * chiCb p a b := by
  unfold chiCb; rw [chi_tw hp h5 h9, map_mul, conj_omegaHex_sq, pow_one]

/-! ## 2. The weight and the reduction -/

section Red

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec (p ^ 2))
include hp h5 hk

theorem sq_weightH : WeightH (p * 3) (AD.lamX (4 * k + 1)) where
  per z := AD.lam_perSq hp h5 hk z
  unit j hj z := AD.lamX_uEq (4 * k + 1) j z hj
  kP6 z h := by unfold AD.lamX; rw [h]; exact mul_zero _

/-- **The primary values for `x³ + y³ = p²`**: `conj λ(−p + 3y) = χ̄(y)`. -/
theorem sq_prim (hp2 : p % 3 = 2) (c d : ℤ) :
    conj (toCW (AD.lamX (4 * k + 1) ⟨-(p : ℤ) + 3 * c, 3 * d⟩)) = chiCb p c d := by
  set x : ZW := ⟨-(p : ℤ) + 3 * c, 3 * d⟩ with hx
  have h3 := p_ne3' hp h5
  have hprim : Prim x := ⟨by simp only [hx]; omega, by simp only [hx]; omega⟩
  have hkP : kP x = 0 := kP_unique (k := 0) (by norm_num) (by
    show (uW 0 * x).re % 3 = 1 ∧ (uW 0 * x).im % 3 = 0
    rw [show uW 0 = 1 from rfl, one_mul]
    exact hprim)
  unfold chiCb RVZRed.chiC
  rw [← toCW_cjW, ← toCW_cjW]
  congr 1
  unfold AD.lamX
  rw [hkP, show uW 0 = 1 from rfl, mul_one, one_mul, cjW_cjW, hk, chiX_cubeSq hp hp2 (by omega) hprim]
  congr 1
  have hIL : chiI p x = chiL p x := by unfold chiL; rw [if_neg (by omega), if_pos hp2]
  rw [hIL]
  rw [chiL_congr hp h3 (z' := ((3 : ℤ) : ZW) * ⟨c, d⟩) (wdvd_iff.2 ⟨⟨-1, ?_⟩, ⟨0, ?_⟩⟩)]
  rotate_left
  · simp only [hx, ZW.re_sub, ZW.re_mul, ZW.re_intCast, ZW.im_intCast]; ring
  · simp only [hx, ZW.im_sub, ZW.im_mul, ZW.re_intCast, ZW.im_intCast]; ring
  rw [chiL_mul hp h3, chiL_int hp h3 (p_ndvd_small hp h5 (by norm_num) (by norm_num)), one_mul]

/-- **(H) ⇒ (T) for `x³ + y³ = p²`** (`p ≡ 2 mod 3`, `Σ χ_p = 0`). -/
theorem red_sq (hp2 : p % 3 = 2) (hs : sq2 p (RVZRed.chiC p) = 0) {u : ℂ}
    (hu : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
        ((AD.lamX (4 * k + 1) ⟨a, b⟩).re : ℝ) * (E1h (zC a b / ((p * 3 : ℕ) : ℂ))).re =
      (-(kappa * u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p)).re := by
  have hp0 : 0 < p := by omega
  have hp3 : ¬ (3 : ℤ) ∣ (p : ℤ) := fun ⟨q, hq⟩ => by omega
  rw [red_main2 hp2 (sq_weightH hp h5 hk) (chiCb p) (sq_prim hp h5 hk hp2) (chiCb_per2 hp h5)
    (chiCb_even hp h5) (chiCb_zero hp h5) (chiCb_sum hs),
    sq2_wp_eq_Tp hp0 hp3 hu _ (chiCb_zero hp h5 0 0 (dvd_zero _) (dvd_zero _))]
  congr 1
  ring

end Red

/-! ## 3. Reality -/

section Real

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p)
include hp h5

theorem sq2_wp_conjCb :
    conj (sq2 p (fun c d => chiCb p c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3)))) =
      sq2 p (fun c d => chiCb p c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3))) := by
  have hp0 : 0 < p := by omega
  set h : ℤ → ℤ → ℂ := fun c d => chiCb p c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3))
    with hh
  have hper : Per2 p h := fun c d => by
    simp only [hh]; rw [← chiCb_per2 hp h5, wp_emod hp0]
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have key := sq2_lin n h (hn ▸ hper) 1 (-1) 0 (-1) 0 0 1 (-1) 0 (-1) (by simp) (by simp) (by simp) (by simp)
  rw [← hn] at key
  conv_rhs => rw [← key]
  unfold sq2
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [hh]
  rw [map_div₀, map_sub, wp_third_real]
  rw [show (1 : ℤ) * a + -1 * b + 0 = a - b by ring, show (0 : ℤ) * a + -1 * b + 0 = -b by ring,
    chiCb_conj hp]
  have e1 : zC ((a : ℤ) - b) (-b) / (p : ℂ) = conj (zC a b / p) := by rw [zC_conj, map_div₀, map_natCast]
  rw [e1, wp_conj]

/-- **`T(χ̄)` is real** (for `u² ℘(1/3) = 12`). -/
theorem Tp_conjCb {u : ℂ} (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    conj (Tp u (chiCb p) p) = Tp u (chiCb p) p := by
  have hp0 : 0 < p := by omega
  have hp3 : ¬ (3 : ℤ) ∣ (p : ℤ) := fun h => p_ne3' hp h5
    (by rcases hp.2 3 (by exact_mod_cast h : (3 : ℕ) ∣ p) with e | e <;> omega)
  have hW := sq2_wp_eq_Tp hp0 hp3 hu12 (chiCb p) (chiCb_zero hp h5 0 0 (dvd_zero _) (dvd_zero _))
  have h0 := wp_third_ne_zero
  have hu2 : u ^ 2 = 12 / hexPair.weierstrassP (1 / 3) := by field_simp; linear_combination hu12
  have hu0 : u ^ 2 ≠ 0 := by rw [hu2]; exact div_ne_zero (by norm_num) h0
  have hcu : conj (u ^ 2) = u ^ 2 := by rw [hu2, map_div₀, wp_third_real, map_ofNat]
  have hT : Tp u (chiCb p) p = sq2 p (fun c d => chiCb p c d /
      (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3))) / u ^ 2 := by
    have hu1 : u ≠ 0 := fun h => hu0 (by simp [h])
    rw [hW]; field_simp
  rw [hT, map_div₀, sq2_wp_conjCb hp h5, hcu]

/-- `u² ℘'(1/3) T(χ̄)` is real. -/
theorem c_realCb {u : ℂ} (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    conj (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p) =
      u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p := by
  have h0 := wp_third_ne_zero
  have hu2 : u ^ 2 = 12 / hexPair.weierstrassP (1 / 3) := by field_simp; linear_combination hu12
  have hcu : conj (u ^ 2) = u ^ 2 := by rw [hu2, map_div₀, wp_third_real, map_ofNat]
  rw [map_mul, map_mul, hcu, dwp_third_real, Tp_conjCb hp h5 hu12]

/-- **The Hecke sum** (any `IsEcal` table `E`): `Σ_{a,b<3p} (λ(a+bω)).re · Re(toC E_ab) = (3/2) · u² ℘'(1/3) T(χ̄)`. -/
theorem red_sq_ecal {k : ℤ} (hk : 4 * k + 1 = Ec (p ^ 2)) (hp2 : p % 3 = 2) (hs : sq2 p (RVZRed.chiC p) = 0)
    {u : ℂ} (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) (E : ℕ → ℕ → TDLean.Constructive.Cx)
    (hE : ∀ a b, a < p * 3 → b < p * 3 → AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
      TDLean.Millennium.BSD.RVZ.IsEcal (p * 3) a b (E a b)) :
    ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
        ((AD.lamX (4 * k + 1) ⟨a, b⟩).re : ℝ) * (TDLean.Audit.BridgeCx.toC (E a b)).re =
      (3 / 2) * (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p).re := by
  have hS := red_sq hp h5 hk hp2 hs hu12
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p with hx
  have hreal : x = (x.re : ℂ) := (Complex.conj_eq_iff_re.1 (c_realCb hp h5 hu12)).symm
  rw [show -(kappa * u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p) = -(kappa * x) by rw [hx]; ring,
    hreal, Complex.neg_re, re_kappa_mul] at hS
  rw [show (3 / 2 : ℝ) * x.re = -(-(3 / 2) * x.re) by ring, ← hS]
  have hQ : 0 < p * 3 := by omega
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  by_cases hl : AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩ = 0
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

end Real

/-! ## 4. `Λ(1)` as a multiple of `T(χ̄)`, and `Λ(1) ≠ 0` -/

open TDLean.Audit TDLean.Constructive TDLean.Audit.BridgeCx TDLean.Audit.RVZT1b RVZFinal RVZGap
open TDLean.Millennium.BSD

theorem lamX_zero_sq {p : ℕ} (h1 : 1 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec (p ^ 2)) : AD.lamX (4 * k + 1) 0 = 0 := by
  refine lamX_zero_of ?_
  rw [hk, Ec_natAbs]
  have h2 : 1 ≤ p ^ 2 := Nat.pow_pos (by omega)
  have := Nat.mul_le_mul h2 h2
  omega

section Lam2

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2) {k : ℤ} (hk : 4 * k + 1 = Ec (p ^ 2))
include hp hp9 hp2 hk

/-- **Route T for `x³ + y³ = p²`, `p ≡ 2 (mod 9)`** (conductor `27p²`): `Λ(1) = s · ((3/2) x)/(6π)`, `s² = 3`,
`x = u² ℘'(1/3) T(χ̄)` real, `Λ = LamPE (scC p) 1 aₙ(y² + y = x³ + k)`. -/
theorem lam_sq2_Tp : ∃ u : ℂ, u ^ 2 * hexPair.weierstrassP (1 / 3) = 12 ∧ u ^ 6 * hexPair.g₃ = 1728 ∧
    (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p) =
      (((u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p).re : ℝ) : ℂ) ∧
    ∃ s : ℝ, s ^ 2 = 3 ∧ toC (LamC p (p_ge5_2 hp hp9 hp2) k) =
      ((s * ((3 / 2) * (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p).re) /
        (6 * Real.pi) : ℝ) : ℂ) := by
  have h5 := p_ge5_2 hp hp9 hp2
  have h0 := lamX_zero_sq (by omega : 1 ≤ p) hk
  obtain ⟨E, hE, hH⟩ := RVZ.hecke_trick_sq2_aN hp h5 hk hp9 h0 (AD.a_kX_bd k)
  obtain ⟨u, hu12, hu6⟩ := exists_hex_u
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p with hx
  have hxr : x = (x.re : ℂ) := (Complex.conj_eq_iff_re.1 (c_realCb hp h5 hu12)).symm
  refine ⟨u, hu12, hu6, hxr, ?_⟩
  have hS := red_sq_ecal hp h5 hk (by omega) (chiC_sum2 hp hp9 hp2) hu12 E hE
  have hC := cx_eqv_iff.1 hH
  rw [toC_mul, toC_mul, toC_piC, toC_ofZ_fin, toC_mul, toC_ofR, toC_bsum] at hC
  simp only [toC_mul, toC_ofZ_fin, toC_ofR] at hC
  have hsum : (∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
      ((AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩).re : ℂ) * (toReal (E a b).re : ℂ)) =
      (((3 / 2) * x.re : ℝ) : ℂ) := by
    rw [← hS]; push_cast; rfl
  rw [hsum] at hC
  refine ⟨toReal RVZ.s3, toReal_s3_sq, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast at hC
  have h6 : (6 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hpi
  push_cast
  rw [eq_div_iff h6]
  linear_combination hC

/-- **`T(χ̄) ≠ 0`** for every prime `p ≡ 2 (mod 9)`, `p ≠ 2` (`χ̄(ω) = ω²`: the `Tp_main5` collapse). -/
theorem Tp_ne_zeroSq2 {u : ℂ} (hu6 : u ^ 6 * hexPair.g₃ = 1728) : Tp u (chiCb p) p ≠ 0 := by
  have h5 := p_ge5_2 hp hp9 hp2
  exact Tp_ne_zeroG2 (by omega) (chiCb_per2 hp h5) (chiCb_zero hp h5) (chiCb_vals (fun _ _ hd => chiC_vals2 hp hp9 hd))
    (TX_props2 hp hp9 hp2 hu6) (chiCb_tw2 hp hp9 hp2) (Or.inl hp9)

/-- **`Λ(1) ≠ 0` for `x³ + y³ = p²`**, every prime `p ≡ 2 (mod 9)`, `p ≠ 2`. -/
theorem lam_sq2_ne : toC (LamC p (p_ge5_2 hp hp9 hp2) k) ≠ 0 := by
  obtain ⟨u, hu12, hu6, hxr, s, hs2, hΛ⟩ := lam_sq2_Tp hp hp9 hp2 hk
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p with hx
  have hd : u ^ 2 * hexPair.derivWeierstrassP (1 / 3) ≠ 0 := fun h => by
    have := u2dwp_sq hu12
    rw [h] at this
    exact wp_third_ne_zero (by linear_combination -this / 432)
  have hx0 : x ≠ 0 := mul_ne_zero hd (Tp_ne_zeroSq2 hp hp9 hp2 hk hu6)
  have hxre : x.re ≠ 0 := fun h => hx0 (by rw [hxr, h]; simp)
  have hs : s ≠ 0 := fun h => by rw [h] at hs2; norm_num at hs2
  rw [hΛ]
  have hpi : (6 * Real.pi : ℝ) ≠ 0 := by positivity
  exact Complex.ofReal_ne_zero.2 (div_ne_zero (mul_ne_zero hs (mul_ne_zero (by norm_num) hxre)) hpi)

end Lam2

section Lam5

variable {p : ℕ} (hp : IsPrime p) (h9 : p % 9 = 5) {k : ℤ} (hk : 4 * k + 1 = Ec (p ^ 2))
include hp h9 hk

/-- **Route T for `x³ + y³ = p²`, `p ≡ 5 (mod 9)`** (conductor `9p²`): `Λ(1) = ((3/2) x)/(6π)`,
`x = u² ℘'(1/3) T(χ̄)` real, `Λ = LamPE (scK p) 1 aₙ(y² + y = x³ + k)`. -/
theorem lam_sq5_Tp : ∃ u : ℂ, u ^ 2 * hexPair.weierstrassP (1 / 3) = 12 ∧ u ^ 6 * hexPair.g₃ = 1728 ∧
    (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p) =
      (((u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p).re : ℝ) : ℂ) ∧
    toC (LamK2 p (SX.CS.p_ge5C hp h9) k) =
      ((((3 / 2) * (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p).re) /
        (6 * Real.pi) : ℝ) : ℂ) := by
  have h5 := SX.CS.p_ge5C hp h9
  have h0 := lamX_zero_sq (by omega : 1 ≤ p) hk
  obtain ⟨E, hE, hH⟩ := RVZ.hecke_trick_sq5_aN hp h5 hk h9 h0 (AD.a_kX_bd k)
  obtain ⟨u, hu12, hu6⟩ := exists_hex_u
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p with hx
  have hxr : x = (x.re : ℂ) := (Complex.conj_eq_iff_re.1 (c_realCb hp h5 hu12)).symm
  refine ⟨u, hu12, hu6, hxr, ?_⟩
  have hS := red_sq_ecal hp h5 hk (by omega) (chiC_sum5 hp h5 h9) hu12 E hE
  have hC := cx_eqv_iff.1 hH
  rw [toC_mul, toC_mul, toC_piC, toC_ofZ_fin, toC_mul, toC_ofR, toC_bsum] at hC
  simp only [toC_mul, toC_ofZ_fin, toC_ofR] at hC
  have hsum : (∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
      ((AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩).re : ℂ) * (toReal (E a b).re : ℂ)) =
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

/-- **`T(χ̄) ≠ 0`** for every prime `p ≡ 5 (mod 9)` (`χ̄(ω) = ω`: the `Tp_main2` collapse). -/
theorem Tp_ne_zeroSq5 {u : ℂ} (hu6 : u ^ 6 * hexPair.g₃ = 1728) : Tp u (chiCb p) p ≠ 0 := by
  have h5 := SX.CS.p_ge5C hp h9
  exact Tp_ne_zeroG1 (by omega) (chiCb_per2 hp h5) (chiCb_zero hp h5) (chiCb_vals (fun _ _ hd => chiC_vals5 hp h5 h9 hd))
    (TX_props hp h5 h9 hu6) (chiCb_tw5 hp h5 h9) (Or.inr h9)

/-- **`Λ(1) ≠ 0` for `x³ + y³ = p²`**, every prime `p ≡ 5 (mod 9)`. -/
theorem lam_sq5_ne : toC (LamK2 p (SX.CS.p_ge5C hp h9) k) ≠ 0 := by
  obtain ⟨u, hu12, hu6, hxr, hΛ⟩ := lam_sq5_Tp hp h9 hk
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiCb p) p with hx
  have hd : u ^ 2 * hexPair.derivWeierstrassP (1 / 3) ≠ 0 := fun h => by
    have := u2dwp_sq hu12
    rw [h] at this
    exact wp_third_ne_zero (by linear_combination -this / 432)
  have hx0 : x ≠ 0 := mul_ne_zero hd (Tp_ne_zeroSq5 hp h9 hk hu6)
  have hxre : x.re ≠ 0 := fun h => hx0 (by rw [hxr, h]; simp)
  rw [hΛ]
  have hpi : (6 * Real.pi : ℝ) ≠ 0 := by positivity
  exact Complex.ofReal_ne_zero.2 (div_ne_zero (mul_ne_zero (by norm_num) hxre) hpi)

end Lam5

end RVZInert

/-- info: 'RVZInert.sq_prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.sq_prim

/-- info: 'RVZInert.lam_sq2_Tp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.lam_sq2_Tp

/-- info: 'RVZInert.lam_sq2_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.lam_sq2_ne

/-- info: 'RVZInert.lam_sq5_Tp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.lam_sq5_Tp

/-- info: 'RVZInert.lam_sq5_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.lam_sq5_ne
