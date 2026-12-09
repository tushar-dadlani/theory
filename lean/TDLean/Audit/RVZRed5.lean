/-
  TDLean.Audit.RVZRed5 -- **route T, (H) ⇒ (R) ⇒ (T), piece 5: the cube instance and `T_p`**
  (Classical, Audit only).

  For `x³ + y³ = p`, `p ≡ 1 (mod 9)` prime, `λ = AD.lamX (4k + 1)` (`4k + 1 = Ec p = −27p²`, the weight of
  `BSDRVZH2.hecke_trick_cube_aN`) and **`χ = chiC p`**, `chiC p c d = chiL p (c + dω)` (the cubic symbol at the
  split prime `p`, `BSDSLocal.chiL`, values `0, 1, ω, ω²`, trivial on `ℤ`), mapped to `ℂ` by `ω ↦ omegaHex`:

  * `cube_weightH`: `λ` satisfies `WeightH (p·3)` (`cube_lam_per`, `lamX_uEq`, `uW 6 = 0`);
  * `cube_prim`: `conj λ(p + 3y) = χ(y)` (`chiX_eqM`: `χ̃(α) = (N/3)³ [p ∤ N] conj(χ₃³ χ_p²)`, and
    `conj(c²) = c` for a cube root of unity `c`);
  * `chiC_per`, `chiC_even`, `chiC_zero`, **`chiC_sum`** (`Σ_{(ℤ/p)²} χ = 0`, by the witness `ν = nuS t` of
    `BSDAdelTame2` with `χ(ν) = c₃(t) ≠ 1`);
  * **`Tp u χ p = Σ_{a,b<p, (a,b)≠0} χ(a,b)/(u² ℘_O((a + bω)/p) − 12)`** (the shared definition) and
    `sq2_wp_eq_Tp`: with `u² ℘(1/3) = 12`, `Σ χ/(℘(y/p) − ℘(1/3)) = u² T_p`;
  * **`red_cube`**: `Σ_{a,b<3p} (λ(a+bω)).re · Re E₁*((a+bω)/3p) = Re(κ · u² ℘'(1/3) · T_p(u, chiC p, p))`,
    `κ = 3ω/(ω̄ − ω) = −(3/2)(1 + i/√3)` (`kappa_eq`); `re_kappa_mul`: `Re(κ x) = −(3/2) x` for real `x`.
-/
import TDLean.Audit.RVZRed4
import TDLean.Millennium.BSDRVZT1
import TDLean.Millennium.BSDAdelSextic2
import TDLean.Millennium.BSDAdelTame3
import Mathlib.Algebra.Field.ZMod

open ComplexConjugate Finset

noncomputable section

namespace RVZRed

open PeriodPair TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSectionVars false

/-! ## The character `χ` -/

/-- **`χ(c, d) = chiL p (c + dω)`** in `ℂ`. -/
def chiC (p : ℕ) (c d : ℤ) : ℂ := toCW (chiL p ⟨c, d⟩)

theorem toCW_eq_one {z : ZW} (h : toCW z = 1) : z = 1 := by
  have e : ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * omegaHex = ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * omegaHex := by
    push_cast; simp only [toCW, zC] at h; rw [h]; ring
  obtain ⟨e1, e2⟩ := hex_coord_inj e
  exact ZW.ext (by exact_mod_cast e1) (by exact_mod_cast e2)

/-- `conj(c²) = c` for `c c̄ = 1`, `c³ = 1`. -/
theorem cjW_sq_of (c : ZW) (h1 : c * cjW c = 1) (h3 : c ^ 3 = 1) : cjW (c ^ 2) = c := by
  have e : cjW c = c ^ 2 := by
    calc cjW c = cjW c * c ^ 3 := by rw [h3, mul_one]
      _ = (c * cjW c) * c ^ 2 := by ring
      _ = c ^ 2 := by rw [h1, one_mul]
  rw [cjW_pow, e, ← pow_mul]
  calc c ^ (2 * 2) = c ^ 3 * c := by ring
    _ = c := by rw [h3, one_mul]

section Cube

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p)
include hp h5

theorem p_ne3' : p ≠ 3 := by omega

theorem chiC_per (hp1 : p % 3 = 1) : Per2 p (chiC p) := fun c d => by
  unfold chiC
  congr 1
  refine chiL_congr hp (p_ne3' hp h5) (wdvd_iff.2 ⟨?_, ?_⟩)
  · show (p : ℤ) ∣ c - c % p; rw [Int.emod_def]; exact ⟨c / p, by ring⟩
  · show (p : ℤ) ∣ d - d % p; rw [Int.emod_def]; exact ⟨d / p, by ring⟩

theorem p_ndvd_small {n : ℤ} (h0 : 0 < n) (h4 : n < 5) : ¬ (p : ℤ) ∣ n := fun h => by
  have := Int.le_of_dvd h0 h; omega

theorem p_ndvd9 : ¬ (p : ℤ) ∣ 9 := fun h => by
  have hP : p.Prime := Nat.prime_def.2 hp
  have h' : p ∣ 3 ^ 2 := Int.natCast_dvd_natCast.1 (by simpa using h)
  have := Nat.le_of_dvd (by norm_num) (hP.dvd_of_dvd_pow h')
  omega

theorem chiC_even (c d : ℤ) : chiC p (-c) (-d) = chiC p c d := by
  unfold chiC
  have e : (⟨-c, -d⟩ : ZW) = ((-1 : ℤ) : ZW) * ⟨c, d⟩ := ZW.ext (by simp [ZW.re_mul, ZW.re_intCast,
    ZW.im_intCast, ZW.re_neg]) (by simp [ZW.im_mul, ZW.re_intCast, ZW.im_intCast, ZW.im_neg])
  rw [e, chiL_mul hp (p_ne3' hp h5), chiL_int hp (p_ne3' hp h5) (n := -1)
    (fun h => p_ndvd_small hp h5 (n := 1) (by norm_num) (by norm_num) (by simpa using h)), one_mul]

theorem chiC_zero (c d : ℤ) (hc : (p : ℤ) ∣ c) (hd : (p : ℤ) ∣ d) : chiC p c d = 0 := by
  unfold chiC
  rw [chiL_dvdN hp (p_ne3' hp h5) (z := ⟨c, d⟩) ?_, toCW_zero]
  obtain ⟨a, rfl⟩ := hc; obtain ⟨b, rfl⟩ := hd
  exact ⟨p * (a ^ 2 - a * b + b ^ 2), by unfold nW; ring⟩

/-- `c₃(t)³ = 1` for `p ∤ t`. -/
theorem c3_cube (hp1 : p % 3 = 1) {w t : ℤ} (hw : (p : ℤ) ∣ w ^ 2 + w + 1) (ht : ¬ (p : ℤ) ∣ t) :
    c3 p w t ^ 3 = 1 := by
  unfold c3 chi6
  have h := chi6_unit hp hp1 hw ht
  generalize chiK6 p w t = k at h
  interval_cases k <;> decide

/-- **`χ(y)³ = 1`** for `p ∤ N y`. -/
theorem chiL_cube (hp1 : p % 3 = 1) {z : ZW} (hN : ¬ (p : ℤ) ∣ nW z) : chiL p z ^ 3 = 1 := by
  rw [AD.chiL_split hp1]
  have hw := AD.hwS hp h5 hp1
  have hr : ¬ (p : ℤ) ∣ rhoW (wS p) z * rhoW (-1 - wS p) z := fun hd => hN (by
    obtain ⟨a, ha⟩ := rhoW_norm hw z; obtain ⟨b, hb⟩ := hd
    exact ⟨b - a, by linear_combination hb - ha⟩)
  have h1 : ¬ (p : ℤ) ∣ rhoW (wS p) z := fun hd => hr (Int.dvd_trans hd (Int.dvd_mul_right _ _))
  have h2 : ¬ (p : ℤ) ∣ rhoW (-1 - wS p) z := fun hd => hr (Int.dvd_trans hd (Int.dvd_mul_left _ _))
  unfold chiS
  rw [mul_pow, ← cjW_pow, c3_cube hp h5 hp1 hw h1, c3_cube hp h5 hp1 hw h2, cjW_one, one_mul]

section Inst

variable {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hk

theorem cube_weightH (h9 : p % 9 = 1) : WeightH (p * 3) (AD.lamX (4 * k + 1)) where
  per z := TDLean.Millennium.BSD.RVZ.cube_lam_per hp h5 hk h9 z
  unit j hj z := AD.lamX_uEq (4 * k + 1) j z hj
  kP6 z h := by unfold AD.lamX; rw [h]; exact mul_zero _

theorem nW_prim (hp1 : p % 3 = 1) (c d : ℤ) : (3 : ℤ) ∣ nW ⟨p + 3 * c, 3 * d⟩ - 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (p : ℤ) = 3 * m + 1 := ⟨p / 3, by omega⟩
  unfold nW
  simp only
  rw [hm]
  exact ⟨3 * m ^ 2 + 2 * m + 2 * c * (3 * m + 1) + 3 * c ^ 2 - (3 * m + 1 + 3 * c) * d + 3 * d ^ 2, by ring⟩

/-- **The primary values**: `conj λ(p + 3y) = χ(y)`. -/
theorem cube_prim (hp1 : p % 3 = 1) (c d : ℤ) :
    conj (toCW (AD.lamX (4 * k + 1) ⟨p + 3 * c, 3 * d⟩)) = chiC p c d := by
  set x : ZW := ⟨p + 3 * c, 3 * d⟩ with hx
  have h3 := p_ne3' hp h5
  have hkP : kP x = 0 := kP_unique (k := 0) (by norm_num) (by
    show (uW 0 * x).re % 3 = 1 ∧ (uW 0 * x).im % 3 = 0
    rw [show uW 0 = 1 from rfl, one_mul, hx]
    exact ⟨by simp only; omega, by simp only; omega⟩)
  rw [← toCW_cjW]
  unfold chiC
  congr 1
  unfold AD.lamX
  rw [hkP, show uW 0 = 1 from rfl, mul_one, one_mul, cjW_cjW, hk]
  unfold chiX qX cubX
  rw [Ec_natAbs, pf_27p2 _ hp (by omega) h3, pf_27p2 _ hp (by omega) h3]
  have hc3' : chiL' 3 x = chi3S x := by unfold chiL'; rw [if_pos rfl]
  have hcp : chiL' p x = chiL p x := by unfold chiL'; rw [if_neg h3]
  have hl3 : leg 3 (nW x) = 1 := by
    rw [leg_congr 3 (nW_prim hp h5 hk hp1 c d)]; decide
  have hc3 : chi3S x ^ 3 = 1 := om_cube _
  rw [hc3', hcp, hl3, hc3, one_mul, Int.one_pow, one_mul]
  -- `x ≡ 3y (mod p)`
  have hxy : chiL p x = chiL p ⟨c, d⟩ := by
    rw [chiL_congr hp h3 (z' := ((3 : ℤ) : ZW) * ⟨c, d⟩) (wdvd_iff.2 ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩)]
    rotate_left
    · simp only [hx, ZW.re_sub, ZW.re_mul, ZW.re_intCast, ZW.im_intCast]; ring
    · simp only [hx, ZW.im_sub, ZW.im_mul, ZW.re_intCast, ZW.im_intCast]; ring
    rw [chiL_mul hp h3,
      chiL_int hp h3 (p_ndvd_small hp h5 (by norm_num) (by norm_num)), one_mul]
  have hNxy : (p : ℤ) ∣ nW x ↔ (p : ℤ) ∣ nW ⟨c, d⟩ := by
    have e : nW x = 9 * nW ⟨c, d⟩ + p * (p + 6 * c - 3 * d) := by unfold nW; simp only [hx]; ring
    rw [e]
    constructor
    · intro h
      have h' : (p : ℤ) ∣ 9 * nW ⟨c, d⟩ := by
        obtain ⟨q, hq⟩ := h; exact ⟨q - (p + 6 * c - 3 * d), by linear_combination hq⟩
      rcases zdvd_mul hp _ _ h' with h9 | h9
      · exact absurd h9 (p_ndvd9 hp h5)
      · exact h9
    · intro h
      exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)
  by_cases hN : (p : ℤ) ∣ nW ⟨c, d⟩
  · rw [leg_dvd hp (hNxy.2 hN), chiL_dvdN hp h3 hN]
    simp
  · have hsq : leg p (nW x) ^ 2 = 1 := by
      rcases leg_unit hp (by omega) _ (fun h => hN (hNxy.1 h)) with h | h <;> rw [h] <;> rfl
    rw [hsq, hxy]
    simp only [Int.cast_one, one_mul]
    exact cjW_sq_of _ (AD.chiL_unit hp h5 hN) (chiL_cube hp h5 hp1 hN)

end Inst

/-- **`Σ_{(ℤ/p)²} χ = 0`** (witness `ν = nuS t`, `χ(ν) = c₃(t) ≠ 1`). -/
theorem chiC_sum (hp1 : p % 3 = 1) : sq2 p (chiC p) = 0 := by
  have h3 := p_ne3' hp h5
  have hp0 : 0 < p := by omega
  have hw := AD.hwS hp h5 hp1
  obtain ⟨t, -, ht, hc⟩ := AD.split_c3_wit hp hp1 hw
  set ν := AD.nuS p (wS p) t with hν
  have hχν : chiL p ν = c3 p (wS p) t := by
    rw [AD.chiL_split hp1]
    unfold chiS
    rw [AD.nuS_rho, c3_congr hp hp1 hw (AD.nuS_rhob hp1 hw t), AD.c3_one' hp h5 hp1 hw, cjW_one, mul_one]
  have hNν : ¬ (p : ℤ) ∣ nW ν := fun h => by
    have e1 := chiL_dvdN hp h3 h
    have e2 := c3_cj hp hp1 hw ht
    rw [hχν] at e1
    rw [e1] at e2
    exact absurd e2 (by decide)
  haveI := Fact.mk (Nat.prime_def.2 hp)
  have hNz : ((nW ν : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  set m : ℤ := (((nW ν : ℤ) : ZMod p)⁻¹.val : ℤ) with hm
  have hm1 : ((m * nW ν : ℤ) : ZMod p) = 1 := by
    rw [hm]; push_cast; rw [ZMod.natCast_zmod_val]; exact ZMod.inv_mul_of_unit _ (IsUnit.mk0 ((nW ν : ℤ) : ZMod p) hNz)
  have hcc : cjW ν * (m : ZW) * ν = ((m * nW ν : ℤ) : ZW) := by
    calc cjW ν * (m : ZW) * ν = (m : ZW) * (ν * cjW ν) := by ring
      _ = _ := by rw [mul_cjW]; push_cast; ring
  have key := sq2_mulW' hp0 (chiC p) (chiC_per hp h5 hp1) ν (cjW ν * (m : ZW)) 0
    (by rw [hcc, ZW.re_intCast]; exact hm1) (by rw [hcc, ZW.im_intCast]; simp)
  have pt : ∀ a b : ℤ, chiC p (ν * ⟨a, b⟩ + 0).re (ν * ⟨a, b⟩ + 0).im = toCW (c3 p (wS p) t) * chiC p a b :=
    fun a b => by
      unfold chiC
      rw [add_zero, show (⟨(ν * ⟨a, b⟩).re, (ν * ⟨a, b⟩).im⟩ : ZW) = ν * ⟨a, b⟩ from rfl, chiL_mul hp h3,
        toCW_mul, hχν]
  rw [sq2_ext pt, sq2_mul_left] at key
  have hne : toCW (c3 p (wS p) t) ≠ 1 := fun h => hc (toCW_eq_one h)
  have : (toCW (c3 p (wS p) t) - 1) * sq2 p (chiC p) = 0 := by linear_combination key
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hne
  · exact h

end Cube

/-! ## `T_p` -/

/-- **The shared `T_p`**: `Σ_{a,b<p, (a,b)≠(0,0)} χ(a,b)/(u² ℘_O((a + bω)/p) − 12)`. -/
def Tp (u : ℂ) (χ : ℤ → ℤ → ℂ) (p : ℕ) : ℂ :=
  ∑ a ∈ range p, ∑ b ∈ range p,
    if (a, b) = (0, 0) then 0 else χ a b / (u ^ 2 * hexPair.weierstrassP ((a + b * omegaHex) / p) - 12)

/-- With `u² ℘(1/3) = 12`: `Σ_y χ(y)/(℘(y/p) − ℘(1/3)) = u² T_p`. -/
theorem sq2_wp_eq_Tp {p : ℕ} (hp0 : 0 < p) (hp3 : ¬ (3 : ℤ) ∣ p) {u : ℂ}
    (hu : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) (χ : ℤ → ℤ → ℂ) (hχ00 : χ 0 0 = 0) :
    sq2 p (fun c d => χ c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3))) =
      u ^ 2 * Tp u χ p := by
  have hu0 : u ^ 2 ≠ 0 := fun h => by rw [h, zero_mul] at hu; norm_num at hu
  unfold sq2 Tp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  by_cases h : (a, b) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [hχ00]
  · rw [if_neg h]
    have hcd : ¬ ((p : ℤ) ∣ (a : ℤ) ∧ (p : ℤ) ∣ (b : ℤ)) := fun ⟨h1, h2⟩ => h (by
      have e1 : a = 0 := by
        have := Int.natCast_dvd_natCast.1 h1
        exact Nat.eq_zero_of_dvd_of_lt this ha'
      have e2 : b = 0 := by
        have := Int.natCast_dvd_natCast.1 h2
        exact Nat.eq_zero_of_dvd_of_lt this hb'
      rw [e1, e2])
    have hne := wp_third_ne hp0 hp3 hcd
    have hz : zC (a : ℤ) (b : ℤ) = ((a : ℂ) + b * omegaHex) := by simp [zC]
    beta_reduce
    rw [hz] at hne ⊢
    rw [← hu]
    generalize hexPair.weierstrassP (((a : ℂ) + b * omegaHex) / p) = W at *
    generalize hexPair.weierstrassP (1 / 3) = W3 at *
    have h1 : W - W3 ≠ 0 := fun h => hne (by linear_combination -h)
    have h2 : u ^ 2 * W - u ^ 2 * W3 ≠ 0 := by
      rw [← mul_sub]; exact mul_ne_zero hu0 h1
    have hu1 : u ≠ 0 := fun h => hu0 (by rw [h]; ring)
    field_simp

/-! ## The constant -/

/-- `κ = 3ω/(ω̄ − ω)`. -/
abbrev kappa : ℂ := 3 * omegaHex / (conj omegaHex - omegaHex)

theorem kappa_eq : kappa = -(3 / 2) * (1 + Complex.I / Real.sqrt 3) := by
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    have : Real.sqrt 3 ≠ 0 := by positivity
    exact_mod_cast this
  have h33 : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by exact_mod_cast sqrt3_mul_self
  have e : conj omegaHex - omegaHex = -((Real.sqrt 3 : ℂ) * Complex.I) := by
    rw [← omegaHex_sub_conj]; ring
  have hω : omegaHex = -1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
    apply Complex.ext <;> simp [omegaHex]
  unfold kappa
  rw [div_eq_iff conj_omega_sub_ne, e, hω]
  have k : Complex.I / Real.sqrt 3 * (Real.sqrt 3 * Complex.I) = Complex.I ^ 2 := by field_simp
  linear_combination (-(3 / 2)) * k + (-(3 / 2)) * Complex.I_sq

/-- `Re(κ x) = −(3/2) x` for real `x`. -/
theorem re_kappa_mul (x : ℝ) : (kappa * x).re = -(3 / 2) * x := by
  rw [kappa_eq]
  simp [Complex.mul_re, Complex.div_re]

/-! ## The cube instance -/

/-- **(H) ⇒ (R) ⇒ (T) for `x³ + y³ = p`**: the Hecke sum of `BSDRVZH2.hecke_trick_cube_aN` (with
`E₁* = E1h`) equals `Re(κ u² ℘'(1/3) T_p(u, chiC p, p))`. -/
theorem red_cube {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p) (h9 : p % 9 = 1)
    {u : ℂ} (hu : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
        ((AD.lamX (4 * k + 1) ⟨a, b⟩).re : ℝ) * (E1h (zC a b / ((p * 3 : ℕ) : ℂ))).re =
      (kappa * u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (chiC p) p).re := by
  have hp1 : p % 3 = 1 := by omega
  have hp0 : 0 < p := by omega
  have hp3 : ¬ (3 : ℤ) ∣ (p : ℤ) := fun ⟨q, hq⟩ => by omega
  rw [red_main hp1 (cube_weightH hp h5 hk h9) (chiC p) (cube_prim hp h5 hk hp1) (chiC_per hp h5 hp1)
    (chiC_even hp h5) (chiC_zero hp h5) (chiC_sum hp h5 hp1),
    sq2_wp_eq_Tp hp0 hp3 hu _ (chiC_zero hp h5 0 0 (dvd_zero _) (dvd_zero _))]
  congr 1
  ring

end RVZRed
