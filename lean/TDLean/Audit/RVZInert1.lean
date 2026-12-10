/-
  TDLean.Audit.RVZInert1 -- **route T at an inert prime: `Λ_p(1)` as a multiple of `T_p`, every prime
  `p ≡ 5 (mod 9)`** (Classical, Audit only).

  For `p ≡ 2 (mod 3)` the primary classes `x ≡ 1 (mod 3)` of `(ℤ/3p)²` are `x = −p + 3y`, `y ∈ (ℤ/p)²`, and
  `(−p + 3y)/3p = −(1/3 − y/p)`. So the `(H) ⇒ (T)` reduction of `RVZRed3/4` goes through with the sign flipped:

  * `sq2_prim2`, `sq2_negI`, `third_add_per`, `sum_chiE2`;
  * **`red_main2`**: for a weight with `conj λ(−p + 3y) = χ(y)`:
    `Σ_{a,b<3p} Re_ω λ(a + bω) Re E₁*((a + bω)/3p) = Re(−κ ℘'(1/3) Σ_y χ(y)/(℘(y/p) − ℘(1/3)))`.

  The character is the repo's `chiC p c d = toCW (chiL p (c + dω))`, which for `p ≡ 2 (mod 3)` is the cubic residue
  symbol `chiI p` of `F_{p²}` (`BSDSLocal.chiL`):

  * `cube_prim5`: `conj λ(−p + 3y) = χ(y)` for `λ = lamX (4k + 1)` (`BSDCubeChar.chiX_cube`);
  * `chiC_per2`, `chiC_omega5` (`χ(ω) = ω²` for `p ≡ 5 (mod 9)`, `BSDCubeGauss2.chiI_uWk`), **`chiC_sum5`**
    (`Σ χ = 0`, reindexing by `ω`);
  * **`red_cube5`**, `Tp_conj5`, `c_real5`, **`red_cube5_ecal`**: the Hecke sum of
    `BSDCube5Hecke.hecke_trick_cube5_aN` is `(3/2) · u² ℘'(1/3) T_p` (a real number), `T_p = RVZRed.Tp u (RVZRed.chiC p) p`;
  * **`lam_cube5_Tp`**: `Λ_p(1) = s · ((3/2) x)/(6π)`, `s² = 3`, `x = u² ℘'(1/3) T_p` real;
  * **`lam_cube5_ne`**: `T_p ≠ 0 ⇒ Λ_p(1) ≠ 0`.
-/
import TDLean.Audit.RVZGap
import TDLean.Millennium.BSDCube5Hecke

open ComplexConjugate Finset

noncomputable section

namespace RVZInert

open PeriodPair RVZRed TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-! ## 1. The primary classes for `p ≡ 2 (mod 3)` -/

/-- **The classes `x ≡ 1 (mod 3)` of `(ℤ/3p)²` are `x = −p + 3y`** (`p ≡ 2 mod 3`). -/
theorem sq2_prim2 (p : ℕ) (hp : p % 3 = 2) (G : ℤ → ℤ → ℂ) (hG : Per2 (p * 3) G) :
    sq2 (p * 3) (fun a b => if a % 3 = 1 ∧ b % 3 = 0 then G a b else 0) =
      sq2 p (fun c d => G (-(p : ℤ) + 3 * c) (3 * d)) := by
  rw [sq2_prim_aux]
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have hper : Per2 (n + 1) (fun c d => G (3 * c + 1) (3 * d)) := fun c d => by
    show G (3 * c + 1) (3 * d) = G (3 * (c % ((n + 1 : ℕ) : ℤ)) + 1) (3 * (d % ((n + 1 : ℕ) : ℤ)))
    have e : ∀ x : ℤ, 3 * (x % ((n + 1 : ℕ) : ℤ)) =
        3 * x + (((n + 1) * 3 : ℕ) : ℤ) * (-(x / ((n + 1 : ℕ) : ℤ))) := fun x => by
      rw [Int.emod_def]; push_cast; ring
    rw [e c, e d, add_right_comm, hG (3 * c + 1 + _) (3 * d + _), Int.add_mul_emod_self_left,
      Int.add_mul_emod_self_left]
    exact hG _ _
  have := sq2_lin n _ hper 1 0 0 1 (-((((n + 1 : ℕ) : ℤ) + 1) / 3)) 0 1 0 0 1 (by simp) (by simp) (by simp)
    (by simp)
  rw [← this]
  unfold sq2
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  refine congrArg₂ G ?_ ?_
  · push_cast; omega
  · ring

/-- Reindexing by `y ↦ −y`. -/
theorem sq2_negI {N : ℕ} (hN : 0 < N) (h : ℤ → ℤ → ℂ) (hper : Per2 N h) :
    sq2 N (fun a b => h (-a) (-b)) = sq2 N h := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have := sq2_lin n h hper (-1) 0 0 (-1) 0 0 (-1) 0 0 (-1) (by simp) (by simp) (by simp) (by simp)
  refine Eq.trans ?_ this
  unfold sq2
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only
  rw [show (-1 : ℤ) * a + 0 * b + 0 = -a by ring, show (0 : ℤ) * a + -1 * b + 0 = -b by ring]

theorem third_add_per {p : ℕ} (hp0 : 0 < p) (hp3 : ¬ (3 : ℤ) ∣ p) (c d : ℤ) :
    E1h (1 / 3 + zC (c % (p : ℤ)) (d % (p : ℤ)) / p) = E1h (1 / 3 + zC c d / p) := by
  have e : (1 / 3 : ℂ) + zC c d / p = (1 / 3 + zC (c % (p : ℤ)) (d % (p : ℤ)) / p) + zC (c / p) (d / p) := by
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    have h1 : (c : ℂ) = ((c % (p : ℤ) : ℤ) : ℂ) + p * ((c / (p : ℤ) : ℤ) : ℂ) := by
      exact_mod_cast (Int.emod_add_mul_ediv c p).symm
    have h2 : (d : ℂ) = ((d % (p : ℤ) : ℤ) : ℂ) + p * ((d / (p : ℤ) : ℤ) : ℂ) := by
      exact_mod_cast (Int.emod_add_mul_ediv d p).symm
    simp only [zC]
    rw [h1, h2]
    field_simp
    ring
  rw [e, E1h_add_mem (third_add_notMem hp0 hp3 _ _) (hex_int_mem _ _)]

/-- **The torsion form at `−1/3`**: `Σ_y χ(y) E₁*((−p + 3y)/3p) = ½ ℘'(1/3) Σ_y χ(y)/(℘(y/p) − ℘(1/3))`. -/
theorem sum_chiE2 {p : ℕ} (hp0 : 0 < p) (hp3 : ¬ (3 : ℤ) ∣ p) (χ : ℤ → ℤ → ℂ) (hχper : Per2 p χ)
    (hχeven : ∀ c d, χ (-c) (-d) = χ c d) (hχ0 : ∀ c d, (p : ℤ) ∣ c → (p : ℤ) ∣ d → χ c d = 0)
    (hχsum : sq2 p χ = 0) :
    sq2 p (fun c d => χ c d * E1h (zC (-(p : ℤ) + 3 * c) (3 * d) / ((p * 3 : ℕ) : ℂ))) =
      (1 / 2) * hexPair.derivWeierstrassP (1 / 3) *
        sq2 p (fun c d => χ c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3))) := by
  have pt : ∀ c d : ℤ, χ c d * E1h (zC (-(p : ℤ) + 3 * c) (3 * d) / ((p * 3 : ℕ) : ℂ)) =
      -(χ (-c) (-d) * E1h (1 / 3 + zC (-c) (-d) / p)) := fun c d => by
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    have e : zC (-(p : ℤ) + 3 * c) (3 * d) / ((p * 3 : ℕ) : ℂ) = -(1 / 3 + zC (-c) (-d) / p) := by
      simp only [zC]; push_cast; field_simp; ring
    rw [e, E1h_neg, hχeven]; ring
  rw [sq2_ext pt, sq2_neg]
  have hper : Per2 p (fun c d => χ c d * E1h (1 / 3 + zC c d / p)) := fun c d => by
    simp only; rw [← hχper c d, third_add_per hp0 hp3 c d]
  have hneg : sq2 p (fun c d => χ (-c) (-d) * E1h (1 / 3 + zC (-c) (-d) / p)) =
      sq2 p (fun c d => χ c d * E1h (1 / 3 + zC c d / p)) :=
    sq2_negI hp0 (fun c d => χ c d * E1h (1 / 3 + zC c d / p)) hper
  rw [hneg, sum_chiE hp0 hp3 χ hχper hχeven hχ0 hχsum]
  ring

/-- **(H) ⇒ (T) for an abstract weight at `p ≡ 2 (mod 3)`.** -/
theorem red_main2 {p : ℕ} (hp : p % 3 = 2) {lam : ZW → ZW} (H : WeightH (p * 3) lam) (χ : ℤ → ℤ → ℂ)
    (hprim : ∀ c d : ℤ, conj (toCW (lam ⟨-(p : ℤ) + 3 * c, 3 * d⟩)) = χ c d)
    (hχper : Per2 p χ) (hχeven : ∀ c d, χ (-c) (-d) = χ c d)
    (hχ0 : ∀ c d, (p : ℤ) ∣ c → (p : ℤ) ∣ d → χ c d = 0) (hχsum : sq2 p χ = 0) :
    ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
        ((lam ⟨a, b⟩).re : ℝ) * (E1h (zC a b / ((p * 3 : ℕ) : ℂ))).re =
      (-(3 * omegaHex / (conj omegaHex - omegaHex)) * hexPair.derivWeierstrassP (1 / 3) *
        sq2 p (fun c d => χ c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3)))).re := by
  have hp0 : 0 < p := by omega
  have hQ : 0 < p * 3 := by omega
  have h3 : (3 : ℤ) ∣ ((p * 3 : ℕ) : ℤ) := ⟨p, by push_cast; ring⟩
  have hp3 : ¬ (3 : ℤ) ∣ (p : ℤ) := fun ⟨k, hk⟩ => by omega
  set E : ℤ → ℤ → ℂ := fun a b => E1h (zC a b / ((p * 3 : ℕ) : ℂ)) with hE
  have hre : ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3), ((lam ⟨a, b⟩).re : ℝ) * (E a b).re =
      (sq2 (p * 3) (fun a b => ((lam ⟨a, b⟩).re : ℂ) * E a b)).re := by
    rw [re_sum_sq2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [Complex.mul_re]
  change ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3), ((lam ⟨a, b⟩).re : ℝ) * (E a b).re = _
  rw [hre]
  congr 1
  have hA : ∀ a b : ℤ, ((lam ⟨a, b⟩).re : ℂ) * E a b = (conj omegaHex * (toCW (lam ⟨a, b⟩) * E a b) -
      omegaHex * (conj (toCW (lam ⟨a, b⟩)) * E a b)) / (conj omegaHex - omegaHex) := fun a b => by
    have r := re_formula (lam ⟨a, b⟩)
    field_simp [conj_omega_sub_ne]
    linear_combination (E a b) * r
  rw [sq2_ext hA]
  have hdiv : ∀ (f : ℤ → ℤ → ℂ), sq2 (p * 3) (fun a b => f a b / (conj omegaHex - omegaHex)) =
      sq2 (p * 3) f / (conj omegaHex - omegaHex) := fun f => by
    unfold sq2; simp only [Finset.sum_div]
  rw [hdiv, sq2_sub, sq2_mul_left, sq2_mul_left, sum_vE' hQ h3 H, sum_cvE hQ h3 H]
  have hGper : Per2 (p * 3) (fun a b => conj (toCW (lam ⟨a, b⟩)) * E1h (zC a b / ((p * 3 : ℕ) : ℂ))) :=
    per_lamE hQ h3 H (fun z => conj (toCW z)) (by simp [toCW_zero])
  rw [sq2_prim2 p hp _ hGper]
  have hC : ∀ c d : ℤ, conj (toCW (lam ⟨-(p : ℤ) + 3 * c, 3 * d⟩)) *
      E1h (zC (-(p : ℤ) + 3 * c) (3 * d) / ((p * 3 : ℕ) : ℂ)) =
      χ c d * E1h (zC (-(p : ℤ) + 3 * c) (3 * d) / ((p * 3 : ℕ) : ℂ)) := fun c d => by
    rw [hprim]
  rw [sq2_ext hC, sum_chiE2 hp0 hp3 χ hχper hχeven hχ0 hχsum]
  field_simp [conj_omega_sub_ne]
  ring

/-! ## 2. The inert character -/

theorem toCW_uW4 : toCW (uW 4) = omegaHex ^ 2 := by
  rw [omegaHex_sq]; simp [uW, toCW, zC]; ring

theorem omega_sq_ne_one : omegaHex ^ 2 ≠ 1 := fun h => omega_ne_one (by
  have h3 := omegaHex_cube
  calc omegaHex = omegaHex ^ 3 - omegaHex * (omegaHex ^ 2 - 1) := by ring
    _ = 1 := by rw [h3, h]; ring)

section Inert

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p)
include hp h5

theorem chiC_per2 : Per2 p (RVZRed.chiC p) := fun c d => by
  unfold RVZRed.chiC
  congr 1
  refine chiL_congr hp (p_ne3' hp h5) (wdvd_iff.2 ⟨?_, ?_⟩)
  · show (p : ℤ) ∣ c - c % p; rw [Int.emod_def]; exact ⟨c / p, by ring⟩
  · show (p : ℤ) ∣ d - d % p; rw [Int.emod_def]; exact ⟨d / p, by ring⟩

/-- **`χ(ω) = ω²`** for `p ≡ 5 (mod 9)`. -/
theorem chiC_omega5 (h9 : p % 9 = 5) : toCW (chiL p (uW 2)) = omegaHex ^ 2 := by
  have : chiL p (uW 2) = uW 4 := by
    unfold chiL
    rw [if_neg (by omega), if_pos (by omega), chiI_uWk hp h9 (by norm_num)]
  rw [this, toCW_uW4]

/-- **`Σ_{(ℤ/p)²} χ = 0`** (`p ≡ 5 mod 9`: reindex by `ω`, `χ(ω) = ω² ≠ 1`). -/
theorem chiC_sum5 (h9 : p % 9 = 5) : sq2 p (RVZRed.chiC p) = 0 := by
  have h3 := p_ne3' hp h5
  have hp0 : 0 < p := by omega
  have key := sq2_mulW' hp0 (RVZRed.chiC p) (chiC_per2 hp h5) (uW 2) (uW 4) 0
    (by rw [show (uW 4 * uW 2).re = 1 by decide]; simp) (by rw [show (uW 4 * uW 2).im = 0 by decide]; simp)
  have pt : ∀ a b : ℤ, RVZRed.chiC p (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im = omegaHex ^ 2 * RVZRed.chiC p a b :=
    fun a b => by
      unfold RVZRed.chiC
      rw [add_zero, show (⟨(uW 2 * ⟨a, b⟩).re, (uW 2 * ⟨a, b⟩).im⟩ : ZW) = uW 2 * ⟨a, b⟩ from rfl,
        chiL_mul hp h3, toCW_mul, chiC_omega5 hp h5 h9]
  rw [sq2_ext pt, sq2_mul_left] at key
  have : (omegaHex ^ 2 - 1) * sq2 p (RVZRed.chiC p) = 0 := by linear_combination key
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) omega_sq_ne_one
  · exact h

section Inst

variable {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hk

theorem cube_weightH5 (h9 : p % 9 = 5) : WeightH (p * 3) (AD.lamX (4 * k + 1)) where
  per z := TDLean.Millennium.BSD.RVZ.cube_lam_per5 hp h5 hk h9 z
  unit j hj z := AD.lamX_uEq (4 * k + 1) j z hj
  kP6 z h := by unfold AD.lamX; rw [h]; exact mul_zero _

/-- **The primary values at an inert prime**: `conj λ(−p + 3y) = χ(y)`. -/
theorem cube_prim5 (hp2 : p % 3 = 2) (c d : ℤ) :
    conj (toCW (AD.lamX (4 * k + 1) ⟨-(p : ℤ) + 3 * c, 3 * d⟩)) = RVZRed.chiC p c d := by
  set x : ZW := ⟨-(p : ℤ) + 3 * c, 3 * d⟩ with hx
  have h3 := p_ne3' hp h5
  have hprim : Prim x := ⟨by simp only [hx]; omega, by simp only [hx]; omega⟩
  have hkP : kP x = 0 := kP_unique (k := 0) (by norm_num) (by
    show (uW 0 * x).re % 3 = 1 ∧ (uW 0 * x).im % 3 = 0
    rw [show uW 0 = 1 from rfl, one_mul]
    exact hprim)
  rw [← toCW_cjW]
  unfold RVZRed.chiC
  congr 1
  unfold AD.lamX
  rw [hkP, show uW 0 = 1 from rfl, mul_one, one_mul, cjW_cjW, hk, chiX_cube hp hp2 (by omega) hprim]
  have hIL : chiI p x = chiL p x := by unfold chiL; rw [if_neg (by omega), if_pos hp2]
  rw [hIL]
  rw [chiL_congr hp h3 (z' := ((3 : ℤ) : ZW) * ⟨c, d⟩) (wdvd_iff.2 ⟨⟨-1, ?_⟩, ⟨0, ?_⟩⟩)]
  rotate_left
  · simp only [hx, ZW.re_sub, ZW.re_mul, ZW.re_intCast, ZW.im_intCast]; ring
  · simp only [hx, ZW.im_sub, ZW.im_mul, ZW.re_intCast, ZW.im_intCast]; ring
  rw [chiL_mul hp h3, chiL_int hp h3 (p_ndvd_small hp h5 (by norm_num) (by norm_num)), one_mul]

/-- **(H) ⇒ (T) for `x³ + y³ = p`, `p ≡ 5 (mod 9)`**. -/
theorem red_cube5 (h9 : p % 9 = 5) {u : ℂ} (hu : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
        ((AD.lamX (4 * k + 1) ⟨a, b⟩).re : ℝ) * (E1h (zC a b / ((p * 3 : ℕ) : ℂ))).re =
      (-(kappa * u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p)).re := by
  have hp2 : p % 3 = 2 := by omega
  have hp0 : 0 < p := by omega
  have hp3 : ¬ (3 : ℤ) ∣ (p : ℤ) := fun ⟨q, hq⟩ => by omega
  rw [red_main2 hp2 (cube_weightH5 hp h5 hk h9) (RVZRed.chiC p) (cube_prim5 hp h5 hk hp2) (chiC_per2 hp h5)
    (chiC_even hp h5) (chiC_zero hp h5) (chiC_sum5 hp h5 h9),
    sq2_wp_eq_Tp hp0 hp3 hu _ (chiC_zero hp h5 0 0 (dvd_zero _) (dvd_zero _))]
  congr 1
  ring

end Inst

/-! ## 3. Reality -/

theorem sq2_wp_conj2 :
    conj (sq2 p (fun c d => RVZRed.chiC p c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3)))) =
      sq2 p (fun c d => RVZRed.chiC p c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3))) := by
  have hp0 : 0 < p := by omega
  set h : ℤ → ℤ → ℂ := fun c d => RVZRed.chiC p c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3))
    with hh
  have hper : Per2 p h := fun c d => by
    simp only [hh]; rw [← chiC_per2 hp h5, wp_emod hp0]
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
    chiC_conj hp]
  have e1 : zC ((a : ℤ) - b) (-b) / (p : ℂ) = conj (zC a b / p) := by rw [zC_conj, map_div₀, map_natCast]
  rw [e1, wp_conj]

/-- **`T_p` is real** at an inert prime (for `u² ℘(1/3) = 12`). -/
theorem Tp_conj5 {u : ℂ} (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    conj (Tp u (RVZRed.chiC p) p) = Tp u (RVZRed.chiC p) p := by
  have hp0 : 0 < p := by omega
  have hp3 : ¬ (3 : ℤ) ∣ (p : ℤ) := fun h => p_ne3' hp h5
    (by rcases hp.2 3 (by exact_mod_cast h : (3 : ℕ) ∣ p) with e | e <;> omega)
  have hW := sq2_wp_eq_Tp hp0 hp3 hu12 (RVZRed.chiC p) (chiC_zero hp h5 0 0 (dvd_zero _) (dvd_zero _))
  have h0 := wp_third_ne_zero
  have hu2 : u ^ 2 = 12 / hexPair.weierstrassP (1 / 3) := by field_simp; linear_combination hu12
  have hu0 : u ^ 2 ≠ 0 := by rw [hu2]; exact div_ne_zero (by norm_num) h0
  have hcu : conj (u ^ 2) = u ^ 2 := by rw [hu2, map_div₀, wp_third_real, map_ofNat]
  have hT : Tp u (RVZRed.chiC p) p = sq2 p (fun c d => RVZRed.chiC p c d /
      (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3))) / u ^ 2 := by
    have hu1 : u ≠ 0 := fun h => hu0 (by simp [h])
    rw [hW]; field_simp
  rw [hT, map_div₀, sq2_wp_conj2 hp h5, hcu]

/-- `u² ℘'(1/3) T_p` is real. -/
theorem c_real5 {u : ℂ} (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    conj (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p) =
      u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p := by
  have h0 := wp_third_ne_zero
  have hu2 : u ^ 2 = 12 / hexPair.weierstrassP (1 / 3) := by field_simp; linear_combination hu12
  have hcu : conj (u ^ 2) = u ^ 2 := by rw [hu2, map_div₀, wp_third_real, map_ofNat]
  rw [map_mul, map_mul, hcu, dwp_third_real, Tp_conj5 hp h5 hu12]

/-- **The Hecke sum of `hecke_trick_cube5_aN`** (any `IsEcal` table `E`):
`Σ_{a,b<3p} (λ(a+bω)).re · Re(toC E_ab) = (3/2) · u² ℘'(1/3) T_p` (real), `p ≡ 5 (mod 9)`. -/
theorem red_cube5_ecal {k : ℤ} (hk : 4 * k + 1 = Ec p) (h9 : p % 9 = 5)
    {u : ℂ} (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) (E : ℕ → ℕ → TDLean.Constructive.Cx)
    (hE : ∀ a b, a < p * 3 → b < p * 3 → AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
      TDLean.Millennium.BSD.RVZ.IsEcal (p * 3) a b (E a b)) :
    ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
        ((AD.lamX (4 * k + 1) ⟨a, b⟩).re : ℝ) * (TDLean.Audit.BridgeCx.toC (E a b)).re =
      (3 / 2) * (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p).re := by
  have hS := red_cube5 hp h5 hk h9 hu12
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p with hx
  have hreal : x = (x.re : ℂ) := (Complex.conj_eq_iff_re.1 (c_real5 hp h5 hu12)).symm
  rw [show -(kappa * u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p) = -(kappa * x) by rw [hx]; ring,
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

end Inert

/-! ## 4. `Λ_p(1)` as a multiple of `T_p` -/

open TDLean.Audit TDLean.Constructive TDLean.Audit.BridgeCx TDLean.Audit.RVZT1b RVZFinal RVZGap
open TDLean.Millennium.BSD

section Lam

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p) (h9 : p % 9 = 5)
include hp hk h9

/-- **The inert route-T identity**: for a hexagonal `u` (`u² ℘(1/3) = 12`, `u⁶ g₃ = 1728`) and
`x = u² ℘'(1/3) T_p` (real), `Λ_p(1) = s · ((3/2) x)/(6π)` with `s² = 3`, every prime `p ≡ 5 (mod 9)`. -/
theorem lam_cube5_Tp : ∃ u : ℂ, u ^ 2 * hexPair.weierstrassP (1 / 3) = 12 ∧ u ^ 6 * hexPair.g₃ = 1728 ∧
    (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p) =
      (((u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p).re : ℝ) : ℂ) ∧
    ∃ s : ℝ, s ^ 2 = 3 ∧ toC (LamC p h5 k) =
      ((s * ((3 / 2) * (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p).re) /
        (6 * Real.pi) : ℝ) : ℂ) := by
  have h0 := lamX_zero_cube (by omega : 1 ≤ p) hk
  obtain ⟨E, hE, hH⟩ := RVZ.hecke_trick_cube5_aN hp h5 hk h9 h0 (AD.a_kX_bd k)
  obtain ⟨u, hu12, hu6⟩ := exists_hex_u
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p with hx
  have hxr : x = (x.re : ℂ) := (Complex.conj_eq_iff_re.1 (c_real5 hp h5 hu12)).symm
  refine ⟨u, hu12, hu6, hxr, ?_⟩
  have hS := red_cube5_ecal hp h5 hk h9 hu12 E hE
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

/-- **`T_p ≠ 0 ⇒ Λ_p(1) ≠ 0`** for every prime `p ≡ 5 (mod 9)`, any hexagonal `u`. -/
theorem lam_cube5_ne (hT : ∀ u : ℂ, u ^ 2 * hexPair.weierstrassP (1 / 3) = 12 → u ^ 6 * hexPair.g₃ = 1728 →
    Tp u (RVZRed.chiC p) p ≠ 0) : toC (LamC p h5 k) ≠ 0 := by
  obtain ⟨u, hu12, hu6, hxr, s, hs2, hΛ⟩ := lam_cube5_Tp hp h5 hk h9
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * Tp u (RVZRed.chiC p) p with hx
  have hd : u ^ 2 * hexPair.derivWeierstrassP (1 / 3) ≠ 0 := fun h => by
    have := u2dwp_sq hu12
    rw [h] at this
    exact wp_third_ne_zero (by linear_combination -this / 432)
  have hx0 : x ≠ 0 := mul_ne_zero hd (hT u hu12 hu6)
  have hxre : x.re ≠ 0 := fun h => hx0 (by rw [hxr, h]; simp)
  have hs : s ≠ 0 := fun h => by rw [h] at hs2; norm_num at hs2
  rw [hΛ]
  have hpi : (6 * Real.pi : ℝ) ≠ 0 := by positivity
  exact Complex.ofReal_ne_zero.2 (div_ne_zero (mul_ne_zero hs (mul_ne_zero (by norm_num) hxre)) hpi)

end Lam

end RVZInert

/-- info: 'RVZInert.red_main2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.red_main2

/-- info: 'RVZInert.chiC_sum5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.chiC_sum5

/-- info: 'RVZInert.cube_prim5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.cube_prim5

/-- info: 'RVZInert.red_cube5_ecal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.red_cube5_ecal

/-- info: 'RVZInert.lam_cube5_Tp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.lam_cube5_Tp

/-- info: 'RVZInert.lam_cube5_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.lam_cube5_ne
