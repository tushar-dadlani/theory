/-
  TDLean.Audit.RVZRed7 -- **route T, (H) ⇒ (R) ⇒ (T), piece 7: reality** (Classical, Audit only).

  * `wp_conj`, `dwp_conj`: `℘_O(z̄) = conj ℘_O(z)`, `℘'_O(z̄) = conj ℘'_O(z)` (`O` is conjugation-stable);
  * `chiC_conj`: `χ(ȳ) = conj χ(y)` (`chiL_cj`);
  * `sq2_wp_conj`: `Σ_y χ(y)/(℘(y/p) − ℘(1/3))` is real (reindex `y ↦ ȳ`);
  * **`Tp_conj`**: for `u² ℘(1/3) = 12`, `conj T_p = T_p` (`RVZGal.Tp`, `χ = chiC p`);
  * **`red_cube_real`**: `Σ_{a,b<3p} (λ(a+bω)).re · Re E₁*(z_ab) = −(3/2) · Re(u² ℘'(1/3) T_p)`, where
    `u² ℘'(1/3) T_p` is real (`c_real`); numerically `−(3/2) u² ℘'(1/3) = 54 Ω₁` for the real `u = 2/Ω₁`
    (`scripts/explore/rvz/rvz_red.out`).
-/
import TDLean.Audit.RVZRed6

open ComplexConjugate Finset

noncomputable section

namespace RVZRed

open PeriodPair TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSectionVars false

theorem conj_mem {x : ℂ} (hx : x ∈ hexPair.lattice) : conj x ∈ hexPair.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hx
  refine mem_lattice.mpr ⟨m - n, -n, ?_⟩
  simp only [hexPair_ω₁, hexPair_ω₂, map_add, map_mul, map_intCast, map_one, conj_omegaHex]
  push_cast; ring

/-- Conjugation as a permutation of `O`. -/
def conjEquiv : hexPair.lattice ≃ hexPair.lattice where
  toFun l := ⟨conj (l : ℂ), conj_mem l.2⟩
  invFun l := ⟨conj (l : ℂ), conj_mem l.2⟩
  left_inv l := Subtype.ext (by simp)
  right_inv l := Subtype.ext (by simp)

theorem wp_conj (z : ℂ) : hexPair.weierstrassP (conj z) = conj (hexPair.weierstrassP z) := by
  simp only [weierstrassP]
  rw [Complex.conj_tsum, ← conjEquiv.tsum_eq]
  congr 1
  funext l
  simp [conjEquiv]

theorem dwp_conj (z : ℂ) : hexPair.derivWeierstrassP (conj z) = conj (hexPair.derivWeierstrassP z) := by
  simp only [derivWeierstrassP]
  rw [map_neg, Complex.conj_tsum, ← conjEquiv.tsum_eq]
  congr 2
  funext l
  simp [conjEquiv, map_ofNat]

theorem wp_third_real : conj (hexPair.weierstrassP (1 / 3)) = hexPair.weierstrassP (1 / 3) := by
  rw [← wp_conj]; congr 1; simp [map_ofNat]

theorem dwp_third_real : conj (hexPair.derivWeierstrassP (1 / 3)) = hexPair.derivWeierstrassP (1 / 3) := by
  rw [← dwp_conj]; congr 1; simp [map_ofNat]

theorem zC_conj (c d : ℤ) : zC (c - d) (-d) = conj (zC c d) := by
  simp only [zC, map_add, map_mul, map_intCast, conj_omegaHex]; push_cast; ring

theorem chiC_conj {p : ℕ} (hp : IsPrime p) (c d : ℤ) : chiC p (c - d) (-d) = conj (chiC p c d) := by
  unfold chiC
  rw [← toCW_cjW, ← AD.chiL_cj hp]
  rfl

/-- **The `℘`-sum is real.** -/
theorem sq2_wp_conj {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (hp1 : p % 3 = 1) :
    conj (sq2 p (fun c d => chiC p c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3)))) =
      sq2 p (fun c d => chiC p c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3))) := by
  have hp0 : 0 < p := by omega
  set h : ℤ → ℤ → ℂ := fun c d => chiC p c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3))
    with hh
  have hper : Per2 p h := fun c d => by
    simp only [hh]; rw [← chiC_per hp h5 hp1, wp_emod hp0]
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

/-- **`T_p` is real** (for `u² ℘(1/3) = 12`). -/
theorem Tp_conj {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (hp1 : p % 3 = 1) {u : ℂ}
    (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    conj (TDLean.Audit.RVZGal.Tp u (chiC p) p) = TDLean.Audit.RVZGal.Tp u (chiC p) p := by
  have hp0 : 0 < p := by omega
  have hp3 : ¬ (3 : ℤ) ∣ (p : ℤ) := fun ⟨q, hq⟩ => by omega
  have hW := sq2_wp_eq_Tp hp0 hp3 hu12 (chiC p) (chiC_zero hp h5 0 0 (dvd_zero _) (dvd_zero _))
  rw [Tp_eq_gal] at hW
  have h0 := wp_third_ne_zero
  have hu2 : u ^ 2 = 12 / hexPair.weierstrassP (1 / 3) := by field_simp; linear_combination hu12
  have hu0 : u ^ 2 ≠ 0 := by rw [hu2]; exact div_ne_zero (by norm_num) h0
  have hcu : conj (u ^ 2) = u ^ 2 := by rw [hu2, map_div₀, wp_third_real, map_ofNat]
  have hT : TDLean.Audit.RVZGal.Tp u (chiC p) p = sq2 p (fun c d => chiC p c d /
      (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3))) / u ^ 2 := by
    have hu1 : u ≠ 0 := fun h => hu0 (by simp [h])
    rw [hW]; field_simp
  rw [hT, map_div₀, sq2_wp_conj hp h5 hp1, hcu]

/-- `u² ℘'(1/3) T_p` is real. -/
theorem c_real {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (hp1 : p % 3 = 1) {u : ℂ}
    (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    conj (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p) =
      u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p := by
  have h0 := wp_third_ne_zero
  have hu2 : u ^ 2 = 12 / hexPair.weierstrassP (1 / 3) := by field_simp; linear_combination hu12
  have hcu : conj (u ^ 2) = u ^ 2 := by rw [hu2, map_div₀, wp_third_real, map_ofNat]
  rw [map_mul, map_mul, hcu, dwp_third_real, Tp_conj hp h5 hp1 hu12]

/-- **(H) ⇒ (R) ⇒ (T), real form**: `Σ (λ.re) · Re E₁*(z_ab) = −(3/2) · u² ℘'(1/3) T_p` (a real number). -/
theorem red_cube_real {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p) (h9 : p % 9 = 1)
    {u : ℂ} (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
        ((AD.lamX (4 * k + 1) ⟨a, b⟩).re : ℝ) *
          (hexPair.weierstrassZeta (zC a b / ((p * 3 : ℕ) : ℂ)) -
            ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) * conj (zC a b / ((p * 3 : ℕ) : ℂ))).re =
      -(3 / 2) * (u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p).re := by
  have hp1 : p % 3 = 1 := by omega
  rw [red_cube_gal hp h5 hk h9 hu12]
  set x := u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p with hx
  have hreal : x = (x.re : ℂ) := (Complex.conj_eq_iff_re.1 (c_real hp h5 hp1 hu12)).symm
  rw [show kappa * u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p =
    kappa * x by rw [hx]; ring, hreal, re_kappa_mul, Complex.ofReal_re]

end RVZRed
