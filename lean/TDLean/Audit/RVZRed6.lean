/-
  TDLean.Audit.RVZRed6 -- **route T, (H) ⇒ (R) ⇒ (T), piece 6: glue to T1b (`RVZT1b3`) and T3 (`RVZGal5`)**
  (Classical, Audit only).

  * `Tp_eq_gal`: `RVZRed.Tp = RVZGal.Tp` (the shared torsion sum over `Sset p`);
  * `isChi_chiC`: `IsChi p (chiC p)` (the hypothesis of `RVZGal.Tp_cube_int`);
  * `E1h_eq`: `E1h z = ζ_O(z) − (2π/√3) conj z` (Legendre, `RVZT1b1.hex_legendre`);
  * **`red_cube_gal`**: `Σ_{a,b<3p} (λ(a+bω)).re · Re(ζ(z_ab) − (2π/√3) conj z_ab) = Re(κ u² ℘'(1/3) T_p)`;
  * **`red_cube_ecal`**: the same with `Re 𝓔(z_ab)` replaced by `Re (toC E_ab)` for any table `E` with
    `IsEcal (3p) a b (E a b)` wherever `λ ≠ 0` (exactly the `E` of `BSDRVZH2.hecke_trick_cube_aN`).
-/
import TDLean.Audit.RVZRed5
import TDLean.Audit.RVZGal5
import TDLean.Audit.RVZT1b3

open ComplexConjugate Finset

noncomputable section

namespace RVZRed

open PeriodPair TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSectionVars false

/-! ## `T_p` -/

theorem sum_Ico_int (p : ℕ) (g : ℤ → ℂ) : ∑ z ∈ Finset.Ico (0 : ℤ) p, g z = ∑ n ∈ range p, g n := by
  refine (Finset.sum_bij' (fun (n : ℕ) _ => (n : ℤ)) (fun (z : ℤ) _ => z.toNat) ?_ ?_ ?_ ?_ ?_).symm
  all_goals first
    | (intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)
    | (intro x hx; simp)

/-- **`RVZRed.Tp = RVZGal.Tp`.** -/
theorem Tp_eq_gal (u : ℂ) (χ : ℤ → ℤ → ℂ) (p : ℕ) : Tp u χ p = TDLean.Audit.RVZGal.Tp u χ p := by
  unfold Tp TDLean.Audit.RVZGal.Tp TDLean.Audit.RVZGal.Sset
  rw [← Finset.filter_ne', Finset.sum_filter, Finset.sum_product, sum_Ico_int]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_Ico_int]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : (a, b) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · have h' : ((a : ℤ), (b : ℤ)) ≠ 0 := fun e => h (by
      simp only [Prod.mk_eq_zero, Nat.cast_eq_zero] at e
      rw [e.1, e.2])
    rw [if_neg h, if_pos h']
    push_cast
    rfl

/-! ## `IsChi` for `χ = chiC p` -/

theorem isChi_chiC {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (hp1 : p % 3 = 1) :
    TDLean.Audit.RVZGal.IsChi p (fun x ↦ chiC p x.1 x.2) := by
  have h3 := p_ne3' hp h5
  have hper := chiC_per hp h5 hp1
  refine TDLean.Audit.RVZGal.isChi_of (fun a b => ?_) (fun a b => ?_) (fun a b c d => ?_) (fun t ht => ?_)
    (fun a b h => ?_) (fun a b h => ?_)
  · rw [hper, hper a b]; congr 1; simp
  · rw [hper, hper a b]; congr 1; simp
  · unfold chiC
    rw [← toCW_mul, ← chiL_mul hp h3]
    rfl
  · unfold chiC
    rw [show (⟨t, 0⟩ : ZW) = ((t : ℤ) : ZW) from ZW.ext rfl rfl, chiL_int hp h3 ht, toCW_one]
  · unfold chiC
    rw [chiL_dvdN hp h3 (z := ⟨a, b⟩) (by unfold nW; exact h), toCW_zero]
  · unfold chiC
    have hc := chiL_cube hp h5 hp1 (z := ⟨a, b⟩) (by unfold nW; exact h)
    rw [show toCW (chiL p ⟨a, b⟩) ^ 3 = toCW (chiL p ⟨a, b⟩ ^ 3) by
      rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one, toCW_mul, toCW_mul], hc, toCW_one]

/-! ## `E₁*` with the Legendre constant -/

theorem E1h_eq (z : ℂ) :
    E1h z = hexPair.weierstrassZeta z - ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) * conj z :=
  E1h_eq_of_legendre TDLean.Audit.RVZT1b.hex_legendre z

/-! ## The final forms -/

/-- **(H) ⇒ (R) ⇒ (T), explicit `E₁*` and the shared `T_p`.** -/
theorem red_cube_gal {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p) (h9 : p % 9 = 1)
    {u : ℂ} (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) :
    ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
        ((AD.lamX (4 * k + 1) ⟨a, b⟩).re : ℝ) *
          (hexPair.weierstrassZeta (zC a b / ((p * 3 : ℕ) : ℂ)) -
            ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) * conj (zC a b / ((p * 3 : ℕ) : ℂ))).re =
      (kappa * u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p).re := by
  rw [← Tp_eq_gal, ← red_cube hp h5 hk h9 hu12]
  simp only [E1h_eq]

/-- **The Hecke sum of `BSDRVZH2.hecke_trick_cube_aN`** (any `IsEcal` table `E`):
`Σ_{a,b<3p} (λ(a+bω)).re · Re(toC E_ab) = Re(κ u² ℘'(1/3) T_p(u, chiC p, p))`. -/
theorem red_cube_ecal {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p) (h9 : p % 9 = 1)
    {u : ℂ} (hu12 : u ^ 2 * hexPair.weierstrassP (1 / 3) = 12) (E : ℕ → ℕ → TDLean.Constructive.Cx)
    (hE : ∀ a b, a < p * 3 → b < p * 3 → AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
      TDLean.Millennium.BSD.RVZ.IsEcal (p * 3) a b (E a b)) :
    ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
        ((AD.lamX (4 * k + 1) ⟨a, b⟩).re : ℝ) * (TDLean.Audit.BridgeCx.toC (E a b)).re =
      (kappa * u ^ 2 * hexPair.derivWeierstrassP (1 / 3) * TDLean.Audit.RVZGal.Tp u (chiC p) p).re := by
  rw [← Tp_eq_gal, ← red_cube hp h5 hk h9 hu12]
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
    -- `zC a b / Q = toC zAB + (lattice point)`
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

/-! ## The scaling `u` -/

theorem notMem_third (c d : ℤ) (h : ¬ ((3 : ℤ) ∣ c ∧ (3 : ℤ) ∣ d)) :
    zC c d / ((3 : ℕ) : ℂ) ∉ hexPair.lattice := fun hm => h (by exact_mod_cast hex_div_mem (by norm_num) hm)

theorem wp_third_ne_zero : hexPair.weierstrassP (1 / 3) ≠ 0 := fun h0 => by
  have h1 : (1 / 3 : ℂ) = zC 1 0 / ((3 : ℕ) : ℂ) := by simp [zC]
  have hw : hexPair.weierstrassP (omegaHex * (1 / 3)) = hexPair.weierstrassP (1 / 3) := by
    rw [TDLean.Audit.RVZGal.weierstrassP_hex_mul_omega, h0, mul_zero]
  have hz : (1 / 3 : ℂ) ∉ hexPair.lattice := by rw [h1]; exact notMem_third 1 0 (by omega)
  have hz' : omegaHex * (1 / 3 : ℂ) ∉ hexPair.lattice := by
    rw [show omegaHex * (1 / 3 : ℂ) = zC 0 1 / ((3 : ℕ) : ℂ) by simp [zC]; ring]
    exact notMem_third 0 1 (by omega)
  rcases hexPair.weierstrassP_eq_imp hz' hz hw with h | h
  · rw [show omegaHex * (1 / 3 : ℂ) - 1 / 3 = zC (-1) 1 / ((3 : ℕ) : ℂ) by simp [zC]; ring] at h
    exact notMem_third (-1) 1 (by omega) h
  · rw [show omegaHex * (1 / 3 : ℂ) + 1 / 3 = zC 1 1 / ((3 : ℕ) : ℂ) by simp [zC]; ring] at h
    exact notMem_third 1 1 (by omega) h

/-- **`℘_O(1/3)³ = g₃(O)`.** -/
theorem wp_third_cube : hexPair.weierstrassP (1 / 3) ^ 3 = hexPair.g₃ := by
  have hz : (1 / 3 : ℂ) ∉ hexPair.lattice := by
    rw [show (1 / 3 : ℂ) = zC 1 0 / ((3 : ℕ) : ℂ) by simp [zC]]; exact notMem_third 1 0 (by omega)
  have h2 : (1 / 3 : ℂ) + 1 / 3 ∉ hexPair.lattice := by
    rw [show (1 / 3 : ℂ) + 1 / 3 = zC 2 0 / ((3 : ℕ) : ℂ) by simp [zC]; ring]; exact notMem_third 2 0 (by omega)
  have hd : hexPair.derivWeierstrassP (1 / 3) ≠ 0 := fun h =>
    h2 (hexPair.add_self_mem_of_derivWeierstrassP_eq_zero hz h)
  have hdbl : hexPair.weierstrassP (1 / 3 + 1 / 3) = hexPair.weierstrassP (1 / 3) := by
    have e := hexPair.weierstrassP_add_coe (-(1 / 3)) hexOne
    simp only [hexOne, weierstrassP_neg] at e
    rw [show (1 / 3 : ℂ) + 1 / 3 = -(1 / 3) + 1 by ring, e]
  have hadd := hexPair.weierstrassP_add_eq hz hz h2
  have hA := hexPair.two_mul_zetaAdd_self hz h2
  rw [hexPair.deriv_derivWeierstrassP hz hd, hex_g₂] at hA
  have hsq := hexPair.derivWeierstrassP_sq (1 / 3) hz
  rw [hex_g₂] at hsq
  have h0 := wp_third_ne_zero
  generalize hexPair.zetaAdd (1 / 3) (1 / 3) = A at *
  generalize hexPair.derivWeierstrassP (1 / 3) = D at *
  rw [hdbl] at hadd
  generalize hexPair.weierstrassP (1 / 3) = P at *
  have hA2 : A ^ 2 = 3 * P := by linear_combination -hadd
  have hAD : A * D = 3 * P ^ 2 := by linear_combination hA / 2
  have key : 3 * P * (P ^ 3 - hexPair.g₃) = 0 := by
    linear_combination (A * D + 3 * P ^ 2) * hAD - D ^ 2 * hA2 - 3 * P * hsq
  have h3P : 3 * P ≠ 0 := mul_ne_zero (by norm_num) h0
  linear_combination (mul_eq_zero.1 key).resolve_left h3P

/-- **A scaling `u` with `X(1/3) = u² ℘(1/3) = 12` and `u⁶ g₃ = 1728`.** -/
theorem exists_hex_u : ∃ u : ℂ, u ^ 2 * hexPair.weierstrassP (1 / 3) = 12 ∧ u ^ 6 * hexPair.g₃ = 1728 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (12 / hexPair.weierstrassP (1 / 3)) (by norm_num : 0 < 2)
  have h0 := wp_third_ne_zero
  refine ⟨u, by rw [hu]; field_simp, ?_⟩
  rw [← wp_third_cube, show u ^ 6 = (u ^ 2) ^ 3 by ring, hu]
  field_simp
  norm_num

end RVZRed
