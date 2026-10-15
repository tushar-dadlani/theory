/-
  TDLean.Spectral.XiHlowRelax

  ORACLE: spectral-theory/XiHlowRelax.v

  WHAT THE ROCQ FILE PROVES. The two places where the constant `1` of `Hlow : 1 ≤ ‖ρₙ‖` is
  used, redone with an arbitrary `r0 > 0`, then instantiated at `r0 = rmin` (`XiRmin`):
  * `KRs r0 r = r² (1 + 3 (1 + r/r0) e^{r/r0})`, `KRs_at_one` (`KRs 1 = KR`), `KRs_mono`;
  * `Efac_dev_le_gen`: `r0 ≤ ‖ρ‖ → ‖Efac z ρ − 1‖ ≤ KRs r0 ‖z‖ · ‖ρ‖⁻²`;
  * `sumlist_le_const`; `xi_sum_inv_sq_r0`: for a peel list `s` of zeros of `ξ` with all
    moduli `≥ r0`, `∑_{x ∈ s} ‖x‖⁻² ≤ Bxi 1 / r0² + 4 agrow` (the zeros of modulus `< 1` are
    split off and counted by `XiZeroDensity.xi_count_peel`);
  * `KRm = KRs rmin`, `KRm_mono`, `KRm_pos`, `KRm_nonneg`, `Efac_dev_le_m`;
  * `Scap = Bxi 1 / rmin² + 4 agrow`, `enum_invsq_cap_m`, `Efac_devsum_cv_gen_m`,
    `hadamard_prod_cv_gen_m`, `Efac_devsum_cv_m`, `hadamard_prod_cv_m` (the convergence
    results of `XiHadamardProd` with `1` relaxed to `rmin`).
  All 15 results and the definitions `KRs`, `KRm`, `Scap` are ported with their names (Rocq
  `sig`s become `∃`; `sum_f_R0 f N` is `∑ n ∈ range (N+1), f n`).

  BEYOND ROCQ.
  * `hadamard_prod_m_tendsto`: the limit in `hadamard_prod_cv_m` is the canonical product
    `hadProd ρ z = ∏'ₙ Efac z ρₙ` (mathlib `tprod`).
  * `one_lt_rmin`, `KRm_le_KR`: since `rmin > 2` (`XiRmin.two_lt_rmin`), `KRm ≤ KR` — the
    relaxed majorant is SMALLER than the original one, not merely an alternative.
  * `xi_sum_inv_sq_r0_small_empty`: in the proof of `xi_sum_inv_sq_r0`, the split-off part
    (zeros of modulus `< 1`) is always empty, by `XiHlow.xi_zero_mod_ge1`.

  FINDINGS. All true as stated; none vacuous (`ZeroEnum` exists; `rmin ≤ ‖ρₙ‖` holds for every
  `ZeroEnum`, `XiRmin.rmin_le_zeroEnum`). The header's premise is OUTDATED for this repository:
  `Hlow` ("ξ has no zero in the closed unit disc", called "unproved, 2-D numerics") is a theorem
  here (`XiHlow.xi_no_zero_unit_disk`, even radius 2: `XiHlow.xi_no_zero_disk_two`), so the
  relaxation is not needed; it is still correct, and with `rmin > 2` slightly sharper.
  Nothing about where the zeros of `ξ` lie. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiHgrow
import TDLean.Spectral.XiHadamardProd
import TDLean.Spectral.XiRmin
import TDLean.Spectral.XiHlow

namespace TDLean.Spectral.XiHlowRelax

open Finset Filter Topology
open TDLean.Spectral.CInfProd (Pprod dev dev_nonneg)
open TDLean.Spectral.CDyadicSum (sumlist invsq sumlist_split)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroEnum (ZeroEnum takeN)
open TDLean.Spectral.XiZeroDensity (XiPeel Bxi)
open TDLean.Spectral.XiHgrow (agrow)
open TDLean.Spectral.XiHadamardProd (Efac KR hadProd)
open TDLean.Spectral.XiRmin (rmin rmin_pos)

/-! ## A. The Weierstrass deviation, with the units freed -/

/-- ORACLE (definition): spectral-theory/XiHlowRelax.v : KRs.
`r² (1 + 3 (1 + r/r0) e^{r/r0})`. -/
noncomputable def KRs (r0 r : ℝ) : ℝ := r ^ 2 * (1 + 3 * (1 + r / r0) * Real.exp (r / r0))

/-- ORACLE: spectral-theory/XiHlowRelax.v : KRs_at_one. -/
theorem KRs_at_one (r : ℝ) : KRs 1 r = KR r := by simp [KRs, KR]

/-- ORACLE: spectral-theory/XiHlowRelax.v : KRs_mono. -/
theorem KRs_mono (r0 r1 r2 : ℝ) (h0 : 0 < r0) (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) :
    KRs r0 r1 ≤ KRs r0 r2 := by
  unfold KRs
  have hd : r1 / r0 ≤ r2 / r0 := div_le_div_of_nonneg_right h12 h0.le
  have hd0 : 0 ≤ r1 / r0 := div_nonneg h1 h0.le
  have he := Real.exp_le_exp.2 hd
  have hep := Real.exp_pos (r1 / r0)
  have hfac : (1 + r1 / r0) * Real.exp (r1 / r0) ≤ (1 + r2 / r0) * Real.exp (r2 / r0) :=
    mul_le_mul (by linarith) he hep.le (by linarith)
  have hsq : r1 ^ 2 ≤ r2 ^ 2 := pow_le_pow_left₀ h1 h12 2
  exact mul_le_mul hsq (by linarith) (by positivity) (by positivity)

/-- ORACLE: spectral-theory/XiHlowRelax.v : Efac_dev_le_gen.
`r0 ≤ ‖ρ‖ → ‖Efac z ρ − 1‖ ≤ KRs r0 ‖z‖ · ‖ρ‖⁻²`. -/
theorem Efac_dev_le_gen (r0 : ℝ) (z rho : ℂ) (hr0 : 0 < r0) (hrho : r0 ≤ ‖rho‖) :
    ‖Efac z rho - 1‖ ≤ KRs r0 ‖z‖ * (‖rho‖ ^ 2)⁻¹ := by
  set w := -(z * rho⁻¹) with hw
  have hshape : Efac z rho = (1 + w) * Complex.exp (-w) := by
    simp only [Efac, hw, neg_neg, sub_eq_add_neg]
  have hrpos : 0 < ‖rho‖ := by linarith
  have hmw : ‖w‖ = ‖z‖ / ‖rho‖ := by
    rw [hw, norm_neg, norm_mul, norm_inv, div_eq_mul_inv]
  have hz0 := norm_nonneg z
  -- the one step the constant was doing: `‖w‖ ≤ ‖z‖ / r0`
  have hmwZ : ‖w‖ ≤ ‖z‖ / r0 := by
    rw [hmw]; exact div_le_div_of_nonneg_left hz0 hr0 hrho
  rw [hshape]
  refine (CWeierFactor.weier_dev_le w).trans ?_
  have hfac : (1 + ‖w‖) * Real.exp ‖w‖ ≤ (1 + ‖z‖ / r0) * Real.exp (‖z‖ / r0) :=
    mul_le_mul (by linarith) (Real.exp_le_exp.2 hmwZ) (Real.exp_pos _).le
      (by have := div_nonneg hz0 hr0.le; linarith)
  have hsq : ‖w‖ ^ 2 = ‖z‖ ^ 2 * (‖rho‖ ^ 2)⁻¹ := by rw [hmw, div_pow, div_eq_mul_inv]
  rw [hsq, KRs]
  have : 0 ≤ ‖z‖ ^ 2 * (‖rho‖ ^ 2)⁻¹ := by positivity
  calc ‖z‖ ^ 2 * (‖rho‖ ^ 2)⁻¹ * (1 + 3 * (1 + ‖w‖) * Real.exp ‖w‖)
      ≤ ‖z‖ ^ 2 * (‖rho‖ ^ 2)⁻¹ * (1 + 3 * (1 + ‖z‖ / r0) * Real.exp (‖z‖ / r0)) :=
        mul_le_mul_of_nonneg_left (by linarith) this
    _ = _ := by ring

/-! ## B. The inverse-square sum, with the dyadic base freed -/

/-- ORACLE: spectral-theory/XiHlowRelax.v : sumlist_le_const. -/
theorem sumlist_le_const (f : ℂ → ℝ) (l : List ℂ) (M : ℝ) (_hM : 0 ≤ M)
    (h : ∀ x ∈ l, f x ≤ M) : sumlist f l ≤ (l.length : ℝ) * M :=
  CDyadicSum.sumlist_le_count f l M h

/-- The test "modulus `< 1`" used to split the list. -/
noncomputable def smallTest (x : ℂ) : Bool := decide (‖x‖ < 1)

/-- ORACLE: spectral-theory/XiHlowRelax.v : xi_sum_inv_sq_r0.
For a peel list of zeros of `ξ` with all moduli `≥ r0 > 0`:
`∑ ‖x‖⁻² ≤ Bxi 1 / r0² + 4 agrow`. -/
theorem xi_sum_inv_sq_r0 (r0 : ℝ) (s : List ℂ) (hr0 : 0 < r0) (hp : XiPeel s)
    (hz : ∀ x ∈ s, XiC x = 0) (hlow : ∀ x ∈ s, r0 ≤ ‖x‖) :
    sumlist invsq s ≤ Bxi 1 * (r0 ^ 2)⁻¹ + 4 * agrow := by
  rw [sumlist_split invsq smallTest s]
  refine add_le_add ?_ ?_
  · -- the finitely many zeros of modulus `< 1`
    have hsm : ∀ x ∈ s.filter smallTest, ‖x‖ < 1 := fun x hx => by
      simpa [smallTest] using (List.mem_filter.1 hx).2
    have hcount := XiZeroDensity.xi_count_peel 1 _ one_pos
      (XiZeroDensity.XiPeel_filter smallTest s hp) hsm
    have hbd : ∀ x ∈ s.filter smallTest, invsq x ≤ (r0 ^ 2)⁻¹ := fun x hx => by
      have hx0 := hlow x (List.mem_filter.1 hx).1
      unfold invsq
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le hx0 2)
    have hinv : 0 ≤ (r0 ^ 2)⁻¹ := by positivity
    calc sumlist invsq (s.filter smallTest)
        ≤ ((s.filter smallTest).length : ℝ) * (r0 ^ 2)⁻¹ := sumlist_le_const _ _ _ hinv hbd
      _ ≤ Bxi 1 * (r0 ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hcount hinv
  · -- the rest: modulus `≥ 1`, so the dyadic bound applies unchanged
    refine XiHgrow.xi_sum_inv_sq_mult_uncond _ (XiZeroDensity.XiPeel_filter _ s hp)
      (fun x hx => hz x (List.mem_filter.1 hx).1) fun x hx => ?_
    have := (List.mem_filter.1 hx).2
    simp only [smallTest, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at this
    exact this

/-- **Beyond Rocq.** The split-off part of `xi_sum_inv_sq_r0` is always empty: every zero of
`ξ` has modulus `≥ 1` (`XiHlow.xi_zero_mod_ge1`). -/
theorem xi_sum_inv_sq_r0_small_empty (s : List ℂ) (hz : ∀ x ∈ s, XiC x = 0) :
    s.filter smallTest = [] := by
  refine List.filter_eq_nil_iff.2 fun x hx => ?_
  have := XiHlow.xi_zero_mod_ge1 x (hz x hx)
  simp [smallTest, not_lt.2 this]

/-! ## C. The majorant instantiated at `rmin` -/

/-- ORACLE (definition): spectral-theory/XiHlowRelax.v : KRm. `KRs rmin`. -/
noncomputable def KRm (r : ℝ) : ℝ := KRs rmin r

/-- ORACLE: spectral-theory/XiHlowRelax.v : KRm_mono. -/
theorem KRm_mono (r1 r2 : ℝ) (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) : KRm r1 ≤ KRm r2 :=
  KRs_mono rmin r1 r2 rmin_pos h1 h12

/-- ORACLE: spectral-theory/XiHlowRelax.v : KRm_pos. -/
theorem KRm_pos (r : ℝ) (hr : 0 < r) : 0 < KRm r := by
  unfold KRm KRs
  have := div_nonneg hr.le rmin_pos.le
  have := Real.exp_pos (r / rmin)
  positivity

/-- ORACLE: spectral-theory/XiHlowRelax.v : KRm_nonneg. -/
theorem KRm_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ KRm r := by
  unfold KRm KRs
  have := div_nonneg hr rmin_pos.le
  have := Real.exp_pos (r / rmin)
  positivity

/-- ORACLE: spectral-theory/XiHlowRelax.v : Efac_dev_le_m. -/
theorem Efac_dev_le_m (z rho : ℂ) (h : rmin ≤ ‖rho‖) :
    ‖Efac z rho - 1‖ ≤ KRm ‖z‖ * (‖rho‖ ^ 2)⁻¹ :=
  Efac_dev_le_gen rmin z rho rmin_pos h

/-- **Beyond Rocq.** `rmin > 1` (indeed `> 2`, `XiRmin.two_lt_rmin`). -/
theorem one_lt_rmin : 1 < rmin := by linarith [XiRmin.two_lt_rmin]

/-- **Beyond Rocq.** For `r0 ≥ 1`, `KRs r0 ≤ KR` on `r ≥ 0`. -/
theorem KRs_le_KR (r0 r : ℝ) (h1 : 1 ≤ r0) (hr : 0 ≤ r) : KRs r0 r ≤ KR r := by
  unfold KRs KR
  have hd : r / r0 ≤ r := div_le_self hr h1
  have hd0 : 0 ≤ r / r0 := div_nonneg hr (by linarith)
  have hfac : (1 + r / r0) * Real.exp (r / r0) ≤ (1 + r) * Real.exp r :=
    mul_le_mul (by linarith) (Real.exp_le_exp.2 hd) (Real.exp_pos _).le (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Beyond Rocq.** The relaxed majorant is smaller: `KRm ≤ KR` on `r ≥ 0`. -/
theorem KRm_le_KR (r : ℝ) (hr : 0 ≤ r) : KRm r ≤ KR r :=
  KRs_le_KR rmin r one_lt_rmin.le hr

/-! ## D. The enumeration-level bounds, at `rmin` -/

/-- ORACLE (definition): spectral-theory/XiHlowRelax.v : Scap. `Bxi 1 / rmin² + 4 agrow`. -/
noncomputable def Scap : ℝ := Bxi 1 * (rmin ^ 2)⁻¹ + 4 * agrow

/-- ORACLE: spectral-theory/XiHlowRelax.v : enum_invsq_cap_m. -/
theorem enum_invsq_cap_m (rho : ℕ → ℂ) (he : ZeroEnum rho) (hl : ∀ n, rmin ≤ ‖rho n‖) (N : ℕ) :
    ∑ n ∈ range (N + 1), invsq (rho n) ≤ Scap := by
  rw [← XiHadamardProd.sumlist_takeN]
  refine xi_sum_inv_sq_r0 rmin _ rmin_pos (he.2.2.1 (N + 1))
    (fun x hx => XiZeroEnum.enum_is_zero rho he x (N + 1) hx) fun x hx => ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  exact hl k

/-- ORACLE: spectral-theory/XiHlowRelax.v : Efac_devsum_cv_gen_m.
(A Rocq `sig`, here `∃`.) -/
theorem Efac_devsum_cv_gen_m (rho : ℕ → ℂ) (Sb : ℝ) (hlow : ∀ n, rmin ≤ ‖rho n‖)
    (hsum : ∀ N, ∑ n ∈ range (N + 1), invsq (rho n) ≤ Sb) (z : ℂ) :
    ∃ T, Tendsto (fun N => ∑ i ∈ range (N + 1), dev (fun n => Efac z (rho n)) i) atTop
      (𝓝 T) := by
  have hmono : Monotone fun N => ∑ i ∈ range (N + 1), dev (fun n => Efac z (rho n)) i :=
    fun a b hab => sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
      fun i _ _ => dev_nonneg _ i
  have hub : ∀ N, ∑ i ∈ range (N + 1), dev (fun n => Efac z (rho n)) i ≤ KRm ‖z‖ * Sb := by
    intro N
    calc ∑ i ∈ range (N + 1), dev (fun n => Efac z (rho n)) i
        ≤ ∑ i ∈ range (N + 1), KRm ‖z‖ * invsq (rho i) :=
          sum_le_sum fun i _ => Efac_dev_le_m z (rho i) (hlow i)
      _ = KRm ‖z‖ * ∑ i ∈ range (N + 1), invsq (rho i) := by rw [mul_sum]
      _ ≤ KRm ‖z‖ * Sb := mul_le_mul_of_nonneg_left (hsum N) (KRm_nonneg _ (norm_nonneg _))
  exact ⟨_, tendsto_atTop_ciSup hmono ⟨_, Set.forall_mem_range.2 hub⟩⟩

/-- ORACLE: spectral-theory/XiHlowRelax.v : hadamard_prod_cv_gen_m.
(A Rocq `sig`, here `∃`.) -/
theorem hadamard_prod_cv_gen_m (rho : ℕ → ℂ) (Sb : ℝ) (hlow : ∀ n, rmin ≤ ‖rho n‖)
    (hsum : ∀ N, ∑ n ∈ range (N + 1), invsq (rho n) ≤ Sb) (z : ℂ) :
    ∃ P : ℂ, Tendsto (Pprod fun n => Efac z (rho n)) atTop (𝓝 P) := by
  obtain ⟨T, hT⟩ := Efac_devsum_cv_gen_m rho Sb hlow hsum z
  exact CInfProd.Pprod_cv _ T ((CInfProd.HT_iff _ T).1 hT)

/-- ORACLE: spectral-theory/XiHlowRelax.v : Efac_devsum_cv_m.
(A Rocq `sig`-valued definition, here `∃`.) -/
theorem Efac_devsum_cv_m (rho : ℕ → ℂ) (he : ZeroEnum rho) (hl : ∀ n, rmin ≤ ‖rho n‖)
    (z : ℂ) : ∃ T, Tendsto (fun N => ∑ i ∈ range (N + 1), dev (fun n => Efac z (rho n)) i)
      atTop (𝓝 T) :=
  Efac_devsum_cv_gen_m rho Scap hl (enum_invsq_cap_m rho he hl) z

/-- ORACLE: spectral-theory/XiHlowRelax.v : hadamard_prod_cv_m.
(A Rocq `sig`-valued definition, here `∃`.) -/
theorem hadamard_prod_cv_m (rho : ℕ → ℂ) (he : ZeroEnum rho) (hl : ∀ n, rmin ≤ ‖rho n‖)
    (z : ℂ) : ∃ P : ℂ, Tendsto (Pprod fun n => Efac z (rho n)) atTop (𝓝 P) :=
  hadamard_prod_cv_gen_m rho Scap hl (enum_invsq_cap_m rho he hl) z

/-- **Beyond Rocq.** The limit is the canonical product `hadProd ρ z = ∏'ₙ Efac z ρₙ`, and the
hypothesis `rmin ≤ ‖ρₙ‖` holds for every `ZeroEnum` (`XiRmin.rmin_le_zeroEnum`). -/
theorem hadamard_prod_m_tendsto (rho : ℕ → ℂ) (he : ZeroEnum rho) (z : ℂ) :
    (∀ n, rmin ≤ ‖rho n‖) ∧
      Tendsto (Pprod fun n => Efac z (rho n)) atTop (𝓝 (hadProd rho z)) :=
  ⟨XiRmin.rmin_le_zeroEnum he, XiHadamardProd.hadProd_tendsto (XiHadamardProd.zeroEnum_hadSeq he) z⟩

end TDLean.Spectral.XiHlowRelax
