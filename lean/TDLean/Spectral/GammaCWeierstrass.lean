/-
  TDLean.Spectral.GammaCWeierstrass

  ORACLE: spectral-theory/GammaCWeierstrass.v

  WHAT THE ROCQ FILE PROVES (all 16 results and 5 definitions ported). For `z ∈ ℂ`:
  * helpers on `Cmod`, casts and `sum_f_R0` (`cmodC1`, `cmodC0`, `cmodInv`, `rtocOpp`,
    `cinvRtoC`, `sumR0_le`, `Snpos'`) and `∑_{k ≤ N} 1/k² ≤ 2` (`invsq_aux`, `invsq_bound`,
    the `k = 0` term being `1/0 = 0`);
  * the factor `wcf z k = (1 + z/k) e^{−z/k}` (`wcf z 0 = 1`) with `|wcf z k − 1| ≤ Kz z/k²`
    (`wcf_dev_le`, `Kz z = |z|² (1 + 3(1 + |z|) e^{|z|})`), so `∑ |wcf z k − 1|` converges
    (`devsum_cv`) and the partial products converge to `Wc z` (`Wc_spec`, `CInfProd.Pprod_cv`);
  * `Pc z = z e^{γ z} Wc z` agrees with the real `Pval` on `s > 0` (`Pc_agree`, via
    `wcf_RtoC`, `Pprod_wcf_RtoC`, `Wc_RtoC`).

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `Cmod` is `‖·‖`, `Cexpf` is `Complex.exp`,
  `RtoC` the cast, `INR` the cast, `sum_f_R0 f N` is `∑ i ∈ range (N+1), f i`, `CUn_cv` is
  `CSeries.CUn_cv` (`↔ Tendsto`). Rocq's `devsum_cv : {T | Un_cv …}` is an `∃`; `Wc z`
  (`proj1_sig` of `Pprod_cv`) is mathlib's `tprod` `∏' k, wcf z k` (`Wc_hasProd`: the product
  converges unconditionally, `CInfProd.Pprod_hasProd`). `gamma` is
  `EulerMascheroni.gamma` (`= eulerMascheroniConstant`).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `inv_GammaSeq_eq`: `1/GammaSeq z n = z e^{z(H_n − log n)} ∏_{k ≤ n} wcf z k` (`n ≥ 1`),
    with mathlib's Gauss sequence `Complex.GammaSeq`.
  * **`Pc_eq_inv_Gamma`: `Pc z = 1/Γ(z)` for every `z ∈ ℂ`** (mathlib's `Complex.Gamma`, with
    `Γ(−m) = 0` and `0⁻¹ = 0`): the complex Weierstrass product, from
    `Complex.GammaSeq_tendsto_Gamma`. Hence `Pc` is entire (`differentiable_Pc`), vanishes
    exactly at `0, −1, −2, …` (`Pc_eq_zero_iff`), `weierstrass_tendsto_complex`.
  * **`GammaC_mul_Pc`: `GammaC z · Pc z = 1` on `Re z > 0`** — the identity the Rocq header
    announces as the next step ("the anchor for …"), closed here.

  FINDINGS. All true as stated, none vacuous. `cmodInv` and `cinvRtoC` do not need their
  hypotheses (`0⁻¹ = 0` in Lean). `wcf_dev_le` at `k = 0` reads `0 ≤ 0`.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaC
import TDLean.Spectral.GammaWeierstrass
import TDLean.Spectral.CInfProd
import TDLean.Spectral.CWeierFactor
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace TDLean.Spectral.GammaCWeierstrass

open Filter Topology Finset
open TDLean.Spectral.CInfProd (Pprod Pprod_S dev dev_nonneg Pprod_hasProd HT_iff)
open TDLean.Spectral.GammaWeierstrass (wq Wprod Winf Pval Wprod_cv Pval_eq_inv_Gamma)
open TDLean.Spectral.EulerMascheroni (gamma gseq gamma_is_limit
  gamma_eq_eulerMascheroniConstant)
open TDLean.Spectral.HarmonicSum (Harm Harm_rec)

/-! ## Small helpers -/

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : cmodC1. -/
theorem cmodC1 : ‖(1 : ℂ)‖ = 1 := norm_one

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : cmodC0. -/
theorem cmodC0 : ‖(0 : ℂ)‖ = 0 := norm_zero

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : cmodInv. (The hypothesis is not needed.) -/
theorem cmodInv (c : ℂ) (_hc : c ≠ 0) : ‖c⁻¹‖ = ‖c‖⁻¹ := norm_inv c

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : rtocOpp. -/
theorem rtocOpp (r : ℝ) : -(r : ℂ) = ((-r : ℝ) : ℂ) := (Complex.ofReal_neg r).symm

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : cinvRtoC. (The hypothesis is not needed.) -/
theorem cinvRtoC (r : ℝ) (_hr : r ≠ 0) : (r : ℂ)⁻¹ = ((r⁻¹ : ℝ) : ℂ) :=
  (Complex.ofReal_inv r).symm

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : sumR0_le. -/
theorem sumR0_le (A B : ℕ → ℝ) (N : ℕ) (H : ∀ i, A i ≤ B i) :
    ∑ i ∈ range (N + 1), A i ≤ ∑ i ∈ range (N + 1), B i :=
  sum_le_sum fun i _ => H i

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : Snpos'. -/
theorem Snpos' (n : ℕ) : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : invsq_aux.
`∑_{k ≤ N} 1/k² ≤ 2 − 1/N` for `N ≥ 1` (the `k = 0` term is `1/0 = 0`). -/
theorem invsq_aux (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ range (N + 1), ((k : ℝ) ^ 2)⁻¹ ≤ 2 - (N : ℝ)⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [sum_range_succ]
  | succ n hn ih =>
    rw [sum_range_succ]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have key : (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      rw [show (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ = ((n : ℝ) * ((n : ℝ) + 1))⁻¹ by field_simp; ring]
      exact inv_anti₀ (by positivity) (by nlinarith)
    linarith

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : invsq_bound. `∑_{k ≤ N} 1/k² ≤ 2`. -/
theorem invsq_bound (N : ℕ) : ∑ k ∈ range (N + 1), ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases N with _ | N
  · norm_num
  · have := invsq_aux (N + 1) (Nat.le_add_left 1 N)
    have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith

/-! ## The factor `(1 + z/k) e^{−z/k}` -/

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : wcf. `(1 + z/k) e^{−z/k}`, `wcf z 0 = 1`. -/
noncomputable def wcf (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | m + 1 => (1 + z / ((m + 1 : ℕ) : ℂ)) * Complex.exp (-(z / ((m + 1 : ℕ) : ℂ)))

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : wcf_RtoC. -/
theorem wcf_RtoC (s : ℝ) (k : ℕ) : wcf (s : ℂ) k = (wq s k : ℂ) := by
  rcases k with _ | m
  · simp [wcf, wq]
  · simp only [wcf, wq]; push_cast; rfl

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : Kz. `|z|² (1 + 3(1 + |z|) e^{|z|})`. -/
noncomputable def Kz (z : ℂ) : ℝ := ‖z‖ ^ 2 * (1 + 3 * (1 + ‖z‖) * Real.exp ‖z‖)

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : Kz_nonneg. -/
theorem Kz_nonneg (z : ℂ) : 0 ≤ Kz z := by unfold Kz; positivity

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : wcf_dev_le. `|wcf z k − 1| ≤ Kz z / k²`. -/
theorem wcf_dev_le (z : ℂ) (k : ℕ) : dev (wcf z) k ≤ Kz z * ((k : ℝ) ^ 2)⁻¹ := by
  rcases k with _ | m
  · simp [dev, wcf]
  · change ‖wcf z (m + 1) - 1‖ ≤ _
    have hn : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
    set w := z / ((m + 1 : ℕ) : ℂ) with hw_def
    have hw : ‖w‖ = ‖z‖ / ((m + 1 : ℕ) : ℝ) := by rw [hw_def, norm_div, Complex.norm_natCast]
    have hwz : ‖w‖ ≤ ‖z‖ := by rw [hw]; exact div_le_self (norm_nonneg _) hn
    refine (CWeierFactor.weier_dev_le w).trans ?_
    have hF : 1 + 3 * (1 + ‖w‖) * Real.exp ‖w‖ ≤ 1 + 3 * (1 + ‖z‖) * Real.exp ‖z‖ := by
      gcongr
    calc ‖w‖ ^ 2 * (1 + 3 * (1 + ‖w‖) * Real.exp ‖w‖)
        ≤ ‖w‖ ^ 2 * (1 + 3 * (1 + ‖z‖) * Real.exp ‖z‖) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = Kz z * ((((m + 1 : ℕ) : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [Kz, hw, div_pow, div_eq_mul_inv]; ring

/-! ## Summability and the infinite product -/

/-- `∑ |wcf z k − 1|` converges (`HasSum` form). -/
theorem devsum_summable (z : ℂ) : Summable (dev (wcf z)) :=
  Summable.of_nonneg_of_le (dev_nonneg _) (wcf_dev_le z)
    ((Real.summable_nat_pow_inv.2 one_lt_two).mul_left (Kz z))

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : devsum_cv.
The partial sums `∑_{k ≤ N} |wcf z k − 1|` converge. -/
theorem devsum_cv (z : ℂ) :
    ∃ T, Tendsto (fun N => ∑ i ∈ range (N + 1), dev (wcf z) i) atTop (𝓝 T) :=
  ⟨_, (HT_iff _ _).2 (devsum_summable z).hasSum⟩

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : Wc.
`∏_{k ≥ 1} (1 + z/k) e^{−z/k}` (mathlib's `tprod`; the factor `k = 0` is `1`). -/
noncomputable def Wc (z : ℂ) : ℂ := ∏' k, wcf z k

/-- The product converges unconditionally to `Wc z` (`HasProd`). -/
theorem Wc_hasProd (z : ℂ) : HasProd (wcf z) (Wc z) := by
  obtain ⟨P, hP⟩ := Pprod_hasProd (wcf z) _ (devsum_summable z).hasSum
  exact hP.multipliable.hasProd

/-- The partial products `Pprod (wcf z) N = ∏_{k ≤ N} wcf z k` tend to `Wc z`. -/
theorem Wc_tendsto (z : ℂ) : Tendsto (Pprod (wcf z)) atTop (𝓝 (Wc z)) :=
  (tendsto_add_atTop_iff_nat 1).2 (Wc_hasProd z).tendsto_prod_nat

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : Wc_spec. -/
theorem Wc_spec (z : ℂ) : CSeries.CUn_cv (Pprod (wcf z)) (Wc z) :=
  (CSeries.CUn_cv_iff _ _).2 (Wc_tendsto z)

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : Pc. `z e^{γ z} Wc z`. -/
noncomputable def Pc (z : ℂ) : ℂ := z * Complex.exp ((gamma : ℂ) * z) * Wc z

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : Pprod_wcf_RtoC. -/
theorem Pprod_wcf_RtoC (s : ℝ) (N : ℕ) : Pprod (wcf (s : ℂ)) N = (Wprod s N : ℂ) := by
  induction N with
  | zero => simp [Pprod, wcf, Wprod]
  | succ N ih => rw [Pprod_S, ih, wcf_RtoC, Wprod]; push_cast; rfl

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : Wc_RtoC. `Wc s = e^{Winf s}` for `s > 0`. -/
theorem Wc_RtoC (s : ℝ) (Hs : 0 < s) : Wc (s : ℂ) = (Real.exp (Winf s) : ℂ) := by
  refine tendsto_nhds_unique (Wc_tendsto (s : ℂ)) ?_
  exact ((Complex.continuous_ofReal.tendsto _).comp (Wprod_cv Hs)).congr fun N =>
    (Pprod_wcf_RtoC s N).symm

/-- ORACLE: spectral-theory/GammaCWeierstrass.v : Pc_agree. `Pc s = Pval s` for `s > 0`. -/
theorem Pc_agree (s : ℝ) (Hs : 0 < s) : Pc (s : ℂ) = (Pval s : ℂ) := by
  rw [Pc, Wc_RtoC s Hs, Pval, mul_comm (gamma : ℂ)]
  push_cast; ring

/-! ## Beyond Rocq: the complex Weierstrass product `Pc = 1/Γ` -/

/-- `Pprod (wcf z) N = ∏_{k < N} (1 + z/(k+1)) e^{−z/(k+1)}` (a `Finset` product). -/
theorem Pprod_wcf_eq_prod (z : ℂ) (N : ℕ) :
    Pprod (wcf z) N =
      ∏ k ∈ range N, (1 + z / ((k : ℂ) + 1)) * Complex.exp (-(z / ((k : ℂ) + 1))) := by
  rw [Pprod, prod_range_succ']
  simp [wcf]

/-- `∑_{k < n} 1/(k+1) = H_n`. -/
theorem sum_inv_eq_Harm (n : ℕ) : ∑ k ∈ range n, (((k : ℂ) + 1))⁻¹ = ((Harm n : ℝ) : ℂ) := by
  induction n with
  | zero => simp [HarmonicSum.Harm_eq_harmonic]
  | succ n ih => rw [sum_range_succ, ih, Harm_rec]; push_cast; ring

/-- `1/GammaSeq z n = z e^{z(H_n − log n)} ∏_{k ≤ n} wcf z k` for `n ≥ 1` (mathlib's Gauss
sequence `Complex.GammaSeq`). -/
theorem inv_GammaSeq_eq (z : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    (Complex.GammaSeq z n)⁻¹ = z * Complex.exp ((gseq n : ℂ) * z) * Pprod (wcf z) n := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  set P := ∏ k ∈ range n, (1 + z / ((k : ℂ) + 1)) with hP
  -- the Pochhammer product
  have hpoch : ∏ j ∈ range (n + 1), (z + j) = z * ((n.factorial : ℕ) : ℂ) * P := by
    rw [prod_range_succ', ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, hP,
      mul_assoc, ← prod_mul_distrib]
    simp only [Nat.cast_zero, add_zero, mul_comm z]
    congr 1
    refine prod_congr rfl fun k _ => ?_
    have : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    push_cast; field_simp; ring
  -- the exponential product
  have hexp : Pprod (wcf z) n = P * Complex.exp (-(z * ((Harm n : ℝ) : ℂ))) := by
    rw [Pprod_wcf_eq_prod, prod_mul_distrib, hP, ← Complex.exp_sum, ← sum_inv_eq_Harm,
      mul_sum, ← Finset.sum_neg_distrib]
    rfl
  -- `n^z = e^{(log n) z}`
  have hpow : (n : ℂ) ^ z = Complex.exp (((Real.log n : ℝ) : ℂ) * z) := by
    rw [Complex.cpow_def_of_ne_zero hn0, Complex.ofReal_log (Nat.cast_nonneg n)]
    rfl
  rw [Complex.GammaSeq, inv_div, hpoch, hexp, hpow, gseq]
  have hE : Complex.exp (((Harm n - Real.log n : ℝ) : ℂ) * z) *
      Complex.exp (-(z * ((Harm n : ℝ) : ℂ))) =
      (Complex.exp (((Real.log n : ℝ) : ℂ) * z))⁻¹ := by
    rw [← Complex.exp_add, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hne := Complex.exp_ne_zero (((Real.log n : ℝ) : ℂ) * z)
  calc z * ((n.factorial : ℕ) : ℂ) * P /
        (Complex.exp (((Real.log n : ℝ) : ℂ) * z) * ((n.factorial : ℕ) : ℂ))
      = z * P * (Complex.exp (((Real.log n : ℝ) : ℂ) * z))⁻¹ := by
        field_simp
    _ = _ := by rw [← hE]; ring

/-- **The complex Weierstrass product.** `Pc z = 1/Γ(z)` for every `z ∈ ℂ` (mathlib's
`Complex.Gamma`; at the poles `z = −m` both sides are `0`). -/
theorem Pc_eq_inv_Gamma (z : ℂ) : Pc z = (Complex.Gamma z)⁻¹ := by
  have hg : Tendsto (fun n : ℕ => gseq n) atTop (𝓝 gamma) :=
    (tendsto_add_atTop_iff_nat 1).1 gamma_is_limit
  have hlim : Tendsto (fun n => z * Complex.exp ((gseq n : ℂ) * z) * Pprod (wcf z) n)
      atTop (𝓝 (Pc z)) := by
    have hc : Tendsto (fun n : ℕ => ((gseq n : ℝ) : ℂ)) atTop (𝓝 (gamma : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hg
    exact (((Complex.continuous_exp.tendsto _).comp (hc.mul_const z)).const_mul z).mul
      (Wc_tendsto z)
  have hinv : Tendsto (fun n => (Complex.GammaSeq z n)⁻¹) atTop (𝓝 (Complex.Gamma z)⁻¹) := by
    by_cases h : Complex.Gamma z = 0
    · obtain ⟨m, rfl⟩ := (Complex.Gamma_eq_zero_iff _).1 h
      rw [h, inv_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [Complex.GammaSeq, prod_eq_zero (i := m) (mem_range.2 (by omega)) (by ring),
        div_zero, inv_zero]
    · exact (Complex.GammaSeq_tendsto_Gamma z).inv₀ h
  refine tendsto_nhds_unique hlim (hinv.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact inv_GammaSeq_eq z n hn

/-- `Γ(z) · Pc z = 1` away from the poles `0, −1, −2, …`. -/
theorem Gamma_mul_Pc (z : ℂ) (hz : Complex.Gamma z ≠ 0) : Complex.Gamma z * Pc z = 1 := by
  rw [Pc_eq_inv_Gamma, mul_inv_cancel₀ hz]

/-- **`GammaC z · Pc z = 1` on `Re z > 0`**, the identity the Rocq file is the anchor for. -/
theorem GammaC_mul_Pc (z : ℂ) (Hz : 0 < z.re) : GammaC.GammaC z * Pc z = 1 := by
  rw [GammaC.GammaC_eq_Gamma z Hz]
  exact Gamma_mul_Pc z (Complex.Gamma_ne_zero_of_re_pos Hz)

/-- `Pc` is entire. -/
theorem differentiable_Pc : Differentiable ℂ Pc := by
  have : Pc = fun z => (Complex.Gamma z)⁻¹ := funext Pc_eq_inv_Gamma
  rw [this]; exact Complex.differentiable_one_div_Gamma

/-- The zeros of `Pc` are exactly `0, −1, −2, …`. -/
theorem Pc_eq_zero_iff (z : ℂ) : Pc z = 0 ↔ ∃ m : ℕ, z = -m := by
  rw [Pc_eq_inv_Gamma, inv_eq_zero, Complex.Gamma_eq_zero_iff]

/-- The complex Weierstrass product in mathlib's language:
`z e^{γ z} ∏_{k=1}^N (1 + z/k) e^{−z/k} → 1/Γ(z)` for every `z ∈ ℂ`. -/
theorem weierstrass_tendsto_complex (z : ℂ) :
    Tendsto (fun N => z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z) *
      ∏ k ∈ range N, (1 + z / ((k : ℂ) + 1)) * Complex.exp (-(z / ((k : ℂ) + 1))))
      atTop (𝓝 (Complex.Gamma z)⁻¹) := by
  rw [← Pc_eq_inv_Gamma, Pc, ← gamma_eq_eulerMascheroniConstant]
  exact ((Wc_tendsto z).const_mul _).congr fun N => by rw [Pprod_wcf_eq_prod]

/-- The real case (`GammaWeierstrass.Pval_eq_inv_Gamma`) is the restriction of
`Pc_eq_inv_Gamma`. -/
theorem Pc_agree_inv_Gamma (s : ℝ) (Hs : 0 < s) : Pc (s : ℂ) = ((Real.Gamma s)⁻¹ : ℝ) := by
  rw [Pc_agree s Hs, Pval_eq_inv_Gamma Hs]

end TDLean.Spectral.GammaCWeierstrass
