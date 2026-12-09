/-
  TDLean.Audit.RVZT1b2 -- **route T, T1b: the `q`-series of `ζ` for the hexagonal lattice** (Classical, Audit only).

  On the strip `|Im z| < √3/2`, with `q = e^{2πiω}` (`|q| = e^{−π√3}`) and `η(1) = 2π/√3` (`RVZT1b1`):

  * `hasSum_Xk_succ`: `h(z + kω) + h(z − kω) = 4π Σ_{j ≥ 1} q^{kj} sin 2πjz` (`k ≥ 1`);
  * `summable_Dq`: the double family `q^{kj} sin 2πjz` (`k, j ≥ 1`) is summable;
  * **`zeta_hex_qseries`**: `ζ(z) = (2π/√3) z + π cot πz + 4π Σ_{n ≥ 1} qⁿ/(1 − qⁿ) sin 2πnz` for `z ∉ O`;
  * **`hasSum_lambert`**: the Lambert form used by `IsEcal`,
    `Σ_{m ≥ 1} q^m Σ_{d | m} sin 2πdz = (ζ(z) − (2π/√3) z − π cot πz)/(4π)`, with the divisor sum written as
    `Σ_{d < m} [m mod (d + 1) = 0] sin 2π(d + 1)z` (as in `BSDRVZ1.sinDiv`).
-/
import TDLean.Audit.RVZT1b1
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

open Filter Topology Set ComplexConjugate Complex PeriodPair

noncomputable section

namespace TDLean.Audit.RVZT1b

set_option linter.style.longLine false

/-- `sin 2πnz`. -/
def sinN (z : ℂ) (n : ℕ) : ℂ := Complex.sin (2 * Real.pi * n * z)

lemma norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2; simp [le_abs_self]
  have h2 : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2; simp [neg_le_abs]
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have := norm_sub_le (Complex.exp (-w * I)) (Complex.exp (w * I))
  linarith

section strip

variable {z : ℂ} (hy : |z.im| < Real.sqrt 3 / 2)
include hy

lemma normE_mul_q_lt : ‖Complex.exp (2 * Real.pi * I * z)‖ * ‖qH‖ < 1 := by
  rw [Complex.norm_exp, norm_qH, ← Real.exp_add, Real.exp_lt_one_iff]
  have : (2 * (Real.pi : ℂ) * I * z).re = -(2 * Real.pi * z.im) := by simp
  rw [this]
  have := neg_abs_le z.im
  nlinarith [Real.pi_pos]

lemma normE'_mul_q_lt : ‖Complex.exp (-(2 * Real.pi * I * z))‖ * ‖qH‖ < 1 := by
  rw [Complex.norm_exp, norm_qH, ← Real.exp_add, Real.exp_lt_one_iff]
  have : (-(2 * (Real.pi : ℂ) * I * z)).re = 2 * Real.pi * z.im := by simp
  rw [this]
  have := le_abs_self z.im
  nlinarith [Real.pi_pos]

omit hy in
lemma norm_mul_qpow_lt {E : ℂ} (hE : ‖E‖ * ‖qH‖ < 1) (k : ℕ) : ‖E * qH ^ (k + 1)‖ < 1 := by
  rw [norm_mul, norm_pow]
  have : ‖qH‖ ^ (k + 1) ≤ ‖qH‖ := pow_le_of_le_one (norm_nonneg _) norm_qH_lt_one.le (by omega)
  calc ‖E‖ * ‖qH‖ ^ (k + 1) ≤ ‖E‖ * ‖qH‖ := by gcongr
    _ < 1 := hE

omit hy in
lemma hasSum_geom_succ {u : ℂ} (hu : ‖u‖ < 1) : HasSum (fun j : ℕ => u ^ (j + 1)) (u / (1 - u)) := by
  have := (hasSum_geometric_of_norm_lt_one hu).mul_left u
  rw [div_eq_mul_inv]
  refine this.congr_fun fun j => ?_
  simp only [pow_succ']

omit hy in
lemma term_eq (z : ℂ) (k j : ℕ) :
    2 * Real.pi * I * ((Complex.exp (-(2 * Real.pi * I * z)) * qH ^ (k + 1)) ^ (j + 1) -
      (Complex.exp (2 * Real.pi * I * z) * qH ^ (k + 1)) ^ (j + 1)) =
    4 * Real.pi * (qH ^ ((k + 1) * (j + 1)) * sinN z (j + 1)) := by
  rw [sinN, Complex.sin, mul_pow, mul_pow, ← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- `X_{k+1}(z) = 4π Σ_{j ≥ 0} q^{(k+1)(j+1)} sin 2π(j + 1)z`. -/
lemma hasSum_Xk_succ (k : ℕ) :
    HasSum (fun j : ℕ => 4 * Real.pi * (qH ^ ((k + 1) * (j + 1)) * sinN z (j + 1))) (Xk z (k + 1)) := by
  set E := Complex.exp (2 * Real.pi * I * z)
  set E' := Complex.exp (-(2 * Real.pi * I * z))
  have hu := norm_mul_qpow_lt (normE_mul_q_lt hy) k
  have hv := norm_mul_qpow_lt (normE'_mul_q_lt hy) k
  have hX : Xk z (k + 1) = 2 * Real.pi * I * (E' * qH ^ (k + 1) / (1 - E' * qH ^ (k + 1)) -
      E * qH ^ (k + 1) / (1 - E * qH ^ (k + 1))) := by
    have e1 := exp_add_mul_omega z (k + 1)
    have e2 := exp_neg_sub_mul_omega z (k + 1)
    rw [Xk, hcot_eq_u _ (by rw [e1]; exact fun h => by rw [h] at hu; simp at hu),
      hcot_eq_v _ (by rw [e2]; exact fun h => by rw [h] at hv; simp at hv), e1, e2]
    ring
  rw [hX]
  have := ((hasSum_geom_succ hv).sub (hasSum_geom_succ hu)).mul_left (2 * Real.pi * I)
  refine this.congr_fun fun j => ?_
  exact (term_eq z k j).symm

/-- The double family `D(k, j) = q^{(k+1)(j+1)} sin 2π(j + 1)z`. -/
def Dq (z : ℂ) (p : ℕ × ℕ) : ℂ := qH ^ ((p.1 + 1) * (p.2 + 1)) * sinN z (p.2 + 1)

omit hy in
lemma norm_qpow_le (a b : ℕ) : ‖qH‖ ^ ((a + 1) * (b + 1)) ≤ ‖qH‖ ^ a * ‖qH‖ ^ (b + 1) := by
  rw [← pow_add]
  have h : a + (b + 1) ≤ (a + 1) * (b + 1) := by
    rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right a (by omega)) _
  exact pow_le_pow_of_le_one (norm_nonneg _) norm_qH_lt_one.le h

omit hy in
lemma norm_sinN_le (z : ℂ) (b : ℕ) : ‖sinN z (b + 1)‖ ≤ Real.exp (2 * Real.pi * |z.im|) ^ (b + 1) := by
  refine (norm_sin_le_exp _).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  have : (2 * (Real.pi : ℂ) * ((b + 1 : ℕ) : ℂ) * z).im = 2 * Real.pi * ((b : ℝ) + 1) * z.im := by
    simp
  rw [this, abs_mul, abs_of_nonneg (by positivity)]
  push_cast; ring

omit hy in
lemma norm_Dq_le (z : ℂ) (p : ℕ × ℕ) :
    ‖Dq z p‖ ≤ ‖qH‖ ^ p.1 * (‖qH‖ * Real.exp (2 * Real.pi * |z.im|)) ^ (p.2 + 1) := by
  rw [Dq, norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul (norm_qpow_le p.1 p.2) (norm_sinN_le z p.2) (norm_nonneg _) (by positivity)

lemma r_lt_one : ‖qH‖ * Real.exp (2 * Real.pi * |z.im|) < 1 := by
  rw [norm_qH, ← Real.exp_add, Real.exp_lt_one_iff]
  have h := mul_lt_mul_of_pos_left hy Real.two_pi_pos
  have : 2 * Real.pi * (Real.sqrt 3 / 2) = Real.pi * Real.sqrt 3 := by ring
  linarith

lemma summable_Dq : Summable (Dq z) := by
  set r := ‖qH‖ * Real.exp (2 * Real.pi * |z.im|) with hrdef
  have hr : r < 1 := r_lt_one hy
  have hr0 : 0 ≤ r := by positivity
  have g1 : Summable fun k : ℕ => ‖qH‖ ^ k := summable_geometric_of_lt_one (norm_nonneg _) norm_qH_lt_one
  have g2 : Summable fun j : ℕ => r ^ (j + 1) :=
    ((summable_geometric_of_lt_one hr0 hr).mul_left r).congr fun j => (pow_succ' r j).symm
  have hg : Summable fun p : ℕ × ℕ => ‖qH‖ ^ p.1 * r ^ (p.2 + 1) :=
    Summable.mul_of_nonneg (f := fun k : ℕ => ‖qH‖ ^ k) (g := fun j : ℕ => r ^ (j + 1)) g1 g2
      (fun k => pow_nonneg (norm_nonneg _) k) (fun j => pow_nonneg hr0 _)
  exact Summable.of_norm_bounded hg (norm_Dq_le z)

lemma tsum_Xk_eq_Dq : ∑' k : ℕ, Xk z (k + 1) = 4 * Real.pi * ∑' p, Dq z p := by
  have hD := summable_Dq hy
  rw [hD.tsum_prod' hD.prod_factor, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← (hasSum_Xk_succ hy k).tsum_eq, tsum_mul_left]
  rfl

theorem zeta_hex_Dq (hz : z ∉ hexPair.lattice) :
    hexPair.weierstrassZeta z = (2 * Real.pi / Real.sqrt 3 : ℝ) * z + hcot z + 4 * Real.pi * ∑' p, Dq z p := by
  rw [zeta_hex_rowForm hz, tsum_Xk_eq_Dq hy, rowA_eq]

/-- **The `q`-series of `ζ_O`**: `ζ(z) = (2π/√3) z + π cot πz + 4π Σ_{n ≥ 1} qⁿ/(1 − qⁿ) sin 2πnz`. -/
theorem zeta_hex_qseries (hz : z ∉ hexPair.lattice) :
    hexPair.weierstrassZeta z = (2 * Real.pi / Real.sqrt 3 : ℝ) * z + Real.pi * Complex.cot (Real.pi * z) +
      4 * Real.pi * ∑' n : ℕ, qH ^ (n + 1) / (1 - qH ^ (n + 1)) * Complex.sin (2 * Real.pi * (n + 1) * z) := by
  rw [zeta_hex_Dq hy hz, hcot]
  congr 2
  have hD := summable_Dq hy
  rw [hD.tsum_prod, ← Summable.tsum_comm (f := fun k j => Dq z (k, j)) hD]
  refine tsum_congr fun j => ?_
  have hu : ‖qH ^ (j + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) norm_qH_lt_one (by omega)
  have := ((hasSum_geom_succ hu).mul_right (sinN z (j + 1))).tsum_eq
  rw [show Complex.sin (2 * Real.pi * ((j : ℂ) + 1) * z) = sinN z (j + 1) by simp [sinN], ← this]
  refine tsum_congr fun k => ?_
  simp only [Dq, sinN, ← pow_mul]
  push_cast
  ring_nf

/-! ## The Lambert form -/

/-- The Lambert term `q^{m+1} Σ_{d | m+1} sin 2πdz`, divisor sum written as in `BSDRVZ1.sinDiv`. -/
def lamT (z : ℂ) (m : ℕ) : ℂ :=
  qH ^ (m + 1) * ∑ d ∈ Finset.range (m + 1), if (m + 1) % (d + 1) = 0 then sinN z (d + 1) else 0

omit hy in
lemma sum_divisors_eq_range (n : ℕ) (g : ℕ → ℂ) :
    ∑ i ∈ n.divisors, g i = ∑ d ∈ Finset.range n, if n % (d + 1) = 0 then g (d + 1) else 0 := by
  rw [Nat.divisors, Finset.sum_filter, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [add_comm 1 d]
  simp only [Nat.dvd_iff_mod_eq_zero]

/-- `(a, b) ↦ (b − 1, a − 1)`. -/
def eP : ℕ+ × ℕ+ ≃ ℕ × ℕ := (Equiv.prodComm ℕ+ ℕ+).trans (Equiv.pnatEquivNat.prodCongr Equiv.pnatEquivNat)

omit hy in
lemma fiber_eq (z : ℂ) (n : ℕ+) :
    ∑ c : (n : ℕ).divisorsAntidiagonal, Dq z (eP (sigmaAntidiagonalEquivProd ⟨n, c⟩)) =
      qH ^ (n : ℕ) * ∑ i ∈ (n : ℕ).divisors, sinN z i := by
  have h : ∀ c : (n : ℕ).divisorsAntidiagonal,
      Dq z (eP (sigmaAntidiagonalEquivProd ⟨n, c⟩)) = qH ^ (c.1.2 * c.1.1) * sinN z c.1.1 := fun c => by
    have hc := Nat.mem_divisorsAntidiagonal.1 c.2
    have h1 : 1 ≤ c.1.1 := Nat.pos_of_ne_zero fun h0 => hc.2 (by rw [← hc.1, h0, zero_mul])
    have h2 : 1 ≤ c.1.2 := Nat.pos_of_ne_zero fun h0 => hc.2 (by rw [← hc.1, h0, mul_zero])
    simp [Dq, eP, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, Equiv.pnatEquivNat_apply,
      Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
  rw [Finset.sum_congr rfl (fun c _ => h c), Finset.univ_eq_attach,
    Finset.sum_attach ((n : ℕ).divisorsAntidiagonal) (fun x => qH ^ (x.2 * x.1) * sinN z x.1),
    Nat.sum_divisorsAntidiagonal (fun a b => qH ^ (b * a) * sinN z a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hi)]

lemma hasSum_lamT_Dq : HasSum (lamT z) (∑' p, Dq z p) := by
  have h1 : HasSum (Dq z ∘ eP) (∑' p, Dq z p) := eP.hasSum_iff.2 (summable_Dq hy).hasSum
  have h2 := sigmaAntidiagonalEquivProd.hasSum_iff.2 h1
  have h3 := h2.sigma (fun n => hasSum_fintype _)
  have h4 := Equiv.pnatEquivNat.symm.hasSum_iff.2 h3
  refine h4.congr_fun fun m => ?_
  simp only [Function.comp_apply]
  rw [fiber_eq, lamT, sum_divisors_eq_range]
  simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Nat.succ_eq_add_one]
  exact congrArg _ (Finset.sum_congr rfl fun d _ => by congr)

/-- **The Lambert form of the `q`-series** (the form of `IsEcal`):
`Σ_{m ≥ 0} q^{m+1} Σ_{d | m+1} sin 2πdz = (ζ(z) − (2π/√3) z − π cot πz)/(4π)`. -/
theorem hasSum_lambert (hz : z ∉ hexPair.lattice) :
    HasSum (lamT z) ((hexPair.weierstrassZeta z - (2 * Real.pi / Real.sqrt 3 : ℝ) * z -
      Real.pi * Complex.cot (Real.pi * z)) / (4 * Real.pi)) := by
  convert hasSum_lamT_Dq hy using 1
  rw [zeta_hex_Dq hy hz, hcot]
  have : (4 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos.ne'; exact_mod_cast (by positivity : (4 * Real.pi : ℝ) ≠ 0)
  field_simp
  ring

end strip

end TDLean.Audit.RVZT1b
