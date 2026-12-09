/-
  TDLean.Audit.RVZT1b3 -- **route T, T1b: the bridge from `IsEcal` (M1) to the hexagonal `ζ`** (Classical, Audit only).

  `BSDRVZ1.IsEcal Q a b E` describes `E = 𝓔(z_{ab})` constructively: a cotangent `C` with `C sin πz = π cos πz`
  and the Lambert partial sums `qPart`. Through `toC : Cx → ℂ`:

  * `toC_sinC`, `toC_cosC`, `toReal_pi_t1b`, `toC_c2pi`, `toC_Wc` (`Wc ↦ ω = e^{2πi/3}`), `toC_zAB`
    (`z_{ab} ↦ ā/Q + (b̄/Q) ω`), `toC_qPart` (`qPart z M ↦ Σ_{m < M} q^{m+1} Σ_{d | m+1} sin 2πdz`);
  * **`toC_isEcal`**: for `0 < Q`, `b < Q` and `IsEcal Q a b E`,
    `toC E = ζ_O(z) − (2π/√3) conj z` with `z = toC (zAB Q a b)` (`ζ_O = hexPair.weierstrassZeta`);
  * `isEcal_notMem`: such a `z` is never a lattice point.
-/
import TDLean.Audit.RVZT1b2
import TDLean.Audit.BridgeCxExp
import TDLean.Millennium.BSDRVZ1

open Filter Topology ComplexConjugate Complex PeriodPair
open TDLean.Constructive TDLean.Audit.BridgeCx
open TDLean.Millennium.BSD.RVZ TDLean.Millennium.BSD.SX.CS

noncomputable section

namespace TDLean.Audit.RVZT1b

set_option linter.style.longLine false

/-! ## 1. Constants, `sin`, `cos`, `π` -/

lemma qR_zero_t1b : qR (0 : Q) = 0 := by show ((0 : Int) : ℝ) / ((1 : Nat) : ℝ) = 0; simp
lemma qR_one_t1b : qR (1 : Q) = 1 := by show ((1 : Int) : ℝ) / ((1 : Nat) : ℝ) = 1; simp
lemma qR_two_t1b : qR (2 : Q) = 2 := by show ((2 : Int) : ℝ) / ((1 : Nat) : ℝ) = 2; simp
lemma qR_qhalf : qR qhalf = 1 / 2 := by show ((1 : Int) : ℝ) / ((2 : Nat) : ℝ) = 1 / 2; simp
lemma qR_qmhalf : qR qmhalf = -1 / 2 := by show ((-1 : Int) : ℝ) / ((2 : Nat) : ℝ) = -1 / 2; simp

lemma toC_ofQ (q : Q) : toC (Cx.ofR (R.ofQ q)) = (qR q : ℂ) := by rw [toC_ofR, toReal_ofQ]

lemma toC_I_t1b : toC Cx.I = I := by
  show (⟨toReal (R.ofQ 0), toReal (R.ofQ 1)⟩ : ℂ) = I
  rw [toReal_ofQ, toReal_ofQ, qR_zero_t1b, qR_one_t1b]
  rfl

lemma toC_half : toC Cx.half = 1 / 2 := by
  rw [Cx.half, toC_ofQ, qR_qhalf]; push_cast; ring

lemma toC_mhalfI : toC Cx.mhalfI = -I / 2 := by
  show (⟨toReal (R.ofQ 0), toReal (R.ofQ qmhalf)⟩ : ℂ) = -I / 2
  rw [toReal_ofQ, toReal_ofQ, qR_zero_t1b, qR_qmhalf]
  apply Complex.ext <;> simp

lemma toC_cosC (z : Cx) : toC (Cx.cos z) = Complex.cos (toC z) := by
  simp only [Cx.cos, toC_mul, toC_add, toC_exp, toC_neg, toC_I_t1b, toC_half, Complex.cos]
  ring_nf

lemma toC_sinC (z : Cx) : toC (Cx.sin z) = Complex.sin (toC z) := by
  simp only [Cx.sin, toC_mul, toC_add, toC_exp, toC_neg, toC_I_t1b, toC_mhalfI, Complex.sin]
  ring_nf

lemma toReal_cos_t1b (x : R) : toReal (R.cos x) = Real.cos (toReal x) := by
  have h := toC_respects (Cx.exp_I_ofR x)
  rw [toC_exp, toC_mul, toC_I_t1b, toC_ofR] at h
  have := congrArg Complex.re h
  rw [mul_comm, Complex.exp_ofReal_mul_I_re] at this
  exact this.symm

lemma toReal_piHalf_t1b : toReal R.piHalf = Real.pi / 2 := by
  have hc := eqv_iff.1 R.cos_piHalf
  rw [toReal_cos_t1b, toReal_ofQ, qR_zero_t1b] at hc
  have h1 := le_iff.1 R.one_le_piHalf
  rw [toReal_ofQ, qR_one_t1b] at h1
  have h2 := le_iff.1 R.piHalf_le_two
  rw [toReal_ofQ, qR_two_t1b] at h2
  exact Real.injOn_cos ⟨by linarith, by linarith [Real.two_le_pi]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (hc.trans Real.cos_pi_div_two.symm)

/-- The tower's `π` is `Real.pi`. -/
lemma toReal_pi_t1b : toReal R.pi = Real.pi := by
  show toReal (R.piHalf + R.piHalf) = _
  rw [toReal_add, toReal_piHalf_t1b]; ring

lemma toC_piC : toC piC = (Real.pi : ℂ) := by rw [toC_ofR, toReal_pi_t1b]

lemma toC_c2pi : toC Cx.c2pi = 2 * Real.pi * I := by
  show (⟨toReal (R.ofQ 0), toReal (R.ofQ 2 * R.pi)⟩ : ℂ) = _
  rw [toReal_ofQ, toReal_mul, toReal_ofQ, qR_zero_t1b, qR_two_t1b, toReal_pi_t1b]
  apply Complex.ext <;> simp

/-- `Wc ↦ ω = e^{2πi/3}`. -/
lemma toC_Wc : toC Wc = omegaHex := by
  show toC (Cx.exp (Cx.c2pi * Cx.ofR (R.ofQ (mq 1 * Constructive.Q.invSucc 2)))) = _
  rw [toC_exp, toC_mul, toC_c2pi, toC_ofQ, qR_mul, qR_mq, qR_invSucc]
  have e : 2 * (Real.pi : ℂ) * I * (((((1 : ℕ) : ℝ) * (1 / (((2 : ℕ) : ℝ) + 1)) : ℝ)) : ℂ) =
      ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [omegaHex]; ring

/-! ## 2. The point `z_{ab}` -/

lemma qR_qOver {P : ℕ} (hP : 0 < P) (x : ℤ) : qR (qOver P x) = (x : ℝ) / P := by
  obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  rw [qOver, qR_mul, qR_ofInt, qR_invSucc, Nat.add_sub_cancel]
  push_cast; ring

/-- `z_{ab} ↦ ā/Q + (b̄/Q) ω`. -/
lemma toC_zAB {Q : ℕ} (hQ : 0 < Q) (a b : ℕ) :
    toC (zAB Q a b) = (((repZ Q a : ℝ) / Q : ℝ) : ℂ) + (((repZ Q b : ℝ) / Q : ℝ) : ℂ) * omegaHex := by
  rw [zAB, toC_add, toC_mul, toC_ofQ, toC_ofQ, qR_qOver hQ, qR_qOver hQ, toC_Wc]

lemma abs_repZ_lt {Q b : ℕ} (hb : b < Q) : |(repZ Q b : ℝ)| < Q := by
  have h : |repZ Q b| < (Q : ℤ) := by
    unfold repZ
    split_ifs with h
    · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hb
    · rw [abs_of_neg (by omega)]; omega
  exact_mod_cast h

lemma im_toC_zAB {Q : ℕ} (hQ : 0 < Q) (a b : ℕ) :
    (toC (zAB Q a b)).im = (repZ Q b : ℝ) / Q * (Real.sqrt 3 / 2) := by
  rw [toC_zAB hQ]
  simp [omegaHex_im]

lemma abs_im_toC_zAB {Q : ℕ} (hQ : 0 < Q) (a : ℕ) {b : ℕ} (hb : b < Q) :
    |(toC (zAB Q a b)).im| < Real.sqrt 3 / 2 := by
  rw [im_toC_zAB hQ, abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < Q by exact_mod_cast hQ),
    abs_of_pos (show (0 : ℝ) < Real.sqrt 3 / 2 by positivity)]
  have h1 : |(repZ Q b : ℝ)| / Q < 1 := by
    rw [div_lt_one (by exact_mod_cast hQ)]; exact abs_repZ_lt hb
  have h2 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  nlinarith

/-! ## 3. The Lambert partial sums -/

lemma toC_esum (f : ℕ → Cx) : ∀ n, toC (Cx.esum f n) = ∑ i ∈ Finset.range n, toC (f i)
  | 0 => by rw [Finset.sum_range_zero]; exact toC_zero
  | n + 1 => by
    show toC (Cx.esum f n + f n) = _
    rw [toC_add, toC_esum f n, Finset.sum_range_succ]

lemma toC_sinDiv (w : Cx) (m : ℕ) :
    toC (sinDiv w m) = ∑ d ∈ Finset.range (m + 1), if (m + 1) % (d + 1) = 0 then sinN (toC w) (d + 1) else 0 := by
  rw [sinDiv, toC_esum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [apply_ite toC, toC_zero]
  congr 1
  rw [toC_sinC, toC_mul, toC_ofR, toReal_mul, toReal_mul, toReal_ofQ, toReal_ofQ, qR_mq, qR_mq,
    toReal_pi_t1b, sinN]
  push_cast; ring_nf

/-- `qPart z M ↦ Σ_{m < M} q^{m+1} Σ_{d | m+1} sin 2πdz`. -/
lemma toC_qPart (w : Cx) (M : ℕ) : toC (qPart w M) = ∑ m ∈ Finset.range M, lamT (toC w) m := by
  rw [qPart, toC_esum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [toC_mul, toC_sinDiv, toC_exp, toC_mul, toC_mul, toC_c2pi, toC_Wc, toC_ofQ, qR_mq, lamT, qH,
    ← Complex.exp_nat_mul]
  congr 2
  push_cast; ring

/-! ## 4. The bridge -/

lemma int_mem_lattice (j : ℤ) : (j : ℂ) ∈ hexPair.lattice := by
  have := lpt_mem 0 j
  simpa [lpt] using this

/-- In the strip `|Im z| < √3/2`, the lattice points are the integers. -/
lemma int_of_mem_strip {z : ℂ} (hz : z ∈ hexPair.lattice) (hy : |z.im| < Real.sqrt 3 / 2) :
    ∃ j : ℤ, z = j := by
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp hz
  simp only [hexPair_ω₁, hexPair_ω₂, mul_one] at hmn
  have him : z.im = n * (Real.sqrt 3 / 2) := by
    rw [← hmn]; simp [omegaHex_im]
  have h3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hn : n = 0 := by
    rw [him, abs_mul, abs_of_pos h3] at hy
    have : |(n : ℝ)| < 1 := by nlinarith
    have : |n| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.1 this
  subst hn
  exact ⟨m, by rw [← hmn]; simp⟩

lemma sin_pi_ne_zero_of_cot {z c : ℂ} (h : c * Complex.sin (Real.pi * z) = Real.pi * Complex.cos (Real.pi * z)) :
    Complex.sin (Real.pi * z) ≠ 0 := by
  intro hs
  rw [hs, mul_zero] at h
  have hc : Complex.cos (Real.pi * z) = 0 := by
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact absurd h' (by exact_mod_cast Real.pi_pos.ne')
    · exact h'
  have := Complex.sin_sq_add_cos_sq (Real.pi * z)
  rw [hs, hc] at this
  norm_num at this

/-- **`IsEcal` points are not lattice points.** -/
lemma isEcal_notMem {Q a b : ℕ} {E : Cx} (hQ : 0 < Q) (hb : b < Q) (h : IsEcal Q a b E) :
    toC (zAB Q a b) ∉ hexPair.lattice := by
  obtain ⟨C, hC, -⟩ := h
  have hC' := toC_respects hC
  rw [toC_mul, toC_mul, toC_sinC, toC_cosC, toC_mul, toC_piC] at hC'
  have hs := sin_pi_ne_zero_of_cot hC'
  intro hmem
  obtain ⟨j, hj⟩ := int_of_mem_strip hmem (abs_im_toC_zAB hQ a hb)
  apply hs
  rw [hj, mul_comm]
  exact Complex.sin_int_mul_pi j

/-- **The bridge to M1**: an `IsEcal` value is `ζ_O(z) − (2π/√3) conj z` at `z = z_{ab}`. -/
theorem toC_isEcal {Q a b : ℕ} {E : Cx} (hQ : 0 < Q) (hb : b < Q) (h : IsEcal Q a b E) :
    toC E = hexPair.weierstrassZeta (toC (zAB Q a b)) -
      ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) * conj (toC (zAB Q a b)) := by
  have hz := isEcal_notMem hQ hb h
  have hy := abs_im_toC_zAB hQ a hb
  obtain ⟨C, hC, hlim⟩ := h
  set z := toC (zAB Q a b) with hzdef
  have hC' := toC_respects hC
  rw [toC_mul, toC_mul, toC_sinC, toC_cosC, toC_mul, toC_piC] at hC'
  have hs := sin_pi_ne_zero_of_cot hC'
  have hCv : toC C = hcot z := by
    rw [hcot, Complex.cot_eq_cos_div_sin, hzdef, mul_div_assoc', eq_div_iff hs]
    exact hC'
  -- the partial sums
  set s : ℕ → Cx := fun M => Cx.c2pi * Cx.ofR (R.ofQ (qOver Q (repZ Q b))) + C +
    Cx.ofR (R.ofQ (mq 4) * R.pi) * qPart (zAB Q a b) M with hsdef
  have hts : Tendsto (fun M => toC (s M)) atTop (𝓝 (toC E)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨M0, hM0⟩ := hlim k
    refine ⟨M0, fun M hM => ?_⟩
    have b := norm_le_of_tower (hM0 M hM)
    rw [toC_sub, qR_invSucc] at b
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt b hk
  have hval : ∀ M, toC (s M) = 2 * Real.pi * I * (((repZ Q b : ℝ) / Q : ℝ) : ℂ) + hcot z +
      4 * Real.pi * ∑ m ∈ Finset.range M, lamT z m := fun M => by
    simp only [hsdef]
    rw [toC_add, toC_add, toC_mul, toC_mul, toC_c2pi, toC_ofQ, qR_qOver hQ, hCv, toC_ofR, toReal_mul,
      toReal_ofQ, qR_mq, toReal_pi_t1b, toC_qPart]
    push_cast; ring
  have hL := (hasSum_lambert hy hz).tendsto_sum_nat
  have ht2 : Tendsto (fun M => toC (s M)) atTop
      (𝓝 (2 * Real.pi * I * (((repZ Q b : ℝ) / Q : ℝ) : ℂ) + hcot z +
        4 * Real.pi * ((hexPair.weierstrassZeta z - (2 * Real.pi / Real.sqrt 3 : ℝ) * z -
          Real.pi * Complex.cot (Real.pi * z)) / (4 * Real.pi)))) := by
    simp only [hval]
    exact (tendsto_const_nhds.add (hL.const_mul _))
  rw [tendsto_nhds_unique hts ht2]
  -- algebra: (2π/√3)(z − z̄) = 2πi b̄/Q
  have hconj : z - conj z = (((repZ Q b : ℝ) / Q : ℝ) : ℂ) * (Real.sqrt 3 : ℂ) * I := by
    rw [Complex.sub_conj, hzdef, im_toC_zAB hQ]
    push_cast; ring
  have hpi : (4 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (4 * Real.pi : ℝ) ≠ 0)
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
  have hc : (((2 * Real.pi / Real.sqrt 3 : ℝ)) : ℂ) * (Real.sqrt 3 : ℂ) = 2 * Real.pi := by
    push_cast; field_simp
  rw [← hcot, mul_div_cancel₀ _ hpi]
  linear_combination (-(((2 * Real.pi / Real.sqrt 3 : ℝ)) : ℂ)) * hconj +
    (-((((repZ Q b : ℝ) / Q : ℝ) : ℂ) * I)) * hc

/-- The real part, as `T1aAgg` uses it: `toReal (Re E) = Re (ζ_O(z) − (2π/√3) conj z)`. -/
theorem toReal_re_isEcal {Q a b : ℕ} {E : Cx} (hQ : 0 < Q) (hb : b < Q) (h : IsEcal Q a b E) :
    toReal E.re = (hexPair.weierstrassZeta (toC (zAB Q a b)) -
      ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) * conj (toC (zAB Q a b))).re := by
  rw [← toC_isEcal hQ hb h]; rfl

end TDLean.Audit.RVZT1b
