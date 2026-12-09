/-
  TDLean.Audit.RVZT1b1 -- **route T, T1b: the row form of `ζ` for the hexagonal lattice, Legendre's relation,
  and `η(1) = 2π/√3`** (Classical, Audit only).

  For `O = ℤ + ℤω` (`hexPair`), with `h(x) = π cot πx`:

  * `hasSum_rowsum`: summing `ζ`'s defining series row by row (rows `m + nω`, `m ∈ ℤ`), each row is
    `h(z − nω) + H(nω) + z U(nω)` (Mathlib's `cot_series_rep'`), with `H` odd;
  * **`zeta_hex_rowForm`**: there is a constant `A` with
    `ζ(z) = A z + h(z) + Σ_{k ≥ 1} (h(z + kω) + h(z − kω))` for every `z ∉ O`;
  * `rowA_eq_eta_one`: `A = η(1)` (`h` is `1`-periodic);
  * `eta_omega_eq`: `η(ω) = ω η(1) − 2πi` (shifting `z` by `ω` telescopes the rows, and
    `h(z + Nω) → −πi`, `h(z − Nω) → πi`);
  * **`hex_legendre`**: `η(1) ω − η(ω) = 2πi`;
  * **`weierstrassEta_hex_eq`**: `η(l) = (2π/√3) conj l` on `O`, and **`weierstrassEta_hex_one`**: `η(1) = 2π/√3`.

  Numerical check: `scripts/explore/rvz/rvz_t1b_qseries.py`.
-/
import TDLean.Audit.RVZWeier6
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

open Filter Topology Set ComplexConjugate Complex PeriodPair

noncomputable section

namespace TDLean.Audit.RVZT1b

set_option linter.style.longLine false

/-! ## 1. `h(x) = π cot πx` through `e^{2πix}` -/

/-- `h(x) = π cot πx`. -/
def hcot (x : ℂ) : ℂ := (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x)

lemma hcot_eq_u (x : ℂ) (h : Complex.exp (2 * Real.pi * I * x) ≠ 1) :
    hcot x = -((Real.pi : ℂ) * I) * (1 + 2 * (Complex.exp (2 * Real.pi * I * x) /
      (1 - Complex.exp (2 * Real.pi * I * x)))) := by
  rw [hcot, Complex.cot_pi_eq_exp_ratio]
  set e := Complex.exp (2 * Real.pi * I * x)
  have h1 : 1 - e ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma hcot_eq_v (x : ℂ) (h : Complex.exp (-(2 * Real.pi * I * x)) ≠ 1) :
    hcot x = (Real.pi : ℂ) * I * (1 + 2 * (Complex.exp (-(2 * Real.pi * I * x)) /
      (1 - Complex.exp (-(2 * Real.pi * I * x))))) := by
  rw [hcot, Complex.cot_pi_eq_exp_ratio, Complex.exp_neg] at *
  set e := Complex.exp (2 * Real.pi * I * x)
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have h1 : e ≠ 1 := by intro h'; apply h; rw [h', inv_one]
  have h2 : 1 - e ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h3 : 1 - e⁻¹ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h4 : e - 1 ≠ 0 := sub_ne_zero.2 h1
  rw [show 1 - e⁻¹ = (e - 1) / e by field_simp]
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma hcot_add_one (x : ℂ) : hcot (x + 1) = hcot x := by
  rw [hcot, hcot, Complex.cot_pi_eq_exp_ratio, Complex.cot_pi_eq_exp_ratio,
    show 2 * (Real.pi : ℂ) * I * (x + 1) = 2 * Real.pi * I * x + 2 * Real.pi * I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma norm_div_one_sub_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : ‖u / (1 - u)‖ ≤ 2 * ‖u‖ := by
  have h1 : 1 / 2 ≤ ‖1 - u‖ := by
    have := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one] at this
    linarith
  rw [norm_div]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg u]

lemma ne_one_of_norm_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : u ≠ 1 := by
  rintro rfl; norm_num at hu

/-- `u/(1 − u) → 0` along `u → 0`. -/
lemma tendsto_hcot_aux {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 0)) (c : ℂ) :
    Tendsto (fun N => c * (1 + 2 * (u N / (1 - u N)))) atTop (𝓝 c) := by
  have : Tendsto (fun N => c * (1 + 2 * (u N / (1 - u N)))) atTop
      (𝓝 (c * (1 + 2 * (0 / (1 - 0))))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (hu.div (tendsto_const_nhds.sub hu) (by simp))))
  simpa using this

/-! ## 2. `q = e^{2πiω}` -/

/-- `q = e^{2πiω}`. -/
def qH : ℂ := Complex.exp (2 * Real.pi * I * omegaHex)

lemma norm_qH : ‖qH‖ = Real.exp (-(Real.pi * Real.sqrt 3)) := by
  rw [qH, Complex.norm_exp]
  congr 1
  simp [omegaHex]
  ring

lemma norm_qH_lt_one : ‖qH‖ < 1 := by
  rw [norm_qH, Real.exp_lt_one_iff, neg_lt_zero]
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
  positivity

lemma exp_add_mul_omega (z : ℂ) (N : ℕ) :
    Complex.exp (2 * Real.pi * I * (z + N * omegaHex)) = Complex.exp (2 * Real.pi * I * z) * qH ^ N := by
  rw [qH, ← Complex.exp_nat_mul, ← Complex.exp_add]
  ring_nf

lemma exp_neg_sub_mul_omega (z : ℂ) (N : ℕ) :
    Complex.exp (-(2 * Real.pi * I * (z - N * omegaHex))) =
      Complex.exp (-(2 * Real.pi * I * z)) * qH ^ N := by
  rw [qH, ← Complex.exp_nat_mul, ← Complex.exp_add]
  ring_nf

lemma tendsto_mul_qH_pow (c : ℂ) : Tendsto (fun N : ℕ => c * qH ^ N) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm_qH_lt_one).const_mul c

lemma eventually_norm_le (c : ℂ) : ∀ᶠ N : ℕ in atTop, ‖c * qH ^ N‖ ≤ 1 / 2 := by
  have := (tendsto_mul_qH_pow c).norm
  rw [norm_zero] at this
  exact this.eventually (ge_mem_nhds (by norm_num))

/-- `h(z + Nω) → −πi`. -/
lemma tendsto_hcot_add (z : ℂ) :
    Tendsto (fun N : ℕ => hcot (z + N * omegaHex)) atTop (𝓝 (-((Real.pi : ℂ) * I))) := by
  refine (tendsto_hcot_aux (tendsto_mul_qH_pow (Complex.exp (2 * Real.pi * I * z))) _).congr' ?_
  filter_upwards [eventually_norm_le (Complex.exp (2 * Real.pi * I * z))] with N hN
  rw [hcot_eq_u _ (by rw [exp_add_mul_omega]; exact ne_one_of_norm_le hN), exp_add_mul_omega]

/-- `h(z − Nω) → πi`. -/
lemma tendsto_hcot_sub (z : ℂ) :
    Tendsto (fun N : ℕ => hcot (z - N * omegaHex)) atTop (𝓝 ((Real.pi : ℂ) * I)) := by
  refine (tendsto_hcot_aux (tendsto_mul_qH_pow (Complex.exp (-(2 * Real.pi * I * z)))) _).congr' ?_
  filter_upwards [eventually_norm_le (Complex.exp (-(2 * Real.pi * I * z)))] with N hN
  rw [hcot_eq_v _ (by rw [exp_neg_sub_mul_omega]; exact ne_one_of_norm_le hN), exp_neg_sub_mul_omega]

/-! ## 3. The paired rows `X_k(z) = h(z + kω) + h(z − kω)` -/

/-- `X_k(z) = h(z + kω) + h(z − kω)`. -/
def Xk (z : ℂ) (k : ℕ) : ℂ := hcot (z + k * omegaHex) + hcot (z - k * omegaHex)

lemma Xk_eq (z : ℂ) (k : ℕ) (hu : ‖Complex.exp (2 * Real.pi * I * z) * qH ^ k‖ ≤ 1 / 2)
    (hv : ‖Complex.exp (-(2 * Real.pi * I * z)) * qH ^ k‖ ≤ 1 / 2) :
    Xk z k = 2 * Real.pi * I * ((Complex.exp (-(2 * Real.pi * I * z)) * qH ^ k) /
        (1 - Complex.exp (-(2 * Real.pi * I * z)) * qH ^ k) -
      (Complex.exp (2 * Real.pi * I * z) * qH ^ k) / (1 - Complex.exp (2 * Real.pi * I * z) * qH ^ k)) := by
  rw [Xk, hcot_eq_u _ (by rw [exp_add_mul_omega]; exact ne_one_of_norm_le hu),
    hcot_eq_v _ (by rw [exp_neg_sub_mul_omega]; exact ne_one_of_norm_le hv), exp_add_mul_omega,
    exp_neg_sub_mul_omega]
  ring

lemma Xk_add_one (z : ℂ) (k : ℕ) : Xk (z + 1) k = Xk z k := by
  rw [Xk, Xk, show z + 1 + k * omegaHex = (z + k * omegaHex) + 1 by ring,
    show z + 1 - k * omegaHex = (z - k * omegaHex) + 1 by ring, hcot_add_one, hcot_add_one]

lemma summable_Xk (z : ℂ) : Summable (Xk z) := by
  set E := Complex.exp (2 * Real.pi * I * z)
  set E' := Complex.exp (-(2 * Real.pi * I * z))
  have hg : Summable (fun k : ℕ => 4 * Real.pi * (‖E‖ + ‖E'‖) * ‖qH‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg _) norm_qH_lt_one).mul_left _
  refine Summable.of_norm_bounded_eventually hg ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_norm_le E, eventually_norm_le E'] with k hu hv
  rw [Xk_eq z k hu hv, norm_mul]
  have h1 := norm_div_one_sub_le hu
  have h2 := norm_div_one_sub_le hv
  have h3 := norm_sub_le (E' * qH ^ k / (1 - E' * qH ^ k)) (E * qH ^ k / (1 - E * qH ^ k))
  have hn : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    simp [Real.pi_pos.le]
  rw [hn]
  simp only [norm_mul, norm_pow] at h1 h2
  have hpi := Real.pi_pos
  calc 2 * Real.pi * ‖E' * qH ^ k / (1 - E' * qH ^ k) - E * qH ^ k / (1 - E * qH ^ k)‖
      ≤ 2 * Real.pi * (2 * (‖E'‖ * ‖qH‖ ^ k) + 2 * (‖E‖ * ‖qH‖ ^ k)) := by
        gcongr; linarith
    _ = 4 * Real.pi * (‖E‖ + ‖E'‖) * ‖qH‖ ^ k := by ring

/-! ## 4. Rows of the lattice sum -/

/-- The lattice point `m + nω`. -/
def lpt (n m : ℤ) : ℂ := m + n * omegaHex

/-- The summand of `ζ`, indexed by `(row, column) = (n, m)`. -/
def fz (z : ℂ) (p : ℤ × ℤ) : ℂ := 1 / (z - lpt p.1 p.2) + 1 / lpt p.1 p.2 + z / lpt p.1 p.2 ^ 2

lemma hasSum_fz (z : ℂ) : HasSum (fz z) (hexPair.weierstrassZeta z) := by
  have h := hexPair.hasSum_weierstrassZeta z
  let e : ℤ × ℤ ≃ hexPair.lattice := (Equiv.prodComm ℤ ℤ).trans hexPair.latticeEquivProd.symm.toEquiv
  rw [← e.hasSum_iff] at h
  convert h using 1
  funext p
  have : ((e p : hexPair.lattice) : ℂ) = (p.2 : ℂ) + p.1 * omegaHex := by
    have := hexPair.latticeEquiv_symm_apply (Prod.swap p)
    simpa using this
  simp only [Function.comp_apply, fz, lpt, this]

/-- `Σ_{m ∈ ℤ} g(m) = g(0) + Σ_{k ≥ 0} (g(k + 1) + g(−(k + 1)))`. -/
lemma tsum_int_split {g : ℤ → ℂ} (hg : Summable g) :
    ∑' m, g m = g 0 + ∑' k : ℕ, (g ((k : ℤ) + 1) + g (-((k : ℤ) + 1))) := by
  have h1 : Summable fun k : ℕ => g ((k : ℤ) + 1) :=
    hg.comp_injective (f := g) (i := fun k : ℕ => (k : ℤ) + 1) (fun a b h => by simpa using h)
  have h2 : Summable fun k : ℕ => g (-((k : ℤ) + 1)) :=
    hg.comp_injective (f := g) (i := fun k : ℕ => -((k : ℤ) + 1)) (fun a b h => by simpa using h)
  rw [tsum_of_add_one_of_neg_add_one h1 h2, h1.tsum_add h2]
  ring

/-- `H(c) = 1/c + Σ_{k ≥ 1} (1/(c + k) + 1/(c − k))` (`= π cot πc` for `c ∉ ℤ`). -/
def rowH (c : ℂ) : ℂ := 1 / c + ∑' k : ℕ, (1 / (c + (k + 1)) + 1 / (c - (k + 1)))

/-- `U(c) = 1/c² + Σ_{k ≥ 1} (1/(c + k)² + 1/(c − k)²)`. -/
def rowU (c : ℂ) : ℂ := 1 / c ^ 2 + ∑' k : ℕ, (1 / (c + (k + 1)) ^ 2 + 1 / (c - (k + 1)) ^ 2)

lemma one_div_neg_add (c a : ℂ) : 1 / (-c + a) = -(1 / (c - a)) := by
  rw [show -c + a = -(c - a) by ring, one_div_neg_eq_neg_one_div]

lemma one_div_neg_sub (c a : ℂ) : 1 / (-c - a) = -(1 / (c + a)) := by
  rw [show -c - a = -(c + a) by ring, one_div_neg_eq_neg_one_div]

lemma rowH_neg (c : ℂ) : rowH (-c) = -rowH c := by
  rw [rowH, rowH, one_div_neg_eq_neg_one_div]
  have : ∀ k : ℕ, 1 / (-c + (k + 1)) + 1 / (-c - (k + 1)) =
      -(1 / (c + (k + 1)) + 1 / (c - (k + 1))) := fun k => by
    rw [one_div_neg_add, one_div_neg_sub]; ring
  simp only [this, tsum_neg]
  ring

lemma rowH_zero : rowH 0 = 0 := by
  have := rowH_neg 0
  rw [neg_zero] at this
  exact CharZero.eq_neg_self_iff.1 this

lemma lpt_mem (n m : ℤ) : lpt n m ∈ hexPair.lattice := by
  rw [lpt]
  exact add_mem (by simpa using zsmul_mem hexPair.ω₁_mem_lattice m)
    (by simpa using zsmul_mem hexPair.ω₂_mem_lattice n)

lemma omegaHex_im : omegaHex.im = Real.sqrt 3 / 2 := rfl

lemma mul_omega_mem_intCompl {n : ℤ} (hn : n ≠ 0) : (n : ℂ) * omegaHex ∈ integerComplement := by
  rintro ⟨j, hj⟩
  have h1 := congrArg Complex.im hj
  rw [Complex.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, omegaHex_im,
    zero_mul, add_zero] at h1
  have h3 := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
  have h2 : (n : ℝ) = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact h
    · linarith
  exact hn (by exact_mod_cast h2)

lemma summable_rowH_terms (n : ℤ) :
    Summable fun k : ℕ => 1 / ((n : ℂ) * omegaHex + (k + 1)) + 1 / ((n : ℂ) * omegaHex - (k + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : ∀ k : ℕ, 1 / (((0 : ℤ) : ℂ) * omegaHex + (k + 1)) + 1 / (((0 : ℤ) : ℂ) * omegaHex - (k + 1)) = 0 :=
      fun k => by
        rw [Int.cast_zero, zero_mul, zero_add, zero_sub, one_div_neg_eq_neg_one_div, add_neg_cancel]
    simp only [this]; exact summable_zero
  · refine (summable_cotTerm (mul_omega_mem_intCompl hn)).congr fun k => ?_
    simp only [cotTerm]; ring

lemma sub_mem_intCompl {z : ℂ} (hz : z ∉ hexPair.lattice) (n : ℤ) :
    z - (n : ℂ) * omegaHex ∈ integerComplement := by
  rintro ⟨j, hj⟩
  apply hz
  have := lpt_mem n j
  rw [lpt, hj] at this
  simpa using this

/-- **One row**: `Σ_m f(m + nω) = h(z − nω) + H(nω) + z U(nω)`. -/
lemma row_eq {z : ℂ} (hz : z ∉ hexPair.lattice) (n : ℤ) :
    ∑' m : ℤ, fz z (n, m) = hcot (z - n * omegaHex) + rowH (n * omegaHex) + z * rowU (n * omegaHex) := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem _)
  have hg : Summable fun m : ℤ => fz z (n, m) := (hasSum_fz z).summable.prod_factor n
  rw [tsum_int_split hg]
  set c : ℂ := (n : ℂ) * omegaHex
  set w : ℂ := z - c
  have hw : w ∈ integerComplement := sub_mem_intCompl hz n
  have hA := summable_cotTerm hw
  have hB := summable_rowH_terms n
  have key : ∀ k : ℕ, fz z (n, (k : ℤ) + 1) + fz z (n, -((k : ℤ) + 1)) =
      (1 / (w - (k + 1)) + 1 / (w + (k + 1))) + (1 / (c + (k + 1)) + 1 / (c - (k + 1))) +
        z * (1 / (c + (k + 1)) ^ 2 + 1 / (c - (k + 1)) ^ 2) := fun k => by
    simp only [fz, lpt, w, c]
    push_cast
    rw [show z - ((k : ℂ) + 1 + n * omegaHex) = z - n * omegaHex - (k + 1) by ring,
      show z - (-((k : ℂ) + 1) + n * omegaHex) = z - n * omegaHex + (k + 1) by ring,
      show (k : ℂ) + 1 + n * omegaHex = n * omegaHex + (k + 1) by ring,
      show -((k : ℂ) + 1) + n * omegaHex = n * omegaHex - (k + 1) by ring]
    rw [show ((n : ℂ) * omegaHex - (k + 1)) ^ 2 = ((n : ℂ) * omegaHex - (k + 1)) ^ 2 from rfl]
    ring
  have hsum : Summable fun k : ℕ => fz z (n, (k : ℤ) + 1) + fz z (n, -((k : ℤ) + 1)) := by
    have h1 : Summable fun k : ℕ => fz z (n, (k : ℤ) + 1) :=
      hg.comp_injective (i := fun k : ℕ => (k : ℤ) + 1) (fun a b h => by simpa using h)
    have h2 : Summable fun k : ℕ => fz z (n, -((k : ℤ) + 1)) :=
      hg.comp_injective (i := fun k : ℕ => -((k : ℤ) + 1)) (fun a b h => by simpa using h)
    exact h1.add h2
  simp only [key] at hsum ⊢
  have hC : Summable fun k : ℕ => z * (1 / (c + (k + 1)) ^ 2 + 1 / (c - (k + 1)) ^ 2) := by
    have := (hsum.sub (hA.add hB))
    refine this.congr fun k => ?_
    simp only [cotTerm]; ring
  have hC' : Summable fun k : ℕ => 1 / (c + (k + 1)) ^ 2 + 1 / (c - (k + 1)) ^ 2 :=
    (summable_mul_left_iff hz0).1 hC
  have hA' : Summable fun k : ℕ => 1 / (w - (k + 1)) + 1 / (w + (k + 1)) := hA
  rw [(hA'.add hB).tsum_add hC, hA'.tsum_add hB, tsum_mul_left, ← cot_series_rep' hw]
  simp only [fz, lpt, rowH, rowU, hcot]
  push_cast
  rw [show z - (0 + n * omegaHex) = w by simp [w, c], show (0 : ℂ) + n * omegaHex = c by simp [c]]
  ring

/-- The row sums. -/
def rowR (z : ℂ) (n : ℤ) : ℂ := hcot (z - n * omegaHex) + rowH (n * omegaHex) + z * rowU (n * omegaHex)

lemma hasSum_rowR {z : ℂ} (hz : z ∉ hexPair.lattice) : HasSum (rowR z) (hexPair.weierstrassZeta z) := by
  have h := (hasSum_fz z).prod_fiberwise fun n => ((hasSum_fz z).summable.prod_factor n).hasSum
  convert h using 1
  funext n
  rw [row_eq hz n, rowR]

/-- `V_k = U(kω) + U(−kω)`. -/
def rowV (k : ℕ) : ℂ := rowU ((k : ℂ) * omegaHex) + rowU (-((k : ℂ) * omegaHex))

lemma rowR_pair (z : ℂ) (k : ℕ) : rowR z k + rowR z (-(k : ℤ)) = Xk z k + z * rowV k := by
  simp only [rowR, Xk, rowV, Int.cast_neg, Int.cast_natCast, neg_mul]
  rw [rowH_neg, show z - -((k : ℂ) * omegaHex) = z + k * omegaHex by ring]
  ring

lemma hasSum_pair {z : ℂ} (hz : z ∉ hexPair.lattice) :
    HasSum (fun k : ℕ => Xk z k + z * rowV k) (hexPair.weierstrassZeta z + rowR z 0) := by
  have := (hasSum_rowR hz).nat_add_neg
  simpa only [rowR_pair] using this

lemma half_notMem : (1 / 2 : ℂ) ∉ hexPair.lattice := by
  simpa using hexPair.ω₁_div_two_notMem_lattice

lemma summable_rowV : Summable rowV := by
  have h := ((hasSum_pair half_notMem).summable.sub (summable_Xk (1 / 2)))
  have h' : Summable fun k => (1 / 2 : ℂ) * rowV k := h.congr fun k => by ring
  exact (summable_mul_left_iff (by norm_num)).1 h'

/-- The constant of the row form. -/
def rowA : ℂ := ∑' k, rowV k - rowU 0

/-- **The row form of `ζ_O`**: `ζ(z) = A z + h(z) + Σ_{k ≥ 1} (h(z + kω) + h(z − kω))`. -/
theorem zeta_hex_rowForm {z : ℂ} (hz : z ∉ hexPair.lattice) :
    hexPair.weierstrassZeta z = rowA * z + hcot z + ∑' k : ℕ, Xk z (k + 1) := by
  have h := (hasSum_pair hz).tsum_eq
  rw [(summable_Xk z).tsum_add (summable_rowV.mul_left z), tsum_mul_left,
    (summable_Xk z).tsum_eq_zero_add] at h
  have h0 : Xk z 0 = 2 * hcot z := by simp [Xk]; ring
  have hR : rowR z 0 = hcot z + z * rowU 0 := by
    simp [rowR, rowH_zero]
  rw [h0, hR] at h
  rw [rowA]
  linear_combination -h

/-! ## 5. `η(1) = A`, `η(ω) = ω A − 2πi`, Legendre -/

lemma hexOne_coe : (hexOne : ℂ) = 1 := rfl
lemma hexOmega_coe : (hexOmega : ℂ) = omegaHex := rfl

theorem rowA_eq_eta_one : rowA = hexPair.weierstrassEta hexOne := by
  have h := hexPair.weierstrassZeta_add_coe half_notMem hexOne
  rw [hexOne_coe] at h
  have h1 : (1 / 2 + 1 : ℂ) ∉ hexPair.lattice := hexPair.add_coe_notMem half_notMem hexOne
  rw [zeta_hex_rowForm h1, zeta_hex_rowForm half_notMem, hcot_add_one] at h
  simp only [Xk_add_one] at h
  linear_combination h

lemma half_add_omega_notMem : (1 / 2 + omegaHex : ℂ) ∉ hexPair.lattice :=
  hexPair.add_coe_notMem half_notMem hexOmega

/-- The telescoping series `Σ_k (X_{k+1}(z + ω) − X_{k+1}(z))`. -/
lemma tsum_Xk_shift (z : ℂ) :
    ∑' k : ℕ, (Xk (z + omegaHex) (k + 1) - Xk z (k + 1)) =
      -(2 * Real.pi * I) - hcot (z + omegaHex) + hcot z := by
  have hs1 : Summable fun k => Xk (z + omegaHex) (k + 1) := (summable_nat_add_iff 1).2 (summable_Xk _)
  have hs2 : Summable fun k => Xk z (k + 1) := (summable_nat_add_iff 1).2 (summable_Xk _)
  have hS := (hs1.sub hs2).hasSum.tendsto_sum_nat
  set a : ℕ → ℂ := fun j => hcot (z + (j + 1 : ℕ) * omegaHex)
  set b : ℕ → ℂ := fun j => hcot (z - j * omegaHex)
  have hterm : ∀ k : ℕ, Xk (z + omegaHex) (k + 1) - Xk z (k + 1) = (a (k + 1) - a k) - (b (k + 1) - b k) :=
    fun k => by
      simp only [Xk, a, b]
      push_cast
      rw [show z + omegaHex + (k + 1) * omegaHex = z + (k + 1 + 1) * omegaHex by ring,
        show z + omegaHex - (k + 1) * omegaHex = z - k * omegaHex by ring]
      ring
  simp only [hterm] at hS
  have hS' : Tendsto (fun n => (a n - a 0) - (b n - b 0)) atTop
      (𝓝 (∑' k : ℕ, (Xk (z + omegaHex) (k + 1) - Xk z (k + 1)))) := by
    simp only [hterm]
    refine hS.congr fun n => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_range_sub]
  have ha : Tendsto (fun N => a N) atTop (𝓝 (-((Real.pi : ℂ) * I))) :=
    (tendsto_hcot_add z).comp (tendsto_add_atTop_nat 1)
  have hb := tendsto_hcot_sub z
  have hlim := (ha.sub_const (a 0)).sub (hb.sub_const (b 0))
  have := tendsto_nhds_unique hS' hlim
  rw [this]
  simp only [a, b, Nat.cast_zero, zero_mul, sub_zero, zero_add, Nat.cast_one, one_mul]
  ring

theorem eta_omega_eq : hexPair.weierstrassEta hexOmega = omegaHex * rowA - 2 * Real.pi * I := by
  have h := hexPair.weierstrassZeta_add_coe half_notMem hexOmega
  rw [hexOmega_coe, zeta_hex_rowForm half_add_omega_notMem, zeta_hex_rowForm half_notMem] at h
  have hs1 : Summable fun k => Xk (1 / 2 + omegaHex) (k + 1) := (summable_nat_add_iff 1).2 (summable_Xk _)
  have hs2 : Summable fun k => Xk (1 / 2) (k + 1) := (summable_nat_add_iff 1).2 (summable_Xk _)
  have ht := tsum_Xk_shift (1 / 2)
  rw [hs1.tsum_sub hs2] at ht
  linear_combination -h + ht

/-- **Legendre's relation** for `O`: `η(1) ω − η(ω) = 2πi`. -/
theorem hex_legendre :
    hexPair.weierstrassEta hexOne * omegaHex - hexPair.weierstrassEta hexOmega = 2 * Real.pi * I := by
  rw [eta_omega_eq, ← rowA_eq_eta_one]; ring

/-- **`η(l) = (2π/√3) conj l`** on `O`. -/
theorem weierstrassEta_hex_eq (l : hexPair.lattice) :
    hexPair.weierstrassEta l = (2 * Real.pi / Real.sqrt 3 : ℝ) * conj (l : ℂ) :=
  weierstrassEta_hex_of_legendre hex_legendre l

/-- **`η(1) = 2π/√3`.** -/
theorem weierstrassEta_hex_one : hexPair.weierstrassEta hexOne = (2 * Real.pi / Real.sqrt 3 : ℝ) := by
  rw [weierstrassEta_hex_eq, hexOne_coe, map_one, mul_one]

theorem rowA_eq : rowA = (2 * Real.pi / Real.sqrt 3 : ℝ) := by
  rw [rowA_eq_eta_one, weierstrassEta_hex_one]

end TDLean.Audit.RVZT1b
