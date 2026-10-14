/-
  TDLean.Spectral.BaselCotPoly

  ORACLE: spectral-theory/BaselCotPoly.v

  What is proved. The binomial theorem over `ℂ`,
  `(x + y)^n = ∑_{i ≤ n} C(n,i) x^i y^(n-i)` (`Cbinomial`), with the finite-sum toolkit it
  uses; then the odd multiple-angle expansion
  `sin((2m+1)θ) = ∑_{j ≤ m} (-1)^j C(2m+1,2j+1) cos^(2(m-j)) θ sin^(2j+1) θ`
  (`sin_odd_expand`) and, for `sin θ ≠ 0`, `sin((2m+1)θ) = sin^(2m+1) θ · Pcot m (cot² θ)`
  with `Pcot m x = ∑_{j ≤ m} (-1)^j C(2m+1,2j+1) x^(m-j)` (`sin_eq_sinpow_Pcot`).

  mathlib identification. `Csum f n = ∑ k ∈ range n, f k`, `Cpow = ^` (RootsOfUnity
  bridges); `sum_f_R0 f m = ∑ j ∈ range (m+1), f j` (`CoqReals.sum_f_R0_eq`); `RSm` is
  `∑ range` (`RSm_eq`); `Rcot = Real.cot` (`Rcot_eq_cot`). `Cbinomial` is mathlib's
  `add_pow`. Coq's real `Binomial.C n k = n! / (k! (n-k)!)` is transcribed as `binC`; it
  equals `Nat.choose n k` for `k ≤ n` (`binC_eq_choose`), which covers every use in the file,
  so statements use `(n.choose k : ℝ)`.

  Findings.
  * Coq's `Binomial.C n k` is NOT the binomial coefficient for `k > n`
    (natural subtraction: `C n k = n!/k!`, e.g. `C 0 1 = 1 ≠ 0`; `binC_gt_ne_choose`).
    Harmless here: every occurrence has `k ≤ n`.
  * The file is "part 1" toward the Basel problem; nothing about `ζ(2)` is proved.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.RootsOfUnity
import TDLean.Spectral.CoqReals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast

namespace TDLean.Spectral.BaselCotPoly

open Complex Finset

/-! ## Finite sums -/

/-- ORACLE: spectral-theory/BaselCotPoly.v : Csum_add. -/
theorem Csum_add (f g : ℕ → ℂ) (N : ℕ) :
    ∑ i ∈ range N, (f i + g i) = ∑ i ∈ range N, f i + ∑ i ∈ range N, g i := sum_add_distrib

/-- ORACLE: spectral-theory/BaselCotPoly.v : Csum_mul_l. -/
theorem Csum_mul_l (c : ℂ) (f : ℕ → ℂ) (N : ℕ) :
    ∑ i ∈ range N, c * f i = c * ∑ i ∈ range N, f i := (mul_sum _ _ _).symm

/-- ORACLE: spectral-theory/BaselCotPoly.v : Csum_ext_lt. -/
theorem Csum_ext_lt (f g : ℕ → ℂ) (N : ℕ) (h : ∀ k, k < N → f k = g k) :
    ∑ i ∈ range N, f i = ∑ i ∈ range N, g i :=
  sum_congr rfl fun k hk => h k (mem_range.1 hk)

/-- ORACLE: spectral-theory/BaselCotPoly.v : Csum_decomp. -/
theorem Csum_decomp (f : ℕ → ℂ) (N : ℕ) :
    ∑ i ∈ range (N + 1), f i = f 0 + ∑ i ∈ range N, f (i + 1) := by
  rw [sum_range_succ', add_comm]

/-- ORACLE: spectral-theory/BaselCotPoly.v : RtoC_add. -/
theorem RtoC_add (a b : ℝ) : ((a + b : ℝ) : ℂ) = a + b := ofReal_add a b

/-! ## Coq's real binomial coefficient -/

/-- Transcription of Coq's `Binomial.C n k = n! / (k! (n - k)!)` (natural subtraction). -/
noncomputable def binC (n k : ℕ) : ℝ := (n.factorial : ℝ) / (k.factorial * (n - k).factorial)

/-- Bridge: `binC n k = Nat.choose n k` for `k ≤ n`. -/
theorem binC_eq_choose {n k : ℕ} (h : k ≤ n) : binC n k = n.choose k := by
  rw [binC, Nat.cast_choose ℝ h]

/-- Finding: `binC` is not the binomial coefficient beyond the diagonal (`C 0 1 = 1`). -/
theorem binC_gt_ne_choose : binC 0 1 ≠ (Nat.choose 0 1 : ℝ) := by
  simp [binC]

/-- ORACLE: spectral-theory/BaselCotPoly.v : C_n_0. -/
theorem C_n_0 (n : ℕ) : binC n 0 = 1 := by
  rw [binC_eq_choose (Nat.zero_le n)]; simp

/-- ORACLE: spectral-theory/BaselCotPoly.v : C_n_n. -/
theorem C_n_n (n : ℕ) : binC n n = 1 := by
  rw [binC_eq_choose le_rfl]; simp

/-! ## Binomial theorem -/

/-- The Coq `bterm x y n i = C(n,i) x^i y^(n-i)` (with `Nat.choose`, `i ≤ n` throughout). -/
def bterm (x y : ℂ) (n i : ℕ) : ℂ := (n.choose i : ℂ) * (x ^ i * y ^ (n - i))

/-- ORACLE: spectral-theory/BaselCotPoly.v : bterm_pascal. -/
theorem bterm_pascal (x y : ℂ) (n i : ℕ) (hi : i < n) :
    bterm x y (n + 1) (i + 1) = x * bterm x y n i + y * bterm x y n (i + 1) := by
  unfold bterm
  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right,
    show n - i = (n - (i + 1)) + 1 by omega]
  ring

/-- ORACLE: spectral-theory/BaselCotPoly.v : Cbinomial. (mathlib: `add_pow`.) -/
theorem Cbinomial (x y : ℂ) (n : ℕ) : (x + y) ^ n = ∑ i ∈ range (n + 1), bterm x y n i := by
  rw [add_pow]; exact sum_congr rfl fun i _ => by unfold bterm; ring

/-! ## Imaginary parts -/

/-- ORACLE: spectral-theory/BaselCotPoly.v : RtoC_mul. -/
theorem RtoC_mul (a b : ℝ) : ((a * b : ℝ) : ℂ) = a * b := ofReal_mul a b

/-- ORACLE: spectral-theory/BaselCotPoly.v : Cpow_Cmul. -/
theorem Cpow_Cmul (a b : ℂ) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n := mul_pow a b n

/-- ORACLE: spectral-theory/BaselCotPoly.v : Cpow_RtoC. -/
theorem Cpow_RtoC (r : ℝ) (n : ℕ) : (r : ℂ) ^ n = ((r ^ n : ℝ) : ℂ) := (ofReal_pow r n).symm

/-- ORACLE: spectral-theory/BaselCotPoly.v : Im_Cadd. -/
theorem Im_Cadd (a b : ℂ) : (a + b).im = a.im + b.im := add_im a b

/-- ORACLE: spectral-theory/BaselCotPoly.v : Im_Copp. -/
theorem Im_Copp (a : ℂ) : (-a).im = -a.im := neg_im a

/-- ORACLE: spectral-theory/BaselCotPoly.v : Im_Cmul_RtoC. -/
theorem Im_Cmul_RtoC (z : ℂ) (r : ℝ) : (z * r).im = z.im * r := by simp [mul_im]

/-- Transcription of the Coq real partial sum `RSm`. -/
def RSm (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => RSm g k + g k

/-- Bridge: `RSm g N = ∑ i ∈ range N, g i`. -/
theorem RSm_eq (g : ℕ → ℝ) (N : ℕ) : RSm g N = ∑ i ∈ range N, g i := by
  induction N with
  | zero => rfl
  | succ k ih => rw [RSm, ih, sum_range_succ]

/-- ORACLE: spectral-theory/BaselCotPoly.v : Im_Csum. -/
theorem Im_Csum (f : ℕ → ℂ) (N : ℕ) : (∑ i ∈ range N, f i).im = ∑ i ∈ range N, (f i).im :=
  im_sum _ _

/-- ORACLE: spectral-theory/BaselCotPoly.v : Cpow_Ci_SS. -/
theorem Cpow_Ci_SS (i : ℕ) : I ^ (i + 2) = -I ^ i := by
  rw [pow_add, I_sq]; ring

/-- ORACLE: spectral-theory/BaselCotPoly.v : Im_Cpow_Ci_even. -/
theorem Im_Cpow_Ci_even (j : ℕ) : (I ^ (2 * j)).im = 0 := by
  rw [pow_mul, I_sq]; rcases neg_one_pow_eq_or ℂ j with h | h <;> simp [h]

/-- ORACLE: spectral-theory/BaselCotPoly.v : Im_Cpow_Ci_odd. -/
theorem Im_Cpow_Ci_odd (j : ℕ) : (I ^ (2 * j + 1)).im = (-1) ^ j := by
  rw [pow_succ, pow_mul, I_sq, show ((-1 : ℂ)) ^ j = (((-1 : ℝ) ^ j : ℝ) : ℂ) by push_cast; rfl]
  rw [mul_I_im, ofReal_re]

/-- ORACLE: spectral-theory/BaselCotPoly.v : RSm_pair. (`sum_f_R0 _ m = ∑ range (m+1)`.) -/
theorem RSm_pair (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (2 * (m + 1)), g i = ∑ j ∈ range (m + 1), (g (2 * j) + g (2 * j + 1)) := by
  induction m with
  | zero => simp [sum_range_succ]
  | succ m ih =>
    rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      ih, sum_range_succ (n := m + 1)]
    ring_nf

/-! ## The odd multiple-angle expansion -/

/-- The Coq `cx θ = i sin θ`. -/
noncomputable def cx (θ : ℝ) : ℂ := I * (Real.sin θ : ℂ)
/-- The Coq `cy θ = cos θ`. -/
noncomputable def cy (θ : ℝ) : ℂ := (Real.cos θ : ℂ)

/-- ORACLE: spectral-theory/BaselCotPoly.v : bterm_Im. -/
theorem bterm_Im (m : ℕ) (θ : ℝ) (i : ℕ) :
    (bterm (cx θ) (cy θ) (2 * m + 1) i).im =
      (I ^ i).im * ((2 * m + 1).choose i * Real.sin θ ^ i * Real.cos θ ^ (2 * m + 1 - i)) := by
  have hb : bterm (cx θ) (cy θ) (2 * m + 1) i = I ^ i *
      (((2 * m + 1).choose i * Real.sin θ ^ i * Real.cos θ ^ (2 * m + 1 - i) : ℝ) : ℂ) := by
    unfold bterm cx cy; push_cast; ring
  rw [hb, Im_Cmul_RtoC]

/-- ORACLE: spectral-theory/BaselCotPoly.v : sin_odd_expand. -/
theorem sin_odd_expand (m : ℕ) (θ : ℝ) :
    Real.sin ((2 * m + 1 : ℕ) * θ) = ∑ j ∈ range (m + 1), (-1) ^ j *
      ((2 * m + 1).choose (2 * j + 1) : ℝ) * Real.cos θ ^ (2 * (m - j)) *
      Real.sin θ ^ (2 * j + 1) := by
  have hxy : cx θ + cy θ = ⟨Real.cos θ, Real.sin θ⟩ := by
    apply Complex.ext <;> simp [cx, cy, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hsin : Real.sin ((2 * m + 1 : ℕ) * θ) =
      (∑ i ∈ range (2 * m + 1 + 1), bterm (cx θ) (cy θ) (2 * m + 1) i).im := by
    rw [← Cbinomial, hxy, RootsOfUnity.de_moivre]
  rw [hsin, Im_Csum, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, RSm_pair]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [bterm_Im, bterm_Im, Im_Cpow_Ci_even, Im_Cpow_Ci_odd,
    show 2 * m + 1 - (2 * j + 1) = 2 * (m - j) by omega]
  ring

/-- Transcription of the Coq `Rcot x = cos x / sin x`. -/
noncomputable def Rcot (x : ℝ) : ℝ := Real.cos x / Real.sin x

/-- Bridge: `Rcot = Real.cot`. -/
theorem Rcot_eq_cot (x : ℝ) : Rcot x = Real.cot x := (Real.cot_eq_cos_div_sin x).symm

/-- The Coq `Pcot m x = ∑_{j ≤ m} (-1)^j C(2m+1, 2j+1) x^(m-j)`. -/
noncomputable def Pcot (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (m + 1), (-1) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℝ) * x ^ (m - j)

/-- ORACLE: spectral-theory/BaselCotPoly.v : sin_eq_sinpow_Pcot. -/
theorem sin_eq_sinpow_Pcot (m : ℕ) (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    Real.sin ((2 * m + 1 : ℕ) * θ) = Real.sin θ ^ (2 * m + 1) * Pcot m (Real.cot θ ^ 2) := by
  rw [sin_odd_expand, Pcot, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hp : Real.sin θ ^ (2 * m + 1) = Real.sin θ ^ (2 * (m - j)) * Real.sin θ ^ (2 * j + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [Real.cot_eq_cos_div_sin, ← pow_mul, hp, div_pow]
  field_simp

end TDLean.Spectral.BaselCotPoly
