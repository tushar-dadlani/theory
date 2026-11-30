import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import TDLean.FE.Theta.Transform
import TDLean.Millennium.BSD
import TDLean.Millennium.BSDThetaCoeffBridge

/-!
# BSD-3, analytic half: the theta series of `y² = x³ − x` and the functional equation of `L(E, s)`

From scratch: no Hurwitz kernels, no `AbstractFuncEq`, no `MellinEqDirichlet` (which pulls in the
banned `Gamma.Deligne`). The banned-import version is the oracle
`TDLean/Audit/CrossCheckBSDTheta.lean`; the headline statements are the same.

`f(τ) = Σ_{a ≡ 1 (4), c ∈ ℤ} (−1)^c a q^{a² + 4c²} = η(4τ)²η(8τ)²`, on the imaginary axis
`F(y) = f(iy)`, is a product of two one-dimensional theta series (`th`):
`F(y) = θ_A(8y) · 4 θ_O(32y)` with `θ_A(t) = Σ (−1)^n e^{−πn²t}`,
`θ_O(x) = Σ (n + 1/4) e^{−π(n+1/4)²x}`.

* **Two theta transformations from general Poisson summation** (`Analysis.Fourier.PoissonSummation`)
  and the Gaussian's Fourier transform:
  `thB_transform : θ_B(u) = u^{−1/2} θ_A(1/u)` (`θ_B(t) = Σ e^{−π(n+1/2)²t}`, Poisson at `x = 1/2`), and
  `thO_transform : θ_O(a) = a^{−3/2} θ_S(1/a)` (`θ_S(t) = Σ n sin(πn/2) e^{−πn²t}`, Poisson at
  `x = 1/4` for `u e^{−πau²}`, whose Fourier transform comes from `Real.fourier_deriv`).
* Continuity on `(0, ∞)` and exponential decay at `∞` of the theta series, by termwise bounds
  (`continuousOn_th`, `abs_th_le`).
* `even_sin_eq : θ_B(4y) θ_S(y) = 4F(y)` (a lattice change of variables) and
  **`F_transform : F(1/(32y)) = 32 y² F(y)`**.
* The Mellin argument for `φ(x) = F(x/√32)`, `φ(1/x) = x² φ(x)`, done by hand:
  `Lambda = mellin φ` is entire (`mellin_differentiableAt_of_isBigO_rpow`, decay at `0` from the
  functional equation) and **`Lambda_feq : Λ(2 − s) = Λ(s)`** (`mellin_cpow_smul`, `mellin_comp_inv`).
* `Lambda_eq`, **`L_W32_eq`**, **`L_W32_entire`**, **`L_W32_functional_equation`** as in the
  cross-check, with the termwise Mellin transform (`mellin_hasSum_pi`) reproved here.
-/

namespace TDLean.Millennium.BSD.Theta

open Real Complex Filter Topology Asymptotics Set MeasureTheory
open scoped FourierTransform

/-- The character mod 4 (`sin (π n / 2)`). -/
def chi (n : ℤ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma sin_quarter (n : ℤ) : Real.sin (2 * π * (1 / 4 : ℝ) * n) = chi n := by
  have hn : n = 4 * (n / 4) + n % 4 := (Int.mul_ediv_add_emod n 4).symm
  have h0 := Int.emod_nonneg n (by norm_num : (4:ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 4)
  have key : Real.sin (2 * π * (1 / 4 : ℝ) * n) = Real.sin (π / 2 * ((n % 4 : ℤ) : ℝ)) := by
    rw [show (2 * π * (1 / 4 : ℝ) * n) = π / 2 * ((n % 4 : ℤ) : ℝ) + ((n / 4 : ℤ) : ℝ) * (2 * π) by
      conv_lhs => rw [hn]
      push_cast; ring]
    exact Real.sin_add_int_mul_two_pi _ _
  rw [key]
  unfold chi
  interval_cases h : n % 4 <;> simp
  rw [show π / 2 * 3 = π / 2 + π by ring, Real.sin_add_pi]; simp

lemma cos_half (n : ℤ) : Real.cos (2 * π * (1 / 2 : ℝ) * n) = (-1 : ℝ) ^ n.natAbs := by
  rw [show 2 * π * (1 / 2 : ℝ) * n = (n : ℝ) * π by ring]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp only [Int.cast_natCast, Int.natAbs_natCast]; exact Real.cos_nat_mul_pi _
  · simp only [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast, neg_mul,
      Real.cos_neg]; exact Real.cos_nat_mul_pi _

/-! ## One-dimensional theta series: summability, continuity, decay -/

lemma summable_exp_shift {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Summable fun n : ℤ => rexp (-b * ((n : ℝ) + c) ^ 2) := by
  have hg : Summable fun n : ℤ => rexp (-(b / 2) * (n : ℝ) ^ 2) := by
    have h := (TDLean.FE.summable_gaussian_int (a := b / (2 * π)) (by positivity)).norm
    refine h.congr fun n => ?_
    rw [show ((n : ℂ)) = (((n : ℝ)) : ℂ) by push_cast; rfl, TDLean.FE.norm_gaussian]
    congr 1
    field_simp
  refine (hg.mul_left (rexp (b * c ^ 2))).of_nonneg_of_le (fun n => (Real.exp_pos _).le)
    fun n => ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hb.le (sq_nonneg ((n : ℝ) + 2 * c))])

lemma abs_mul_exp_le {b : ℝ} (hb : 0 < b) (v : ℝ) :
    |v| * rexp (-b * v ^ 2) ≤ rexp (-b * v ^ 2) + 2 / b * rexp (-(b / 2) * v ^ 2) := by
  have h1 : |v| ≤ 1 + v ^ 2 := by nlinarith [sq_abs v, sq_nonneg (|v| - 1), abs_nonneg v]
  have h2 : v ^ 2 ≤ 2 / b * rexp (b / 2 * v ^ 2) := by
    have := Real.add_one_le_exp (b / 2 * v ^ 2)
    calc v ^ 2 = 2 / b * (b / 2 * v ^ 2) := by field_simp
      _ ≤ 2 / b * rexp (b / 2 * v ^ 2) := by gcongr; linarith
  have h3 : rexp (b / 2 * v ^ 2) * rexp (-b * v ^ 2) = rexp (-(b / 2) * v ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have hE := (Real.exp_pos (-b * v ^ 2)).le
  calc |v| * rexp (-b * v ^ 2) ≤ (1 + v ^ 2) * rexp (-b * v ^ 2) :=
        mul_le_mul_of_nonneg_right h1 hE
    _ = rexp (-b * v ^ 2) + v ^ 2 * rexp (-b * v ^ 2) := by ring
    _ ≤ rexp (-b * v ^ 2) + (2 / b * rexp (b / 2 * v ^ 2)) * rexp (-b * v ^ 2) := by gcongr
    _ = rexp (-b * v ^ 2) + 2 / b * rexp (-(b / 2) * v ^ 2) := by rw [mul_assoc, h3]

lemma summable_mul_exp_shift {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Summable fun n : ℤ => |(n : ℝ) + c| * rexp (-b * ((n : ℝ) + c) ^ 2) :=
  ((summable_exp_shift hb c).add ((summable_exp_shift (half_pos hb) c).mul_left (2 / b))).of_nonneg_of_le
    (fun n => by positivity) fun n => abs_mul_exp_le hb _

/-- A one-dimensional theta series `Σ_n w(n) e^{−π (n + c)² x}`. -/
noncomputable def th (w : ℤ → ℝ) (c x : ℝ) : ℝ :=
  ∑' n : ℤ, w n * rexp (-π * ((n : ℝ) + c) ^ 2 * x)

/-- Admissible weights: `|w n| ≤ |n + c| + 1`. -/
def Adm (w : ℤ → ℝ) (c : ℝ) : Prop := ∀ n : ℤ, |w n| ≤ |(n : ℝ) + c| + 1

lemma summable_th {w : ℤ → ℝ} {c : ℝ} (hw : Adm w c) {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ => |w n| * rexp (-π * ((n : ℝ) + c) ^ 2 * x) := by
  have hb : 0 < π * x := by positivity
  refine ((summable_mul_exp_shift hb c).add (summable_exp_shift hb c)).of_nonneg_of_le
    (fun n => by positivity) fun n => ?_
  have e : rexp (-π * ((n : ℝ) + c) ^ 2 * x) = rexp (-(π * x) * ((n : ℝ) + c) ^ 2) := by
    congr 1; ring
  rw [e]
  have := mul_le_mul_of_nonneg_right (hw n) (Real.exp_pos (-(π * x) * ((n : ℝ) + c) ^ 2)).le
  rw [add_mul, one_mul] at this
  exact this

lemma norm_th_term (w : ℤ → ℝ) (c x : ℝ) (n : ℤ) :
    ‖w n * rexp (-π * ((n : ℝ) + c) ^ 2 * x)‖ = |w n| * rexp (-π * ((n : ℝ) + c) ^ 2 * x) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

lemma hasSum_th {w : ℤ → ℝ} {c : ℝ} (hw : Adm w c) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ => w n * rexp (-π * ((n : ℝ) + c) ^ 2 * x)) (th w c x) :=
  (Summable.of_norm ((summable_th hw hx).congr fun n => (norm_th_term w c x n).symm)).hasSum

lemma continuousOn_th {w : ℤ → ℝ} {c : ℝ} (hw : Adm w c) : ContinuousOn (th w c) (Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  have hx2 : (0 : ℝ) < x / 2 := half_pos hx0
  have h : ContinuousOn (th w c) (Ioi (x / 2)) := by
    refine continuousOn_tsum (u := fun n => |w n| * rexp (-π * ((n : ℝ) + c) ^ 2 * (x / 2)))
      (fun n => by fun_prop) (summable_th hw hx2) fun n y hy => ?_
    rw [norm_th_term]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have hy' : x / 2 < y := hy
    have := mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg ((n : ℝ) + c))) (sub_nonneg.2 hy'.le)
    nlinarith
  exact (h.continuousAt (Ioi_mem_nhds (half_lt_self hx0))).continuousWithinAt

/-- Exponential decay: if `(n + c)² ≥ q₀` whenever `w n ≠ 0`, then for `x ≥ 1`,
`|θ(x)| ≤ θ_{|w|}(1) e^{−π q₀ (x − 1)}`. -/
lemma abs_th_le {w : ℤ → ℝ} {c : ℝ} (hw : Adm w c) {q0 : ℝ}
    (hq : ∀ n : ℤ, w n ≠ 0 → q0 ≤ ((n : ℝ) + c) ^ 2) {x : ℝ} (hx : 1 ≤ x) :
    |th w c x| ≤ (∑' n : ℤ, |w n| * rexp (-π * ((n : ℝ) + c) ^ 2 * 1)) *
      rexp (-π * q0 * (x - 1)) := by
  have hx0 : 0 < x := by linarith
  have hs := summable_th hw hx0
  rw [← tsum_mul_right]
  calc |th w c x| = ‖∑' n : ℤ, w n * rexp (-π * ((n : ℝ) + c) ^ 2 * x)‖ := by
        rw [Real.norm_eq_abs]; rfl
    _ ≤ ∑' n : ℤ, ‖w n * rexp (-π * ((n : ℝ) + c) ^ 2 * x)‖ :=
        norm_tsum_le_tsum_norm (hs.congr fun n => (norm_th_term w c x n).symm)
    _ ≤ _ := by
      refine Summable.tsum_le_tsum (fun n => ?_) (hs.congr fun n => (norm_th_term w c x n).symm)
        ((summable_th hw one_pos).mul_right _)
      rw [norm_th_term, mul_assoc |w n| (rexp _) (rexp _)]
      by_cases h0 : w n = 0
      · simp [h0]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hx)) (sub_nonneg.2 (hq n h0))
      nlinarith

/-! ## The four theta series -/

/-- `(−1)^n`. -/
noncomputable def wA (n : ℤ) : ℝ := (-1 : ℝ) ^ n.natAbs
/-- `1`. -/
noncomputable def wB (_ : ℤ) : ℝ := 1
/-- `n + 1/4`. -/
noncomputable def wO (n : ℤ) : ℝ := (n : ℝ) + 1 / 4
/-- `n sin(πn/2)`. -/
noncomputable def wS (n : ℤ) : ℝ := (chi n : ℝ) * n

/-- `θ_A(t) = Σ (−1)^n e^{−πn²t}`. -/
noncomputable def thA (t : ℝ) : ℝ := th wA 0 t
/-- `θ_B(t) = Σ e^{−π(n+1/2)²t}`. -/
noncomputable def thB (t : ℝ) : ℝ := th wB (1 / 2) t
/-- `θ_O(t) = Σ (n + 1/4) e^{−π(n+1/4)²t}`. -/
noncomputable def thO (t : ℝ) : ℝ := th wO (1 / 4) t
/-- `θ_S(t) = Σ n sin(πn/2) e^{−πn²t}`. -/
noncomputable def thS (t : ℝ) : ℝ := th wS 0 t

lemma adm_A : Adm wA 0 := fun n => by simp [wA]
lemma adm_B : Adm wB (1 / 2) := fun n => by simp [wB]
lemma adm_O : Adm wO (1 / 4) := fun n => by simp only [wO]; linarith
lemma adm_S : Adm wS 0 := fun n => by
  simp only [wS, add_zero, abs_mul]
  have : |(chi n : ℝ)| ≤ 1 := by unfold chi; split_ifs <;> simp
  nlinarith [abs_nonneg (n : ℝ), abs_nonneg (chi n : ℝ)]

lemma hasSum_A {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (-1 : ℝ) ^ n.natAbs * rexp (-π * (n : ℝ) ^ 2 * t)) (thA t) := by
  unfold thA; simpa only [wA, add_zero] using hasSum_th adm_A ht

lemma hasSum_B {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => rexp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t)) (thB t) := by
  unfold thB; simpa only [wB, one_mul] using hasSum_th adm_B ht

lemma hasSum_O {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => ((n : ℝ) + 1 / 4) * rexp (-π * ((n : ℝ) + 1 / 4) ^ 2 * t)) (thO t) := by
  unfold thO; simpa only [wO] using hasSum_th adm_O ht

lemma hasSum_sin {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (chi n : ℝ) * n * rexp (-π * (n : ℝ) ^ 2 * t)) (thS t) := by
  unfold thS; simpa only [wS, add_zero] using hasSum_th adm_S ht

/-! ## The two transformations, from Poisson summation -/

lemma fourier_val (n : ℤ) (x : ℝ) :
    fourier n (x : UnitAddCircle) = cexp (((2 * π * x * n : ℝ) : ℂ) * I) := by
  rw [fourier_coe_apply]; congr 1; push_cast; ring

lemma cexp_gauss (a x : ℝ) :
    cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2) = ((rexp (-π * x ^ 2 * a) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; congr 1; push_cast; ring

lemma re_negI (R θ : ℝ) : (-I * (R : ℂ) * cexp ((θ : ℂ) * I)).re = R * Real.sin θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [mul_add, neg_mul, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma summable_poisson {g : ℝ → ℂ} (hg : g =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ)) (x : ℝ) :
    Summable fun n : ℤ => g n * fourier n (x : UnitAddCircle) := by
  have h : Summable fun n : ℤ => g n :=
    summable_of_isBigO (Real.summable_abs_int_rpow (b := 2) (by norm_num))
      (hg.comp_tendsto Int.tendsto_coe_cofinite)
  refine Summable.of_norm_bounded h.norm fun n => ?_
  rw [norm_mul, fourier_val, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- `v e^{−πav²}` decays like `|v|^{−2}`. -/
lemma mul_gauss_isBigO {a : ℝ} (ha : 0 < a) :
    (fun v : ℝ => (v : ℂ) * cexp (-(π : ℂ) * (a : ℂ) * (v : ℂ) ^ 2)) =O[cocompact ℝ]
      fun x : ℝ => |x| ^ (-2 : ℝ) := by
  have h1 : (fun v : ℝ => (v : ℂ)) =O[cocompact ℝ] fun v : ℝ => |v| ^ (1 : ℝ) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun v => by simp [Real.rpow_one, Complex.norm_real])
  have h2 := (TDLean.FE.gaussian_isLittleO_cocompact ha (-3)).isBigO
  refine (h1.mul h2).congr_right fun v => ?_
  rw [← Real.rpow_add' (abs_nonneg v) (by norm_num)]; norm_num

/-- **Theta transformation (T1)**: `θ_B(u) = u^{−1/2} θ_A(1/u)`, i.e.
`Σ e^{−πu(n+1/2)²} = u^{−1/2} Σ (−1)^n e^{−πn²/u}` (Poisson summation at `x = 1/2`). -/
theorem thB_transform {u : ℝ} (hu : 0 < u) : thB u = 1 / Real.sqrt u * thA (1 / u) := by
  have hure : (0 : ℝ) < ((u : ℂ)).re := by simpa using hu
  have hinv : (0 : ℝ) < 1 / u := by positivity
  set f : ℝ → ℂ := fun x => cexp (-(π : ℂ) * (u : ℂ) * (x : ℂ) ^ 2) with hfdef
  have hcont : Continuous f := by rw [hfdef]; fun_prop
  have hFf : 𝓕 f = fun t : ℝ => ((1 / Real.sqrt u : ℝ) : ℂ) *
      cexp (-(π : ℂ) * ((1 / u : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
    rw [hfdef, fourier_gaussian_pi hure]
    funext t
    rw [TDLean.FE.cpow_half_eq_sqrt hu.le]
    congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  have hdecay : f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) :=
    (TDLean.FE.gaussian_isLittleO_cocompact hu (-2)).isBigO
  have hdecayF : 𝓕 f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    rw [hFf]; exact ((TDLean.FE.gaussian_isLittleO_cocompact hinv (-2)).isBigO).const_mul_left _
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont (b := 2) (by norm_num)
    hdecay hdecayF (1 / 2)
  have hL : HasSum (fun n : ℤ => f (1 / 2 + n)) (thB u : ℂ) := by
    refine (Complex.hasSum_ofReal.mpr (hasSum_B hu)).congr_fun fun n => ?_
    simp only [hfdef]
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hR : HasSum (fun n : ℤ => (𝓕 f n * fourier n ((1 / 2 : ℝ) : UnitAddCircle)).re)
      (1 / Real.sqrt u * thA (1 / u)) := by
    refine ((hasSum_A hinv).mul_left (1 / Real.sqrt u)).congr_fun fun n => ?_
    rw [hFf, fourier_val]
    simp only []
    rw [cexp_gauss, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      cos_half]
    ring
  have h := Complex.hasSum_re (summable_poisson hdecayF (1 / 2)).hasSum
  rw [← hpois, hL.tsum_eq, Complex.ofReal_re] at h
  exact h.unique hR

/-- **Theta transformation (T2)**: `θ_O(a) = a^{−3/2} θ_S(1/a)`, i.e.
`Σ (n + 1/4) e^{−πa(n+1/4)²} = a^{−3/2} Σ n sin(πn/2) e^{−πn²/a}` (Poisson summation at
`x = 1/4` for `u e^{−πau²}`, whose Fourier transform is `−i ξ a^{−3/2} e^{−πξ²/a}`). -/
theorem thO_transform {a : ℝ} (ha : 0 < a) : thO a = 1 / (a * Real.sqrt a) * thS (1 / a) := by
  have hare : (0 : ℝ) < ((a : ℂ)).re := by simpa using ha
  have hinv : (0 : ℝ) < 1 / a := by positivity
  have hpa : (0 : ℝ) < ((π : ℂ) * (a : ℂ)).re := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]; positivity
  set g : ℝ → ℂ := fun x => cexp (-(π : ℂ) * (a : ℂ) * (x : ℂ) ^ 2) with hgdef
  set f : ℝ → ℂ := fun x => (x : ℂ) * g x with hfdef
  have hgd : ∀ x : ℝ, HasDerivAt g (-2 * (π : ℂ) * (a : ℂ) * f x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have h2 := ((h1.pow 2).const_mul (-(π : ℂ) * (a : ℂ))).cexp
    simp only [Pi.pow_apply] at h2
    convert h2 using 1
    simp only [hfdef, hgdef]
    ring_nf
  have hderiv : deriv g = fun x => (-2 * (π : ℂ) * (a : ℂ)) * f x :=
    funext fun x => (hgd x).deriv
  have hg_int : Integrable g := by
    have := integrable_cexp_neg_mul_sq hpa
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [hgdef]; ring_nf
  have hf_int : Integrable f := by
    have := integrable_mul_cexp_neg_mul_sq hpa
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [hfdef, hgdef]; ring_nf
  have hFd := Real.fourier_deriv hg_int (fun x => (hgd x).differentiableAt)
    (by rw [hderiv]; exact hf_int.const_mul _)
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpne : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsne : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ha).ne'
  have hFf : 𝓕 f = fun t : ℝ => (-I * ((1 / (a * Real.sqrt a) : ℝ) : ℂ)) *
      ((t : ℂ) * cexp (-(π : ℂ) * ((1 / a : ℝ) : ℂ) * (t : ℂ) ^ 2)) := by
    funext t
    have h1 : 𝓕 f t = (-1 / (2 * (π : ℂ) * (a : ℂ))) * 𝓕 (deriv g) t := by
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      refine Eq.trans ?_ (MeasureTheory.integral_const_mul _ _)
      congr 1; funext v
      rw [hderiv]
      simp only [smul_eq_mul]
      field_simp
    rw [h1, hFd, fourier_gaussian_pi hare]
    simp only [smul_eq_mul]
    rw [TDLean.FE.cpow_half_eq_sqrt ha.le]
    have e : -(π : ℂ) * ((1 / a : ℝ) : ℂ) * (t : ℂ) ^ 2 = -(π : ℂ) / (a : ℂ) * (t : ℂ) ^ 2 := by
      push_cast; ring
    rw [e]
    generalize cexp (-(π : ℂ) / (a : ℂ) * (t : ℂ) ^ 2) = E
    push_cast
    field_simp
  have hcont : Continuous f := by rw [hfdef, hgdef]; fun_prop
  have hdecay : f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := mul_gauss_isBigO ha
  have hdecayF : 𝓕 f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    rw [hFf]; exact (mul_gauss_isBigO hinv).const_mul_left _
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont (b := 2) (by norm_num)
    hdecay hdecayF (1 / 4)
  have hL : HasSum (fun n : ℤ => f (1 / 4 + n)) (thO a : ℂ) := by
    refine (Complex.hasSum_ofReal.mpr (hasSum_O ha)).congr_fun fun n => ?_
    simp only [hfdef, hgdef]
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hR : HasSum (fun n : ℤ => (𝓕 f n * fourier n ((1 / 4 : ℝ) : UnitAddCircle)).re)
      (1 / (a * Real.sqrt a) * thS (1 / a)) := by
    refine ((hasSum_sin hinv).mul_left (1 / (a * Real.sqrt a))).congr_fun fun n => ?_
    rw [hFf, fourier_val]
    simp only []
    rw [cexp_gauss]
    have e : (-I * ((1 / (a * Real.sqrt a) : ℝ) : ℂ)) * (((n : ℝ) : ℂ) *
        ((rexp (-π * (n : ℝ) ^ 2 * (1 / a)) : ℝ) : ℂ)) * cexp (((2 * π * (1 / 4) * n : ℝ) : ℂ) * I)
        = -I * ((1 / (a * Real.sqrt a) * n * rexp (-π * (n : ℝ) ^ 2 * (1 / a)) : ℝ) : ℂ) *
          cexp (((2 * π * (1 / 4) * n : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [e, re_negI, sin_quarter]
    ring
  have h := Complex.hasSum_re (summable_poisson hdecayF (1 / 4)).hasSum
  rw [← hpois, hL.tsum_eq, Complex.ofReal_re] at h
  exact h.unique hR

/-! ## The theta function of `y² = x³ − x` -/

/-- Lattice coefficient: `(−1)^c a` if `a ≡ 1 (mod 4)`, else `0`. -/
noncomputable def tc (x : ℤ × ℤ) : ℝ := if x.1 % 4 = 1 then (-1 : ℝ) ^ x.2.natAbs * x.1 else 0

/-- The norm form `a² + 4c²`. -/
def nrm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 + 4 * x.2 ^ 2

/-- One term of the theta series `Σ (−1)^c a e^{−2π (a² + 4c²) y}`. -/
noncomputable def term (y : ℝ) (x : ℤ × ℤ) : ℝ := tc x * rexp (-2 * π * nrm x * y)

/-- **The theta function** `F(y) = f(iy)`, `f = η(4τ)²η(8τ)²`, as a product of two
one-dimensional theta series: `Σ_c (−1)^c e^{−8πc²y}` times `Σ_{a ≡ 1 (4)} a e^{−2πa²y}`. -/
noncomputable def F (y : ℝ) : ℝ := thA (8 * y) * (4 * thO (32 * y))

lemma summable_abs_of_summable {ι : Type*} {f : ι → ℝ} (h : Summable f) : Summable fun i => ‖f i‖ :=
  summable_norm_iff.mpr h

theorem hasSum_F {y : ℝ} (hy : 0 < y) : HasSum (term y) (F y) := by
  have hA := hasSum_A (t := 8 * y) (by positivity)
  have hB := (hasSum_O (t := 32 * y) (by positivity)).mul_left 4
  have hP := hA.mul hB (summable_mul_of_summable_norm (summable_abs_of_summable hA.summable)
    (summable_abs_of_summable hB.summable))
  let g : ℤ × ℤ → ℤ × ℤ := fun p => (4 * p.2 + 1, p.1)
  have hg : Function.Injective g := by
    intro p q h
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext h.2 (by omega)
  have hzero : ∀ x, x ∉ Set.range g → term y x = 0 := by
    intro x hx
    have : x.1 % 4 ≠ 1 := by
      intro h1
      exact hx ⟨(x.2, x.1 / 4), by simp only [g]; ext <;> simp <;> omega⟩
    simp [term, tc, this]
  rw [← hg.hasSum_iff hzero]
  convert hP using 1
  ext p
  simp only [Function.comp, g, term, tc, nrm]
  rw [if_pos (by omega)]
  have e : rexp (-2 * π * (((4 * p.2 + 1) ^ 2 + 4 * p.1 ^ 2 : ℤ) : ℝ) * y) =
      rexp (-π * (p.1 : ℝ) ^ 2 * (8 * y)) * rexp (-π * ((p.2 : ℝ) + 1 / 4) ^ 2 * (32 * y)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [e]; push_cast; ring

/-! ## The lattice identity `θ_B · θ_S = 4 F` -/

lemma sgn_int (c : ℤ) : (-1 : ℝ) ^ c.natAbs = ((if c % 2 = 0 then 1 else -1 : ℤ) : ℝ) := by
  rcases Nat.even_or_odd c.natAbs with h | h
  · rw [h.neg_one_pow]
    have : c % 2 = 0 := Int.even_iff.mp (Int.natAbs_even.mp h)
    simp [this]
  · rw [h.neg_one_pow]
    have : c % 2 = 1 := Int.odd_iff.mp (Int.natAbs_odd.mp h)
    simp [this]

lemma chi_shift (u c : ℤ) (hu : u % 2 = 1) :
    chi (u + 2 * c) = (if c % 2 = 0 then 1 else -1) * chi u := by
  unfold chi; split_ifs <;> omega

lemma chi_even (u : ℤ) (hu : u % 2 = 0) : chi u = 0 := by
  unfold chi; split_ifs <;> omega

/-- The symmetric lattice function `χ(u+v)(u+v) e^{−2π(u²+v²)y}`. -/
noncomputable def G (y : ℝ) (x : ℤ × ℤ) : ℝ :=
  (chi (x.1 + x.2) : ℝ) * ((x.1 + x.2 : ℤ) : ℝ) * rexp (-2 * π * ((x.1 ^ 2 + x.2 ^ 2 : ℤ) : ℝ) * y)

lemma hasSum_G {y : ℝ} (hy : 0 < y) : HasSum (G y) (thB (4 * y) * thS y) := by
  have hE := hasSum_B (t := 4 * y) (by positivity)
  have hS := hasSum_sin hy
  have hP := hE.mul hS (summable_mul_of_summable_norm (summable_abs_of_summable hE.summable)
    (summable_abs_of_summable hS.summable))
  -- drop the even `n`
  let g1 : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, 2 * p.2 + 1)
  have hg1 : Function.Injective g1 := by
    intro p q h; simp only [g1, Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
  have hz1 : ∀ x, x ∉ Set.range g1 →
      rexp (-π * ((x.1 : ℝ) + 1 / 2) ^ 2 * (4 * y)) *
        ((chi x.2 : ℝ) * x.2 * rexp (-π * (x.2 : ℝ) ^ 2 * y)) = 0 := by
    intro x hx
    have : x.2 % 2 = 0 := by
      by_contra h
      exact hx ⟨(x.1, x.2 / 2), by simp only [g1]; ext <;> simp <;> omega⟩
    simp [chi_even _ this]
  have h1 := (hg1.hasSum_iff hz1).mpr hP
  -- change variables `(j, k) ↦ (j + k + 1, k − j)`
  let g2 : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 + p.2 + 1, p.2 - p.1)
  have hg2 : Function.Injective g2 := by
    intro p q h; simp only [g2, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hz2 : ∀ x, x ∉ Set.range g2 → G y x = 0 := by
    intro x hx
    have : (x.1 + x.2) % 2 = 0 := by
      by_contra h
      exact hx ⟨((x.1 - x.2 - 1) / 2, (x.1 + x.2 - 1) / 2), by
        simp only [g2]; ext <;> simp <;> omega⟩
    simp [G, chi_even _ this]
  rw [← hg2.hasSum_iff hz2]
  convert h1 using 1
  ext p
  simp only [Function.comp, g1, g2, G]
  rw [show p.1 + p.2 + 1 + (p.2 - p.1) = 2 * p.2 + 1 by ring]
  have e : rexp (-2 * π * (((p.1 + p.2 + 1) ^ 2 + (p.2 - p.1) ^ 2 : ℤ) : ℝ) * y) =
      rexp (-π * ((p.1 : ℝ) + 1 / 2) ^ 2 * (4 * y)) *
        rexp (-π * (((2 * p.2 + 1 : ℤ) : ℝ)) ^ 2 * y) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [e]; ring

/-- `G` restricted to odd first coordinate. -/
noncomputable def G1 (y : ℝ) (x : ℤ × ℤ) : ℝ := if x.1 % 2 = 1 then G y x else 0

lemma G_zero (y : ℝ) (x : ℤ × ℤ) (h : (x.1 + x.2) % 2 = 0) : G y x = 0 := by
  rw [G, chi_even _ h, Int.cast_zero, zero_mul, zero_mul]

lemma G_swap (y : ℝ) (x : ℤ × ℤ) : G y x.swap = G y x := by
  simp only [G, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm x.2 x.1, add_comm (x.2 ^ 2) (x.1 ^ 2)]

lemma G_eq (y : ℝ) (x : ℤ × ℤ) : G y x = G1 y x + G1 y x.swap := by
  unfold G1
  rw [G_swap, Prod.fst_swap]
  by_cases h1 : x.1 % 2 = 1 <;> by_cases h2 : x.2 % 2 = 1
  · rw [if_pos h1, if_pos h2, G_zero y x (by omega), add_zero]
  · rw [if_pos h1, if_neg h2, add_zero]
  · rw [if_neg h1, if_pos h2, zero_add]
  · rw [if_neg h1, if_neg h2, G_zero y x (by omega), add_zero]

lemma abs_G1_le (y : ℝ) (x : ℤ × ℤ) : ‖G1 y x‖ ≤ ‖G y x‖ := by
  unfold G1; split_ifs <;> simp

/-- `K(u, c) = χ(u) (−1)^c u e^{−2π(u² + 4c²)y}` for odd `u`. -/
noncomputable def K (y : ℝ) (x : ℤ × ℤ) : ℝ :=
  if x.1 % 2 = 1 then (chi x.1 : ℝ) * (-1 : ℝ) ^ x.2.natAbs * x.1 *
    rexp (-2 * π * ((x.1 ^ 2 + 4 * x.2 ^ 2 : ℤ) : ℝ) * y) else 0

lemma hasSum_K {y : ℝ} (hy : 0 < y) : HasSum (K y) (thB (4 * y) * thS y / 2) := by
  have hG := hasSum_G hy
  have hs1 : Summable (G1 y) :=
    Summable.of_norm_bounded (summable_abs_of_summable hG.summable) (abs_G1_le y)
  obtain ⟨s1, h1⟩ := hs1
  have h1s : HasSum (G1 y ∘ (Equiv.prodComm ℤ ℤ)) s1 := (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr h1
  have h2 : HasSum (G y) (2 * s1) := by
    rw [two_mul]
    have := h1.add h1s
    refine this.congr_fun ?_
    intro x
    exact G_eq y x
  have hs1v : s1 = thB (4 * y) * thS y / 2 := by
    rw [hG.unique h2]; ring
  -- restrict to even second coordinate
  let g : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, 2 * p.2)
  have hg : Function.Injective g := by
    intro p q h; simp only [g, Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
  have hz : ∀ x, x ∉ Set.range g → G1 y x = 0 := by
    intro x hx
    have : x.2 % 2 = 1 := by
      by_contra h
      exact hx ⟨(x.1, x.2 / 2), by simp only [g]; ext <;> simp <;> omega⟩
    unfold G1; split_ifs with h
    · simp [G, chi_even (x.1 + x.2) (by omega)]
    · rfl
  have h3 := (hg.hasSum_iff hz).mpr h1
  -- symmetrise `c ↦ −c`
  let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  have h3n : HasSum ((G1 y ∘ g) ∘ e) s1 := e.hasSum_iff.mpr h3
  have h4 := (h3.add h3n).div_const 2
  rw [hs1v.symm]
  rw [show (s1 + s1) / 2 = s1 by ring] at h4
  refine h4.congr_fun ?_
  intro p
  simp only [Function.comp, g, G1, G, K, e, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    id, Equiv.neg_apply]
  split_ifs with hu
  · rw [chi_shift p.1 p.2 hu, show p.1 + 2 * -p.2 = p.1 + 2 * (-p.2) by ring,
      chi_shift p.1 (-p.2) hu, sgn_int p.2]
    have hc : (-p.2) % 2 = 0 ↔ p.2 % 2 = 0 := by omega
    have e1 : ((p.1 ^ 2 + (2 * p.2) ^ 2 : ℤ) : ℝ) = ((p.1 ^ 2 + 4 * p.2 ^ 2 : ℤ) : ℝ) := by
      push_cast; ring
    have e2 : ((p.1 ^ 2 + (2 * -p.2) ^ 2 : ℤ) : ℝ) = ((p.1 ^ 2 + 4 * p.2 ^ 2 : ℤ) : ℝ) := by
      push_cast; ring
    rw [e1, e2]
    by_cases h0 : p.2 % 2 = 0
    · simp only [h0, hc.mpr h0, if_true]; push_cast; ring
    · simp only [h0, (not_congr hc).mpr h0, if_false]; push_cast; ring
  · simp

lemma K_eq (y : ℝ) (x : ℤ × ℤ) : K y x = term y x + term y (-x.1, x.2) := by
  have hn : ((nrm (-x.1, x.2) : ℤ) : ℝ) = ((x.1 ^ 2 + 4 * x.2 ^ 2 : ℤ) : ℝ) := by
    simp only [nrm]; push_cast; ring
  have hn' : ((nrm x : ℤ) : ℝ) = ((x.1 ^ 2 + 4 * x.2 ^ 2 : ℤ) : ℝ) := rfl
  simp only [K, term, tc, hn, hn']
  by_cases h1 : x.1 % 4 = 1
  · have h2 : ¬ (-x.1) % 4 = 1 := by omega
    have hc : chi x.1 = 1 := by unfold chi; simp [h1]
    rw [if_pos (by omega), if_pos h1, if_neg h2, hc]; push_cast; ring
  · by_cases h3 : x.1 % 4 = 3
    · have h2 : (-x.1) % 4 = 1 := by omega
      have hc : chi x.1 = -1 := by unfold chi; simp [h3]
      rw [if_pos (by omega), if_neg h1, if_pos h2, hc]; push_cast; ring
    · have h2 : ¬ (-x.1) % 4 = 1 := by omega
      rw [if_neg (by omega), if_neg h1, if_neg h2]; ring

/-- **The lattice identity**: `θ_B(4y) · θ_S(y) = 4 F(y)`. -/
theorem even_sin_eq {y : ℝ} (hy : 0 < y) : thB (4 * y) * thS y = 4 * F y := by
  have hT := hasSum_F hy
  let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)
  have hTn : HasSum (term y ∘ e) (F y) := e.hasSum_iff.mpr hT
  have hS : HasSum (K y) (F y + F y) := by
    refine (hT.add hTn).congr_fun ?_
    intro x
    simp only [Function.comp, e, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
      Equiv.neg_apply]
    exact K_eq y x
  have := (hasSum_K hy).unique hS
  linarith

/-! ## The transformation law `F(1/(32y)) = 32 y² F(y)` -/

/-- **Theta transformation** (the Fricke involution on `η(4τ)²η(8τ)²`, root number `+1`). -/
theorem F_transform {y : ℝ} (hy : 0 < y) : F (1 / (32 * y)) = 32 * y ^ 2 * F y := by
  have h4y : (0 : ℝ) < 4 * y := by positivity
  have hA : thA (1 / (4 * y)) = Real.sqrt (4 * y) * thB (4 * y) := by
    have h := thB_transform h4y
    have hs : 0 < Real.sqrt (4 * y) := Real.sqrt_pos.mpr h4y
    rw [h]; field_simp
  have hO : thO (1 / y) = y * Real.sqrt y * thS y := by
    have h := thO_transform (a := 1 / y) (by positivity)
    rw [h, one_div_one_div, Real.sqrt_div' _ hy.le, Real.sqrt_one]
    have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    field_simp
  have h2 : Real.sqrt (4 * y) = 2 * Real.sqrt y := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
  have key := even_sin_eq hy
  unfold F
  rw [show 8 * (1 / (32 * y)) = 1 / (4 * y) by field_simp; ring,
    show 32 * (1 / (32 * y)) = 1 / y by field_simp, hA, hO, h2]
  unfold F at key
  calc 2 * Real.sqrt y * thB (4 * y) * (4 * (y * Real.sqrt y * thS y))
      = 8 * y * (Real.sqrt y * Real.sqrt y) * (thB (4 * y) * thS y) := by ring
    _ = _ := by rw [h3, key]; ring

/-! ## Continuity and decay of `F` -/

lemma continuousOn_F : ContinuousOn F (Ioi 0) := by
  have h1 : ContinuousOn (fun y : ℝ => thA (8 * y)) (Ioi 0) :=
    (continuousOn_th adm_A).comp (continuousOn_const.mul continuousOn_id)
      (fun y (hy : 0 < y) => show (0 : ℝ) < 8 * y by positivity)
  have h2 : ContinuousOn (fun y : ℝ => thO (32 * y)) (Ioi 0) :=
    (continuousOn_th adm_O).comp (continuousOn_const.mul continuousOn_id)
      (fun y (hy : 0 < y) => show (0 : ℝ) < 32 * y by positivity)
  exact h1.mul (continuousOn_const.mul h2)

lemma wO_sq (n : ℤ) : (1 / 16 : ℝ) ≤ ((n : ℝ) + 1 / 4) ^ 2 := by
  rcases le_or_gt 0 n with h | h
  · have : (0 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt h)
    nlinarith

lemma F_isBigO : ∃ p, 0 < p ∧ F =O[atTop] fun y => rexp (-p * y) := by
  set CA := ∑' n : ℤ, |wA n| * rexp (-π * ((n : ℝ) + 0) ^ 2 * 1) with hCA
  set CO := ∑' n : ℤ, |wO n| * rexp (-π * ((n : ℝ) + 1 / 4) ^ 2 * 1) with hCO
  have hCA0 : 0 ≤ CA := tsum_nonneg fun n => by positivity
  refine ⟨2 * π, by positivity, IsBigO.of_bound (CA * (4 * (CO * rexp (π / 16)))) ?_⟩
  filter_upwards [eventually_ge_atTop (1 / 8 : ℝ)] with y hy
  have h8 : 1 ≤ 8 * y := by linarith
  have h32 : 1 ≤ 32 * y := by linarith
  have hA := abs_th_le adm_A (q0 := 0) (fun n _ => sq_nonneg _) h8
  have hO := abs_th_le adm_O (q0 := 1 / 16) (fun n _ => wO_sq n) h32
  have e1 : rexp (-π * 0 * (8 * y - 1)) = 1 := by simp
  have e2 : rexp (-π * (1 / 16) * (32 * y - 1)) = rexp (π / 16) * rexp (-(2 * π) * y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, mul_one] at hA
  rw [e2] at hO
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  unfold F thA thO
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc |th wA 0 (8 * y)| * (4 * |th wO (1 / 4) (32 * y)|)
      ≤ CA * (4 * (CO * (rexp (π / 16) * rexp (-(2 * π) * y)))) :=
        mul_le_mul hA (by linarith) (by positivity) hCA0
    _ = CA * (4 * (CO * rexp (π / 16))) * rexp (-(2 * π) * y) := by ring

/-! ## The Mellin transform and its functional equation -/

lemma isBigO_rpow_of_exp {g : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (h : g =O[atTop] fun x => rexp (-p * x))
    (r : ℝ) : g =O[atTop] fun x => x ^ r :=
  h.trans (isLittleO_exp_neg_mul_rpow_atTop hp r).isBigO

/-- `φ(x) = F(x/√32)`, the theta function normalised for the involution `x ↦ 1/x`. -/
noncomputable def phi (x : ℝ) : ℝ := F (x / Real.sqrt 32)

lemma sqrt32_pos : (0 : ℝ) < Real.sqrt 32 := Real.sqrt_pos.mpr (by norm_num)
lemma sqrt32_sq : Real.sqrt 32 ^ 2 = 32 := Real.sq_sqrt (by norm_num)

theorem phi_feq {x : ℝ} (hx : 0 < x) : phi (1 / x) = x ^ 2 * phi x := by
  have hy : 0 < x / Real.sqrt 32 := div_pos hx sqrt32_pos
  have h := F_transform hy
  have e : 1 / (32 * (x / Real.sqrt 32)) = 1 / x / Real.sqrt 32 := by
    have := sqrt32_pos.ne'
    field_simp
    nlinarith [sqrt32_sq]
  unfold phi
  rw [← e, h, div_pow, sqrt32_sq]
  field_simp

lemma phi_isBigO (r : ℝ) : phi =O[atTop] fun x => x ^ r := by
  obtain ⟨p, hp, h⟩ := F_isBigO
  have t : Tendsto (fun x : ℝ => x / Real.sqrt 32) atTop atTop :=
    tendsto_id.atTop_div_const sqrt32_pos
  refine isBigO_rpow_of_exp (p := p / Real.sqrt 32) (div_pos hp sqrt32_pos) ?_ r
  refine ((h.comp_tendsto t).congr_left (fun x => rfl)).congr_right ?_
  intro x; simp only [Function.comp]; ring_nf

/-- `φ(x) = x^{−2} φ(1/x)`. -/
lemma phi_eq_inv {x : ℝ} (hx : 0 < x) : phi x = x ^ (-2 : ℝ) * phi x⁻¹ := by
  have h := phi_feq (inv_pos.mpr hx)
  rw [one_div, inv_inv] at h
  rw [h, Real.rpow_neg hx.le, Real.rpow_two, inv_pow]

/-- Rapid decay at `0`, from the functional equation. -/
lemma phi_isBigO_zero (b : ℝ) : phi =O[𝓝[>] 0] fun x => x ^ (-b) := by
  have h1 := (phi_isBigO (b - 2)).comp_tendsto tendsto_inv_nhdsGT_zero
  have h2 : (fun x : ℝ => x ^ (-2 : ℝ)) =O[𝓝[>] 0] fun x : ℝ => x ^ (-2 : ℝ) := isBigO_refl _ _
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  refine (h2.mul h1).congr' ?_ ?_
  · filter_upwards [hpos] with x hx
    simp only [Function.comp]
    exact (phi_eq_inv hx).symm
  · filter_upwards [hpos] with x hx
    simp only [Function.comp]
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
    ring_nf

lemma continuousOn_phi : ContinuousOn phi (Ioi 0) :=
  continuousOn_F.comp (continuousOn_id.div_const _)
    (fun x (hx : 0 < x) => show (0 : ℝ) < x / Real.sqrt 32 from div_pos hx sqrt32_pos)

/-- `φ` as a complex-valued function. -/
noncomputable def phiC (x : ℝ) : ℂ := (phi x : ℂ)

lemma phiC_int : LocallyIntegrableOn phiC (Ioi 0) :=
  (Complex.continuous_ofReal.comp_continuousOn continuousOn_phi).locallyIntegrableOn
    measurableSet_Ioi

lemma phiC_of_real {l : Filter ℝ} {g : ℝ → ℝ} (h : phi =O[l] g) : phiC =O[l] g := by
  refine isBigO_norm_left.mp ((h.norm_left).congr_left fun x => ?_)
  simp [phiC, Complex.norm_real]

/-- **The completed L-function** `Λ(s) = ∫₀^∞ φ(x) x^{s−1} dx`. -/
noncomputable def Lambda (s : ℂ) : ℂ := mellin phiC s

/-- `Λ` is entire. -/
theorem differentiable_Lambda : Differentiable ℂ Lambda := fun s =>
  mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1) phiC_int
    (phiC_of_real (phi_isBigO _)) (by linarith) (phiC_of_real (phi_isBigO_zero _)) (by linarith)

/-- **The functional equation** `Λ(2 − s) = Λ(s)`. -/
theorem Lambda_feq (s : ℂ) : Lambda (2 - s) = Lambda s := by
  have h : mellin phiC s = mellin (fun t : ℝ => (t : ℂ) ^ (-2 : ℂ) • phiC t⁻¹) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    simp only [smul_eq_mul]
    congr 1
    rw [phiC, phiC, phi_eq_inv ht, Complex.ofReal_mul, Complex.ofReal_cpow ht.le]
    push_cast; rfl
  unfold Lambda
  rw [h, mellin_cpow_smul, mellin_comp_inv]
  congr 1; ring

/-! ## The Dirichlet series -/

set_option backward.isDefEq.respectTransparency false in
/-- The Mellin transform of `Σ aᵢ e^{−pᵢ t}` is `Γ(s) Σ aᵢ pᵢ^{−s}` (reproves mathlib's
`hasSum_mellin`, whose file imports the banned `Gamma.Deligne`). -/
lemma mellin_hasSum {ι : Type*} [Countable ι] {a : ι → ℂ} {p : ι → ℝ} {F : ℝ → ℂ} {s : ℂ}
    (hp : ∀ i, a i = 0 ∨ 0 < p i) (hs : 0 < s.re)
    (hF : ∀ t ∈ Ioi 0, HasSum (fun i ↦ a i * rexp (-p i * t)) (F t))
    (h_sum : Summable fun i ↦ ‖a i‖ / (p i) ^ s.re) :
    HasSum (fun i ↦ Gamma s * a i / p i ^ s) (mellin F s) := by
  simp_rw [mellin, smul_eq_mul, ← setIntegral_congr_fun measurableSet_Ioi
    (fun t ht ↦ congr_arg _ (hF t ht).tsum_eq), ← tsum_mul_left]
  convert hasSum_integral_of_summable_integral_norm
    (F := fun i t ↦ t ^ (s - 1) * (a i * rexp (-p i * t))) (fun i ↦ ?_) ?_ using 2 with i
  · simp_rw [← mul_assoc, mul_comm _ (a _), mul_assoc (a _), mul_div_assoc, integral_const_mul]
    rcases hp i with hai | hpi
    · rw [hai, zero_mul, zero_mul]
    have := integral_cpow_mul_exp_neg_mul_Ioi hs hpi
    simp_rw [← ofReal_mul, ← ofReal_neg, ← ofReal_exp, ← neg_mul (p i)] at this
    rw [this, one_div, inv_cpow _ _ (arg_ofReal_of_nonneg hpi.le ▸ pi_pos.ne), div_eq_inv_mul]
  · rcases hp i with hai | hpi
    · simp [hai]
    simp_rw [← mul_assoc, mul_comm _ (a i), mul_assoc]
    have := Complex.GammaIntegral_convergent hs
    rw [← mul_zero (p i), ← integrableOn_Ioi_comp_mul_left_iff _ _ hpi] at this
    refine (IntegrableOn.congr_fun (this.const_mul (1 / p i ^ (s - 1)))
      (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi).const_mul _
    simp_rw [mul_comm (↑(rexp _) : ℂ), ← mul_assoc, neg_mul, ofReal_mul]
    rw [mul_cpow_ofReal_nonneg hpi.le ht.le, ← mul_assoc, one_div, inv_mul_cancel₀, one_mul]
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl (ofReal_ne_zero.mpr hpi.ne')
  · apply Summable.of_norm
    convert h_sum.mul_left (Real.Gamma s.re) using 2 with i
    simp_rw [← mul_assoc, mul_comm _ (a i), mul_assoc, norm_mul (a i), integral_const_mul]
    rw [← mul_div_assoc, mul_comm (Real.Gamma _), mul_div_assoc, norm_mul ‖a i‖, norm_norm]
    rcases hp i with hai | hpi
    · simp [hai]
    congr 1
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hpi
    simp_rw [← neg_mul (p i), one_div, inv_rpow hpi.le, ← div_eq_inv_mul] at this
    rw [norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _)), ← this]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
    rw [norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp,
      norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]

set_option backward.isDefEq.respectTransparency false in
/-- The special case `pᵢ = π qᵢ` (reproves mathlib's `hasSum_mellin_pi_mul`). -/
lemma mellin_hasSum_pi {ι : Type*} [Countable ι] {a : ι → ℂ} {q : ι → ℝ} {F : ℝ → ℂ} {s : ℂ}
    (hq : ∀ i, a i = 0 ∨ 0 < q i) (hs : 0 < s.re)
    (hF : ∀ t ∈ Ioi 0, HasSum (fun i ↦ a i * rexp (-π * q i * t)) (F t))
    (h_sum : Summable fun i ↦ ‖a i‖ / (q i) ^ s.re) :
    HasSum (fun i ↦ π ^ (-s) * Gamma s * a i / q i ^ s) (mellin F s) := by
  have hp i : a i = 0 ∨ 0 < π * q i := by rcases hq i with h | h <;> simp [h, pi_pos]
  convert mellin_hasSum hp hs (by simpa using hF) ?_ using 2 with i
  · have : a i / ↑(π * q i) ^ s = π ^ (-s) * a i / q i ^ s := by
      rcases hq i with h | h
      · simp [h]
      · rw [ofReal_mul, mul_cpow_ofReal_nonneg pi_pos.le h.le, ← div_div, cpow_neg,
          ← div_eq_inv_mul]
    simp_rw [mul_div_assoc, this]
    ring_nf
  · have (i : _) : ‖a i‖ / ↑(π * q i) ^ s.re = π ^ (-s.re) * ‖a i‖ / q i ^ s.re := by
      rcases hq i with h | h
      · simp [h]
      · rw [mul_rpow pi_pos.le h.le, ← div_div, rpow_neg pi_pos.le, ← div_eq_inv_mul]
    simpa only [this, mul_div_assoc] using h_sum.mul_left _

lemma summable_lat {k : ℝ} (hk : 2 < k) : Summable fun x : ℤ × ℤ => ‖x‖ ^ (-k) := by
  have h := EisensteinSeries.summable_one_div_norm_rpow hk
  rw [← (finTwoArrowEquiv ℤ).summable_iff]
  refine h.congr fun v => ?_
  simp only [Function.comp, finTwoArrowEquiv_apply, EisensteinSeries.norm_eq_max_natAbs,
    Prod.norm_def, Int.norm_eq_abs, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  rfl

lemma norm_le_nrm (x : ℤ × ℤ) : ‖x‖ ^ 2 ≤ ((nrm x : ℤ) : ℝ) := by
  rw [Prod.norm_def, Int.norm_eq_abs, Int.norm_eq_abs]
  simp only [nrm]; push_cast
  rcases le_total |(x.1 : ℝ)| |(x.2 : ℝ)| with h | h
  · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg (x.1 : ℝ)]
  · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg (x.2 : ℝ)]

lemma tc_zero_or (x : ℤ × ℤ) :
    tc x = 0 ∨ (|tc x| ≤ ‖x‖ ∧ 1 ≤ ‖x‖ ∧ (1 : ℝ) ≤ ((nrm x : ℤ) : ℝ)) := by
  unfold tc
  split_ifs with h
  · right
    have h1 : |(x.1 : ℝ)| ≤ ‖x‖ := by
      rw [Prod.norm_def, Int.norm_eq_abs]; exact le_max_left _ _
    have h2 : (1 : ℝ) ≤ |(x.1 : ℝ)| := by
      have : x.1 ≠ 0 := by omega
      exact_mod_cast Int.one_le_abs this
    refine ⟨?_, h2.trans h1, ?_⟩
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact h1
    · have : (1 : ℤ) ≤ nrm x := by
        simp only [nrm]; nlinarith [sq_nonneg x.2, Int.one_le_abs (show x.1 ≠ 0 by omega),
          sq_abs x.1, abs_nonneg x.1]
      exact_mod_cast this
  · left; rfl

/-- `|tc x| / nrm(x)^σ` is summable for `σ > 3/2`. -/
lemma summable_tc {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun x : ℤ × ℤ => |tc x| / ((nrm x : ℤ) : ℝ) ^ σ := by
  refine (summable_lat (k := 2 * σ - 1) (by linarith)).of_nonneg_of_le
    (fun x => div_nonneg (abs_nonneg _) (Real.rpow_nonneg (by
      have := norm_le_nrm x; nlinarith [norm_nonneg x]) _)) (fun x => ?_)
  rcases tc_zero_or x with h | ⟨h1, h2, h3⟩
  · rw [h, abs_zero, zero_div]; exact Real.rpow_nonneg (norm_nonneg _) _
  · have hx : 0 < ‖x‖ := by linarith
    have hn : (‖x‖ ^ 2) ^ σ ≤ ((nrm x : ℤ) : ℝ) ^ σ :=
      Real.rpow_le_rpow (by positivity) (norm_le_nrm x) (by linarith)
    have e : (‖x‖ ^ 2) ^ σ = ‖x‖ ^ (2 * σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
    rw [e] at hn
    have hp : 0 < ‖x‖ ^ (2 * σ) := Real.rpow_pos_of_pos hx _
    calc |tc x| / ((nrm x : ℤ) : ℝ) ^ σ ≤ ‖x‖ / ‖x‖ ^ (2 * σ) :=
          div_le_div₀ hx.le h1 hp hn
      _ = ‖x‖ ^ (-(2 * σ - 1)) := by
          rw [show -(2 * σ - 1) = 1 - 2 * σ by ring, Real.rpow_sub hx, Real.rpow_one]

/-- The theta coefficients `c_n = Σ_{a ≡ 1 (4), a² + 4c² = n} (−1)^c a` (as in `BSDThetaCoeff`). -/
noncomputable def cfC (n : ℕ) : ℂ :=
  ((∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n, CF.tcTerm n p.1 p.2 : ℤ) : ℂ)

/-- The lattice Dirichlet series term `tc x / nrm(x)^s`. -/
noncomputable def D (s : ℂ) (x : ℤ × ℤ) : ℂ := (tc x : ℂ) / ((((nrm x : ℤ) : ℝ)) : ℂ) ^ s

lemma nrm_nonneg (x : ℤ × ℤ) : 0 ≤ nrm x := by simp only [nrm]; positivity

lemma norm_D (s : ℂ) (x : ℤ × ℤ) : ‖D s x‖ = |tc x| / ((nrm x : ℤ) : ℝ) ^ s.re := by
  rcases tc_zero_or x with h | ⟨_, _, h3⟩
  · simp [D, h]
  · rw [D, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]

lemma mem_box_of_nrm {n : ℕ} {x : ℤ × ℤ} (h : nrm x = n) :
    x ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n := by
  simp only [nrm] at h
  simp only [Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (x.1 + 1), sq_nonneg (x.1 - 1),
    sq_nonneg (x.2 + 1), sq_nonneg (x.2 - 1), sq_nonneg x.1, sq_nonneg x.2]

lemma fiber_sum (s : ℂ) (n : ℕ) :
    ∑' x : (fun x : ℤ × ℤ => (nrm x).toNat) ⁻¹' {n}, D s x = LSeries.term cfC s n := by
  classical
  rw [tsum_subtype ((fun x : ℤ × ℤ => (nrm x).toNat) ⁻¹' {n}) (D s)]
  have hiff : ∀ x : ℤ × ℤ, (nrm x).toNat = n ↔ nrm x = n := by
    intro x; have := nrm_nonneg x; omega
  rw [tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n)]
  · rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [Finset.sum_eq_single (0, 0)]
      · simp [D, tc]
      · intro b hb hne
        simp only [Finset.mem_product, Finset.mem_Icc] at hb
        exact absurd (Prod.ext (by simp; omega) (by simp; omega)) hne
      · intro h; exact absurd (by simp) h
    · rw [cfC, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Set.indicator_apply]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff]
      unfold CF.tcTerm
      by_cases hx : nrm x = n
      · rw [if_pos hx, D, hx]
        have hx' : x.1 ^ 2 + 4 * x.2 ^ 2 = (n : ℤ) := hx
        unfold tc
        by_cases h4 : x.1 % 4 = 1
        · rw [if_pos h4, if_pos ⟨h4, hx'⟩]; push_cast; rfl
        · rw [if_neg h4, if_neg (fun h => h4 h.1)]; simp
      · rw [if_neg hx, if_neg (fun h => hx h.2)]; simp
  · intro x hx
    rw [Set.indicator_apply, if_neg]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff]
    exact fun h => hx (mem_box_of_nrm h)

/-- **The Dirichlet series**: `Σ_{(a,c)} tc / nrm^s = Σ_n c_n n^{−s}` on `Re s > 3/2`. -/
theorem hasSum_D {s : ℂ} (hs : 3 / 2 < s.re) : HasSum (D s) (LSeries cfC s) := by
  have hsum : Summable (D s) :=
    Summable.of_norm ((summable_tc hs).congr fun x => (norm_D s x).symm)
  have hf := hsum.hasSum.tsum_fiberwise (fun x : ℤ × ℤ => (nrm x).toNat)
  simp only [fiber_sum] at hf
  rw [LSeries, hf.tsum_eq]
  exact hsum.hasSum

/-- The scale `2/√32` of the exponents. -/
noncomputable def cq : ℝ := 2 / Real.sqrt 32

lemma cq_pos : 0 < cq := div_pos (by norm_num) sqrt32_pos

/-- **`Λ` is the completed L-series**: `Λ(s) = π^{−s} Γ(s) (2/√32)^{−s} Σ c_n n^{−s}` on
`Re s > 3/2`. -/
theorem Lambda_eq {s : ℂ} (hs : 3 / 2 < s.re) :
    Lambda s = (π : ℂ) ^ (-s) * Complex.Gamma s / ((cq : ℝ) : ℂ) ^ s * LSeries cfC s := by
  have hs0 : 0 < s.re := by linarith
  have hM := mellin_hasSum_pi (a := fun x : ℤ × ℤ => (tc x : ℂ))
    (q := fun x => cq * ((nrm x : ℤ) : ℝ)) (F := phiC) (s := s) ?_ hs0 ?_ ?_
  · have hD := (hasSum_D hs).mul_left ((π : ℂ) ^ (-s) * Complex.Gamma s / ((cq : ℝ) : ℂ) ^ s)
    refine hM.unique (hD.congr_fun fun x => ?_)
    have hn : (0 : ℝ) ≤ ((nrm x : ℤ) : ℝ) := by exact_mod_cast nrm_nonneg x
    simp only [D]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg cq_pos.le hn]
    ring
  · intro x
    rcases tc_zero_or x with h | ⟨_, _, h3⟩
    · left; simp [h]
    · right; exact mul_pos cq_pos (by linarith)
  · intro t ht
    have h := hasSum_F (y := t / Real.sqrt 32) (div_pos ht sqrt32_pos)
    have h' := Complex.hasSum_ofReal.mpr h
    show HasSum _ ((phi t : ℝ) : ℂ)
    refine h'.congr_fun fun x => ?_
    simp only [term, cq]; push_cast; congr 2; ring
  · refine ((summable_tc hs).mul_left ((cq ^ s.re)⁻¹)).congr fun x => ?_
    have hn : (0 : ℝ) ≤ ((nrm x : ℤ) : ℝ) := by exact_mod_cast nrm_nonneg x
    rw [Complex.norm_real, Real.norm_eq_abs, Real.mul_rpow cq_pos.le hn]
    ring

/-! ## `L(E, s)` for `y² = x³ − x`: entire continuation and functional equation -/

/-- `L(E, s) = Σ c_n n^{−s}`: the L-series of `W32` is the theta Dirichlet series
(`an_W32_eq_theta`, through the choice-free `aN_W32_eq`). -/
theorem L_W32_eq (s : ℂ) : L CF.W32 s = LSeries cfC s := by
  unfold L
  refine LSeries_congr (fun {n} hn => ?_) s
  rw [cfC, an_W32_eq_theta (Nat.pos_of_ne_zero hn)]

/-- The continuation `L(E, s) = Λ(s) (2/√32)^s π^s / Γ(s)`, entire. -/
noncomputable def Lcont (s : ℂ) : ℂ :=
  Lambda s * ((cq : ℝ) : ℂ) ^ s * (π : ℂ) ^ s * (Complex.Gamma s)⁻¹

theorem differentiable_Lcont : Differentiable ℂ Lcont := by
  intro s
  have hc : ((cq : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cq_pos.ne'
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact (((differentiable_Lambda s).mul (differentiableAt_id.const_cpow (Or.inl hc))).mul
    (differentiableAt_id.const_cpow (Or.inl hp))).mul (Complex.differentiable_one_div_Gamma s)

theorem Lcont_eq {s : ℂ} (hs : 3 / 2 < s.re) : Lcont s = L CF.W32 s := by
  have hc : ((cq : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push_neg
    intro h; exact absurd (Complex.ofReal_eq_zero.mp h) cq_pos.ne'
  have hp : (π : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push_neg
    intro h; exact absurd (Complex.ofReal_eq_zero.mp h) Real.pi_ne_zero
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  rw [Lcont, Lambda_eq hs, L_W32_eq, Complex.cpow_neg]
  field_simp

/-- **`L(E, s)` of `y² = x³ − x` has an entire continuation** (the analytic half of `BSDAt`). -/
theorem L_W32_entire : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
    ∀ s : ℂ, 3 / 2 < s.re → G s = L CF.W32 s :=
  ⟨Lcont, differentiable_Lcont, fun _ hs => Lcont_eq hs⟩

/-- **The functional equation of `L(E, s)`**: with `Λ(s) = (√32/2π)^s Γ(s) L(E, s)`
(entire, `differentiable_Lambda`; equal to the completed L-series on `Re s > 3/2`,
`Lambda_eq`, `L_W32_eq`), `Λ(2 − s) = Λ(s)`: conductor `32`, root number `+1`. -/
theorem L_W32_functional_equation :
    Differentiable ℂ Lambda ∧ (∀ s, Lambda (2 - s) = Lambda s) ∧
    ∀ s : ℂ, 3 / 2 < s.re →
      Lambda s = (π : ℂ) ^ (-s) * Complex.Gamma s / ((cq : ℝ) : ℂ) ^ s * L CF.W32 s :=
  ⟨differentiable_Lambda, Lambda_feq, fun s hs => by rw [Lambda_eq hs, L_W32_eq]⟩

end TDLean.Millennium.BSD.Theta
