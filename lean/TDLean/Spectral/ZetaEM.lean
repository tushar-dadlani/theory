/-
  TDLean.Spectral.ZetaEM

  ORACLE: spectral-theory/ZetaEM.v

  WHAT IS PROVED. The trapezoid (second-order Euler–Maclaurin) representation of ζ on
  `Re s > 0`, `s ≠ 1`, with an explicit truncation error. With `gC s x = x^{−s}`, the
  first-order term `gtermC` (wave 3, `CZetaTerm`) and the trapezoid defect `htermC` (wave 5,
  `ZetaTrap`):
  * `gtermC_htermC`: `gtermC s n = htermC s n + ½(gC s (n+1) − gC s (n+2))`, and summed,
    `telescope`: `Σ_{n≤M} gtermC = Σ_{n≤M} htermC + ½(1 − gC s (M+2))` (`gC_one`: `1^{−s} = 1`);
  * the boundary term dies, `gC_to_0` (from `Rpower_to_0`: `(n+1)^{−a} → 0`, `a > 0`);
  * `htermC_cv`: `Σ htermC s n` converges to `Hsum s = (Σ gtermC s n) − ½`, and
    `zetaC_trapezoid`: `zetaC s = 1/(s−1) + ½ + Hsum s`;
  * the truncation error, `htermC_tail`: for every `M`,
    `‖Hsum s − Σ_{n≤M} htermC s n‖ ≤ Kh(s)·(M+1)^{−Re s}/(M+1)`, `Kh(s) = |s||s+1|/6`, via the
    majorant `hmaj s n = Kh(s)(n+1)^{−Re s−2}` (`hmaj_bound`, from `ZetaTrap.Cmod_htermC_bound`)
    and the telescoping estimate `hmaj_step`.
  Helpers: `Cexpf_C0'`, `Kh_nonneg`, `Rpower_pos'`, `hmaj_nonneg`, `Rpower_m2`, `cv_le_ub'`,
  `sum_hmaj_mono`, `sum_scal_hmaj`. All 18 Rocq results and the definitions `Hsum`, `Kh`,
  `hmaj` are ported.

  TRANSCRIPTION. `C` is `ℂ`; `INR (S n)` is `(n : ℝ) + 1`; `RtoC (/ 2)` is `((2⁻¹ : ℝ) : ℂ)`;
  `Cpsum a M = Σ_{i ∈ range (M+1)} a i` (`CSeries.Cpsum_eq`), `sum_f_R0` likewise; `Un_cv`,
  `CUn_cv` are `Tendsto … atTop (𝓝 ·)` (`CoqReals.Un_cv_iff`, `CSeries.CUn_cv_iff`);
  `proj1_sig (gtermC_cv …)` is `Classical.choose`; Rocq's `Rpower` is kept in `hmaj` and in
  `htermC_tail` (positive bases, `= rpow` by `CoqReals.Rpower_eq_rpow`).

  REPOSITORY / MATHLIB IDENTIFICATIONS.
  * `Hsum s = ζ(s) − 1/(s−1) − 1/2` with ζ the repository's `TDLean.Zeta.zetaCont`
    (`Hsum_eq`, from wave 5's `ZetaTrap.htermC_hasSum_zetaCont` — the same second-order
    representation, proved there by the same telescoping); so `zetaC_trapezoid` is
    `zetaCont s = 1/(s−1) + 1/2 + ∑' n, htermC s n` (`zetaCont_trapezoid`).
  * Combined, a computable approximation of ζ with an explicit error (beyond Rocq's wording):
    `zetaCont_trapezoid_error`:
    `‖ζ(s) − (1/(s−1) + 1/2 + Σ_{n≤M} htermC s n)‖ ≤ |s||s+1|(M+1)^{−Re s−1}/6`.
  * Sharper, from the sharp trapezoid constant `ZetaTrap.norm_htermC_le` (1/12) and the
    integral-comparison tail `RPowerTail.ptail_tsum_le`: for `N ≥ 1`,
    `‖ζ(s) − (1/(s−1) + 1/2 + Σ_{n<N} htermC s n)‖ ≤ |s||s+1| N^{−Re s−1} / (12 (Re s + 1))`
    (`zetaCont_trapezoid_error_sharp`).
  * The first-order Euler–Maclaurin form `ζ(s) = 1/(s−1) + Σ gtermC s n` is wave 8's
    `CZeta.zetaC_eq_tsum`; `gtermC = TDLean.Zeta.zetaDiff` (`CZetaTerm.gtermC_eq_zetaDiff`).

  FINDINGS. All true as stated; nothing vacuous. The constant `1/6` in `Kh` is twice the sharp
  `1/12`, and the tail bound loses a further factor `Re s + 1` (`hmaj_step` freezes
  `(n+1)^{−Re s}` at its left end). `Rpower_pos'` holds for every base (Rocq's
  `Rpower x y = exp (y ln x)`). The file is about representing and approximating ζ; nothing
  about ζ's zeros. Rocq: standard-library reals; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZeta
import TDLean.Spectral.ZetaTrap
import TDLean.Spectral.CZetaRegular4
import TDLean.Spectral.RPowerTail

namespace TDLean.Spectral.ZetaEM

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CexpFull
  TDLean.Spectral.CZetaTerm TDLean.Spectral.ZetaTrap TDLean.Spectral.CZeta
  TDLean.Spectral.CSeries

/-- ORACLE: spectral-theory/ZetaEM.v : Cexpf_C0'. -/
theorem Cexpf_C0' : Cexpf 0 = 1 := by rw [Cexpf_eq, Complex.exp_zero]

/-- ORACLE: spectral-theory/ZetaEM.v : gtermC_htermC.
The first-order and trapezoid defects differ by `½(gC(n+1) − gC(n+2))`. -/
theorem gtermC_htermC (s : ℂ) (n : ℕ) :
    gtermC s n = htermC s n + ((2⁻¹ : ℝ) : ℂ) * (gC s ((n : ℝ) + 1) - gC s ((n : ℝ) + 2)) := by
  rw [htermC_eq_gtermC_add]; push_cast; ring

/-- ORACLE: spectral-theory/ZetaEM.v : gC_one. `1^{−s} = 1`. -/
theorem gC_one (s : ℂ) : gC s 1 = 1 := by
  rw [gC, Cpw, Cexpf_eq, ln_of_pos one_pos, Real.log_one]; simp

/-- ORACLE: spectral-theory/ZetaEM.v : telescope. -/
theorem telescope (s : ℂ) (M : ℕ) :
    Cpsum (gtermC s) M = Cpsum (htermC s) M + ((2⁻¹ : ℝ) : ℂ) * (1 - gC s ((M : ℝ) + 2)) := by
  induction M with
  | zero =>
    simp only [Cpsum]; rw [gtermC_htermC s 0]
    simp only [Nat.cast_zero, zero_add, gC_one]
  | succ M ih =>
    simp only [Cpsum]; rw [ih, gtermC_htermC s (M + 1)]; push_cast; ring_nf

/-! ## The boundary term dies -/

/-- ORACLE: spectral-theory/ZetaEM.v : Rpower_to_0. `(n+1)^{−a} → 0` for `a > 0`. -/
theorem Rpower_to_0 (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => Rpower ((n : ℝ) + 1) (-a)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine ((tendsto_rpow_neg_atTop ha).comp h1).congr fun n => ?_
  simp only [Function.comp]; rw [Rpower_eq_rpow (by positivity)]

/-- ORACLE: spectral-theory/ZetaEM.v : gC_to_0. `(M+2)^{−s} → 0` for `Re s > 0`. -/
theorem gC_to_0 (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun M : ℕ => gC s ((M : ℝ) + 2)) atTop (𝓝 0) := by
  refine ((tendsto_gC s hs).comp (tendsto_add_atTop_nat 1)).congr fun M => ?_
  simp only [Function.comp]; push_cast; ring_nf

/-! ## The trapezoid series and its sum -/

/-- ORACLE: spectral-theory/ZetaEM.v : Hsum. `(Σ gtermC s n) − ½`. -/
noncomputable def Hsum (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) : ℂ :=
  Classical.choose (gtermC_cv s H0 H1) - ((2⁻¹ : ℝ) : ℂ)

/-- `Hsum s = ζ(s) − 1/(s−1) − 1/2`, ζ the repository's `zetaCont`. -/
theorem Hsum_eq (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Hsum s H0 H1 = TDLean.Zeta.zetaCont s - 1 / (s - 1) - 1 / 2 := by
  rw [Hsum, choose_gtermC_cv s H0 H1]; push_cast; ring

/-- ORACLE: spectral-theory/ZetaEM.v : htermC_cv. -/
theorem htermC_cv (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Cseries_cv (htermC s) (Hsum s H0 H1) := by
  rw [Hsum_eq s H0 H1]; exact Cseries_cv_of_hasSum (htermC_hasSum_zetaCont s H0 H1)

/-- ORACLE: spectral-theory/ZetaEM.v : zetaC_trapezoid.
`ζ(s) = 1/(s−1) + ½ + Σ htermC s n`. -/
theorem zetaC_trapezoid (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    zetaC s H0 H1 = (s - 1)⁻¹ + ((2⁻¹ : ℝ) : ℂ) + Hsum s H0 H1 := by
  rw [zetaC, Hsum]; ring

/-- `zetaC_trapezoid` for the repository's ζ: `ζ(s) = 1/(s−1) + 1/2 + ∑' htermC s n`. -/
theorem zetaCont_trapezoid (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    TDLean.Zeta.zetaCont s = 1 / (s - 1) + 1 / 2 + ∑' n, htermC s n := by
  rw [(htermC_hasSum_zetaCont s H0 H1).tsum_eq]; ring

/-! ## The truncation error -/

/-- ORACLE: spectral-theory/ZetaEM.v : Kh. `|s||s+1|/6`. -/
noncomputable def Kh (s : ℂ) : ℝ := 6⁻¹ * (‖s‖ * ‖s + 1‖)

/-- ORACLE: spectral-theory/ZetaEM.v : hmaj. `Kh(s)·(n+1)^{−Re s−2}`. -/
noncomputable def hmaj (s : ℂ) (n : ℕ) : ℝ := Kh s * Rpower ((n : ℝ) + 1) (-s.re - 2)

theorem hmaj_eq (s : ℂ) (n : ℕ) : hmaj s n = Kh s * ((n : ℝ) + 1) ^ (-s.re - 2) := by
  rw [hmaj, Rpower_eq_rpow (by positivity)]

/-- ORACLE: spectral-theory/ZetaEM.v : Kh_nonneg. -/
theorem Kh_nonneg (s : ℂ) : 0 ≤ Kh s := by unfold Kh; positivity

/-- ORACLE: spectral-theory/ZetaEM.v : Rpower_pos'. (Every base: `Rpower x y = exp (y ln x)`.) -/
theorem Rpower_pos' (x y : ℝ) : 0 < Rpower x y := Real.exp_pos _

/-- ORACLE: spectral-theory/ZetaEM.v : hmaj_nonneg. -/
theorem hmaj_nonneg (s : ℂ) (n : ℕ) : 0 ≤ hmaj s n :=
  mul_nonneg (Kh_nonneg s) (Rpower_pos' _ _).le

/-- ORACLE: spectral-theory/ZetaEM.v : hmaj_bound. -/
theorem hmaj_bound (s : ℂ) (n : ℕ) (hs : 0 ≤ s.re) (hs1 : 1 - s ≠ 0) :
    ‖htermC s n‖ ≤ hmaj s n := by
  rw [hmaj_eq, Kh]
  have := Cmod_htermC_bound s n hs hs1
  linarith

/-- ORACLE: spectral-theory/ZetaEM.v : Rpower_m2. -/
theorem Rpower_m2 (x : ℝ) (hx : 0 < x) : Rpower x (-2) = (x * x)⁻¹ := by
  rw [Rpower_eq_rpow hx, Real.rpow_neg hx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, sq]

/-- ORACLE: spectral-theory/ZetaEM.v : cv_le_ub'. -/
theorem cv_le_ub' (u : ℕ → ℝ) (l M : ℝ) (hcv : Tendsto u atTop (𝓝 l)) (hub : ∀ n, u n ≤ M) :
    l ≤ M :=
  le_of_tendsto' hcv hub

/-- ORACLE: spectral-theory/ZetaEM.v : sum_hmaj_mono. -/
theorem sum_hmaj_mono (s : ℂ) (n m : ℕ) (h : n ≤ m) :
    ∑ i ∈ range (n + 1), hmaj s i ≤ ∑ i ∈ range (m + 1), hmaj s i :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
    fun i _ _ => hmaj_nonneg s i

/-- The one-step estimate behind `hmaj_step`: for `m ≥ 1`,
`hmaj s m ≤ Kh(s)(M+1)^{−Re s}(1/m − 1/(m+1))` whenever `M + 1 ≤ m`. -/
theorem hmaj_le_tele (s : ℂ) (hs : 0 ≤ s.re) (M m : ℕ) (hm : M + 1 ≤ m) :
    hmaj s m ≤ Kh s * Rpower ((M : ℝ) + 1) (-s.re) * ((m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹) := by
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hMm : (M : ℝ) + 1 ≤ (m : ℝ) + 1 := by
    have : ((M + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at this; linarith
  have hx : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [hmaj_eq, Rpower_eq_rpow hM, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Kh_nonneg s)
  rw [show -s.re - 2 = -s.re + -2 by ring, Real.rpow_add hx, Real.rpow_neg hx.le (2 : ℝ),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hA : ((m : ℝ) + 1) ^ (-s.re) ≤ ((M : ℝ) + 1) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos hM hMm (by linarith)
  have hB : (((m : ℝ) + 1) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹ := by
    rw [inv_sub_inv (by positivity) (by positivity)]
    rw [show (m : ℝ) + 1 - m = 1 by ring, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  calc ((m : ℝ) + 1) ^ (-s.re) * (((m : ℝ) + 1) ^ 2)⁻¹
      ≤ ((M : ℝ) + 1) ^ (-s.re) * (((m : ℝ) + 1) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hA (by positivity)
    _ ≤ ((M : ℝ) + 1) ^ (-s.re) * ((m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹) :=
        mul_le_mul_of_nonneg_left hB (by positivity)

/-- ORACLE: spectral-theory/ZetaEM.v : hmaj_step.
`Σ_{n=M+1}^{M+J} hmaj s n ≤ Kh(s)(M+1)^{−Re s}(1/(M+1) − 1/(M+J+1))`. -/
theorem hmaj_step (s : ℂ) (M J : ℕ) (hs : 0 ≤ s.re) :
    ∑ i ∈ range (M + J + 1), hmaj s i - ∑ i ∈ range (M + 1), hmaj s i
      ≤ Kh s * Rpower ((M : ℝ) + 1) (-s.re)
        * (((M : ℝ) + 1)⁻¹ - ((M : ℝ) + J + 1)⁻¹) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show M + (J + 1) + 1 = (M + J + 1) + 1 by ring, sum_range_succ]
    have hstep := hmaj_le_tele s hs M (M + J + 1) (by omega)
    push_cast at hstep ⊢
    have e : ((M : ℝ) + J + 1 + 1)⁻¹ = ((M : ℝ) + (J + 1) + 1)⁻¹ := by ring_nf
    rw [← e]
    nlinarith

/-- ORACLE: spectral-theory/ZetaEM.v : sum_scal_hmaj. -/
theorem sum_scal_hmaj (f : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), c * f k = c * ∑ k ∈ range (N + 1), f k :=
  (mul_sum _ _ _).symm

theorem summable_hmaj (s : ℂ) (hs : 0 ≤ s.re) : Summable (hmaj s) := by
  have := (summable_pseries (s.re + 2) (by linarith)).mul_left (Kh s)
  refine this.congr fun n => ?_
  rw [hmaj_eq, show -s.re - 2 = -(s.re + 2) by ring]

/-- ORACLE: spectral-theory/ZetaEM.v : htermC_tail.
`‖Hsum s − Σ_{n≤M} htermC s n‖ ≤ Kh(s)(M+1)^{−Re s}/(M+1)`. -/
theorem htermC_tail (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (M : ℕ) :
    ‖Hsum s H0 H1 - Cpsum (htermC s) M‖
      ≤ Kh s * Rpower ((M : ℝ) + 1) (-s.re) / ((M : ℝ) + 1) := by
  have hS : HasSum (htermC s) (Hsum s H0 H1) := by
    rw [Hsum_eq s H0 H1]; exact htermC_hasSum_zetaCont s H0 H1
  have hT := (summable_hmaj s H0.le).hasSum
  have hrem := CZetaRegular4.cseries_remainder_bound hS.tendsto_sum_nat
    (fun n => hmaj_bound s n H0.le H1) hT.tendsto_sum_nat (M + 1)
  rw [Cpsum_eq]
  set B := Kh s * Rpower ((M : ℝ) + 1) (-s.re) / ((M : ℝ) + 1)
  have hB : ∀ J, ∑ i ∈ range (M + J + 1), hmaj s i - ∑ i ∈ range (M + 1), hmaj s i ≤ B := by
    intro J
    refine (hmaj_step s M J H0.le).trans ?_
    have hK : 0 ≤ Kh s * Rpower ((M : ℝ) + 1) (-s.re) :=
      mul_nonneg (Kh_nonneg s) (Rpower_pos' _ _).le
    have hJ : 0 ≤ ((M : ℝ) + J + 1)⁻¹ := by positivity
    calc _ ≤ Kh s * Rpower ((M : ℝ) + 1) (-s.re) * ((M : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (by linarith) hK
      _ = B := (div_eq_mul_inv _ _).symm
  have hall : ∀ n, ∑ i ∈ range n, hmaj s i ≤ ∑ i ∈ range (M + 1), hmaj s i + B := by
    intro n
    rcases le_or_gt n (M + 1) with hn | hn
    · have := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hn)
        fun i _ _ => hmaj_nonneg s i
      have hB0 : 0 ≤ B := by
        have := hB 0; simpa using this
      linarith
    · have := hB (n - (M + 1))
      rw [show M + (n - (M + 1)) + 1 = n by omega] at this
      linarith
  have hlim := le_of_tendsto' hT.tendsto_sum_nat hall
  linarith

/-! ## ζ with an explicit truncation error -/

/-- **ζ by the trapezoid rule, with explicit error** (Rocq's constants):
`‖ζ(s) − (1/(s−1) + 1/2 + Σ_{n≤M} htermC s n)‖ ≤ (|s||s+1|/6)(M+1)^{−Re s}/(M+1)`,
for `Re s > 0`, `s ≠ 1`. -/
theorem zetaCont_trapezoid_error (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (M : ℕ) :
    ‖TDLean.Zeta.zetaCont s - (1 / (s - 1) + 1 / 2 + ∑ n ∈ range (M + 1), htermC s n)‖
      ≤ Kh s * ((M : ℝ) + 1) ^ (-s.re) / ((M : ℝ) + 1) := by
  have h := htermC_tail s H0 H1 M
  rw [Hsum_eq, Cpsum_eq, Rpower_eq_rpow (by positivity)] at h
  convert h using 2; ring

/-- **Sharper truncation error** (beyond Rocq): for `Re s > 0`, `s ≠ 1`, `N ≥ 1`,
`‖ζ(s) − (1/(s−1) + 1/2 + Σ_{n<N} htermC s n)‖ ≤ |s||s+1| N^{−(Re s+1)} / (12 (Re s + 1))`. -/
theorem zetaCont_trapezoid_error_sharp (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (N : ℕ)
    (hN : 1 ≤ N) :
    ‖TDLean.Zeta.zetaCont s - (1 / (s - 1) + 1 / 2 + ∑ n ∈ range N, htermC s n)‖
      ≤ 12⁻¹ * (‖s‖ * ‖s + 1‖) * ((s.re + 1)⁻¹ * (N : ℝ) ^ (-(s.re + 1))) := by
  have hS := htermC_hasSum_zetaCont s H0 H1
  have hsum := (hS.summable.sum_add_tsum_nat_add N).trans hS.tsum_eq
  have e : TDLean.Zeta.zetaCont s - (1 / (s - 1) + 1 / 2 + ∑ n ∈ range N, htermC s n)
      = ∑' i, htermC s (i + N) := by
    rw [← sub_eq_zero]; linear_combination -hsum
  rw [e]
  set c := 12⁻¹ * (‖s‖ * ‖s + 1‖)
  have hp : Summable fun i : ℕ => (((N + i : ℕ) : ℝ) + 1) ^ (-(s.re + 2)) := by
    have := (summable_nat_add_iff N).2 (summable_pseries (s.re + 2) (by linarith))
    simpa [add_comm] using this
  have hb : ∀ i, ‖htermC s (i + N)‖ ≤ c * (((N + i : ℕ) : ℝ) + 1) ^ (-(s.re + 2)) := by
    intro i
    refine (norm_htermC_le s (i + N) (by linarith) H1).trans (le_of_eq ?_)
    rw [show -s.re - 2 = -(s.re + 2) by ring, add_comm i N]; ring
  refine (tsum_of_norm_bounded (hp.mul_left c).hasSum hb).trans ?_
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := RPowerTail.ptail_tsum_le (s.re + 2) N (by linarith) hN
  rw [show s.re + 2 - 1 = s.re + 1 by ring] at this
  exact this

end TDLean.Spectral.ZetaEM
