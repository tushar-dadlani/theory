/-
  TDLean.Spectral.XMomentSum

  ORACLE: spectral-theory/XMomentSum.v

  WHAT THE ROCQ FILE PROVES. The x-space moment sums
    `Sig i x = Σ_{k≥1} (πk²eˣ)^i e^{−πk²eˣ}`   (`i ≤ 4`, `x ≥ −1/2`; junk `0` otherwise),
  built from the nonnegative terms `mterm i x n` (`k = n + 1`) and partials `mpartial`:
  convergence with bound `KMu i = Cm i/(1 − e^{−π/4})` (`mpartial_bound`, `msum_converges`,
  `Sig_spec`, `Sig_nonneg`, `Sig_bound`), the termwise recursion
    `mterm_deriv : d/dx mterm i x n = i · mterm i x n − mterm (i+1) x n`
  (`mpartial_deriv`), explicit tails (`mpartial_tail`, `Sig_tail`), uniform convergence on any
  ball inside `[−1/2, ∞)` (`mpartial_CVU`), continuity of the partials (`cont_mfn`), the
  linear-combination lemma for `CVU` (`CVU_lin`), and the derivative
    `Sig_deriv : i + 1 ≤ 4 → −1/4 ≤ x → (Sig i)'(x) = i · Sig i x − Sig (i+1) x`,
  plus the bridges `mterm0_eq`, `Sig0_eq_GPsi` (`Sig 0 = ψ(eˣ)`), `mterm1_eq`, `Sig1_eq_DG`.
  All 21 Rocq results and the definitions `mterm`, `mpartial`, `KMu`, `Sig`, `mfn`, `rq` are
  ported with their names.

  TRANSCRIPTION. `sum_f_R0 f N` is `∑ k ∈ range (N + 1), f k`, `Un_cv` is `Tendsto`,
  `Un_growing` is `Monotone`, `derivable_pt_lim f x l` is `HasDerivAt f l x`, `continuity_pt`
  is `ContinuousAt`, `INR (S n)` is `((n + 1 : ℕ) : ℝ)`, `- / 2` is `-2⁻¹`. Rocq's `Sig` takes
  `proj1_sig` of a `growing_cv` witness under two guards; here the guarded `tsum` (the limit
  is unique, `Sig_spec`). Stdlib's `CVU fn f c r` is `CVU` below (literal), and is mathlib's
  `TendstoUniformlyOn fn f atTop (Metric.ball c r)` (`CVU_iff`); `posreal` radii are `0 < r`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `hasSum_Sig`: `HasSum (mterm i x) (Sig i x)` (`i ≤ 4`, `x ≥ −1/2`).
  * `Sig_deriv_of_gt`: the recursion holds on the open half-line `x > −1/2`, not only
    `x ≥ −1/4` (mathlib's `hasDerivAt_of_tendstoUniformlyOn`, the Rocq route).
  * `Sig1_eq_neg_DG`: `Sig 1 x = −DG x` for `x ≥ −1/2` (Rocq: `x ≥ 0`).
  * The derivative tower the header announces but the file does not state, for `x > −1/2`
    and `GPsi x = ψ(eˣ)` (`PsiXDeriv.GPsi`): `hasDerivAt_GPsi` (`GPsi' = −Sig 1`),
    `hasDerivAt_deriv_GPsi` (`GPsi'' = Sig 2 − Sig 1`), `hasDerivAt_deriv2_GPsi`
    (`GPsi''' = −Sig 3 + 3 Sig 2 − Sig 1`).

  FINDINGS. All true as stated, none vacuous. `mpartial_tail` and `Sig_tail` hold for any
  `M`, `N`; `cont_mfn` holds everywhere (the partials are entire in `x`). The guard `i ≤ 4`
  only reflects the majorant table `Cm` (`XMomentMajorant`); the guard value `Sig i x = 0` for
  `x < −1/2` is junk, not the series. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JacobiTheta
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.ThetaTailSharp
import TDLean.Spectral.CertifiedPi
import TDLean.Spectral.PsiXDeriv
import TDLean.Spectral.ThetaDerivMajorant
import TDLean.Spectral.ThetaDeriv
import TDLean.Spectral.XMomentMajorant

namespace TDLean.Spectral.XMomentSum

open Real Filter Topology Finset
open TDLean.Spectral.XMomentMajorant (Cm Cm_pos mterm_geo_bound summable_mterm)
open TDLean.Spectral.ThetaDeriv (qd qd_bounds)
open TDLean.Spectral.PsiXDeriv (GPsi DG gterm)

/-! ## Definitions and convergence -/

/-- ORACLE (definition): spectral-theory/XMomentSum.v : mterm.
`(πk²eˣ)^i e^{−πk²eˣ}`, `k = n + 1`. -/
noncomputable def mterm (i : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp x) ^ i
    * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp x))

/-- ORACLE (definition): spectral-theory/XMomentSum.v : mpartial. -/
noncomputable def mpartial (i : ℕ) (x : ℝ) (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), mterm i x k

/-- ORACLE (definition): spectral-theory/XMomentSum.v : KMu. `Cm i/(1 − e^{−π/4})`. -/
noncomputable def KMu (i : ℕ) : ℝ := Cm i / (1 - Real.exp (-(π / 4)))

/-- ORACLE: spectral-theory/XMomentSum.v : exp_ge_half. `x ≥ −1/2 → eˣ ≥ 1/2`. -/
theorem exp_ge_half (x : ℝ) (Hx : -2⁻¹ ≤ x) : 2⁻¹ ≤ Real.exp x := by
  have := Real.add_one_le_exp x; linarith

/-- ORACLE: spectral-theory/XMomentSum.v : mterm_nonneg. -/
theorem mterm_nonneg (i : ℕ) (x : ℝ) (n : ℕ) : 0 ≤ mterm i x n := by
  unfold mterm; have := Real.pi_pos; positivity

/-- ORACLE: spectral-theory/XMomentSum.v : mpartial_growing. -/
theorem mpartial_growing (i : ℕ) (x : ℝ) : Monotone (mpartial i x) := fun a b hab =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun k _ _ => mterm_nonneg i x k

theorem summable_mterm' (i : ℕ) (x : ℝ) (hi : i ≤ 4) (hx : -2⁻¹ ≤ x) :
    Summable (mterm i x) :=
  summable_mterm i (Real.exp x) hi (exp_ge_half x hx)

theorem mterm_le_geo (i : ℕ) (x : ℝ) (n : ℕ) (hi : i ≤ 4) (hx : -2⁻¹ ≤ x) :
    mterm i x n ≤ Cm i * qd ^ n :=
  mterm_geo_bound i (Real.exp x) n hi (exp_ge_half x hx)

theorem tsum_mterm_le (i : ℕ) (x : ℝ) (hi : i ≤ 4) (hx : -2⁻¹ ≤ x) :
    ∑' n, mterm i x n ≤ KMu i := by
  have hq := summable_geometric_of_lt_one qd_bounds.1.le qd_bounds.2
  calc ∑' n, mterm i x n ≤ ∑' n : ℕ, Cm i * qd ^ n :=
        (summable_mterm' i x hi hx).tsum_le_tsum (fun n => mterm_le_geo i x n hi hx)
          (hq.mul_left _)
    _ = KMu i := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one qd_bounds.1.le qd_bounds.2]
        simp only [KMu, qd, div_eq_mul_inv]

theorem mpartial_le_tsum (i : ℕ) (x : ℝ) (N : ℕ) (hi : i ≤ 4) (hx : -2⁻¹ ≤ x) :
    mpartial i x N ≤ ∑' n, mterm i x n :=
  (summable_mterm' i x hi hx).sum_le_tsum _ fun k _ => mterm_nonneg i x k

/-- ORACLE: spectral-theory/XMomentSum.v : mpartial_bound. -/
theorem mpartial_bound (i : ℕ) (x : ℝ) (N : ℕ) (Hi : i ≤ 4) (Hx : -2⁻¹ ≤ x) :
    mpartial i x N ≤ KMu i :=
  (mpartial_le_tsum i x N Hi Hx).trans (tsum_mterm_le i x Hi Hx)

theorem tendsto_mpartial (i : ℕ) (x : ℝ) (hi : i ≤ 4) (hx : -2⁻¹ ≤ x) :
    Tendsto (mpartial i x) atTop (𝓝 (∑' n, mterm i x n)) :=
  ((summable_mterm' i x hi hx).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/XMomentSum.v : msum_converges. -/
theorem msum_converges (i : ℕ) (x : ℝ) (Hi : i ≤ 4) (Hx : -2⁻¹ ≤ x) :
    ∃ L, Tendsto (mpartial i x) atTop (𝓝 L) :=
  ⟨_, tendsto_mpartial i x Hi Hx⟩

/-- ORACLE (definition): spectral-theory/XMomentSum.v : Sig.
`Σ' mterm i x` for `i ≤ 4`, `x ≥ −1/2`; junk value `0` otherwise. -/
noncomputable def Sig (i : ℕ) (x : ℝ) : ℝ :=
  open Classical in if i ≤ 4 ∧ -2⁻¹ ≤ x then ∑' n, mterm i x n else 0

theorem Sig_eq_tsum (i : ℕ) (x : ℝ) (hi : i ≤ 4) (hx : -2⁻¹ ≤ x) :
    Sig i x = ∑' n, mterm i x n := by
  simp [Sig, hi, hx]

/-- `HasSum (mterm i x) (Sig i x)` for `i ≤ 4`, `x ≥ −1/2`. -/
theorem hasSum_Sig (i : ℕ) (x : ℝ) (hi : i ≤ 4) (hx : -2⁻¹ ≤ x) :
    HasSum (mterm i x) (Sig i x) := by
  rw [Sig_eq_tsum i x hi hx]; exact (summable_mterm' i x hi hx).hasSum

/-- ORACLE: spectral-theory/XMomentSum.v : Sig_spec. -/
theorem Sig_spec (i : ℕ) (x : ℝ) (Hi : i ≤ 4) (Hx : -2⁻¹ ≤ x) :
    Tendsto (mpartial i x) atTop (𝓝 (Sig i x)) := by
  rw [Sig_eq_tsum i x Hi Hx]; exact tendsto_mpartial i x Hi Hx

/-- ORACLE: spectral-theory/XMomentSum.v : Sig_nonneg. -/
theorem Sig_nonneg (i : ℕ) (x : ℝ) (Hi : i ≤ 4) (Hx : -2⁻¹ ≤ x) : 0 ≤ Sig i x := by
  rw [Sig_eq_tsum i x Hi Hx]; exact tsum_nonneg (mterm_nonneg i x)

/-- ORACLE: spectral-theory/XMomentSum.v : Sig_bound. -/
theorem Sig_bound (i : ℕ) (x : ℝ) (Hi : i ≤ 4) (Hx : -2⁻¹ ≤ x) : Sig i x ≤ KMu i := by
  rw [Sig_eq_tsum i x Hi Hx]; exact tsum_mterm_le i x Hi Hx

/-! ## The calculus lemma -/

/-- `d/dx ((aeˣ)^i e^{−aeˣ}) = i (aeˣ)^i e^{−aeˣ} − (aeˣ)^{i+1} e^{−aeˣ}`, any real `a`. -/
theorem wexp_deriv (a : ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (fun s => (a * Real.exp s) ^ i * Real.exp (-(a * Real.exp s)))
      ((i : ℝ) * ((a * Real.exp x) ^ i * Real.exp (-(a * Real.exp x)))
        - (a * Real.exp x) ^ (i + 1) * Real.exp (-(a * Real.exp x))) x := by
  have hw : HasDerivAt (fun s => a * Real.exp s) (a * Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_mul a
  have hm := (hw.fun_pow i).mul hw.fun_neg.exp
  convert hm using 1
  rcases i with _ | j
  · simp; ring
  · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    ring

/-- ORACLE: spectral-theory/XMomentSum.v : mterm_deriv.
`d/dx (w^i e^{−w}) = i w^i e^{−w} − w^{i+1} e^{−w}` for `w = πk²eˣ` (since `dw/dx = w`). -/
theorem mterm_deriv (i : ℕ) (x : ℝ) (n : ℕ) :
    HasDerivAt (fun s => mterm i s n) ((i : ℝ) * mterm i x n - mterm (i + 1) x n) x :=
  wexp_deriv (π * ((n + 1 : ℕ) : ℝ) ^ 2) i x

/-- ORACLE: spectral-theory/XMomentSum.v : mpartial_deriv. -/
theorem mpartial_deriv (i N : ℕ) (x : ℝ) :
    HasDerivAt (fun s => mpartial i s N)
      ((i : ℝ) * mpartial i x N - mpartial (i + 1) x N) x := by
  have h := HasDerivAt.fun_sum (u := range (N + 1)) fun k _ => mterm_deriv i x k
  unfold mpartial
  convert h using 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

/-! ## Uniform convergence, once, for every order -/

/-- ORACLE (definition): spectral-theory/XMomentSum.v : mfn. `mpartial i x N`. -/
noncomputable def mfn (i N : ℕ) (x : ℝ) : ℝ := mpartial i x N

/-- Stdlib's `CVU fn f c r`, literally: `∀ ε > 0, ∃ N, ∀ n y, N ≤ n → |y − c| < r →
|f y − fn n y| < ε`. -/
def CVU (fn : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (c r : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n y, N ≤ n → |y - c| < r → |f y - fn n y| < ε

/-- Bridge: `CVU fn f c r ↔ TendstoUniformlyOn fn f atTop (Metric.ball c r)`. Exact. -/
theorem CVU_iff (fn : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (c r : ℝ) :
    CVU fn f c r ↔ TendstoUniformlyOn fn f atTop (Metric.ball c r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  simp only [Metric.mem_ball, Real.dist_eq, eventually_atTop, CVU]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn y hy => hN n y hn hy⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n y hn hy => hN n hn y hy⟩

/-- The tail `Σ' mterm i x (k + N + 1) ≤ Cm i qd^{N+1}/(1 − qd)`. -/
theorem tail_le (i : ℕ) (x : ℝ) (N : ℕ) (hi : i ≤ 4) (hx : -2⁻¹ ≤ x) :
    ∑' k, mterm i x (k + (N + 1)) ≤ Cm i * qd ^ (N + 1) / (1 - qd) := by
  have hq := summable_geometric_of_lt_one qd_bounds.1.le qd_bounds.2
  have hg : Summable fun k : ℕ => Cm i * qd ^ (N + 1) * qd ^ k := hq.mul_left _
  calc ∑' k, mterm i x (k + (N + 1)) ≤ ∑' k : ℕ, Cm i * qd ^ (N + 1) * qd ^ k :=
        ((summable_nat_add_iff (N + 1)).2 (summable_mterm' i x hi hx)).tsum_le_tsum
          (fun k => (mterm_le_geo i x _ hi hx).trans (le_of_eq (by ring))) hg
    _ = Cm i * qd ^ (N + 1) / (1 - qd) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one qd_bounds.1.le qd_bounds.2,
          div_eq_mul_inv]

/-- ORACLE: spectral-theory/XMomentSum.v : Sig_tail. -/
theorem Sig_tail (i : ℕ) (x : ℝ) (N : ℕ) (Hi : i ≤ 4) (Hx : -2⁻¹ ≤ x) :
    Sig i x ≤ mpartial i x N
      + Cm i * Real.exp (-(π / 4)) ^ (N + 1) / (1 - Real.exp (-(π / 4))) := by
  rw [Sig_eq_tsum i x Hi Hx, ← (summable_mterm' i x Hi Hx).sum_add_tsum_nat_add (N + 1)]
  exact add_le_add_right (tail_le i x N Hi Hx) _

/-- ORACLE: spectral-theory/XMomentSum.v : mpartial_tail. -/
theorem mpartial_tail (i : ℕ) (x : ℝ) (N M : ℕ) (Hi : i ≤ 4) (Hx : -2⁻¹ ≤ x) :
    mpartial i x M ≤ mpartial i x N
      + Cm i * Real.exp (-(π / 4)) ^ (N + 1) / (1 - Real.exp (-(π / 4))) :=
  ((mpartial_le_tsum i x M Hi Hx).trans_eq (Sig_eq_tsum i x Hi Hx).symm).trans
    (Sig_tail i x N Hi Hx)

theorem abs_Sig_sub_mfn (i : ℕ) (y : ℝ) (n : ℕ) (hi : i ≤ 4) (hy : -2⁻¹ ≤ y) :
    |Sig i y - mfn i n y| ≤ Cm i * qd ^ (n + 1) / (1 - qd) := by
  have hlo := mpartial_le_tsum i y n hi hy
  rw [← Sig_eq_tsum i y hi hy] at hlo
  have hup := Sig_tail i y n hi hy
  rw [mfn, abs_le]
  constructor <;> simp only [qd] at * <;> linarith

/-- ORACLE: spectral-theory/XMomentSum.v : mpartial_CVU.
`CVU (mfn i) (Sig i) c r` for any ball inside `[−1/2, ∞)`. -/
theorem mpartial_CVU (i : ℕ) (c r : ℝ) (_hr : 0 < r) (Hi : i ≤ 4)
    (Hdom : ∀ y, |y - c| < r → -2⁻¹ ≤ y) : CVU (mfn i) (Sig i) c r := by
  intro ε hε
  obtain ⟨hq0, hq1⟩ := qd_bounds
  have hlim : Tendsto (fun n : ℕ => Cm i * qd ^ (n + 1) / (1 - qd)) atTop (𝓝 0) := by
    have h := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
      (tendsto_add_atTop_nat 1)).const_mul (Cm i)).div_const (1 - qd)
    simpa [Function.comp_def] using h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  exact ⟨N, fun n y hn hy => (abs_Sig_sub_mfn i y n Hi (Hdom y hy)).trans_lt (hN n hn)⟩

/-- `mpartial_CVU` as mathlib's `TendstoUniformlyOn` on `Metric.ball c r`. -/
theorem mpartial_tendstoUniformlyOn (i : ℕ) (c r : ℝ) (hr : 0 < r) (hi : i ≤ 4)
    (hdom : ∀ y, |y - c| < r → -2⁻¹ ≤ y) :
    TendstoUniformlyOn (mfn i) (Sig i) atTop (Metric.ball c r) :=
  (CVU_iff _ _ _ _).1 (mpartial_CVU i c r hr hi hdom)

/-- ORACLE: spectral-theory/XMomentSum.v : cont_mfn. (Every point; the partials are smooth.) -/
theorem cont_mfn (i N : ℕ) (y : ℝ) : ContinuousAt (mfn i N) y :=
  (mpartial_deriv i N y).continuousAt

/-! ## The derivative, uniformly in `i` -/

/-- ORACLE: spectral-theory/XMomentSum.v : Hr4'. -/
theorem Hr4' : (0 : ℝ) < 4⁻¹ := by norm_num

/-- ORACLE (definition): spectral-theory/XMomentSum.v : rq. The radius `1/4`. -/
noncomputable def rq : ℝ := 4⁻¹

/-- ORACLE: spectral-theory/XMomentSum.v : CVU_lin.
`CVU` is preserved by real linear combinations. -/
theorem CVU_lin (f g : ℕ → ℝ → ℝ) (F G : ℝ → ℝ) (c r a b : ℝ) (Hf : CVU f F c r)
    (Hg : CVU g G c r) :
    CVU (fun N y => a * f N y + b * g N y) (fun y => a * F y + b * G y) c r := by
  intro ε hε
  set m := |a| + |b| + 1 with hm
  have hm0 : 0 < m := by positivity
  have he : 0 < ε / m := div_pos hε hm0
  obtain ⟨N1, H1⟩ := Hf _ he
  obtain ⟨N2, H2⟩ := Hg _ he
  refine ⟨max N1 N2, fun n y hn hy => ?_⟩
  have G1 := H1 n y (le_of_max_le_left hn) hy
  have G2 := H2 n y (le_of_max_le_right hn) hy
  have e : a * F y + b * G y - (a * f n y + b * g n y)
      = a * (F y - f n y) + b * (G y - g n y) := by ring
  rw [e]
  have P1 : |a| * |F y - f n y| ≤ |a| * (ε / m) :=
    mul_le_mul_of_nonneg_left G1.le (abs_nonneg a)
  have P2 : |b| * |G y - g n y| ≤ |b| * (ε / m) :=
    mul_le_mul_of_nonneg_left G2.le (abs_nonneg b)
  have P3 : (|a| + |b|) * (ε / m) < m * (ε / m) :=
    mul_lt_mul_of_pos_right (by rw [hm]; linarith) he
  have P4 : m * (ε / m) = ε := by field_simp
  calc |a * (F y - f n y) + b * (G y - g n y)|
      ≤ |a * (F y - f n y)| + |b * (G y - g n y)| := abs_add_le _ _
    _ = |a| * |F y - f n y| + |b| * |G y - g n y| := by rw [abs_mul, abs_mul]
    _ < ε := by nlinarith

/-- **The recursion `(Sig i)' = i · Sig i − Sig (i+1)` on the open half-line `x > −1/2`**
(`i + 1 ≤ 4`), by uniform convergence of the derivative partials on `ball x (x + 1/2)`. -/
theorem Sig_deriv_of_gt (i : ℕ) (x : ℝ) (HSi : i + 1 ≤ 4) (Hx : -2⁻¹ < x) :
    HasDerivAt (Sig i) ((i : ℝ) * Sig i x - Sig (i + 1) x) x := by
  have Hi : i ≤ 4 := by omega
  set r := x + 2⁻¹ with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have Hdom : ∀ y, |y - x| < r → -2⁻¹ ≤ y := fun y hy => by
    have := (abs_lt.1 hy).1; rw [hr] at this; linarith
  have Hc1 := mpartial_CVU i x r hr0 Hi Hdom
  have Hc2 := mpartial_CVU (i + 1) x r hr0 HSi Hdom
  have Hcomb := CVU_lin _ _ _ _ x r (i : ℝ) (-1) Hc1 Hc2
  have hcvu := (CVU_iff _ _ _ _).1 Hcomb
  have h := hasDerivAt_of_tendstoUniformlyOn (f := fun N y => mfn i N y)
    Metric.isOpen_ball hcvu
    (Eventually.of_forall fun N y _ => by
      have := mpartial_deriv i N y
      convert this using 1; simp only [mfn]; ring)
    (fun y hy => Sig_spec i y Hi (Hdom y (by rwa [Metric.mem_ball, Real.dist_eq] at hy)))
    (Metric.mem_ball_self hr0)
  convert h using 1; ring

/-- ORACLE: spectral-theory/XMomentSum.v : Sig_deriv.
`(Sig i)'(x) = i · Sig i x − Sig (i+1) x` for `i + 1 ≤ 4`, `x ≥ −1/4`. -/
theorem Sig_deriv (i : ℕ) (x : ℝ) (HSi : i + 1 ≤ 4) (Hx : -4⁻¹ ≤ x) :
    HasDerivAt (Sig i) ((i : ℝ) * Sig i x - Sig (i + 1) x) x :=
  Sig_deriv_of_gt i x HSi (by linarith)

/-! ## Bridges to `GPsi` and `DG` -/

/-- ORACLE: spectral-theory/XMomentSum.v : mterm0_eq. -/
theorem mterm0_eq (x : ℝ) (n : ℕ) :
    mterm 0 x n = JacobiTheta.theta_term (Real.exp x) n := by
  simp [mterm, JacobiTheta.theta_term]

/-- ORACLE: spectral-theory/XMomentSum.v : Sig0_eq_GPsi. `Sig 0 x = ψ(eˣ)` for `x ≥ −1/2`. -/
theorem Sig0_eq_GPsi (x : ℝ) (Hx : -2⁻¹ ≤ x) : Sig 0 x = GPsi x := by
  rw [Sig_eq_tsum 0 x (by norm_num) Hx, GPsi, RiemannPsi.Psi_eq_tsum]
  exact tsum_congr fun n => mterm0_eq x n

/-- ORACLE: spectral-theory/XMomentSum.v : mterm1_eq. -/
theorem mterm1_eq (x : ℝ) (n : ℕ) : mterm 1 x n = gterm x n := by
  simp [mterm, gterm]

/-- `Sig 1 x = −DG x` for every `x ≥ −1/2`. -/
theorem Sig1_eq_neg_DG (x : ℝ) (Hx : -2⁻¹ ≤ x) : Sig 1 x = -DG x := by
  have h := PsiXDeriv.hasSum_gterm x (exp_ge_half x Hx)
  have e : mterm 1 x = gterm x := funext (mterm1_eq x)
  exact (hasSum_Sig 1 x (by norm_num) Hx).unique (e ▸ h)

/-- ORACLE: spectral-theory/XMomentSum.v : Sig1_eq_DG. `Sig 1 x = −DG x` for `x ≥ 0`. -/
theorem Sig1_eq_DG (x : ℝ) (Hx : 0 ≤ x) : Sig 1 x = -DG x :=
  Sig1_eq_neg_DG x (by linarith)

/-! ## Beyond Rocq: the derivative tower of `GPsi x = ψ(eˣ)` -/

/-- `GPsi' = −Sig 1` on `x > −1/2`. -/
theorem hasDerivAt_GPsi (x : ℝ) (hx : -2⁻¹ < x) : HasDerivAt GPsi (-Sig 1 x) x := by
  have h := Sig_deriv_of_gt 0 x (by norm_num) hx
  simp only [Nat.cast_zero, zero_mul, zero_sub, zero_add] at h
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => (Sig0_eq_GPsi y hy.le).symm)

theorem deriv_GPsi_eq (x : ℝ) (hx : -2⁻¹ < x) : deriv GPsi x = -Sig 1 x :=
  (hasDerivAt_GPsi x hx).deriv

/-- `GPsi'' = Sig 2 − Sig 1` on `x > −1/2`. -/
theorem hasDerivAt_deriv_GPsi (x : ℝ) (hx : -2⁻¹ < x) :
    HasDerivAt (deriv GPsi) (Sig 2 x - Sig 1 x) x := by
  have h := (Sig_deriv_of_gt 1 x (by norm_num) hx).neg
  have e : -((((1 : ℕ) : ℝ)) * Sig 1 x - Sig (1 + 1) x) = Sig 2 x - Sig 1 x := by
    norm_num
  rw [e] at h
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => deriv_GPsi_eq y hy)

theorem deriv2_GPsi_eq (x : ℝ) (hx : -2⁻¹ < x) : deriv (deriv GPsi) x = Sig 2 x - Sig 1 x :=
  (hasDerivAt_deriv_GPsi x hx).deriv

/-- `GPsi''' = −Sig 3 + 3 Sig 2 − Sig 1` on `x > −1/2`. -/
theorem hasDerivAt_deriv2_GPsi (x : ℝ) (hx : -2⁻¹ < x) :
    HasDerivAt (deriv (deriv GPsi)) (-Sig 3 x + 3 * Sig 2 x - Sig 1 x) x := by
  have h := (Sig_deriv_of_gt 2 x (by norm_num) hx).sub (Sig_deriv_of_gt 1 x (by norm_num) hx)
  have e : (((2 : ℕ) : ℝ) * Sig 2 x - Sig (2 + 1) x) - (((1 : ℕ) : ℝ) * Sig 1 x - Sig (1 + 1) x)
      = -Sig 3 x + 3 * Sig 2 x - Sig 1 x := by
    norm_num; ring
  rw [e] at h
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => deriv2_GPsi_eq y hy)

end TDLean.Spectral.XMomentSum
