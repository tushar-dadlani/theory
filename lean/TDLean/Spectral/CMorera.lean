/-
  TDLean.Spectral.CMorera

  ORACLE: spectral-theory/CMorera.v

  WHAT IS PROVED. Two halves of Weierstrass's convergence theorem and the theorem itself.
  (A) The interval integral of a uniform limit of continuous functions is the limit of the
  integrals (`Cintf_unif_limit`). (B) Morera's primitive: if the triangle integrals of a
  continuous `F` vanish on an open `U` and `F` is pointwise continuous there, the segment
  integral `MPrim z = ∫_{[z0, z]} F` is a primitive of `F` on `U` (`MPrim_diff`,
  `MPrim_deriv`). (C) Segment and triangle integrals pass to uniform limits on a convex set
  (`seg_int_unif_limit`, `tri_int_unif_limit`), with helpers `CUn_cv_add2`, `CUn_cv_C0`,
  `CUn_cv_ext2`. (C') A locally uniform limit of continuous functions is continuous
  (`unif_limit_ptcont`). (D) Weierstrass: a uniform limit on `|w| < R` (`R > 1`) of entire
  functions is holomorphic on `|z| < (R − 1)/2` (`unif_limit_holo`). All 11 Rocq results and
  the definition `MPrim` are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `Cintf f a b` with `Ccont f` is `∫ x in a..b, f x`,
  `seg_int` is `CSegInt.seg_int`, `tri_int` is `CTriangle.tri_int` (no witness), `CUn_cv` is
  `CSeries.CUn_cv` (`CUn_cv_iff`: `Tendsto … atTop (𝓝 l)`), `Convex`/`Open` are `CPrimConv`'s.

  MATHLIB IDENTIFICATIONS. `MPrim F z0 = CPrimConv.PrimC F z0` (`MPrim_eq_PrimC`) and it
  witnesses `Complex.IsExactOn F U` (`isExactOn_MPrim`, Morera's primitive in mathlib's
  vocabulary). `unif_limit_ptcont` gives `Continuous g` (`unif_limit_continuous`); the uniform
  hypothesis of `unif_limit_holo` is `TendstoUniformlyOn fn g atTop (ball 0 R)`
  (`tendstoUniformlyOn_of_unif`), and the honest Weierstrass theorem is mathlib's
  `TendstoLocallyUniformlyOn.differentiableOn` (`unif_limit_holo_ball`).

  FINDINGS. All true as stated, none vacuous. `unif_limit_holo` is weaker than it needs to be:
  the shrink `R ↦ (R − 1)/2` is an artifact of `deriv_holo_radius`, and the hypotheses
  `CcontC g`, pointwise continuity of `g`, `CcontC (fn n)` and entireness of `fn n` are all
  redundant — `unif_limit_holo_ball` concludes `DifferentiableOn ℂ g (ball 0 R)` from uniform
  convergence on `ball 0 R` of functions holomorphic there. `MPrim_deriv` does not use the
  section's `Convex U` (Rocq's section discharges it). Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.CPrimConv
import TDLean.Spectral.CPrimitiveDisk
import TDLean.Spectral.CDerivHoloDisk
import TDLean.Spectral.CSeries
import TDLean.Spectral.CGoursatML
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace TDLean.Spectral.CMorera

open Complex Set Filter Topology Asymptotics Metric TDLean.Spectral.CIntegral2
  TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt TDLean.Spectral.CTriangle
  TDLean.Spectral.CPrimConv TDLean.Spectral.CSeries

/-! ## A. The integral of a uniform limit -/

/-- ORACLE: spectral-theory/CMorera.v : Cintf_unif_limit.
The interval integral of a uniform limit on `[a, b]` is the limit of the integrals. -/
theorem Cintf_unif_limit (fn : ℕ → ℝ → ℂ) (g : ℝ → ℂ) (_Hfn : ∀ n, Continuous (fn n))
    (_Hg : Continuous g) (a b : ℝ) (hab : a ≤ b)
    (Hunif : ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n → ∀ t, a ≤ t ∧ t ≤ b → ‖fn n t - g t‖ ≤ eps) :
    CUn_cv (fun n => ∫ x in a..b, fn n x) (∫ x in a..b, g x) := by
  intro eps heps
  have hM : 0 < b - a + 1 := by linarith
  obtain ⟨N, hN⟩ := Hunif (eps / 2 / (b - a + 1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [← intervalIntegral.integral_sub ((_Hfn n).intervalIntegrable _ _)
    (_Hg.intervalIntegrable _ _)]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := eps / 2 / (b - a + 1)) fun x hx => ?_) ?_
  · rw [uIoc_of_le hab] at hx
    exact hN n hn x ⟨hx.1.le, hx.2⟩
  · rw [abs_of_nonneg (by linarith)]
    have : eps / 2 / (b - a + 1) * (b - a) ≤ eps / 2 / (b - a + 1) * (b - a + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [div_mul_cancel₀ _ hM.ne'] at this
    linarith

/-! ## B. Morera's primitive from vanishing triangle integrals -/

section MoreraPrim

variable {U : ℂ → Prop} {F : ℂ → ℂ} {z0 : ℂ}

/-- ORACLE: spectral-theory/CMorera.v : MPrim. `MPrim z = ∫_{[z0, z]} F`. -/
noncomputable def MPrim (F : ℂ → ℂ) (z0 : ℂ) (z : ℂ) : ℂ := seg_int F z0 z

/-- `MPrim` is `CPrimConv.PrimC` (the same segment integral). -/
theorem MPrim_eq_PrimC (F : ℂ → ℂ) (z0 : ℂ) : MPrim F z0 = PrimC F z0 := rfl

/-- ORACLE: spectral-theory/CMorera.v : MPrim_diff. -/
theorem MPrim_diff (HF : CcontC F)
    (Hvan : ∀ a b c, U a → U b → U c → tri_int F a b c = 0) (HUz0 : U z0) (z k : ℂ)
    (hz : U z) (hzk : U (z + k)) :
    seg_int F z (z + k) = MPrim F z0 (z + k) - MPrim F z0 z := by
  have HG := Hvan z0 z (z + k) HUz0 hz hzk
  rw [tri_int_eq_seg_int _ _ _ _ (continuous_seg_of_CcontC HF _ _)
    (continuous_seg_of_CcontC HF _ _) (continuous_seg_of_CcontC HF _ _)] at HG
  have hrev : seg_int F (z + k) z0 = -seg_int F z0 (z + k) := by
    rw [seg_int_eq (continuous_seg_of_CcontC HF _ _), seg_int_eq (continuous_seg_of_CcontC HF _ _)]
    exact seg_reverse F z0 (z + k)
  rw [hrev] at HG
  simp only [MPrim]
  linear_combination HG

/-- ORACLE: spectral-theory/CMorera.v : MPrim_deriv.
Morera's primitive: vanishing triangle integrals and pointwise continuity on an open `U` make
`MPrim` a primitive of `F` on `U`. -/
theorem MPrim_deriv (HO : Open U) (HF : CcontC F)
    (Hvan : ∀ a b c, U a → U b → U c → tri_int F a b c = 0)
    (Hptc : ∀ z, U z → ∀ eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ w, ‖w - z‖ < del → ‖F w - F z‖ < eps)
    (HUz0 : U z0) (z : ℂ) (hz : U z) : HasDerivAt (MPrim F z0) (F z) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  obtain ⟨del, hdel, hcont⟩ := Hptc z hz c hc
  obtain ⟨r, hr, hball⟩ := HO z hz
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hdel hr)] with k hk
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hk
  have hzk : U (z + k) := hball _ (by simpa using hk.2)
  rw [← MPrim_diff HF Hvan HUz0 z k hz hzk, seg_int_eq (continuous_seg_of_CcontC HF _ _)]
  have hcF := continuous_seg_of_CcontC HF z (z + k)
  have e : (∫ u in (0 : ℝ)..1, F (seg z (z + k) u) * (z + k - z)) - k • F z =
      edge (fun w => F w - F z) z (z + k) := by
    rw [edge, smul_eq_mul]
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (f := fun u => F (seg z (z + k) u) * (z + k - z))
      (g := fun _ => F z * (z + k - z)) ((hcF.mul continuous_const).intervalIntegrable _ _)
      intervalIntegrable_const]
    simp [mul_comm]
  rw [e]
  refine (CGoursatML.seg_int_ML_sharp _ z (z + k) c fun s hs0 hs1 => ?_).trans
    (by simp)
  refine (hcont _ ?_).le
  have : seg z (z + k) s - z = (s : ℂ) * k := by simp [seg]
  rw [this, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
  calc s * ‖k‖ ≤ 1 * ‖k‖ := by gcongr
    _ < del := by simpa using hk.1

/-- Morera's primitive in mathlib's vocabulary: a continuous `F` whose triangle integrals
vanish on an open set `V` is exact on `V` (`Complex.IsExactOn`). -/
theorem isExactOn_MPrim {V : Set ℂ} (hO : IsOpen V) (hcont : Continuous F)
    (Hvan : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, tri_int F a b c = 0) {w0 : ℂ} (hw0 : w0 ∈ V) :
    Complex.IsExactOn F V :=
  ⟨MPrim F w0, fun z hz => MPrim_deriv (U := (· ∈ V)) ((Open_iff V).2 hO)
    (CcontC_of_continuous hcont) (fun a b c ha hb hc => Hvan a ha b hb c hc)
    (fun z _ eps heps => by
      obtain ⟨del, hdel, h⟩ := Metric.continuous_iff.1 hcont z eps heps
      exact ⟨del, hdel, fun w hw => by simpa [dist_eq_norm] using h w (by simpa [dist_eq_norm])⟩)
    hw0 z hz⟩

end MoreraPrim

/-! ## C. Segment and triangle integrals of a uniform limit -/

/-- ORACLE: spectral-theory/CMorera.v : CUn_cv_add2. -/
theorem CUn_cv_add2 (u v : ℕ → ℂ) (a b : ℂ) (hu : CUn_cv u a) (hv : CUn_cv v b) :
    CUn_cv (fun n => u n + v n) (a + b) := by
  rw [CUn_cv_iff] at *; exact hu.add hv

/-- ORACLE: spectral-theory/CMorera.v : CUn_cv_C0. -/
theorem CUn_cv_C0 : CUn_cv (fun _ : ℕ => (0 : ℂ)) 0 := by
  rw [CUn_cv_iff]; exact tendsto_const_nhds

/-- ORACLE: spectral-theory/CMorera.v : CUn_cv_ext2. -/
theorem CUn_cv_ext2 (u v : ℕ → ℂ) (l : ℂ) (heq : ∀ n, u n = v n) (h : CUn_cv u l) :
    CUn_cv v l := by
  have : u = v := funext heq
  exact this ▸ h

/-- Uniform limit along one edge (the mathlib-integral form of `seg_int_unif_limit`). -/
theorem edge_unif_limit (Fn : ℕ → ℂ → ℂ) (G : ℂ → ℂ) (HFn : ∀ n, CcontC (Fn n))
    (HG : CcontC G) (U : ℂ → Prop) (a b : ℂ) (HU : Convex U) (Ha : U a) (Hb : U b)
    (Hunif : ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n → ∀ w, U w → ‖Fn n w - G w‖ ≤ eps) :
    CUn_cv (fun n => edge (Fn n) a b) (edge G a b) := by
  refine Cintf_unif_limit (fun n u => Fn n (seg a b u) * (b - a))
    (fun u => G (seg a b u) * (b - a))
    (fun n => (continuous_seg_of_CcontC (HFn n) a b).mul continuous_const)
    ((continuous_seg_of_CcontC HG a b).mul continuous_const) 0 1 zero_le_one ?_
  intro eps heps
  have hM : 0 < ‖b - a‖ + 1 := by positivity
  obtain ⟨N, hN⟩ := Hunif (eps / (‖b - a‖ + 1)) (by positivity)
  refine ⟨N, fun n hn t ht => ?_⟩
  rw [← sub_mul, norm_mul]
  have hd := hN n hn (seg a b t) (HU a b Ha Hb t ht)
  calc ‖Fn n (seg a b t) - G (seg a b t)‖ * ‖b - a‖
      ≤ eps / (‖b - a‖ + 1) * (‖b - a‖ + 1) := by gcongr; linarith
    _ = eps := div_mul_cancel₀ _ hM.ne'

/-- ORACLE: spectral-theory/CMorera.v : seg_int_unif_limit. -/
theorem seg_int_unif_limit (Fn : ℕ → ℂ → ℂ) (G : ℂ → ℂ) (HFn : ∀ n, CcontC (Fn n))
    (HG : CcontC G) (U : ℂ → Prop) (a b : ℂ) (HU : Convex U) (Ha : U a) (Hb : U b)
    (Hunif : ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n → ∀ w, U w → ‖Fn n w - G w‖ ≤ eps) :
    CUn_cv (fun n => seg_int (Fn n) a b) (seg_int G a b) := by
  have h := edge_unif_limit Fn G HFn HG U a b HU Ha Hb Hunif
  rw [seg_int_eq (continuous_seg_of_CcontC HG a b)]
  exact CUn_cv_ext2 _ _ _ (fun n => (seg_int_eq (continuous_seg_of_CcontC (HFn n) a b)).symm) h

/-- ORACLE: spectral-theory/CMorera.v : tri_int_unif_limit. -/
theorem tri_int_unif_limit (Fn : ℕ → ℂ → ℂ) (G : ℂ → ℂ) (HFn : ∀ n, CcontC (Fn n))
    (HG : CcontC G) (U : ℂ → Prop) (a b c : ℂ) (HU : Convex U) (Ha : U a) (Hb : U b)
    (Hc : U c)
    (Hunif : ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n → ∀ w, U w → ‖Fn n w - G w‖ ≤ eps) :
    CUn_cv (fun n => tri_int (Fn n) a b c) (tri_int G a b c) :=
  CUn_cv_add2 _ _ _ _ (edge_unif_limit Fn G HFn HG U a b HU Ha Hb Hunif)
    (CUn_cv_add2 _ _ _ _ (edge_unif_limit Fn G HFn HG U b c HU Hb Hc Hunif)
      (edge_unif_limit Fn G HFn HG U c a HU Hc Ha Hunif))

/-! ## C'. A locally uniform limit of continuous functions is continuous -/

/-- ORACLE: spectral-theory/CMorera.v : Cmod_minus_sym0. -/
theorem Cmod_minus_sym0 (a b : ℂ) : ‖a - b‖ = ‖b - a‖ := norm_sub_rev a b

/-- ORACLE: spectral-theory/CMorera.v : unif_limit_ptcont.
A locally uniform limit of pointwise-continuous functions is pointwise continuous. -/
theorem unif_limit_ptcont (fn : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (Hptc : ∀ n z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖fn n z' - fn n z‖ < eps)
    (Hunif : ∀ z0 : ℂ, ∃ r, 0 < r ∧ ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n →
      ∀ w, ‖w - z0‖ < r → ‖fn n w - g w‖ ≤ eps) :
    ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖g z' - g z‖ < eps := by
  intro z eps heps
  obtain ⟨r, hr, hu⟩ := Hunif z
  obtain ⟨N, hN⟩ := hu (eps / 4) (by linarith)
  obtain ⟨del0, hdel0, hc⟩ := Hptc N z (eps / 4) (by linarith)
  refine ⟨min del0 r, lt_min hdel0 hr, fun z' hz' => ?_⟩
  have h1 := hN N le_rfl z' (lt_of_lt_of_le hz' (min_le_right _ _))
  have h2 := hN N le_rfl z (by simpa using hr)
  have h3 := hc z' (lt_of_lt_of_le hz' (min_le_left _ _))
  have e : g z' - g z = -(fn N z' - g z') + ((fn N z' - fn N z) + (fn N z - g z)) := by ring
  rw [e]
  calc ‖-(fn N z' - g z') + ((fn N z' - fn N z) + (fn N z - g z))‖
      ≤ ‖fn N z' - g z'‖ + (‖fn N z' - fn N z‖ + ‖fn N z - g z‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]; gcongr; exact norm_add_le _ _
    _ < eps := by linarith

/-- `unif_limit_ptcont` in mathlib's vocabulary: the limit is `Continuous`. -/
theorem unif_limit_continuous (fn : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (hfn : ∀ n, Continuous (fn n))
    (Hunif : ∀ z0 : ℂ, ∃ r, 0 < r ∧ ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n →
      ∀ w, ‖w - z0‖ < r → ‖fn n w - g w‖ ≤ eps) : Continuous g := by
  rw [Metric.continuous_iff]
  intro z eps heps
  obtain ⟨del, hdel, h⟩ := unif_limit_ptcont fn g (fun n z eps heps => by
    obtain ⟨del, hdel, h⟩ := Metric.continuous_iff.1 (hfn n) z eps heps
    exact ⟨del, hdel, fun w hw => by simpa [dist_eq_norm] using h w (by simpa [dist_eq_norm])⟩)
    Hunif z eps heps
  exact ⟨del, hdel, fun w hw => by
    simpa [dist_eq_norm] using h w (by simpa [dist_eq_norm] using hw)⟩

/-! ## D. Weierstrass's convergence theorem -/

/-- Rocq's uniform hypothesis on `|w| < R` is `TendstoUniformlyOn fn g atTop (ball 0 R)`. -/
theorem tendstoUniformlyOn_of_unif (fn : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (Rr : ℝ)
    (Hunif : ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n → ∀ w, ‖w‖ < Rr → ‖fn n w - g w‖ ≤ eps) :
    TendstoUniformlyOn fn g atTop (ball 0 Rr) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro eps heps
  obtain ⟨N, hN⟩ := Hunif (eps / 2) (by linarith)
  filter_upwards [eventually_ge_atTop N] with n hn w hw
  rw [dist_comm, dist_eq_norm]
  have := hN n hn w (by simpa using hw)
  linarith

/-- Weierstrass's convergence theorem, honest form (mathlib's
`TendstoLocallyUniformlyOn.differentiableOn`): a uniform limit on `ball 0 R` of functions
holomorphic there is holomorphic on the whole of `ball 0 R`. -/
theorem unif_limit_holo_ball (fn : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (Rr : ℝ)
    (Hfnh : ∀ n, DifferentiableOn ℂ (fn n) (ball 0 Rr))
    (Hunif : TendstoUniformlyOn fn g atTop (ball 0 Rr)) :
    DifferentiableOn ℂ g (ball 0 Rr) :=
  Hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall Hfnh) isOpen_ball

/-- ORACLE: spectral-theory/CMorera.v : unif_limit_holo.
A uniform limit on `|w| < R` of entire functions is holomorphic on `|z| < (R − 1)/2`. The
shrink and the continuity hypotheses are redundant: see `unif_limit_holo_ball`. -/
theorem unif_limit_holo (fn : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (Rr : ℝ) (HR : 1 < Rr)
    (_Hfnc : ∀ n, CcontC (fn n)) (Hfnh : ∀ n z, ∃ d, HasDerivAt (fn n) d z) (_Hgc : CcontC g)
    (_Hgptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖g z' - g z‖ < eps)
    (Hunif : ∀ eps, 0 < eps → ∃ N, ∀ n, N ≤ n → ∀ w, ‖w‖ < Rr → ‖fn n w - g w‖ ≤ eps) :
    ∀ z, ‖z‖ < (Rr - 1) / 2 → ∃ d, HasDerivAt g d z := by
  intro z hz
  have hd := unif_limit_holo_ball fn g Rr
    (fun n w _ => (Hfnh n w).choose_spec.differentiableAt.differentiableWithinAt)
    (tendstoUniformlyOn_of_unif fn g Rr Hunif)
  have hzb : z ∈ ball (0 : ℂ) Rr := by
    rw [mem_ball, dist_zero_right]; linarith
  exact ⟨_, ((hd z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt⟩

/-- Non-vacuity: the constant sequence `fn n = id` satisfies every hypothesis of
`unif_limit_holo` with limit `id`. -/
theorem unif_limit_holo_nonvacuous :
    ∀ z : ℂ, ‖z‖ < (2 - 1) / 2 → ∃ d, HasDerivAt (fun w : ℂ => w) d z :=
  unif_limit_holo (fun _ w => w) (fun w => w) 2 one_lt_two
    (fun _ => CcontC_of_continuous continuous_id) (fun _ z => ⟨1, hasDerivAt_id z⟩)
    (CcontC_of_continuous continuous_id)
    (fun _ eps h => ⟨eps, h, fun _ hz => hz⟩)
    (fun eps h => ⟨0, fun _ _ _ _ => by simp [h.le]⟩)

end TDLean.Spectral.CMorera
