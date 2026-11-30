/-
  TDLean.Audit.BridgeBSD800 -- **rank-1 BSD at `y² = x³ − 25x` (Cremona 800), classical bridge**.

  The Constructive tower builds `Λ = MCx.Lam800 c800 c800_bd` (`Millennium/BSD800ThetaGlue`) with
  no `Classical.choice`: holomorphic on every disk, `Λ(2 − w) = −Λ(w)`, and
  `Λ(w) = e^{−w(lB − log 5)} Γ(w) Σ c800(n) n^{−w}` on `Re w ≥ 3 + 1/(j+1)`. Through
  `toC : Cx → ℂ`:

  * **`hasDerivAt_of_hasDerivOnD_at`**: a tower derivative `G` on `Ball S` is a mathlib derivative
    at every tower point `w₀` of the open disk, `HasDerivAt (toC ∘ f ∘ ofC) (toC (G w₀ _)) (toC w₀)`;
  * `Lcl z = toC (Λ (ofC z))` is entire, `Lcl 1 = 0` (`Lcl_one`, from the sign `−1`);
  * `F800 s = Lcl s · e^{s(lB − log 5)} / Γ(s)`, entire (`differentiable_F800`);
  * `toC_LB800`: the tower's Dirichlet series `Σ c800(n) n^{−w}` is `BSD.L W800` (`an_W800`);
  * **`F800_eq_L`**: `F800 = BSD.L W800` on `Re s > 3/2` (agreement on `Re s > 4`, then the
    identity theorem: `BSD.L W800` is analytic on `Re s > 3/2`, `L_analyticOnNhd`);
  * **`analyticOrderAt_F800_of`**: if `Lcl` has a nonzero derivative at `1`, then
    `analyticOrderAt F800 1 = 1`;
  * **`BSD_W800_of`**, **`BSD_E800_of`**: rank-1 BSD at Cremona 800, given a tower derivative of
    `Λ` at a tower point `w₀` with `toC w₀ = 1` whose image in `ℂ` is nonzero.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDCx
import TDLean.Millennium.BSD800ThetaGlue
import TDLean.Millennium.BSD800CoeffBridge
import TDLean.Millennium.BSD800RankBridge
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Convex

namespace TDLean.Audit.BridgeBSD800

open TDLean.Constructive TDLean.Audit.BridgeCx Filter Topology
open TDLean.Millennium.BSD

/-! ## Tower derivatives at a tower point -/

/-- **A tower derivative is a mathlib derivative at any tower point of the open disk.** -/
theorem hasDerivAt_of_hasDerivOnD_at {S : ℕ} {f : Cx → Cx}
    (hf : ∀ z w, Cx.Eqv z w → Cx.Eqv (f z) (f w))
    {G : (z : Cx) → Cx.Ball S z → Cx} {ω : ℕ → ℕ}
    (hd : Cx.HasDerivOnD (Cx.Ball S) (fun w _ => f w) G ω) {w₀ : Cx} (hw₀ : Cx.Ball S w₀)
    (hz : |(toC w₀).re| + |(toC w₀).im| < S) :
    HasDerivAt (fun z => toC (f (ofC z))) (toC (G w₀ hw₀)) (toC w₀) := by
  set z₀ := toC w₀
  set g' := toC (G w₀ hw₀)
  have hw0 : toC (f (ofC z₀)) = toC (f w₀) :=
    toC_respects (hf _ _ (cx_eqv_iff.2 (toC_ofC _)))
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hc)
  set r : ℝ := min ((S - (|z₀.re| + |z₀.im|)) / 2) (1 / ((ω k : ℝ) + 1) / 2)
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun {h} hh => ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ < (S - (|z₀.re| + |z₀.im|)) / 2 := lt_of_lt_of_le hh (min_le_left _ _)
  have hh2 : ‖h‖ < 1 / ((ω k : ℝ) + 1) / 2 := lt_of_lt_of_le hh (min_le_right _ _)
  have hl := l1_le_two_norm h
  set hC : Cx := ofC (z₀ + h) + -w₀
  have ehC : toC hC = h := by rw [toC_sub, toC_ofC]; ring
  have hsum : Cx.Eqv (w₀ + hC) (ofC (z₀ + h)) := by
    rw [cx_eqv_iff, toC_add, ehC, toC_ofC]
  have hb : Cx.Ball S (w₀ + hC) := by
    rw [ball_iff, toC_add, ehC]
    have := l1_add_le z₀ h; linarith
  have hsm : R.Le (Cx.norm hC) (R.ofQ (Q.invSucc (ω k))) := by
    rw [le_iff, toReal_norm, toReal_ofQ, qR_invSucc, ehC]; linarith
  have e := le_iff.1 (hd k w₀ hC hw₀ hb hsm)
  rw [toReal_norm, toReal_mul, toReal_ofQ, qR_invSucc, toReal_norm, ehC] at e
  have e2 : toC (f (w₀ + hC) + -f w₀ + -(G w₀ hw₀ * hC)) =
      toC (f (ofC (z₀ + h))) - toC (f (ofC z₀)) - h • g' := by
    rw [toC_add, toC_add, toC_neg, toC_neg, toC_mul, ehC, cx_eqv_iff.1 (hf _ _ hsum), smul_eq_mul,
      hw0]
    ring
  rw [e2] at e
  have hn := Complex.norm_le_abs_re_add_abs_im
    (toC (f (ofC (z₀ + h))) - toC (f (ofC z₀)) - h • g')
  have hk0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  calc _ ≤ _ := hn
    _ ≤ 1 / ((k : ℝ) + 1) * (|h.re| + |h.im|) := e
    _ ≤ 1 / ((k : ℝ) + 1) * (2 * ‖h‖) := mul_le_mul_of_nonneg_left hl hk0
    _ ≤ c / 2 * (2 * ‖h‖) := mul_le_mul_of_nonneg_right hk.le (by positivity)
    _ = c * ‖h‖ := by ring

/-! ## The classical completed `L`-function -/

/-- The tower's `Λ` for `y² = x³ − 25x`. -/
abbrev Lam : Cx → Cx := MCx.Lam800 MCx.c800 MCx.c800_bd

theorem Lam_respects (z w : Cx) (e : Cx.Eqv z w) : Cx.Eqv (Lam z) (Lam w) :=
  Cx.add_respects (MCx.IvC8_respects _ _ e)
    (Cx.neg_respects (MCx.IvC8_respects _ _ (Cx.add_respects (Cx.eqv_refl _) (Cx.neg_respects e))))

/-- `Λ` read on `ℂ`. -/
noncomputable def Lcl (z : ℂ) : ℂ := toC (Lam (ofC z))

theorem differentiable_Lcl : Differentiable ℂ Lcl :=
  differentiable_of_holo Lam_respects MCx.L_W800_continuation.1

theorem Lcl_toC (w : Cx) : Lcl (toC w) = toC (Lam w) :=
  toC_respects (Lam_respects _ _ (cx_eqv_iff.2 (toC_ofC _)))

theorem toC_two : toC MCx.two = 2 := by
  show toC (Cx.ofR (R.ofQ (mq 2))) = 2
  rw [toC_ofR, toReal_ofQ, qR_mq']; push_cast; rfl

/-- `Λ(2 − z) = −Λ(z)` on `ℂ`. -/
theorem Lcl_symm (z : ℂ) : Lcl (2 - z) = -Lcl z := by
  have h := toC_respects (MCx.L_W800_continuation.2.1 (ofC z))
  rw [toC_neg, ← Lcl_toC, toC_sub, toC_two, toC_ofC] at h
  exact h

/-- **`Λ(1) = 0`** (root number `−1`). -/
theorem Lcl_one : Lcl 1 = 0 := by
  have h := Lcl_symm 1
  rw [show (2 : ℂ) - 1 = 1 by norm_num] at h
  linear_combination h / 2

/-- `lB − log 5`, so that `e^{−s κ} = (√800/2π)^s`. -/
noncomputable def kappa : ℝ := toReal MCx.lB - Real.log 5

/-- **The classical continuation**: `F(s) = Λ(s) · (2π/√800)^s / Γ(s)`. -/
noncomputable def F800 (s : ℂ) : ℂ := Lcl s * Complex.exp (s * kappa) * (Complex.Gamma s)⁻¹

theorem differentiable_F800 : Differentiable ℂ F800 :=
  (differentiable_Lcl.mul (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _)))).mul Complex.differentiable_one_div_Gamma

/-! ## The Dirichlet series -/

theorem chi5v_eq (n : ℕ) : Cx.chi5v (n % 5) = CF.chi5 n := by
  unfold Cx.chi5v CF.chi5
  have h : n % 5 < 5 := Nat.mod_lt n (by decide)
  generalize n % 5 = r at h ⊢
  match r, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

theorem c800_eq {n : ℕ} (hn : 0 < n) : MCx.c800 n = an CF.W800 n := by
  rw [an_W800 hn, ← aN_eq _ hn, ← chi5v_eq]; rfl

theorem toC_ofZ (a : ℤ) : toC (Cx.ofZ a) = (a : ℂ) := by
  show toC (Cx.ofR (R.ofQ (Q.ofInt a))) = _
  rw [toC_ofR, toReal_ofQ, qR_ofInt]; push_cast; rfl

theorem toC_term800 (s : Cx) (m : ℕ) :
    toC (Cx.ofZ (MCx.c800 (m + 1)) * Cx.npow s m) =
      LSeries.term (fun n => (an CF.W800 n : ℂ)) (toC s) (m + 1) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), toC_mul, toC_ofZ, toC_npow,
    c800_eq (Nat.succ_pos m), div_eq_mul_inv, Complex.cpow_neg]
  push_cast; rfl

/-- **The tower's `Σ c800(n) n^{−w}` is `BSD.L W800`.** -/
theorem toC_LB800 {j : ℕ} {s : Cx} (hσ : MCx.SigB j s) :
    toC (MCx.LB MCx.c800 MCx.c800_bd hσ) = L CF.W800 (toC s) := by
  set f : ℕ → ℂ := LSeries.term (fun n => (an CF.W800 n : ℂ)) (toC s)
  have h1 := tendsto_dLim (MCx.npowB_dbound MCx.c800_bd hσ)
  have hsum : Summable (fun n => f (n + 1)) := by
    have := summable_of_dbound (MCx.npowB_dbound MCx.c800_bd hσ)
    simpa only [toC_term800] using this
  have hL : L CF.W800 (toC s) = ∑' n, f (n + 1) := by
    unfold L LSeries
    change ∑' n, f n = _
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hsum)]
    simp [f, LSeries.term_zero]
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f (n + 1)) atTop
      (𝓝 (∑' n, f (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  simp only [toC_term800] at h1
  rw [hL]
  exact tendsto_nhds_unique h1 h2

/-- `BSD.L W` is analytic on `Re s > 3/2` (absolute convergence, the tower's bound). -/
theorem L_analyticOnNhd (W : WeierstrassCurve ℤ) :
    AnalyticOnNhd ℂ (L W) {s | 3 / 2 < s.re} := by
  have hab : LSeries.abscissaOfAbsConv (fun n => (an W n : ℂ)) ≤ ((3 / 2 : ℝ) : EReal) := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
    obtain ⟨t, j, hs, -⟩ := Lsharp_eq_L W (z := (y : ℂ)) (by simpa using hy)
    have := summable_of_dbound (CF.lT_dbound_sharp W t j hs)
    simp only [toC_lT, toC_ofC] at this
    exact (summable_nat_add_iff 1).mp this
  refine (LSeries_analyticOnNhd _).mono fun s hs => ?_
  exact lt_of_le_of_lt hab (by exact_mod_cast hs)

/-! ## `F = L` on `Re s > 3/2` -/

theorem exp_kappa (z : ℂ) :
    Complex.exp (-(z * (toReal (MCx.lB + -R.lnat 4) : ℂ))) * Complex.exp (z * kappa) = 1 := by
  rw [← Complex.exp_add, toReal_add, toReal_neg, toReal_lnat, kappa, ← Complex.exp_zero]
  have h5 : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
  rw [h5]; congr 1; push_cast; ring

theorem F800_eq_of_re {z : ℂ} (hz : 4 < z.re) : F800 z = L CF.W800 z := by
  obtain ⟨S, hS⟩ := exists_nat_ge (|z.re| + |z.im|)
  have hS' : R.Le (Cx.norm (ofC z)) (R.ofQ (mq S)) := ball_iff.2 (by rw [toC_ofC]; exact hS)
  have hre : toReal (ofC z).re = z.re := congrArg Complex.re (toC_ofC z)
  have hσ : MCx.SigB 0 (ofC z) := by
    show R.Le (R.ofQ (mq 3 + Q.invSucc 0)) (ofC z).re
    rw [le_iff, toReal_ofQ, qR_add, qR_mq', qR_invSucc, hre]; push_cast; linarith
  have h := toC_respects (MCx.L_W800_continuation.2.2 hσ hS')
  rw [toC_mul, toC_mul, toC_exp, toC_neg, toC_mul, toC_ofR, toC_ofC, toC_Gam, toC_ofC, toC_LB800,
    toC_ofC] at h
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  unfold F800 Lcl
  rw [h]
  have e : Complex.exp (-(z * (toReal (MCx.lB + -R.lnat 4) : ℂ))) * Complex.Gamma z * L CF.W800 z *
      Complex.exp (z * kappa) * (Complex.Gamma z)⁻¹ =
      (Complex.exp (-(z * (toReal (MCx.lB + -R.lnat 4) : ℂ))) * Complex.exp (z * kappa)) *
        L CF.W800 z * (Complex.Gamma z * (Complex.Gamma z)⁻¹) := by ring
  rw [e, exp_kappa, mul_inv_cancel₀ hG, one_mul, mul_one]

/-- **`F800 = BSD.L W800` on `Re s > 3/2`.** -/
theorem F800_eq_L {s : ℂ} (hs : 3 / 2 < s.re) : F800 s = L CF.W800 s := by
  have hU : F800 =ᶠ[𝓝 (5 : ℂ)] L CF.W800 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with z hz
    exact F800_eq_of_re hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => differentiable_F800.analyticAt z) (L_analyticOnNhd CF.W800)
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (3 / 2 : ℝ) < (5 : ℂ).re by norm_num) hU hs

/-! ## The order of vanishing at `s = 1` -/

theorem F800_one : F800 1 = 0 := by rw [F800, Lcl_one, zero_mul, zero_mul]

/-- **Order exactly `1`** from a nonzero derivative of `Λ` at `1`. -/
theorem analyticOrderAt_F800_of {D : ℂ} (hd : HasDerivAt Lcl D 1) (hD : D ≠ 0) :
    analyticOrderAt F800 1 = 1 := by
  set g : ℂ → ℂ := fun s => Complex.exp (s * kappa) * (Complex.Gamma s)⁻¹
  have hg : Differentiable ℂ g := (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _))).mul Complex.differentiable_one_div_Gamma
  have hF : F800 = fun s => Lcl s * g s := by funext s; simp only [F800, g, mul_assoc]
  have hg1 : g 1 ≠ 0 := by
    simp only [g, Complex.Gamma_one, inv_one, mul_one, one_mul]; exact Complex.exp_ne_zero _
  have hdF : HasDerivAt F800 (D * g 1) 1 := by
    rw [hF]
    have := hd.mul (hg 1).hasDerivAt
    rwa [Lcl_one, zero_mul, add_zero] at this
  have hA : AnalyticAt ℂ F800 1 := differentiable_F800.analyticAt 1
  refine (hA.analyticOrderAt_eq_natCast (n := 1)).2 ⟨dslope F800 1, ?_, ?_, ?_⟩
  · exact ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).2
      differentiable_F800.differentiableOn).analyticOnNhd isOpen_univ 1 (Set.mem_univ _)
  · rw [dslope_same, hdF.deriv]; exact mul_ne_zero hD hg1
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [pow_one, sub_smul_dslope, F800_one, sub_zero]

/-- **Rank-1 BSD at `y² = x³ − 25x`, given a nonzero (mathlib) derivative of `Λ` at `1`.** -/
theorem BSD_W800_of_hasDerivAt {D : ℂ} (hd : HasDerivAt Lcl D 1) (hD : D ≠ 0) :
    BSDAt CF.W800 E800 :=
  ⟨F800, differentiable_F800, fun _ hs => F800_eq_L hs, 1, by rw [E800_rank]; rfl,
    by rw [analyticOrderAt_F800_of hd hD]; rfl⟩

/-- **Rank-1 BSD at `y² = x³ − 25x`, given a nonzero tower derivative of `Λ` at `1`.** -/
theorem BSD_W800_of {S : ℕ} {G : (z : Cx) → Cx.Ball S z → Cx} {ω : ℕ → ℕ}
    (hd : Cx.HasDerivOnD (Cx.Ball S) (fun w _ => Lam w) G ω) {w₀ : Cx} (hw₀ : Cx.Ball S w₀)
    (h1 : toC w₀ = 1) (hS : 1 < S) (hD : toC (G w₀ hw₀) ≠ 0) : BSDAt CF.W800 E800 := by
  have hz : |(toC w₀).re| + |(toC w₀).im| < S := by
    rw [h1]
    simp only [Complex.one_re, _root_.abs_one, Complex.one_im, abs_zero, add_zero, Nat.one_lt_cast]
    exact hS
  have hder := hasDerivAt_of_hasDerivOnD_at Lam_respects hd hw₀ hz
  rw [h1] at hder
  exact BSD_W800_of_hasDerivAt hder hD

/-- Same, with the derivative's real part bounded below by `1/(k+1)` in the tower. -/
theorem BSD_W800_of_re {S k : ℕ} {G : (z : Cx) → Cx.Ball S z → Cx} {ω : ℕ → ℕ}
    (hd : Cx.HasDerivOnD (Cx.Ball S) (fun w _ => Lam w) G ω) {w₀ : Cx} (hw₀ : Cx.Ball S w₀)
    (h1 : toC w₀ = 1) (hS : 1 < S) (hre : R.Le (R.ofQ (Q.invSucc k)) (G w₀ hw₀).re) :
    BSDAt CF.W800 E800 := by
  refine BSD_W800_of hd hw₀ h1 hS fun h0 => ?_
  have h := le_iff.1 hre
  rw [toReal_ofQ, qR_invSucc] at h
  have h' : toReal (G w₀ hw₀).re = (toC (G w₀ hw₀)).re := rfl
  rw [h', h0, Complex.zero_re] at h
  have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith

/-- **The Birch and Swinnerton-Dyer conjecture for `y² = x³ − 25x`**, given the derivative. -/
theorem BSD_E800_of {S : ℕ} {G : (z : Cx) → Cx.Ball S z → Cx} {ω : ℕ → ℕ}
    (hd : Cx.HasDerivOnD (Cx.Ball S) (fun w _ => Lam w) G ω) {w₀ : Cx} (hw₀ : Cx.Ball S w₀)
    (h1 : toC w₀ = 1) (hS : 1 < S) (hD : toC (G w₀ hw₀) ≠ 0) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W E800 ∧ BSDAt W E800 :=
  ⟨CF.W800, W800_minimal, BSD_W800_of hd hw₀ h1 hS hD⟩

end TDLean.Audit.BridgeBSD800

/-- info: 'TDLean.Audit.BridgeBSD800.hasDerivAt_of_hasDerivOnD_at' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD800.hasDerivAt_of_hasDerivOnD_at

/-- info: 'TDLean.Audit.BridgeBSD800.F800_eq_L' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD800.F800_eq_L

/-- info: 'TDLean.Audit.BridgeBSD800.analyticOrderAt_F800_of' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD800.analyticOrderAt_F800_of

/-- info: 'TDLean.Audit.BridgeBSD800.BSD_W800_of' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD800.BSD_W800_of

/-- info: 'TDLean.Audit.BridgeBSD800.BSD_E800_of' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD800.BSD_E800_of
