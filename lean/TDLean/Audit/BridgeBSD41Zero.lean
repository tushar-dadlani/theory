/-
  TDLean.Audit.BridgeBSD41Zero -- **rank-2 BSD at `y² = x³ − 1681x`: `Λ(1) = 0`, classically**.

  The tower's theta function `Φ = MCx.Phi c41 c41_bd` and its completed `Λ = MCx.Lam41 c41 c41_bd`
  (`Millennium/BSD41ThetaGlue`, choice-free) read through `toC : Cx → ℂ`:

  * `leg_chi41v`, `c41_succ`, `c41_eq`: the tower coefficients `c41 n = χ₄₁(n mod 41) aₙ(32a2)` are
    `(n/41) aₙ(32a2)` and `BSD.an CF.W41 n`;
  * **`toC_Phi41`**: `toC (Φ x) = E41.Psi41 (eˣ/√32)` (the classical theta series, `Psi41_eq_nsum`);
  * **`thetaFE41_of_tower`**: the classical theta functional equation `E41.ThetaFE41` follows from
    the tower's `Phi41_feq`;
  * `toC_hpiece`, `tendsto_toC_HInt`: the tower's half-line integral `HInt f` is the limit of the
    mathlib interval integrals `∫₀^{N+1} toC (f u) du` (from `toC_intI01`);
  * `toC_Hv41_one`: the integrand at `w = 1` is `eᵘ Ψ(eᵘ/√N)`, `N = 53792`;
  * **`toC_IvC41_one`**: `toC (IvC41 1) = 0`, from `E41.half_integral_tendsto_zero41`;
  * **`toC_Lam41_one`**: `toC (Λ(1)) = 0`.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSD800
import TDLean.Millennium.BSD41ThetaGlue
import TDLean.Millennium.BSD41Lambda
import TDLean.Millennium.BSD41CoeffBridge

namespace TDLean.Audit.BridgeBSD41

open TDLean.Constructive TDLean.Audit.BridgeCx TDLean.Audit.BridgeBSD800 Filter Topology
open TDLean.Millennium.BSD
open scoped Real

/-! ## The coefficients -/

theorem leg_mod41 (n : ℕ) : K41.leg n 41 = K41.leg (n % 41) 41 := by
  unfold K41.leg
  rw [Nat.mod_mod, ← Nat.pow_mod]

theorem leg_chi41v_lt : ∀ r, r < 41 → K41.leg r 41 = Cx.chi41v r := by decide +kernel

theorem chi41r_chi41v_lt : ∀ r, r < 41 → CF.chi41r r = Cx.chi41v r := by decide +kernel

theorem leg_chi41v (n : ℕ) : K41.leg n 41 = Cx.chi41v (n % 41) := by
  rw [leg_mod41]; exact leg_chi41v_lt _ (Nat.mod_lt _ (by decide))

theorem c41_succ (m : ℕ) : MCx.c41 (m + 1) = K41.leg (m + 1) 41 * an CF.W32 (m + 1) := by
  rw [leg_chi41v, ← aN_eq _ (Nat.succ_pos m)]; rfl

theorem c41_eq {n : ℕ} (hn : 0 < n) : MCx.c41 n = an CF.W41 n := by
  rw [an_W41 hn, ← aN_eq _ hn, CF.chi41, chi41r_chi41v_lt _ (Nat.mod_lt _ (by decide))]; rfl

/-! ## The theta function -/

theorem exp_toReal_lB : Real.exp (toReal MCx.lB) * Real.sqrt 32 = 2 * π := by
  have hc : Real.exp (toReal MCx.lB) = π * Theta.cq := by
    rw [BridgeBSDCx.toReal_lB, sub_eq_add_neg, ← BridgeBSDCx.log_cq, ← Real.log_mul Real.pi_ne_zero
      Theta.cq_pos.ne', Real.exp_log (mul_pos Real.pi_pos Theta.cq_pos)]
  have hs : 0 < Real.sqrt 32 := Real.sqrt_pos.2 (by norm_num)
  rw [hc, Theta.cq]; field_simp

theorem toC_qB41 (x : R) (m : ℕ) :
    toC (MCx.qB MCx.c41 x m) =
      (K41.leg (m + 1) 41 : ℂ) * (an CF.W32 (m + 1) : ℂ) *
        (Real.exp (-2 * π * ((m + 1 : ℕ) : ℝ) * (Real.exp (toReal x) / Real.sqrt 32)) : ℂ) := by
  have hs : 0 < Real.sqrt 32 := Real.sqrt_pos.2 (by norm_num)
  show toC (Cx.ofZ (MCx.c41 (m + 1)) * Cx.exp (-Cx.ofR (R.exp (MCx.Lb m) * R.exp x))) = _
  rw [toC_mul, toC_ofZ, toC_exp, toC_neg, toC_ofR, toReal_mul, toReal_exp, toReal_exp,
    toReal_add, toReal_lnat, Real.exp_add, Real.exp_log (by positivity), c41_succ]
  have e : Real.exp (toReal MCx.lB) * ((m : ℝ) + 1) * Real.exp (toReal x) =
      2 * π * ((m + 1 : ℕ) : ℝ) * (Real.exp (toReal x) / Real.sqrt 32) := by
    rw [← exp_toReal_lB]; push_cast; field_simp
  rw [e]; push_cast; ring_nf

/-- **The tower's `Φ(x)` is the classical theta series at `y = eˣ/√32`.** -/
theorem toC_Phi41 (x : R) :
    toC (MCx.Phi MCx.c41 MCx.c41_bd x) = E41.Psi41 (Real.exp (toReal x) / Real.sqrt 32) := by
  have hy : 0 < Real.exp (toReal x) / Real.sqrt 32 :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by norm_num))
  set y := Real.exp (toReal x) / Real.sqrt 32
  set f : ℕ → ℂ := fun n => (K41.leg n 41 : ℂ) * (an CF.W32 n : ℂ) *
    (Real.exp (-2 * π * n * y) : ℂ)
  have hS := E41.Psi41_eq_nsum hy
  have h0 : f 0 = 0 := by simp [f, K41.leg]
  have hS1 : HasSum (fun m => f (m + 1)) (E41.Psi41 y) := by
    have := (hasSum_nat_add_iff' (f := f) 1).2 hS
    rw [Finset.sum_range_one, h0, sub_zero] at this
    exact this
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f (n + 1)) atTop (𝓝 (E41.Psi41 y)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hS1.tendsto_sum_nat
  have h1 := tendsto_dLim (MCx.qB_dbound MCx.c41_bd x)
  have e : ∀ m, toC (MCx.qB MCx.c41 x m) = f (m + 1) := fun m => toC_qB41 x m
  simp only [e] at h1
  exact tendsto_nhds_unique h1 h2

/-! ## The classical theta functional equation from the tower -/

theorem sqrt32_sq : Real.sqrt 32 * Real.sqrt 32 = 32 := Real.mul_self_sqrt (by norm_num)

/-- **The classical theta functional equation of `E₄₁` (root number `+1`), from the tower.** -/
theorem thetaFE41_of_tower : E41.ThetaFE41 := by
  intro y hy
  have hs : 0 < Real.sqrt 32 := Real.sqrt_pos.2 (by norm_num)
  set U : ℝ := Real.log (41 * Real.sqrt 32 * y)
  have hU : Real.exp U = 41 * Real.sqrt 32 * y := Real.exp_log (by positivity)
  have h := toC_respects (MCx.Phi41_feq (ofReal U))
  rw [toC_Phi41, toC_mul, toC_exp, toC_ofR, toC_Phi41] at h
  simp only [toReal_add, toReal_neg, toReal_mul, toReal_ofQ, toReal_lnat, toReal_ofReal,
    qR_mq'] at h
  have l41 : Real.log ((40 : ℕ) + 1 : ℝ) = Real.log 41 := by norm_num
  rw [l41] at h
  have e1 : Real.exp (-U + -Real.log 41) / Real.sqrt 32 = 1 / (E41.N41 * y) := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_neg, hU, Real.exp_log (by norm_num), E41.N41]
    field_simp
    nlinarith [sqrt32_sq]
  have e2 : Real.exp (U + -Real.log 41) / Real.sqrt 32 = y := by
    rw [Real.exp_add, Real.exp_neg, hU, Real.exp_log (by norm_num)]
    field_simp
  have e3 : Complex.exp (((2 : ℕ) : ℝ) * U : ℝ) = ((E41.N41 * y ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]; congr 1
    rw [show ((2 : ℕ) : ℝ) * U = U + U by push_cast; ring, Real.exp_add, hU, E41.N41]
    nlinarith [sqrt32_sq]
  rw [e1, e2, e3] at h
  exact h

/-! ## Half-line integrals -/

section HInt

variable {f : R → Cx} {ω : ℕ → ℕ → ℕ}

theorem toReal_argR (n : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    toReal (R.ofQ (mq n) + R.clampQ 0 1 (ofReal τ)) = τ + n := by
  rw [toReal_add, toReal_ofQ, qR_mq', toReal_clamp01 hτ, _root_.add_comm]

theorem toC_resp (hU : Cx.LocUC f ω) {x : R} {t : ℝ} (h : toReal x = t) :
    toC (f x) = toC (f (ofReal t)) :=
  toC_respects (Cx.locuc_respects hU (eqv_iff.2 (by rw [h, toReal_ofReal])))

/-- **The `n`-th piece of a half-line integral** in mathlib. -/
theorem toC_hpiece (hU : Cx.LocUC f ω) (n : ℕ) :
    toC (Cx.hpiece f hU n) = ∫ u in (n : ℝ)..((n : ℝ) + 1), toC (f (ofReal u)) := by
  unfold Cx.hpiece
  rw [toC_intI01]
  have e : Set.EqOn (fun τ => toC (f (R.ofQ (mq n) + R.clampQ 0 1 (ofReal τ))))
      (fun τ => toC (f (ofReal (τ + n)))) (Set.uIcc 0 1) := fun τ hτ => by
    rw [Set.uIcc_of_le zero_le_one] at hτ
    exact toC_resp hU (toReal_argR n hτ)
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_comp_add_right
    (fun u => toC (f (ofReal u)))]
  congr 1 <;> ring

/-- **The tower's `∫₀^∞ f` is the limit of `∫₀^{N+1} f`**, for `f` interval integrable on `[0, ∞)`. -/
theorem tendsto_toC_HInt (hU : Cx.LocUC f ω) {K : ℕ} (hD : Cx.RDecay f K)
    (hi : ∀ n : ℕ, IntervalIntegrable (fun u => toC (f (ofReal u))) MeasureTheory.volume
      (n : ℝ) ((n : ℝ) + 1)) :
    Tendsto (fun N : ℕ => ∫ u in (0 : ℝ)..((N + 1 : ℕ) : ℝ), toC (f (ofReal u))) atTop
      (𝓝 (toC (Cx.HInt f hU hD))) := by
  have t := tendsto_dLim (Cx.hpiece_bound hU hD)
  simp only [toC_hpiece] at t
  refine t.congr fun N => ?_
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ => (n : ℝ))
    (f := fun u => toC (f (ofReal u))) (μ := MeasureTheory.volume) (n := N + 1)
    fun k _ => by simpa using hi k
  simpa using this

end HInt

/-! ## `I(1) = 0` -/

theorem sqrtN41 : Real.sqrt E41.N41 = 41 * Real.sqrt 32 := by
  rw [E41.N41, show (53792 : ℝ) = 41 ^ 2 * 32 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- The classical integrand `eᵘ Ψ(eᵘ/√N)`. -/
noncomputable def G41 (u : ℝ) : ℂ := (Real.exp u : ℂ) * E41.Psi41 (Real.exp u / Real.sqrt E41.N41)

theorem continuousOn_G41 : ContinuousOn G41 Set.univ := by
  have hs : 0 < Real.sqrt E41.N41 := Real.sqrt_pos.2 E41.N41_pos
  refine (Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn.mul ?_
  refine E41.continuousOn_Psi41.comp (Real.continuous_exp.div_const _).continuousOn ?_
  intro u _; exact div_pos (Real.exp_pos u) hs

theorem toC_Hv41_one {S : ℕ} (hS : R.Le (Cx.norm MCx.oneB) (R.ofQ (mq S))) {u : ℝ} (hu : 0 ≤ u) :
    toC (MCx.Hv41 MCx.c41 MCx.c41_bd MCx.oneB hS (ofReal u)) = G41 u := by
  have hu' : R.Le (R.ofQ 0) (ofReal u) := by
    rw [le_iff, toReal_ofQ, qR_zero', toReal_ofReal]; exact hu
  rw [toC_respects (MCx.Hv41_split MCx.c41_bd MCx.oneB hS hu'), toC_mul, toC_exp, toC_mul,
    BridgeBSDCx.toC_oneB, toC_ofR, toReal_ofReal, one_mul, MCx.Psi41, toC_Phi41, G41]
  congr 2
  · rw [← Complex.ofReal_exp]
  · rw [toReal_add, toReal_neg, toReal_ofReal, toReal_lnat, Real.exp_add, Real.exp_neg, sqrtN41,
      show ((40 : ℕ) : ℝ) + 1 = 41 by norm_num, Real.exp_log (by norm_num)]
    field_simp

/-- **`I(1) = ∫₀^∞ eᵘ Ψ(eᵘ/√N) du = 0`**, through `toC`. -/
theorem toC_IvC41_one : toC (MCx.IvC41 MCx.c41 MCx.c41_bd MCx.oneB) = 0 := by
  set hS := Cx.norm_le_cxM MCx.oneB
  have hi : ∀ n : ℕ, IntervalIntegrable
      (fun u => toC (MCx.Hv41 MCx.c41 MCx.c41_bd MCx.oneB hS (ofReal u))) MeasureTheory.volume
      (n : ℝ) ((n : ℝ) + 1) := fun n => by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_G41.mono (Set.subset_univ _)).congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact toC_Hv41_one hS (le_trans (Nat.cast_nonneg n) hu.1)
  have t := tendsto_toC_HInt (MCx.Hv41_locuc MCx.c41 MCx.c41_bd MCx.oneB hS)
    (MCx.Hv41_rdecay MCx.c41 MCx.c41_bd MCx.oneB hS) hi
  have e : ∀ N : ℕ, ∫ u in (0 : ℝ)..((N + 1 : ℕ) : ℝ),
      toC (MCx.Hv41 MCx.c41 MCx.c41_bd MCx.oneB hS (ofReal u)) =
      ∫ u in (0 : ℝ)..((N + 1 : ℕ) : ℝ), G41 u := fun N => by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by positivity)] at hu
    exact toC_Hv41_one hS hu.1
  simp only [e] at t
  have hN : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have t2 := (E41.half_integral_tendsto_zero41 thetaFE41_of_tower).comp hN
  exact tendsto_nhds_unique t t2

/-! ## `Λ(1) = 0` -/

/-- The tower's `Λ` for `y² = x³ − 1681x`. -/
abbrev Lam : Cx → Cx := MCx.Lam41 MCx.c41 MCx.c41_bd

theorem Lam_respects (z w : Cx) (e : Cx.Eqv z w) : Cx.Eqv (Lam z) (Lam w) :=
  Cx.add_respects (MCx.IvC41_respects _ _ e)
    (MCx.IvC41_respects _ _ (Cx.add_respects (Cx.eqv_refl _) (Cx.neg_respects e)))

/-- **`Λ(1) = 2 I(1) = 0`** (root number `+1`: the theta functional equation). -/
theorem toC_Lam41_one : toC (Lam MCx.oneB) = 0 := by
  show toC (MCx.IvC41 MCx.c41 MCx.c41_bd MCx.oneB +
    MCx.IvC41 MCx.c41 MCx.c41_bd (MCx.two + -MCx.oneB)) = 0
  rw [toC_add, toC_respects (MCx.IvC41_respects MCx.c41 MCx.c41_bd MCx.two_one_B),
    toC_IvC41_one, add_zero]

end TDLean.Audit.BridgeBSD41

/-- info: 'TDLean.Audit.BridgeBSD41.thetaFE41_of_tower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD41.thetaFE41_of_tower

/-- info: 'TDLean.Audit.BridgeBSD41.toC_Lam41_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD41.toC_Lam41_one
