/-
  TDLean.Spectral.COrderOne

  ORACLE: spectral-theory/COrderOne.v

  WHAT IS PROVED. All nine Rocq results and both definitions, and the one hypothesis the Rocq
  file leaves open. The file is the last step of Hadamard factorisation for an order-1 function:
  an entire zero-free `H` whose `log |H|` grows like `o(r²)` is `A · e^{bz}`.
  * Helpers: `cmod_pos_ne`, `is_Cderiv_val`, `Convex_all`, `Cderiv_lin`.
  * `SubQuadLog H`: a monotone majorant `Mf` with `log ‖H z‖ ≤ Mf ‖z‖` and `Mf r = o(r²)`.
  * A: `zero_free_log_entire` (`H = Cc · e^G`, `Cc ≠ 0`, `G' = H'/H`, from wave 14's
    `CLogFExpEntire.logF_exp_entire`); B: `log_mod_split` (`log ‖H‖ = log ‖Cc‖ + Re G`);
    C: `affine_of_deriv_const` (`G' ≡ b ⇒ G z = G 0 + b z`) and
    `order_one_of_logderiv_const` (`H'/H ≡ b ⇒ H = A e^{bz}`, `A ≠ 0`).
  * `BorelCaratheodory` (a `Prop`, as in Rocq): every entire `G` with `Re G(z) ≤ Mf ‖z‖`, `Mf`
    monotone and `o(r²)`, has constant derivative. `order_one_step`: `BorelCaratheodory →`
    (entire, zero-free, `CcontC (H'/H)`, `SubQuadLog H`) `→ ∃ A ≠ 0, b, H = A e^{bz}`.
  * NEW: `borelCaratheodory_holds : BorelCaratheodory` — the Rocq file's open step is proved,
    from mathlib's `Complex.borelCaratheodory` (on the disc of radius `2ρ`: `‖G‖ ≤ 2M + 3‖G 0‖`
    on `‖z‖ ≤ ρ`, `bc_bound`) and Cauchy's estimate
    `norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` at order 2: `‖G''(c)‖ ≤ 65ε` for every
    `ε > 0`, so `G'' ≡ 0`, `G'` is constant (`is_const_of_deriv_eq_zero`). Hence
    `order_one_step_unconditional`, and the mathlib-form `order_one_mathlib`: `H` entire
    (`Differentiable ℂ H`), zero-free, `SubQuadLog H` ⇒ `H = A e^{bz}`, `A ≠ 0`.

  MATHLIB IDENTIFICATIONS. `is_Cderiv F z d` is `HasDerivAt F d z`, `Cexpf = Complex.exp`,
  `Cmod = ‖·‖`, Rocq `ln` is `Real.log` (both `0` at `0`), `∀ z, ∃ d, is_Cderiv F z d` is
  `Differentiable ℂ F`; Rocq's `Convex` is `CPrimConv.Convex` (= `Convex ℝ`, `Convex_iff`).
  Borel–Carathéodory is mathlib's `Complex.borelCaratheodory`.

  FINDINGS. All nine Rocq results are true as stated, none vacuous (`H = exp` satisfies every
  hypothesis of `order_one_step` with `Mf r = r`). The Prop named `BorelCaratheodory` is not the
  Borel–Carathéodory inequality but its consequence via Cauchy's estimates (a Liouville theorem
  for `Re G = o(r²)`); it is true, and proved here, so `order_one_step`'s hypothesis is
  discharged. Monotonicity of `Mf` is used exactly as the Rocq header says (to bound `Re G` on
  a disc by `Mf` at the radius). Redundant hypotheses, as in `CLogFExpEntire`: holomorphy of
  `Hp` and `CcontC (Hp/H)` (`order_one_mathlib` drops them). Instantiation at ξ is not in the
  file. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLogFExpEntire
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville

namespace TDLean.Spectral.COrderOne

open Complex Metric TDLean.Spectral.CSegInt

/-! ## Helpers -/

/-- ORACLE: spectral-theory/COrderOne.v : cmod_pos_ne. -/
theorem cmod_pos_ne (c : ℂ) (hc : c ≠ 0) : 0 < ‖c‖ := norm_pos_iff.2 hc

/-- ORACLE: spectral-theory/COrderOne.v : is_Cderiv_val. -/
theorem is_Cderiv_val (F : ℂ → ℂ) (z d d' : ℂ) (h : HasDerivAt F d z) (e : d = d') :
    HasDerivAt F d' z := e ▸ h

/-- ORACLE: spectral-theory/COrderOne.v : Convex_all. -/
theorem Convex_all : CPrimConv.Convex (fun _ : ℂ => True) := fun _ _ _ _ _ _ => trivial

/-- ORACLE: spectral-theory/COrderOne.v : Cderiv_lin. -/
theorem Cderiv_lin (b z : ℂ) : HasDerivAt (fun w => b * w) b z := by
  simpa using (hasDerivAt_id z).const_mul b

/-! ## The growth predicate -/

/-- ORACLE: spectral-theory/COrderOne.v : SubQuadLog.
`log ‖H‖` has a monotone majorant `Mf (‖z‖)` with `Mf r = o(r²)`. -/
def SubQuadLog (H : ℂ → ℂ) : Prop :=
  ∃ Mf : ℝ → ℝ, (∀ r1 r2, r1 ≤ r2 → Mf r1 ≤ Mf r2) ∧
    (∀ z, Real.log ‖H z‖ ≤ Mf ‖z‖) ∧
    (∀ ε, 0 < ε → ∃ R0, 0 < R0 ∧ ∀ r, R0 ≤ r → Mf r ≤ ε * r ^ 2)

/-! ## A, B, C -/

/-- ORACLE: spectral-theory/COrderOne.v : zero_free_log_entire. -/
theorem zero_free_log_entire (H Hp : ℂ → ℂ) (Hhol : ∀ z, HasDerivAt H (Hp z) z)
    (Hphol : ∀ z, ∃ d, HasDerivAt Hp d z) (Hne0 : ∀ z, H z ≠ 0)
    (Hcont : CcontC fun w => Hp w * (H w)⁻¹) :
    ∃ (G : ℂ → ℂ) (Cc : ℂ), Cc ≠ 0 ∧ (∀ z, HasDerivAt G (Hp z * (H z)⁻¹) z) ∧
      ∀ z, H z = Cc * exp (G z) := by
  obtain ⟨G, Cc, HG, Hexp⟩ := CLogFExpEntire.logF_exp_entire H Hp Hhol Hphol Hne0 Hcont
  refine ⟨G, Cc, fun hCc => Hne0 0 ?_, HG, Hexp⟩
  rw [Hexp 0, hCc, zero_mul]

/-- ORACLE: spectral-theory/COrderOne.v : log_mod_split. `log ‖H‖ = log ‖Cc‖ + Re G`. -/
theorem log_mod_split (H G : ℂ → ℂ) (Cc : ℂ) (hCc : Cc ≠ 0)
    (Hexp : ∀ z, H z = Cc * exp (G z)) (z : ℂ) :
    Real.log ‖H z‖ = Real.log ‖Cc‖ + (G z).re := by
  rw [Hexp z, norm_mul, norm_exp, Real.log_mul (norm_ne_zero_iff.2 hCc) (Real.exp_pos _).ne',
    Real.log_exp]

/-- ORACLE: spectral-theory/COrderOne.v : affine_of_deriv_const. -/
theorem affine_of_deriv_const (G Gp : ℂ → ℂ) (b : ℂ) (HG : ∀ z, HasDerivAt G (Gp z) z)
    (Hb : ∀ z, Gp z = b) (z : ℂ) : G z = G 0 + b * z := by
  have HK : ∀ w, HasDerivAt (fun v => G v - b * v) 0 w := fun w => by
    simpa [Hb w] using (HG w).sub (Cderiv_lin b w)
  have h := CDerivConst.Cderiv0_const (fun _ => True) Convex_all _ (fun w _ => HK w) z 0
    trivial trivial
  simp only [mul_zero, sub_zero] at h
  rw [← h]; ring

/-- ORACLE: spectral-theory/COrderOne.v : order_one_of_logderiv_const.
A zero-free entire `H` with constant logarithmic derivative `b` is `A e^{bz}`, `A ≠ 0`. -/
theorem order_one_of_logderiv_const (H Hp : ℂ → ℂ) (b : ℂ) (Hhol : ∀ z, HasDerivAt H (Hp z) z)
    (Hphol : ∀ z, ∃ d, HasDerivAt Hp d z) (Hne0 : ∀ z, H z ≠ 0)
    (Hcont : CcontC fun w => Hp w * (H w)⁻¹) (Hlog : ∀ z, Hp z * (H z)⁻¹ = b) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ z, H z = A * exp (b * z) := by
  obtain ⟨G, Cc, hCc, HG, Hexp⟩ := zero_free_log_entire H Hp Hhol Hphol Hne0 Hcont
  have Haff := affine_of_deriv_const G _ b HG Hlog
  refine ⟨Cc * exp (G 0), mul_ne_zero hCc (exp_ne_zero _), fun z => ?_⟩
  rw [Hexp z, Haff z, Complex.exp_add]; ring

/-! ## D -/

/-- ORACLE: spectral-theory/COrderOne.v : BorelCaratheodory.
(Proved below: `borelCaratheodory_holds`.) An entire `G` with `Re G(z) ≤ Mf ‖z‖`, `Mf` monotone
and `o(r²)`, has constant derivative. -/
def BorelCaratheodory : Prop :=
  ∀ (G Gp : ℂ → ℂ) (Mf : ℝ → ℝ), (∀ z, HasDerivAt G (Gp z) z) →
    (∀ z, ∃ d, HasDerivAt Gp d z) → (∀ z, (G z).re ≤ Mf ‖z‖) →
    (∀ r1 r2, r1 ≤ r2 → Mf r1 ≤ Mf r2) →
    (∀ ε, 0 < ε → ∃ R0, 0 < R0 ∧ ∀ r, R0 ≤ r → Mf r ≤ ε * r ^ 2) →
    ∃ b, ∀ z, Gp z = b

/-- The `log ‖Cc‖` shift of a majorant keeps it `o(r²)`. -/
theorem subquad_shift (Mf : ℝ → ℝ) (c : ℝ)
    (hsub : ∀ ε, 0 < ε → ∃ R0, 0 < R0 ∧ ∀ r, R0 ≤ r → Mf r ≤ ε * r ^ 2) :
    ∀ ε, 0 < ε → ∃ R0, 0 < R0 ∧ ∀ r, R0 ≤ r → Mf r - c ≤ ε * r ^ 2 := by
  intro ε hε
  obtain ⟨R0, hR0, hb⟩ := hsub (ε / 2) (by linarith)
  refine ⟨max (max R0 1) (2 * |c| / ε + 1), lt_of_lt_of_le hR0
    ((le_max_left _ _).trans (le_max_left _ _)), fun r hr => ?_⟩
  have hr0 : R0 ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
  have hr1 : 1 ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
  have hr2 : 2 * |c| / ε + 1 ≤ r := (le_max_right _ _).trans hr
  have hc : 2 * |c| ≤ ε * r := by
    have := (div_le_iff₀ hε).1 (by linarith : 2 * |c| / ε ≤ r); linarith
  have hsq : r ≤ r ^ 2 := by nlinarith
  have := hb r hr0
  have hneg : -c ≤ |c| := neg_le_abs c
  nlinarith

/-- ORACLE: spectral-theory/COrderOne.v : order_one_step.
Hadamard's order-one step, as a reduction to `BorelCaratheodory`. -/
theorem order_one_step (BC : BorelCaratheodory) (H Hp : ℂ → ℂ)
    (Hhol : ∀ z, HasDerivAt H (Hp z) z) (Hphol : ∀ z, ∃ d, HasDerivAt Hp d z)
    (Hne0 : ∀ z, H z ≠ 0) (Hcont : CcontC fun w => Hp w * (H w)⁻¹) (Hsq : SubQuadLog H) :
    ∃ A b : ℂ, A ≠ 0 ∧ ∀ z, H z = A * exp (b * z) := by
  obtain ⟨Mf, Hmono, Hbd, Hsub⟩ := Hsq
  obtain ⟨G, Cc, hCc, HG, Hexp⟩ := zero_free_log_entire H Hp Hhol Hphol Hne0 Hcont
  have HGp : ∀ z, ∃ d, HasDerivAt (fun w => Hp w * (H w)⁻¹) d z := fun z => by
    obtain ⟨d, hd⟩ := Hphol z
    exact ⟨_, CHoloCalculus.Cderiv_div hd (Hhol z) (Hne0 z)⟩
  have HReG : ∀ z, (G z).re ≤ Mf ‖z‖ - Real.log ‖Cc‖ := fun z => by
    have := log_mod_split H G Cc hCc Hexp z; have := Hbd z; linarith
  obtain ⟨b, hb⟩ := BC G _ (fun r => Mf r - Real.log ‖Cc‖) HG HGp HReG
    (fun r1 r2 h => by have := Hmono r1 r2 h; linarith) (subquad_shift Mf _ Hsub)
  obtain ⟨A, hA, hAe⟩ := order_one_of_logderiv_const H Hp b Hhol Hphol Hne0 Hcont hb
  exact ⟨A, b, hA, hAe⟩

/-! ## D is true: Borel–Carathéodory + Cauchy's estimate -/

/-- Borel–Carathéodory on the disc of radius `2ρ`: `‖G z‖ ≤ 2M + 3‖G 0‖` for `‖z‖ ≤ ρ`. -/
theorem bc_bound {G : ℂ → ℂ} (hG : Differentiable ℂ G) {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ)
    (hre : ∀ w : ℂ, ‖w‖ < 2 * ρ → (G w).re ≤ M) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖G z‖ ≤ 2 * M + 3 * ‖G 0‖ := by
  have h := Complex.borelCaratheodory hM hG.differentiableOn
    (fun w hw => hre w (mem_ball_zero_iff.1 hw)) (by linarith : 0 < 2 * ρ)
    (mem_ball_zero_iff.2 (by linarith))
  have hd : 0 < 2 * ρ - ‖z‖ := by linarith
  have hz0 := norm_nonneg z
  have hG0 := norm_nonneg (G 0)
  have h1 : 2 * M * ‖z‖ / (2 * ρ - ‖z‖) ≤ 2 * M := by
    rw [div_le_iff₀ hd]; nlinarith
  have h2 : ‖G 0‖ * (2 * ρ + ‖z‖) / (2 * ρ - ‖z‖) ≤ 3 * ‖G 0‖ := by
    rw [div_le_iff₀ hd]; nlinarith
  linarith

/-- The Rocq `BorelCaratheodory` holds. -/
theorem borelCaratheodory_holds : BorelCaratheodory := by
  intro G Gp Mf HG HGp hRe hmono hsub
  have hG : Differentiable ℂ G := fun z => (HG z).differentiableAt
  have hGp : Differentiable ℂ Gp := fun z => (HGp z).choose_spec.differentiableAt
  have hdG : deriv G = Gp := funext fun z => (HG z).deriv
  have h2 : ∀ c, iteratedDeriv 2 G c = deriv Gp c := fun c => by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdG]
  set A := ‖G 0‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  have key : ∀ c, deriv Gp c = 0 := by
    intro c
    have hbound : ∀ ε, 0 < ε → ‖deriv Gp c‖ ≤ 65 * ε := by
      intro ε hε
      obtain ⟨R0, hR0, hb⟩ := hsub ε hε
      set R := max (max R0 (‖c‖ + 1)) ((4 + 6 * A) / ε + 1) with hRdef
      have hRR0 : R0 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
      have hRc : ‖c‖ + 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
      have hRe' : (4 + 6 * A) / ε + 1 ≤ R := le_max_right _ _
      have hc0 := norm_nonneg c
      have hR1 : 1 ≤ R := by linarith
      have hRpos : 0 < R := by linarith
      set ρ := ‖c‖ + R with hρ
      have hρpos : 0 < ρ := by linarith
      set M := max (Mf (2 * ρ)) 1 with hMdef
      have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hreM : ∀ w : ℂ, ‖w‖ < 2 * ρ → (G w).re ≤ M := fun w hw =>
        (hRe w).trans ((hmono _ _ hw.le).trans (le_max_left _ _))
      have hC : ∀ z ∈ sphere c R, ‖G z‖ ≤ 2 * M + 3 * A := by
        intro z hz
        refine bc_bound hG hMpos hρpos hreM ?_
        have : ‖z - c‖ = R := mem_sphere_iff_norm.1 hz
        calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ = ρ := by rw [this, hρ]; ring
      have hD := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hRpos
        hG.diffContOnCl hC
      rw [h2] at hD
      have hD' : ‖deriv Gp c‖ ≤ 2 * (2 * M + 3 * A) / R ^ 2 := by
        simpa [Nat.factorial] using hD
      -- the arithmetic
      have hεR : 4 + 6 * A ≤ ε * R := by
        have := (div_le_iff₀ hε).1 (by linarith : (4 + 6 * A) / ε ≤ R); linarith
      have hRsq : R ≤ R ^ 2 := by nlinarith
      have hεR2 : ε * R ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_left hRsq hε.le
      have h2ρ : R0 ≤ 2 * ρ := by linarith
      have hMf : Mf (2 * ρ) ≤ ε * (2 * ρ) ^ 2 := hb _ h2ρ
      have hρR : (2 * ρ) ^ 2 ≤ 16 * R ^ 2 := by nlinarith
      have hM : M ≤ 16 * ε * R ^ 2 + 1 := by
        refine max_le ?_ ?_
        · nlinarith
        · nlinarith
      have hR2pos : 0 < R ^ 2 := by positivity
      refine hD'.trans ?_
      rw [div_le_iff₀ hR2pos]
      linarith
    by_contra hne
    have hpos : 0 < ‖deriv Gp c‖ := norm_pos_iff.2 hne
    have := hbound (‖deriv Gp c‖ / 130) (by positivity)
    linarith
  exact ⟨Gp 0, fun z => is_const_of_deriv_eq_zero hGp key z 0⟩

/-- `order_one_step` without its hypothesis. -/
theorem order_one_step_unconditional (H Hp : ℂ → ℂ)
    (Hhol : ∀ z, HasDerivAt H (Hp z) z) (Hphol : ∀ z, ∃ d, HasDerivAt Hp d z)
    (Hne0 : ∀ z, H z ≠ 0) (Hcont : CcontC fun w => Hp w * (H w)⁻¹) (Hsq : SubQuadLog H) :
    ∃ A b : ℂ, A ≠ 0 ∧ ∀ z, H z = A * exp (b * z) :=
  order_one_step borelCaratheodory_holds H Hp Hhol Hphol Hne0 Hcont Hsq

/-- Mathlib form: an entire zero-free `H` with `log ‖H‖ = o(r²)` (monotone majorant) is
`A e^{bz}`, `A ≠ 0`. -/
theorem order_one_mathlib {H : ℂ → ℂ} (hH : Differentiable ℂ H) (hne : ∀ z, H z ≠ 0)
    (hsq : SubQuadLog H) : ∃ A b : ℂ, A ≠ 0 ∧ ∀ z, H z = A * exp (b * z) := by
  have hd2 : Differentiable ℂ (deriv H) :=
    differentiableOn_univ.1 (hH.differentiableOn.deriv isOpen_univ)
  exact order_one_step_unconditional H (deriv H) (fun z => (hH z).hasDerivAt)
    (fun z => ⟨_, (hd2 z).hasDerivAt⟩) hne
    (CcontC_of_continuous (hd2.continuous.mul (hH.continuous.inv₀ hne))) hsq

/-- Non-vacuity: `exp` satisfies `SubQuadLog` (with `Mf r = r`). -/
theorem subQuadLog_exp : SubQuadLog exp := by
  refine ⟨fun r => r, fun _ _ h => h, fun z => ?_, fun ε hε => ⟨1 / ε, by positivity,
    fun r hr => ?_⟩⟩
  · rw [norm_exp, Real.log_exp]; exact re_le_norm z
  · have h1 : 1 ≤ ε * r := by rwa [div_le_iff₀ hε, mul_comm] at hr
    have hr0 : 0 ≤ r := le_trans (by positivity) hr
    nlinarith

end TDLean.Spectral.COrderOne
