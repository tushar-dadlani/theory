/-
  TDLean.Audit.BridgeCxHolo -- **tower holomorphy is mathlib holomorphy**.

  The Constructive tower's `Cx.HoloOn D F` carries a derivative `G` with an explicit modulus
  `ω` (`Cx.HasDerivOnD`: `‖F(z+h) − F z − G z h‖ ≤ ‖h‖/(k+1)` for `‖h‖ ≤ 1/(ω k + 1)`, in the
  tower's ℓ¹ norm). Through `toC : Cx → ℂ` and its section `ofC` (`Audit/BridgeCxProto`):

  * `ball_iff`: the tower disk `Cx.Ball S` is `|Re| + |Im| ≤ S`;
  * **`hasDerivAt_of_hasDerivOnD`**: for `f` respecting `Cx.Eqv`, a tower derivative on
    `Ball S` is a mathlib `HasDerivAt` of `z ↦ toC (f (ofC z))` at every point of the open disk
    `|Re z| + |Im z| < S`, with derivative `toC (G (ofC z) _)`;
  * **`differentiable_of_holo`**: a tower function holomorphic on every disk is an entire
    function of mathlib.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeCxLim
import TDLean.Constructive.CxHoloCalc
import TDLean.Constructive.CxTruncHolo
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace TDLean.Audit.BridgeCx

open TDLean.Constructive Q Filter Topology

theorem qR_mq' (M : ℕ) : qR (mq M) = M := by
  rw [qR_ofInt]; push_cast; rfl

/-- The tower disk `‖s‖ ≤ S`, read in `ℂ`. -/
theorem ball_iff {S : ℕ} {s : Cx} : Cx.Ball S s ↔ |(toC s).re| + |(toC s).im| ≤ S := by
  show R.Le (Cx.norm s) (R.ofQ (mq S)) ↔ _
  rw [le_iff, toReal_norm, toReal_ofQ, qR_mq']

theorem l1_le_two_norm (z : ℂ) : |z.re| + |z.im| ≤ 2 * ‖z‖ := by
  have := Complex.abs_re_le_norm z; have := Complex.abs_im_le_norm z; linarith

theorem l1_add_le (z w : ℂ) : |(z + w).re| + |(z + w).im| ≤ (|z.re| + |z.im|) + (|w.re| + |w.im|) := by
  rw [Complex.add_re, Complex.add_im]
  have := abs_add_le z.re w.re; have := abs_add_le z.im w.im; linarith

/-- **A tower derivative is a mathlib derivative** at interior points of the disk. -/
theorem hasDerivAt_of_hasDerivOnD {S : ℕ} {f : Cx → Cx}
    (hf : ∀ z w, Cx.Eqv z w → Cx.Eqv (f z) (f w))
    {G : (z : Cx) → Cx.Ball S z → Cx} {ω : ℕ → ℕ}
    (hd : Cx.HasDerivOnD (Cx.Ball S) (fun w _ => f w) G ω) {z₀ : ℂ}
    (hz : |z₀.re| + |z₀.im| < S) :
    HasDerivAt (fun z => toC (f (ofC z)))
      (toC (G (ofC z₀) (ball_iff.2 (by rw [toC_ofC]; exact hz.le)))) z₀ := by
  set hw₀ : Cx.Ball S (ofC z₀) := ball_iff.2 (by rw [toC_ofC]; exact hz.le)
  set g' := toC (G (ofC z₀) hw₀)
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
  -- the tower increment
  set hC : Cx := ofC (z₀ + h) + -ofC z₀
  have ehC : toC hC = h := by rw [toC_sub, toC_ofC, toC_ofC]; ring
  have hsum : Cx.Eqv (ofC z₀ + hC) (ofC (z₀ + h)) := by
    rw [cx_eqv_iff, toC_add, ehC, toC_ofC, toC_ofC]
  have hb : Cx.Ball S (ofC z₀ + hC) := by
    rw [ball_iff, toC_add, ehC, toC_ofC]
    have := l1_add_le z₀ h; linarith
  have hsm : R.Le (Cx.norm hC) (R.ofQ (invSucc (ω k))) := by
    rw [le_iff, toReal_norm, toReal_ofQ, qR_invSucc, ehC]; linarith
  have e := le_iff.1 (hd k (ofC z₀) hC hw₀ hb hsm)
  rw [toReal_norm, toReal_mul, toReal_ofQ, qR_invSucc, toReal_norm, ehC] at e
  have e2 : toC (f (ofC z₀ + hC) + -f (ofC z₀) + -(G (ofC z₀) hw₀ * hC)) =
      toC (f (ofC (z₀ + h))) - toC (f (ofC z₀)) - h • g' := by
    rw [toC_add, toC_add, toC_neg, toC_neg, toC_mul, ehC, cx_eqv_iff.1 (hf _ _ hsum), smul_eq_mul]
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

/-- **A tower function holomorphic on every disk is entire in mathlib.** -/
theorem differentiable_of_holo {f : Cx → Cx} (hf : ∀ z w, Cx.Eqv z w → Cx.Eqv (f z) (f w))
    (hh : ∀ S : ℕ, Cx.HoloOn (Cx.Ball S) (fun w _ => f w)) :
    Differentiable ℂ (fun z => toC (f (ofC z))) := by
  intro z₀
  obtain ⟨S, hS⟩ := exists_nat_gt (|z₀.re| + |z₀.im|)
  obtain ⟨G, ω, _, _, hd, _, _⟩ := hh S
  exact (hasDerivAt_of_hasDerivOnD hf hd hS).differentiableAt

end TDLean.Audit.BridgeCx

/-- info: 'TDLean.Audit.BridgeCx.differentiable_of_holo' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeCx.differentiable_of_holo
