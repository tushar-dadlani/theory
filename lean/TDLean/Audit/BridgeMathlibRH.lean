/-
  TDLean.Audit.BridgeMathlibRH -- cross-check of the project's classical RH against Mathlib's.

  The project builds ζ from scratch (`TDLean.Zeta.zetaCont`, the continuation to `Re s > 0`
  by the difference series) and states RH as `TDLean.Zeta.RiemannHypothesis`. Mathlib's
  `riemannZeta` is banned outside `TDLean/Audit/`; here, and only here, we compare:

    * `zetaCont_eq_riemannZeta` : the two functions agree on `{Re s > 0} \ {1}`
      (identity theorem on four convex open pieces, seeded by the Dirichlet series on
      `Re s > 1`);
    * `zeta_rh_iff_mathlib` : the project's RH is equivalent to Mathlib's
      `_root_.RiemannHypothesis`.

  This is an audit file: classical axioms are used (Mathlib's zeta API needs them).
  Neither statement bears on the truth of RH; it is a check that the project's
  proposition is the standard one.
-/
import TDLean.Zeta.CriticalLine
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace TDLean.Audit.BridgeMathlibRH

open Complex Filter Topology

/-- Identity theorem on a convex open set inside the punctured half-plane where both
    functions are holomorphic: agreement near one point gives agreement everywhere. -/
theorem eqOn_convex {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hsub : U ⊆ {s : ℂ | 0 < s.re} \ {1}) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (h : TDLean.Zeta.zetaCont =ᶠ[𝓝 z₀] riemannZeta) :
    Set.EqOn TDLean.Zeta.zetaCont riemannZeta U := by
  have hf : AnalyticOnNhd ℂ TDLean.Zeta.zetaCont U := fun z hz =>
    TDLean.Zeta.analyticAt_zetaCont (hsub hz).1 (by simpa using (hsub hz).2)
  have hg : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta (by simpa using (hsub hz).2)).differentiableWithinAt
  exact hf.eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hUo)
    hUc.isPreconnected hz₀ h

/-- Agreement on an open set gives eventual agreement at each of its points. -/
theorem ev_of_eqOn {V : Set ℂ} (hV : IsOpen V) (hEq : Set.EqOn TDLean.Zeta.zetaCont riemannZeta V)
    {p : ℂ} (hp : p ∈ V) : TDLean.Zeta.zetaCont =ᶠ[𝓝 p] riemannZeta :=
  Filter.eventuallyEq_of_mem (hV.mem_nhds hp) hEq

theorem isOpen_re_gt (a : ℝ) : IsOpen {s : ℂ | a < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem isOpen_re_lt (a : ℝ) : IsOpen {s : ℂ | s.re < a} :=
  isOpen_lt Complex.continuous_re continuous_const

theorem isOpen_im_gt (a : ℝ) : IsOpen {s : ℂ | a < s.im} :=
  isOpen_lt continuous_const Complex.continuous_im

theorem isOpen_im_lt (a : ℝ) : IsOpen {s : ℂ | s.im < a} :=
  isOpen_lt Complex.continuous_im continuous_const

/-- **The project's ζ is Mathlib's ζ** on `{Re s > 0} \ {1}`. -/
theorem zetaCont_eq_riemannZeta :
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → TDLean.Zeta.zetaCont s = riemannZeta s := by
  -- C = {Re s > 1}: the Dirichlet series
  set C : Set ℂ := {s : ℂ | 1 < s.re} with hCdef
  have hC : Set.EqOn TDLean.Zeta.zetaCont riemannZeta C := fun s hs => by
    rw [TDLean.Zeta.zetaCont_eq_zetaSeries hs, zeta_eq_tsum_one_div_nat_cpow hs]
    rfl
  have hCo : IsOpen C := isOpen_re_gt 1
  -- A = {Re s > 0, Im s > 0}, B = {Re s > 0, Im s < 0}, D = {0 < Re s < 1}
  set A : Set ℂ := {s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im} with hAdef
  set B : Set ℂ := {s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0} with hBdef
  set D : Set ℂ := {s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1} with hDdef
  have hAo : IsOpen A := (isOpen_re_gt 0).inter (isOpen_im_gt 0)
  have hBo : IsOpen B := (isOpen_re_gt 0).inter (isOpen_im_lt 0)
  have hDo : IsOpen D := (isOpen_re_gt 0).inter (isOpen_re_lt 1)
  have hAc : Convex ℝ A := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
  have hBc : Convex ℝ B := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)
  have hDc : Convex ℝ D := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)
  have hne1 : ∀ s : ℂ, s.im ≠ 0 → s ≠ 1 := fun s h e => h (by rw [e]; simp)
  have hAs : A ⊆ {s : ℂ | 0 < s.re} \ {1} := fun s hs =>
    ⟨hs.1, by simpa using hne1 s (ne_of_gt hs.2)⟩
  have hBs : B ⊆ {s : ℂ | 0 < s.re} \ {1} := fun s hs =>
    ⟨hs.1, by simpa using hne1 s (ne_of_lt hs.2)⟩
  have hDs : D ⊆ {s : ℂ | 0 < s.re} \ {1} := fun s hs =>
    ⟨hs.1, by
      simp only [Set.mem_singleton_iff]
      intro e; have := hs.2; rw [e] at this; simp at this⟩
  -- seed points
  have p1 : (2 + I : ℂ) ∈ A ∩ C := ⟨⟨by simp, by simp⟩, by norm_num [hCdef]⟩
  have p2 : (2 - I : ℂ) ∈ B ∩ C := ⟨⟨by simp, by simp⟩, by norm_num [hCdef]⟩
  have hA : Set.EqOn TDLean.Zeta.zetaCont riemannZeta A :=
    eqOn_convex hAo hAc hAs p1.1 (ev_of_eqOn hCo hC p1.2)
  have hB : Set.EqOn TDLean.Zeta.zetaCont riemannZeta B :=
    eqOn_convex hBo hBc hBs p2.1 (ev_of_eqOn hCo hC p2.2)
  have p3 : ((1 / 2 : ℂ) + I) ∈ D ∩ A := ⟨⟨by simp, by simp; norm_num⟩, ⟨by simp, by simp⟩⟩
  have hD : Set.EqOn TDLean.Zeta.zetaCont riemannZeta D :=
    eqOn_convex hDo hDc hDs p3.1 (ev_of_eqOn hAo hA p3.2)
  intro s hs hs1
  rcases lt_trichotomy s.im 0 with h | h | h
  · exact hB ⟨hs, h⟩
  · rcases lt_trichotomy s.re 1 with h' | h' | h'
    · exact hD ⟨hs, h'⟩
    · exact absurd (Complex.ext (by simpa using h') (by simpa using h)) hs1
    · exact hC h'
  · exact hA ⟨hs, h⟩

/-- Mathlib's ζ has no nontrivial zeros with `Re s ≤ 0`: reflect by the functional
    equation to `Re ≥ 1`, where ζ, Γ and `(2π)^(-w)` are nonzero, so the cosine vanishes,
    which forces `s ∈ -2ℕ`. -/
theorem riemannZeta_re_nonpos_trivial {s : ℂ} (hz : riemannZeta s = 0) (hre : s.re ≤ 0) :
    ∃ n : ℕ, s = -2 * (n + 1) := by
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [riemannZeta_zero] at hz; norm_num at hz
  set w : ℂ := 1 - s with hw
  have hwre : 1 ≤ w.re := by simp [hw]; linarith
  have hwn : ∀ n : ℕ, w ≠ -n := by
    intro n e
    have := congrArg Complex.re e
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hw1 : w ≠ 1 := by
    intro e; apply hs0
    have : s = 1 - w := by simp [hw]
    rw [this, e]; ring
  have hFE := riemannZeta_one_sub hwn hw1
  have hsw : 1 - w = s := by simp [hw]
  rw [hsw, hz] at hFE
  have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hwre
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hwn
  have hP : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    push_neg
    intro h; exfalso
    have : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    exact this h
  have hcos : Complex.cos (Real.pi * w / 2) = 0 := by
    by_contra hc
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hP) hG) hc) hzw)
      hFE.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hwk : w = 2 * k + 1 := by
    have h2 : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * k + 1) := by linear_combination 2 * hk
    exact mul_left_cancel₀ hpi h2
  have hkre : (1 : ℝ) ≤ 2 * k + 1 := by
    have := congrArg Complex.re hwk
    simp at this
    linarith
  have hk0 : 0 ≤ k := by
    have : (0 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hsk : s = -2 * k := by
    have : s = 1 - w := by simp [hw]
    rw [this, hwk]; ring
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  cases m with
  | zero => exact absurd (by simpa using hsk) hs0
  | succ n =>
    refine ⟨n, ?_⟩
    rw [hsk]; push_cast; ring

/-- **The project's RH is Mathlib's RH.** -/
theorem zeta_rh_iff_mathlib : TDLean.Zeta.RiemannHypothesis ↔ _root_.RiemannHypothesis := by
  constructor
  · intro h s hz hnt hs1
    rcases le_or_gt s.re 0 with hre | hre
    · exact absurd (riemannZeta_re_nonpos_trivial hz hre) hnt
    · exact h s hre hs1 (by rw [zetaCont_eq_riemannZeta s hre hs1]; exact hz)
  · intro h s hre hs1 hz
    refine h s (by rw [← zetaCont_eq_riemannZeta s hre hs1]; exact hz) ?_ hs1
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at hre
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

end TDLean.Audit.BridgeMathlibRH

/-- info: 'TDLean.Audit.BridgeMathlibRH.zetaCont_eq_riemannZeta' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeMathlibRH.zetaCont_eq_riemannZeta

/-- info: 'TDLean.Audit.BridgeMathlibRH.zeta_rh_iff_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeMathlibRH.zeta_rh_iff_mathlib
