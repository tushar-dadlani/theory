/-
  TDLean.Spectral.RSubQuad

  ORACLE: spectral-theory/RSubQuad.v

  WHAT IS PROVED. `SubQuad f` (for every `ε > 0`, eventually `f r ≤ ε r²`) and `MonoR f`
  (`f` nondecreasing), with all nine Rocq closure results: `SubQuad` holds for constants
  and `r (log r)²`, and is closed under `+`, nonnegative scaling and eventual domination;
  `MonoR` holds for constants and `r ↦ max r 0 + c`, and is closed under `+` and
  composition.

  MATHLIB IDENTIFICATION.
  * `SubQuad_iff_eventually : SubQuad f ↔ ∀ ε > 0, ∀ᶠ r in atTop, f r ≤ ε r²` — a one-sided
    little-o; `SubQuad_of_isLittleO`: `f =o[atTop] (· ^ 2)` implies `SubQuad f` (the
    converse fails: `SubQuad (fun r ↦ -r³)`, `not_isLittleO_neg_cube`);
  * `MonoR_iff_monotone : MonoR f ↔ Monotone f` (definitional).
  `SubQuad_rln2` reuses `RLogPower.r_ln2_subquad`.

  FINDINGS. All nine true as stated, none vacuous. `SubQuad` is only an upper bound, so it
  is strictly weaker than mathlib's `=o[atTop] (· ^ 2)`. Rocq's `ln` is `Real.log` on
  `(0, ∞)`; Lean's `Real.log` differs for `r ≤ 0`, which `SubQuad` never sees (thresholds are
  positive). Lean: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RLogPower

namespace TDLean.Spectral.RSubQuad

open Real Filter Topology

/-- ORACLE: spectral-theory/RSubQuad.v : SubQuad. Eventually `f r ≤ ε r²`, for every `ε`. -/
def SubQuad (f : ℝ → ℝ) : Prop :=
  ∀ eps, 0 < eps → ∃ R0, 0 < R0 ∧ ∀ r, R0 ≤ r → f r ≤ eps * r ^ 2

/-- ORACLE: spectral-theory/RSubQuad.v : MonoR. -/
def MonoR (f : ℝ → ℝ) : Prop := ∀ a b, a ≤ b → f a ≤ f b

theorem MonoR_iff_monotone (f : ℝ → ℝ) : MonoR f ↔ Monotone f := Iff.rfl

theorem SubQuad_iff_eventually (f : ℝ → ℝ) :
    SubQuad f ↔ ∀ eps, 0 < eps → ∀ᶠ r in atTop, f r ≤ eps * r ^ 2 := by
  refine forall₂_congr fun eps _ => ⟨fun ⟨R0, _, h⟩ => eventually_atTop.2 ⟨R0, h⟩, fun h => ?_⟩
  obtain ⟨R0, h⟩ := eventually_atTop.1 h
  exact ⟨max R0 1, by positivity, fun r hr => h r (le_trans (le_max_left _ _) hr)⟩

theorem SubQuad_of_isLittleO (f : ℝ → ℝ) (h : f =o[atTop] (fun r => r ^ 2)) : SubQuad f := by
  rw [SubQuad_iff_eventually]
  intro eps heps
  filter_upwards [h.bound heps] with r hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)] at hr
  exact (le_abs_self _).trans hr

/-- `SubQuad` is strictly weaker than little-o: `-r³` is `SubQuad` but not `o(r²)`. -/
theorem not_isLittleO_neg_cube :
    SubQuad (fun r => -r ^ 3) ∧ ¬ (fun r : ℝ => -r ^ 3) =o[atTop] (fun r => r ^ 2) := by
  refine ⟨fun eps heps => ⟨1, one_pos, fun r hr => ?_⟩, fun h => ?_⟩
  · have : 0 ≤ r ^ 3 := by positivity
    have : 0 ≤ eps * r ^ 2 := by positivity
    linarith
  · obtain ⟨R0, hR⟩ := eventually_atTop.1 (h.bound one_pos)
    have := hR (max R0 2) (le_max_left _ _)
    have h2 : (2 : ℝ) ≤ max R0 2 := le_max_right _ _
    rw [norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      one_mul] at this
    nlinarith [pow_pos (show (0 : ℝ) < max R0 2 by linarith) 2]

/-- ORACLE: spectral-theory/RSubQuad.v : SubQuad_const. -/
theorem SubQuad_const (c : ℝ) : SubQuad (fun _ => c) := by
  intro eps heps
  refine ⟨max 1 (|c| / eps + 1), by positivity, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : |c| / eps + 1 ≤ r := le_trans (le_max_right _ _) hr
  have hc : |c| ≤ eps * r := by
    have := (div_le_iff₀ heps).1 (by linarith : |c| / eps ≤ r); linarith
  have : eps * r ≤ eps * r ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) heps.le
  linarith [le_abs_self c]

/-- ORACLE: spectral-theory/RSubQuad.v : SubQuad_plus. -/
theorem SubQuad_plus (f g : ℝ → ℝ) (hf : SubQuad f) (hg : SubQuad g) :
    SubQuad (fun r => f r + g r) := by
  intro eps heps
  obtain ⟨R1, hR1, h1⟩ := hf (eps / 2) (by linarith)
  obtain ⟨R2, -, h2⟩ := hg (eps / 2) (by linarith)
  refine ⟨max R1 R2, lt_of_lt_of_le hR1 (le_max_left _ _), fun r hr => ?_⟩
  have := h1 r (le_trans (le_max_left _ _) hr)
  have := h2 r (le_trans (le_max_right _ _) hr)
  linarith

/-- ORACLE: spectral-theory/RSubQuad.v : SubQuad_le. Eventual domination suffices. -/
theorem SubQuad_le (f g : ℝ → ℝ) (hg : SubQuad g) (hdom : ∃ R1, ∀ r, R1 ≤ r → f r ≤ g r) :
    SubQuad f := by
  obtain ⟨R1, hd⟩ := hdom
  intro eps heps
  obtain ⟨R0, hR0, hb⟩ := hg eps heps
  refine ⟨max R0 R1, lt_of_lt_of_le hR0 (le_max_left _ _), fun r hr => ?_⟩
  exact (hd r (le_trans (le_max_right _ _) hr)).trans (hb r (le_trans (le_max_left _ _) hr))

/-- ORACLE: spectral-theory/RSubQuad.v : SubQuad_scal. -/
theorem SubQuad_scal (c : ℝ) (f : ℝ → ℝ) (hc : 0 ≤ c) (hf : SubQuad f) :
    SubQuad (fun r => c * f r) := by
  rcases hc.lt_or_eq with hpos | rfl
  · intro eps heps
    obtain ⟨R0, hR0, hb⟩ := hf (eps / c) (div_pos heps hpos)
    refine ⟨R0, hR0, fun r hr => ?_⟩
    have := mul_le_mul_of_nonneg_left (hb r hr) hpos.le
    calc c * f r ≤ c * (eps / c * r ^ 2) := this
      _ = eps * r ^ 2 := by field_simp
  · intro eps heps
    exact ⟨1, one_pos, fun r _ => by simp only [zero_mul]; positivity⟩

/-- ORACLE: spectral-theory/RSubQuad.v : SubQuad_rln2. `r (log r)²` is `SubQuad`. -/
theorem SubQuad_rln2 : SubQuad (fun r => r * (log r) ^ 2) := by
  intro eps heps
  obtain ⟨R0, hR0, hb⟩ := TDLean.Spectral.RLogPower.r_ln2_subquad 1 eps one_pos heps
  exact ⟨R0, hR0, fun r hr => by simpa using hb r hr⟩

/-- ORACLE: spectral-theory/RSubQuad.v : MonoR_const. -/
theorem MonoR_const (c : ℝ) : MonoR (fun _ => c) := fun _ _ _ => le_rfl

/-- ORACLE: spectral-theory/RSubQuad.v : MonoR_plus. -/
theorem MonoR_plus (f g : ℝ → ℝ) (hf : MonoR f) (hg : MonoR g) :
    MonoR (fun r => f r + g r) := fun a b h => add_le_add (hf a b h) (hg a b h)

/-- ORACLE: spectral-theory/RSubQuad.v : MonoR_comp. -/
theorem MonoR_comp (f g : ℝ → ℝ) (hf : MonoR f) (hg : MonoR g) :
    MonoR (fun r => f (g r)) := fun a b h => hf _ _ (hg a b h)

/-- ORACLE: spectral-theory/RSubQuad.v : MonoR_shift. -/
theorem MonoR_shift (c : ℝ) : MonoR (fun r => max r 0 + c) := fun a b h => by
  have := max_le_max h (le_refl (0 : ℝ)); linarith

end TDLean.Spectral.RSubQuad
