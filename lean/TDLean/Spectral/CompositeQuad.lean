/-
  TDLean.Spectral.CompositeQuad

  ORACLE: spectral-theory/CompositeQuad.v

  WHAT IS PROVED. The composite midpoint rule. With
  `msum f a h n = ∑_{k<n} h · f (a + (k + ½) h)` (Rocq's `Fixpoint`, `msum_eq_sum`): if `f` has
  derivative `f'` on `[a, a + n h]` and `f'` is `M`-Lipschitz there, `h, M ≥ 0`, then
  * `composite_midpoint`: `|∫_a^{a+nh} f − msum f a h n| ≤ n · M h³ / 24`;
  * `composite_midpoint_ab`: with `h = (b − a)/n` (`n > 0`, `a ≤ b`),
    `|∫_a^b f − msum f a ((b−a)/n) n| ≤ M (b − a)³ / (24 n²)`;
  with the two helpers `RI_endpoint` (a Rocq Riemann integral depends only on the endpoint
  value, not on the integrability proof) and `cont_of_deriv`. All 4 results ported.

  MATHLIB IDENTIFICATIONS. `RiemannInt pr` is `∫ x in a..b, f x` for every witness `pr`
  (`RiemannInt.RiemannInt_eq`), so the mathlib-side theorems drop the witness; the `_coq`
  versions keep it and Rocq's `derivable_pt_lim`. The gluing is
  `intervalIntegral.integral_add_adjacent_intervals` (Rocq: `RiemannInt_P26`), the single
  panel is `MidpointQuad.midpoint_single`. `msum` is a `Finset.range` sum (`msum_eq_sum`).
  `RI_endpoint` is immediate in Lean (`RiemannInt_eq` on both sides after `subst`).

  FINDINGS. All statements true and correctly stated; nothing vacuous. The constant is the
  classical one and is attained (at `n = 1` it is `MidpointQuad.midpoint_single_sharp`).
  The dependent-typing friction the Rocq header describes does not arise over mathlib's
  integral. Axioms: Rocq closed under classical `Reals`; Lean `[propext, Classical.choice,
  Quot.sound]` (L1).
-/
import TDLean.Spectral.MidpointQuad

namespace TDLean.Spectral.CompositeQuad

open Set MeasureTheory TDLean.Spectral.CoqReals

/-- ORACLE (definition): spectral-theory/CompositeQuad.v : msum.
`msum f a h n = ∑_{k<n} h · f (a + (k + ½) h)`, by recursion as in Rocq. -/
noncomputable def msum (f : ℝ → ℝ) (a h : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => msum f a h k + h * f (a + ((k : ℝ) + 2⁻¹) * h)

/-- `msum` is the `Finset.range` midpoint sum. -/
theorem msum_eq_sum (f : ℝ → ℝ) (a h : ℝ) (n : ℕ) :
    msum f a h n = ∑ k ∈ Finset.range n, h * f (a + ((k : ℝ) + 2⁻¹) * h) := by
  induction n with
  | zero => simp [msum]
  | succ n ih => rw [msum, ih, Finset.sum_range_succ]

/-- ORACLE: spectral-theory/CompositeQuad.v : RI_endpoint.
A Rocq Riemann integral depends only on the value of the endpoint. -/
theorem RI_endpoint (f : ℝ → ℝ) (a b b' : ℝ) (pr : RiemannInt.Riemann_integrable f a b)
    (pr' : RiemannInt.Riemann_integrable f a b') (h : b = b') :
    RiemannInt.RiemannInt pr = RiemannInt.RiemannInt pr' := by
  subst h; rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq]

/-- ORACLE: spectral-theory/CompositeQuad.v : cont_of_deriv. -/
theorem cont_of_deriv (f f' : ℝ → ℝ) (A B : ℝ)
    (hd : ∀ y, A ≤ y ∧ y ≤ B → HasDerivAt f (f' y) y) (y : ℝ) (hy : A ≤ y ∧ y ≤ B) :
    ContinuousAt f y :=
  (hd y hy).continuousAt

private theorem ii_of_deriv {f f' : ℝ → ℝ} {A B u v : ℝ} (huv : u ≤ v) (hA : A ≤ u)
    (hB : v ≤ B) (hd : ∀ y, A ≤ y ∧ y ≤ B → HasDerivAt f (f' y) y) :
    IntervalIntegrable f volume u v := by
  refine ContinuousOn.intervalIntegrable fun y hy => ?_
  rw [uIcc_of_le huv] at hy
  exact (hd y ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt

/-- ORACLE: spectral-theory/CompositeQuad.v : composite_midpoint.
`|∫_a^{a+nh} f − msum f a h n| ≤ n · M h³ / 24`. -/
theorem composite_midpoint (f f' : ℝ → ℝ) (a h M : ℝ) (n : ℕ) (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hd : ∀ y, a ≤ y ∧ y ≤ a + n * h → HasDerivAt f (f' y) y)
    (hlip : ∀ y z, a ≤ y ∧ y ≤ a + n * h → a ≤ z ∧ z ≤ a + n * h →
      |f' y - f' z| ≤ M * |y - z|) :
    |(∫ x in a..a + n * h, f x) - msum f a h n| ≤ n * (M * h ^ 3 / 24) := by
  induction n with
  | zero => simp [msum]
  | succ n ih =>
    have hS : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
    rw [hS] at hd hlip ⊢
    have hnh : 0 ≤ (n : ℝ) * h := mul_nonneg n.cast_nonneg hh
    have hd_n : ∀ y, a ≤ y ∧ y ≤ a + n * h → HasDerivAt f (f' y) y := fun y hy =>
      hd y ⟨hy.1, by nlinarith [hy.2]⟩
    have hlip_n : ∀ y z, a ≤ y ∧ y ≤ a + n * h → a ≤ z ∧ z ≤ a + n * h →
        |f' y - f' z| ≤ M * |y - z| := fun y z hy hz =>
      hlip y z ⟨hy.1, by nlinarith [hy.2]⟩ ⟨hz.1, by nlinarith [hz.2]⟩
    have IH := ih hd_n hlip_n
    set c := a + ((n : ℝ) + 2⁻¹) * h with hc
    have Eb : c - h / 2 = a + n * h := by rw [hc]; ring
    have Ec : c + h / 2 = a + (n + 1) * h := by rw [hc]; ring
    have i1 : IntervalIntegrable f volume a (a + n * h) :=
      ii_of_deriv (by linarith) le_rfl (by nlinarith) hd
    have i2 : IntervalIntegrable f volume (a + n * h) (a + (n + 1) * h) :=
      ii_of_deriv (by nlinarith) (by linarith) le_rfl hd
    have hsplit := intervalIntegral.integral_add_adjacent_intervals i1 i2
    have hseg := MidpointQuad.midpoint_single f f' c M (h / 2) (by linarith) hM
      (fun y hy => hd y ⟨by nlinarith [hy.1], by linarith [hy.2]⟩)
      (fun y z hy hz => hlip y z ⟨by nlinarith [hy.1], by linarith [hy.2]⟩
        ⟨by nlinarith [hz.1], by linarith [hz.2]⟩)
    rw [Eb, Ec, show 2 * (h / 2) * f c = h * f c by ring,
      show M * (h / 2) ^ 3 / 3 = M * h ^ 3 / 24 by ring] at hseg
    rw [← hsplit, msum]
    have := abs_add_le ((∫ x in a..a + n * h, f x) - msum f a h n)
      ((∫ x in a + n * h..a + (n + 1) * h, f x) - h * f c)
    rw [show (∫ x in a..a + n * h, f x) + (∫ x in a + n * h..a + (n + 1) * h, f x)
        - (msum f a h n + h * f c) = ((∫ x in a..a + n * h, f x) - msum f a h n)
        + ((∫ x in a + n * h..a + (n + 1) * h, f x) - h * f c) by ring]
    nlinarith

/-- `composite_midpoint` for every Rocq integrability witness, with `derivable_pt_lim`. -/
theorem composite_midpoint_coq (f f' : ℝ → ℝ) (a h M : ℝ) (n : ℕ)
    (pr : RiemannInt.Riemann_integrable f a (a + n * h)) (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hd : ∀ y, a ≤ y ∧ y ≤ a + n * h → derivable_pt_lim f y (f' y))
    (hlip : ∀ y z, a ≤ y ∧ y ≤ a + n * h → a ≤ z ∧ z ≤ a + n * h →
      |f' y - f' z| ≤ M * |y - z|) :
    |RiemannInt.RiemannInt pr - msum f a h n| ≤ n * (M * h ^ 3 / 24) := by
  rw [RiemannInt.RiemannInt_eq]
  exact composite_midpoint f f' a h M n hh hM
    (fun y hy => (derivable_pt_lim_iff _ _ _).1 (hd y hy)) hlip

/-- ORACLE: spectral-theory/CompositeQuad.v : composite_midpoint_ab.
`n` panels of width `(b − a)/n`: `|∫_a^b f − msum| ≤ M (b − a)³ / (24 n²)`. -/
theorem composite_midpoint_ab (f f' : ℝ → ℝ) (a b M : ℝ) (n : ℕ) (hn : 0 < n) (hab : a ≤ b)
    (hM : 0 ≤ M) (hd : ∀ y, a ≤ y ∧ y ≤ b → HasDerivAt f (f' y) y)
    (hlip : ∀ y z, a ≤ y ∧ y ≤ b → a ≤ z ∧ z ≤ b → |f' y - f' z| ≤ M * |y - z|) :
    |(∫ x in a..b, f x) - msum f a ((b - a) / n) n| ≤ M * (b - a) ^ 3 / (24 * n ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have Etop : a + n * ((b - a) / n) = b := by field_simp; ring
  have key := composite_midpoint f f' a ((b - a) / n) M n
    (div_nonneg (by linarith) hn0.le) hM (by rw [Etop]; exact hd) (by rw [Etop]; exact hlip)
  rw [Etop] at key
  convert key using 1
  field_simp

/-- `composite_midpoint_ab` for every Rocq integrability witness, as in Rocq. -/
theorem composite_midpoint_ab_coq (f f' : ℝ → ℝ) (a b M : ℝ) (n : ℕ)
    (pr : RiemannInt.Riemann_integrable f a b) (hn : 0 < n) (hab : a ≤ b) (hM : 0 ≤ M)
    (hd : ∀ y, a ≤ y ∧ y ≤ b → derivable_pt_lim f y (f' y))
    (hlip : ∀ y z, a ≤ y ∧ y ≤ b → a ≤ z ∧ z ≤ b → |f' y - f' z| ≤ M * |y - z|) :
    |RiemannInt.RiemannInt pr - msum f a ((b - a) / n) n| ≤ M * (b - a) ^ 3 / (24 * n ^ 2) := by
  rw [RiemannInt.RiemannInt_eq]
  exact composite_midpoint_ab f f' a b M n hn hab hM
    (fun y hy => (derivable_pt_lim_iff _ _ _).1 (hd y hy)) hlip

end TDLean.Spectral.CompositeQuad
