/-
  TDLean.Spectral.LipCalc

  ORACLE: spectral-theory/LipCalc.v

  What the Rocq file proves. With
  `BddOn f A B M := ∀ x ∈ [A,B], |f x| ≤ M` and
  `LipOn f A B K := ∀ x y ∈ [A,B], |f x - f y| ≤ K |x - y|`, it proves the bridge
  `lip_of_deriv` (a two-sided derivative bounded by `M` on `[A,B]` gives `LipOn f A B M`,
  via the mean value theorem) and the closure rules `bdd_nonneg`, `lip_const`,
  `bdd_const`, `lip_scal`, `bdd_scal`, `lip_plus`, `bdd_plus`, `bdd_mult`, `lip_mult`
  (constant `M1 K2 + M2 K1`), `lip_comp`, `bdd_comp`, `lip_weaken`, `bdd_weaken`.
  All 14 are ported with the same hypotheses.

  mathlib identifications.
  * `lipOn_iff_lipschitzOnWith : LipOn f A B K ↔ LipschitzOnWith ⟨K, hK⟩ f (Icc A B)`
    for `0 ≤ K`; `lipschitzOnWith_of_deriv` restates `lip_of_deriv` as a
    `LipschitzOnWith` edge. `lip_of_deriv` itself is proved from mathlib's mean value
    inequality `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`.
  * `bddOn_iff_bddAbove : BddOn f A B M` for some `M` ↔ `BddAbove (|f| '' Icc A B)`.

  Findings.
  * `LipOn` does not require `0 ≤ K`. With `K < 0` it holds iff `[A,B]` has at most one
    point (`lipOn_neg_iff`), so negative constants are vacuous rather than wrong; every rule
    that needs `0 ≤ K` assumes it.
  * `lip_scal` assumes `0 ≤ K` but does not need it (`lip_scal'` drops it); likewise
    `lip_mult` assumes `0 ≤ K1`, `0 ≤ K2` without using them.
  * `bdd_scal`'s Rocq proof contains a no-op `replace (c * f x) with (c * f x)`.
  * Rocq: `Print Assumptions` on `lip_of_deriv` lists the classical `Reals` axioms (MVT).
    Lean results report `[propext, Classical.choice, Quot.sound]` (tier L1).
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz

namespace TDLean.Spectral.LipCalc

open Set

/-- ORACLE: spectral-theory/LipCalc.v : BddOn. -/
def BddOn (f : ℝ → ℝ) (A B M : ℝ) : Prop :=
  ∀ x, A ≤ x ∧ x ≤ B → |f x| ≤ M

/-- ORACLE: spectral-theory/LipCalc.v : LipOn. -/
def LipOn (f : ℝ → ℝ) (A B K : ℝ) : Prop :=
  ∀ x y, A ≤ x ∧ x ≤ B → A ≤ y ∧ y ≤ B → |f x - f y| ≤ K * |x - y|

/-! ## A. The bridge from calculus -/

/-- ORACLE: spectral-theory/LipCalc.v : lip_of_deriv. Proved from mathlib's mean value
  inequality on the convex set `Icc A B`. -/
theorem lip_of_deriv (f f' : ℝ → ℝ) (A B M : ℝ)
    (Hd : ∀ x, A ≤ x ∧ x ≤ B → HasDerivAt f (f' x) x) (Hb : BddOn f' A B M) :
    LipOn f A B M := by
  intro x y hx hy
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (s := Icc A B) (fun z hz => (Hd z hz).hasDerivWithinAt)
    (fun z hz => by simpa [Real.norm_eq_abs] using Hb z hz) (convex_Icc A B) hy hx
  simpa [Real.norm_eq_abs] using h

/-! ## B. Closure rules -/

/-- ORACLE: spectral-theory/LipCalc.v : bdd_nonneg. -/
theorem bdd_nonneg (f : ℝ → ℝ) (A B M x : ℝ) (hx : A ≤ x ∧ x ≤ B) (Hb : BddOn f A B M) :
    0 ≤ M :=
  (abs_nonneg _).trans (Hb x hx)

/-- ORACLE: spectral-theory/LipCalc.v : lip_const. -/
theorem lip_const (c A B : ℝ) : LipOn (fun _ => c) A B 0 := by
  intro x y _ _; simp

/-- ORACLE: spectral-theory/LipCalc.v : bdd_const. -/
theorem bdd_const (c A B : ℝ) : BddOn (fun _ => c) A B |c| := fun _ _ => le_rfl

/-- ORACLE: spectral-theory/LipCalc.v : lip_scal. (`0 ≤ K` is assumed but unused; see
  `lip_scal'`.) -/
theorem lip_scal (f : ℝ → ℝ) (A B K c : ℝ) (_HK : 0 ≤ K) (HL : LipOn f A B K) :
    LipOn (fun x => c * f x) A B (|c| * K) := by
  intro x y hx hy
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (HL x y hx hy) (abs_nonneg c)

/-- `lip_scal` without the unused hypothesis `0 ≤ K`. -/
theorem lip_scal' (f : ℝ → ℝ) (A B K c : ℝ) (HL : LipOn f A B K) :
    LipOn (fun x => c * f x) A B (|c| * K) := by
  intro x y hx hy
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (HL x y hx hy) (abs_nonneg c)

/-- ORACLE: spectral-theory/LipCalc.v : bdd_scal. -/
theorem bdd_scal (f : ℝ → ℝ) (A B M c : ℝ) (Hb : BddOn f A B M) :
    BddOn (fun x => c * f x) A B (|c| * M) := by
  intro x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Hb x hx) (abs_nonneg c)

/-- ORACLE: spectral-theory/LipCalc.v : lip_plus. -/
theorem lip_plus (f g : ℝ → ℝ) (A B K1 K2 : ℝ) (Hf : LipOn f A B K1) (Hg : LipOn g A B K2) :
    LipOn (fun x => f x + g x) A B (K1 + K2) := by
  intro x y hx hy
  have h1 := Hf x y hx hy
  have h2 := Hg x y hx hy
  calc |f x + g x - (f y + g y)| = |(f x - f y) + (g x - g y)| := by ring_nf
    _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
    _ ≤ (K1 + K2) * |x - y| := by linarith

/-- ORACLE: spectral-theory/LipCalc.v : bdd_plus. -/
theorem bdd_plus (f g : ℝ → ℝ) (A B M1 M2 : ℝ) (Hf : BddOn f A B M1) (Hg : BddOn g A B M2) :
    BddOn (fun x => f x + g x) A B (M1 + M2) := fun x hx =>
  (abs_add_le _ _).trans (add_le_add (Hf x hx) (Hg x hx))

/-- ORACLE: spectral-theory/LipCalc.v : bdd_mult. -/
theorem bdd_mult (f g : ℝ → ℝ) (A B M1 M2 : ℝ) (HM1 : 0 ≤ M1) (Hf : BddOn f A B M1)
    (Hg : BddOn g A B M2) : BddOn (fun x => f x * g x) A B (M1 * M2) := by
  intro x hx
  rw [abs_mul]
  exact mul_le_mul (Hf x hx) (Hg x hx) (abs_nonneg _) HM1

/-- ORACLE: spectral-theory/LipCalc.v : lip_mult. Constant `M1 K2 + M2 K1`. The hypotheses
  `0 ≤ K1`, `0 ≤ K2` are kept for fidelity but are unused. -/
theorem lip_mult (f g : ℝ → ℝ) (A B M1 M2 K1 K2 : ℝ) (HM1 : 0 ≤ M1) (HM2 : 0 ≤ M2)
    (_HK1 : 0 ≤ K1) (_HK2 : 0 ≤ K2) (Hbf : BddOn f A B M1) (Hbg : BddOn g A B M2)
    (Hlf : LipOn f A B K1) (Hlg : LipOn g A B K2) :
    LipOn (fun x => f x * g x) A B (M1 * K2 + M2 * K1) := by
  intro x y hx hy
  have T1 : |f x| * |g x - g y| ≤ M1 * (K2 * |x - y|) :=
    mul_le_mul (Hbf x hx) (Hlg x y hx hy) (abs_nonneg _) HM1
  have T2 : |g y| * |f x - f y| ≤ M2 * (K1 * |x - y|) :=
    mul_le_mul (Hbg y hy) (Hlf x y hx hy) (abs_nonneg _) HM2
  calc |f x * g x - f y * g y| = |f x * (g x - g y) + g y * (f x - f y)| := by ring_nf
    _ ≤ |f x * (g x - g y)| + |g y * (f x - f y)| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |g y| * |f x - f y| := by rw [abs_mul, abs_mul]
    _ ≤ (M1 * K2 + M2 * K1) * |x - y| := by linarith

/-- ORACLE: spectral-theory/LipCalc.v : lip_comp. -/
theorem lip_comp (h f : ℝ → ℝ) (A B A' B' K1 K2 : ℝ) (HK1 : 0 ≤ K1)
    (Hrng : ∀ x, A ≤ x ∧ x ≤ B → A' ≤ h x ∧ h x ≤ B')
    (Hlh : LipOn h A B K2) (Hlf : LipOn f A' B' K1) :
    LipOn (fun x => f (h x)) A B (K1 * K2) := by
  intro x y hx hy
  refine (Hlf _ _ (Hrng x hx) (Hrng y hy)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Hlh x y hx hy) HK1

/-- ORACLE: spectral-theory/LipCalc.v : bdd_comp. -/
theorem bdd_comp (h f : ℝ → ℝ) (A B A' B' M : ℝ)
    (Hrng : ∀ x, A ≤ x ∧ x ≤ B → A' ≤ h x ∧ h x ≤ B') (Hb : BddOn f A' B' M) :
    BddOn (fun x => f (h x)) A B M := fun x hx => Hb _ (Hrng x hx)

/-- ORACLE: spectral-theory/LipCalc.v : lip_weaken. -/
theorem lip_weaken (f : ℝ → ℝ) (A B K K' : ℝ) (Hle : K ≤ K') (HL : LipOn f A B K) :
    LipOn f A B K' := fun x y hx hy =>
  (HL x y hx hy).trans (mul_le_mul_of_nonneg_right Hle (abs_nonneg _))

/-- ORACLE: spectral-theory/LipCalc.v : bdd_weaken. -/
theorem bdd_weaken (f : ℝ → ℝ) (A B M M' : ℝ) (Hle : M ≤ M') (Hb : BddOn f A B M) :
    BddOn f A B M' := fun x hx => (Hb x hx).trans Hle

/-! ## mathlib identifications -/

/-- For `0 ≤ K`, `LipOn f A B K` is mathlib's `LipschitzOnWith` on `Icc A B`. -/
theorem lipOn_iff_lipschitzOnWith (f : ℝ → ℝ) (A B K : ℝ) (hK : 0 ≤ K) :
    LipOn f A B K ↔ LipschitzOnWith ⟨K, hK⟩ f (Icc A B) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  simp only [Real.dist_eq, NNReal.coe_mk, mem_Icc]
  exact ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h x hx y hy⟩

/-- `lip_of_deriv` as a `LipschitzOnWith` edge. -/
theorem lipschitzOnWith_of_deriv (f f' : ℝ → ℝ) (A B M : ℝ) (hM : 0 ≤ M)
    (Hd : ∀ x, A ≤ x ∧ x ≤ B → HasDerivAt f (f' x) x) (Hb : BddOn f' A B M) :
    LipschitzOnWith ⟨M, hM⟩ f (Icc A B) :=
  (lipOn_iff_lipschitzOnWith f A B M hM).1 (lip_of_deriv f f' A B M Hd Hb)

/-- `BddOn f A B M` for some `M` is boundedness above of `|f|` on `Icc A B`. -/
theorem bddOn_iff_bddAbove (f : ℝ → ℝ) (A B : ℝ) :
    (∃ M, BddOn f A B M) ↔ BddAbove ((fun x => |f x|) '' Icc A B) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩
  · rintro ⟨M, hM⟩
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩

/-- With a negative constant `LipOn` is vacuous: it holds iff `[A,B]` has at most one
  point. -/
theorem lipOn_neg_iff (f : ℝ → ℝ) (A B K : ℝ) (hK : K < 0) : LipOn f A B K ↔ B ≤ A := by
  constructor
  · intro h
    by_contra hBA
    push_neg at hBA
    have := h A B ⟨le_rfl, hBA.le⟩ ⟨hBA.le, le_rfl⟩
    have hpos : 0 < |A - B| := abs_pos.mpr (sub_ne_zero.mpr hBA.ne)
    nlinarith [abs_nonneg (f A - f B)]
  · intro hBA x y hx hy
    have : x = y := by linarith [hx.1, hx.2, hy.1, hy.2]
    subst this
    simp

end TDLean.Spectral.LipCalc
