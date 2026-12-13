/-
  TDLean.Symbols.CoqCover61 -- unnamed results of `05-higher-symbols/Layers.v` and
  `05-higher-symbols/PredicateExtractTower.v` (real analysis; PORTED).

  * `Layers.v`: `S³ ⊂ ℂ²` as four real coordinates with `|z₁|² + |z₂|² = 1`; the "Hopf
    coordinate" `|z₁|²` lies in `[0, 1]`, the swap `(z₁, z₂) ↦ (z₂, z₁)` sends it to `1 − h`,
    its fixed level is `h = ½` (the Clifford torus), inner/outer tori are exchanged. All
    elementary; ported. Not ported: `ambient_space_is_S3` (restates the file's
    `Axiom poincare_perelman` about the undefined `Parameter Manifold3`), and
    `RH_symmetry_is_hopf_involution` (two definitions with the same body `fun s => 1 - s`).
    The "crossing coefficients" `π`, `2π` are *defined* as `2π/2` and `2π`; "derived" means
    unfolding (`layer4_crossings`). `uniqueness_of_hopf_coord` (Admitted) is already refuted
    in `HigherCounts.hopf_uniqueness_false`.
  * `PredicateExtractTower.v`: over `number-systems/GeometryInterval.v`'s intervals
    (`affine = (0, 1]`, `projective = [0, 1]`) the unique "contradiction" point is `0`;
    the kernel tower of `millennium-problems/RiemannContradictions.v` (local copy
    `FS`) resolves in one step; `1/n → 0`; the first and second differences of `1/(n+1)`
    tend to `0`, the second is positive (`HigherCounts.second_difference`). The level
    names ("metric", "topological", "smooth", "Riemannian") are labels: no manifold is built.

  Tier: L1 (at most `propext`, `Classical.choice`, `Quot.sound`).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace TDLean.Symbols.CoqCover61

/-! ## `Layers.v` -/

/-- ORACLE: 05-higher-symbols/Layers.v : S3 -/
structure S3 where
  z1r : ℝ
  z1i : ℝ
  z2r : ℝ
  z2i : ℝ
  unit : z1r ^ 2 + z1i ^ 2 + z2r ^ 2 + z2i ^ 2 = 1

/-- ORACLE: 05-higher-symbols/Layers.v : hopf_coord mod2_z1 -/
def hopf (p : S3) : ℝ := p.z1r ^ 2 + p.z1i ^ 2
/-- ORACLE: 05-higher-symbols/Layers.v : mod2_z2 -/
def mod2z2 (p : S3) : ℝ := p.z2r ^ 2 + p.z2i ^ 2

/-- ORACLE: 05-higher-symbols/Layers.v : swap -/
def swap (p : S3) : S3 :=
  ⟨p.z2r, p.z2i, p.z1r, p.z1i, by linarith [p.unit]⟩

/-- ORACLE: 05-higher-symbols/Layers.v : CliffordTorus -/
def Clifford (p : S3) : Prop := hopf p = 1 / 2
/-- ORACLE: 05-higher-symbols/Layers.v : InnerTorus -/
def Inner (p : S3) : Prop := hopf p < 1 / 2
/-- ORACLE: 05-higher-symbols/Layers.v : OuterTorus -/
def Outer (p : S3) : Prop := hopf p > 1 / 2

/-- Layers 0–2: the Hopf coordinate and the swap.
  ORACLE: 05-higher-symbols/Layers.v : unit_via_mod2 mod2_z1_in_01 swap_complement swap_fixed_point_unique mod2_z2_from_z1 layer1_hopf_is_canonical diagonal_in_clifford swap_preserves_clifford S3_trichotomy swap_exchanges_tori clifford_is_swap_invariant layer2_clifford_canonical -/
theorem hopf_layers :
    (∀ p, hopf p + mod2z2 p = 1) ∧ (∀ p, 0 ≤ hopf p ∧ hopf p ≤ 1) ∧
    (∀ p, hopf (swap p) = 1 - hopf p) ∧
    (∀ p, hopf p = hopf (swap p) ↔ hopf p = 1 / 2) ∧
    (∀ p, mod2z2 p = 1 - hopf p) ∧
    (∀ p, hopf p = 1 / 2 ↔ hopf (swap p) = hopf p) ∧
    (∀ p : S3, p.z1r = p.z2r ∧ p.z1i = p.z2i → Clifford p) ∧
    (∀ p, Clifford p → Clifford (swap p)) ∧
    (∀ p, Inner p ∨ Clifford p ∨ Outer p) ∧
    (∀ p, Inner p ↔ Outer (swap p)) := by
  have hu : ∀ p, hopf p + mod2z2 p = 1 := fun p => by
    simp only [hopf, mod2z2]; linarith [p.unit]
  have hs : ∀ p, hopf (swap p) = 1 - hopf p := fun p => by
    have := hu p; simp only [hopf, mod2z2, swap] at *; linarith
  refine ⟨hu, fun p => ?_, hs, fun p => ?_, fun p => by linarith [hu p], fun p => ?_,
    fun p ⟨h1, h2⟩ => ?_, fun p h => ?_, fun p => ?_, fun p => ?_⟩
  · have := hu p
    have h1 : 0 ≤ hopf p := by simp only [hopf]; positivity
    have h2 : 0 ≤ mod2z2 p := by simp only [mod2z2]; positivity
    exact ⟨h1, by linarith⟩
  · rw [hs]; constructor <;> intro h <;> linarith
  · rw [hs]; constructor <;> intro h <;> linarith
  · have := hu p
    simp only [Clifford, hopf, mod2z2] at *; rw [h1, h2] at *; linarith
  · simp only [Clifford] at *; rw [hs]; linarith
  · rcases lt_trichotomy (hopf p) (1 / 2) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · simp only [Inner, Outer]; rw [hs]; constructor <;> intro h <;> linarith

/-- Layers 3–4: `s ↦ 1 − s` fixes exactly `½`; the "crossing coefficients" by definition.
  ORACLE: 05-higher-symbols/Layers.v : RH_fixed_point RH_coord_is_fixed_point RH_coord_is_unique_fixed_point clifford_at_RH_coord layer3_RH_forces_clifford involution_period_is_pi RH_crossing_is_pi BSD_crossing_is_2pi BSD_double_RH_derived layer4_crossings_derived -/
theorem layer34 :
    (∀ s : ℝ, 1 - s = s ↔ s = 1 / 2) ∧ (1 - (1 / 2 : ℝ) = 1 / 2) ∧
    (∀ s : ℝ, 1 - s = s → s = 1 / 2) ∧ (∀ p, Clifford p → hopf p = 1 / 2) ∧
    (∀ p, Clifford p ↔ hopf p = 1 / 2) ∧
    (2 * Real.pi / 2 = Real.pi ∧ 2 * Real.pi = 2 * (2 * Real.pi / 2) ∧
      2 * Real.pi / (2 * Real.pi / 2) = 2) := by
  refine ⟨fun s => ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩, by norm_num,
    fun s h => by linarith, fun _ h => h, fun _ => Iff.rfl, by ring, by ring, ?_⟩
  have := Real.pi_pos
  field_simp

/-- The master statement without its first clause (the `Parameter`/`Axiom` Poincaré clause).
  ORACLE: 05-higher-symbols/Layers.v : godelian_space_derived -/
theorem godelian_space_derived :
    (∀ p, 0 ≤ hopf p ∧ hopf p ≤ 1) ∧ (∀ p, hopf (swap p) = 1 - hopf p) ∧
    (∀ p, hopf p = 1 / 2 ↔ hopf (swap p) = hopf p) ∧
    (∀ p, Clifford p → hopf p = 1 / 2) ∧ (∀ p, Clifford p → Clifford (swap p)) ∧
    (∀ p, Inner p ∨ Clifford p ∨ Outer p) ∧ (∀ s : ℝ, 1 - s = s ↔ s = 1 / 2) ∧
    (∀ p, hopf p = 1 / 2 ↔ Clifford p) ∧ 2 * Real.pi / 2 = Real.pi :=
  ⟨hopf_layers.2.1, hopf_layers.2.2.1, hopf_layers.2.2.2.2.2.1, fun _ h => h,
    hopf_layers.2.2.2.2.2.2.2.1, hopf_layers.2.2.2.2.2.2.2.2.1, layer34.1, fun _ => Iff.rfl,
    layer34.2.2.2.2.2.1⟩

/-! ## `PredicateExtractTower.v` -/

/-- ORACLE: 05-higher-symbols/PredicateExtractTower.v : the_gap (subspace: `affine_interval`) -/
def Affine (x : ℝ) : Prop := 0 < x ∧ x ≤ 1
/-- ORACLE: 05-higher-symbols/PredicateExtractTower.v : the_gap (space: `projective_interval`) -/
def Projective (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1
/-- `RiemannContradictions.v : is_contradiction`. -/
def IsContradiction (x : ℝ) : Prop := ¬ (Affine x ↔ Projective x)

/-- `RiemannContradictions.v : FormalSystem`. -/
structure FS where
  domain : ℕ → Prop
  kernel : ℕ → Prop
  kid : ∀ p, kernel p → domain p

/-- `RiemannContradictions.v : tower_step`. -/
def FS.step (F : FS) : FS :=
  ⟨fun p => F.domain p ∨ F.kernel p, fun p => F.kernel p ∧ ¬ F.domain p, fun _ h => Or.inr h.1⟩

/-- ORACLE: 05-higher-symbols/PredicateExtractTower.v : level0 -/
def level0 : FS := ⟨fun _ => True, fun p => p = 0, fun _ _ => trivial⟩

/-- The gap point `0` is the unique contradiction; it is in the space, not the subspace,
  and is a limit of subspace points `1/n`; the kernel tower resolves in one step.
  ORACLE: 05-higher-symbols/PredicateExtractTower.v : gap_is_contradiction gap_unique level0_has_contradiction level0_step_resolves level0_mirrors_geometry approach_witnesses_metric approach_stays_in_subspace gap_is_limit_point projective_closes_limit level2_resolved -/
theorem gap_facts :
    IsContradiction 0 ∧ (∀ x, IsContradiction x → x = 0) ∧
    (∃ p, level0.kernel p) ∧ (∀ p, ¬ level0.step.kernel p) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧ |1 / (n : ℝ) - 0| < ε) ∧
    (∀ n : ℕ, 1 ≤ n → Affine (1 / (n : ℝ))) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ y, Affine y ∧ |y - 0| < ε) ∧ ¬ Affine 0) ∧
    Projective 0 ∧ (∀ p, ¬ level0.step.step.kernel p) := by
  have hc : IsContradiction 0 := fun h =>
    lt_irrefl _ (h.2 ⟨le_refl 0, zero_le_one⟩).1
  have happ : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧ |1 / (n : ℝ) - 0| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N + 1, by omega, ?_⟩
    rw [sub_zero, abs_of_pos (by positivity)]; push_cast; exact hN
  have hsub : ∀ n : ℕ, 1 ≤ n → Affine (1 / (n : ℝ)) := by
    intro n hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩
  refine ⟨hc, fun x h => ?_, ⟨0, rfl⟩, fun p h => h.2 trivial, happ, hsub, ⟨fun ε hε => ?_,
    fun h => lt_irrefl _ h.1⟩, ⟨le_refl 0, zero_le_one⟩, fun p h => h.2 (Or.inl trivial)⟩
  · by_contra hx
    apply h
    exact ⟨fun ⟨a, b⟩ => ⟨a.le, b⟩, fun ⟨a, b⟩ => ⟨lt_of_le_of_ne a (Ne.symm hx), b⟩⟩
  · obtain ⟨n, hn, h⟩ := happ ε hε
    exact ⟨_, hsub n hn, h⟩

/-- `real_dist x y := |x − y|` is a metric (mathlib's `dist` on `ℝ`).
  ORACLE: 05-higher-symbols/PredicateExtractTower.v : real_dist_pos real_dist_zero real_dist_sym real_dist_triangle -/
theorem real_dist_facts :
    (∀ x y : ℝ, 0 ≤ |x - y|) ∧ (∀ x y : ℝ, |x - y| = 0 ↔ x = y) ∧
    (∀ x y : ℝ, |x - y| = |y - x|) ∧ (∀ x y z : ℝ, |x - z| ≤ |x - y| + |y - z|) :=
  ⟨fun _ _ => abs_nonneg _, fun _ _ => by rw [abs_eq_zero, sub_eq_zero], fun _ _ => abs_sub_comm _ _,
    fun _ _ _ => abs_sub_le _ _ _⟩

/-- `1 / (N+1) < ε` and `N ≤ n` give `1 < ε · (n+1)(n+2)`. -/
theorem tail_bound {ε : ℝ} (hε : 0 < ε) {N n : ℕ} (hN : 1 / ((N : ℝ) + 1) < ε) (h : N ≤ n) :
    1 < ε * (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hn : (N : ℝ) ≤ n := by exact_mod_cast h
  rw [div_lt_iff₀ (by positivity)] at hN
  have h0 : (0 : ℝ) ≤ n := by positivity
  have h2 : (N : ℝ) + 1 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]

/-- The first difference `1/(n+2) − 1/(n+1)` is negative and tends to `0`; the second
  difference of `1/(n+1)` tends to `0`; products of positives are positive.
  ORACLE: 05-higher-symbols/PredicateExtractTower.v : tangent_negative tangent_converges pos_product_3 curvature_vanishes -/
theorem differences :
    (∀ n : ℕ, 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 1) < 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → |1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 1)| < ε) ∧
    (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 0 < a * b * c) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      1 / ((n : ℝ) + 3) - 2 * (1 / ((n : ℝ) + 2)) + 1 / ((n : ℝ) + 1) < ε) := by
  have e1 : ∀ n : ℕ, 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 1) =
      -(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := fun n => by field_simp; ring
  have e2 : ∀ n : ℕ, 1 / ((n : ℝ) + 3) - 2 * (1 / ((n : ℝ) + 2)) + 1 / ((n : ℝ) + 1) =
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := fun n => by field_simp; ring
  refine ⟨fun n => ?_, fun ε hε => ?_, fun a b c ha hb hc => by positivity, fun ε hε => ?_⟩
  · rw [e1]; have : 0 < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by positivity
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [e1, abs_neg, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    exact tail_bound hε hN hn
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [e2, div_lt_iff₀ (by positivity)]
    have h := tail_bound (half_pos hε) hN hn
    have h0 : (0 : ℝ) ≤ n := by positivity
    have h3 : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) := by
      have : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hε.le]

/-- The fields of the record `PREDICATE_EXTRACT_TOWER` builds, and `tower_soundness`: a
  unique contradiction point, a kernel at level 0, an empty limit kernel (by definition of
  `tower_limit`), positive second differences tending to `0`.
  ORACLE: 05-higher-symbols/PredicateExtractTower.v : PREDICATE_EXTRACT_TOWER tower_soundness -/
theorem tower_soundness :
    (∃! x, IsContradiction x) ∧ (∃ p, level0.kernel p) ∧
    (∀ n : ℕ, 0 < 1 / ((n : ℝ) + 3) - 2 * (1 / ((n : ℝ) + 2)) + 1 / ((n : ℝ) + 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      1 / ((n : ℝ) + 3) - 2 * (1 / ((n : ℝ) + 2)) + 1 / ((n : ℝ) + 1) < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → |1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 1)| < ε) := by
  refine ⟨⟨0, gap_facts.1, gap_facts.2.1⟩, gap_facts.2.2.1, fun n => ?_, differences.2.2.2,
    differences.2.1⟩
  have e2 : 1 / ((n : ℝ) + 3) - 2 * (1 / ((n : ℝ) + 2)) + 1 / ((n : ℝ) + 1) =
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by field_simp; ring
  rw [e2]; positivity

end TDLean.Symbols.CoqCover61
