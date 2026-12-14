/-
  TDLean.Geometry.Euclid -- the Euclidean content `geometry-metric/` gestures at, stated in
  mathlib's Euclidean geometry.

  ORACLE: geometry-metric/three_rays_unit_metric.v, geometry-metric/ForcedGeometryAtEachLevel.v,
          geometry-metric/PythagorasOnSymbolLengths.v, geometry-metric/PythagoreanTriangle.v,
          geometry-metric/InverseDistance.v, geometry-metric/QuotientRemainderGeometry.v,
          geometry-metric/triadic_euclidean_geometry.v, geometry-metric/metricpole.v,
          geometry-metric/DiamondMetric.v

  No file of `geometry-metric/` uses a point of ℝ², an inner product or an angle: the "metrics" are
  3×3 tables on symbols and the "Pythagoras" is `3² + 4² = 5²` by `reflexivity`. This module states
  the honest mathematics over mathlib's `EuclideanSpace ℝ (Fin 2)` and Euclidean affine spaces:

  * **corrected** (`three_rays_unit_metric.v`): its "metric" table `g` puts the orthogonal pair
    `(0°, 90°)` at "Ω/degenerate" and the `45°` pairs at "zero". The Gram matrix is the opposite:
    `⟪e₀, e₁⟫ = 0` and `⟪e₀, e₀ + e₁⟫ = 1 ≠ 0`; and "without the 45° ray the metric is
    degenerate" is false (`{e₀, e₁}` is orthonormal), while the three rays together are linearly
    dependent (`three_rays_dependent`).
  * **absent in Rocq** (`ForcedGeometryAtEachLevel.v`, whose bisector theorem is `x = x`): the
    diagonal bisects the right angle, `∠(e₀, e₀ + e₁) = π/4` (`bisector_angle`).
  * **strengthened** (`PythagorasOnSymbolLengths.v`, `PythagoreanTriangle.v`): the converse of
    Pythagoras for side lengths `3, 4, 5` in every Euclidean affine space (`right_angle_345`), the
    minimality of `(3, 4, 5)` (`no_smaller_pythagorean_triple`), Euclid's parametrisation for all
    `m, n ∈ ℤ` and its converse from mathlib's classification (`euclid_parametrisation`,
    `pythagorean_classification`).
  * **corrected** (`InverseDistance.v:71`: "`(b − a)²` can be taken as a METRIC"): it fails the
    triangle inequality (`gap_sq_not_metric`); and the file's comment that `4i + 1` is a square
    exactly at pronic `i` is proved (`square_four_mul_add_one_iff`).
  * **strengthened** (`QuotientRemainderGeometry.v`): uniqueness of Euclidean division.
  * **absent in Rocq** (`triadic_euclidean_geometry.v`, where Euclid's postulates hold or fail by
    definition, `parallel := False` across "species"): Euclid I (`line_through`) and Playfair's
    axiom in every affine space (`playfair`).
  * **corrected** (`metricpole.v:98`: the fixed points of `z ↦ z(1 + i)/2` are "`z = 0` or the
    diagonal"): the only fixed point is `0`, and every orbit converges to it
    (`metricpole_fixed_iff`, `metricpole_orbit_tendsto`).
  * **confirmed** (`DiamondMetric.v`): the point reflection through `c` fixes only `c`.
-/
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

namespace TDLean.Geometry.Euclid

open Real InnerProductGeometry EuclideanGeometry

/-! ## The three rays (`three_rays_unit_metric.v`) and the bisector -/

/-- The `0°` and `90°` unit rays of the plane. -/
noncomputable def e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
noncomputable def e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

theorem inner_single_single (i j : Fin 2) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.single_apply]

theorem inner_e₀_e₁ : inner ℝ e₀ e₁ = 0 := by rw [e₀, e₁, inner_single_single]; simp

theorem inner_e₀_diag : inner ℝ e₀ (e₀ + e₁) = 1 := by
  simp [e₀, e₁, inner_add_right, inner_single_single]

theorem inner_e₁_diag : inner ℝ e₁ (e₀ + e₁) = 1 := by
  simp [e₀, e₁, inner_add_right, inner_single_single]

theorem norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

theorem norm_diag : ‖e₀ + e₁‖ = √2 := by
  have h : ‖e₀ + e₁‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp [e₀, e₁, inner_single_single]; norm_num
  rw [← h, sqrt_sq (norm_nonneg _)]

/-- ORACLE: three_rays_unit_metric.v : g, metric_emergent_from_rays -- **corrected**: the Gram
  matrix of the `0°, 90°, 45°` rays. The orthogonal pair has inner product `0` (Rocq: "Ω,
  degenerate"); the diagonal pairs have nonzero inner product (Rocq: "zero"). -/
theorem three_rays_gram :
    inner ℝ e₀ e₁ = 0 ∧ inner ℝ e₀ (e₀ + e₁) ≠ 0 ∧ inner ℝ e₁ (e₀ + e₁) ≠ 0 :=
  ⟨inner_e₀_e₁, by rw [inner_e₀_diag]; norm_num, by rw [inner_e₁_diag]; norm_num⟩

/-- ORACLE: three_rays_unit_metric.v : gaussian_ray_necessary -- **corrected**: the three rays are
  linearly dependent (three vectors in a 2-dimensional space), while the two axis rays alone are
  already orthonormal. -/
theorem three_rays_dependent : ¬ LinearIndependent ℝ ![e₀, e₁, e₀ + e₁] := by
  intro h
  have := h.fintype_card_le_finrank
  simp at this

/-- ORACLE: ForcedGeometryAtEachLevel.v : bisector_angle_independent_of_level -- there `x = x`;
  here the bisector of the right angle makes the angle `π/4` with each axis. -/
theorem bisector_angle : InnerProductGeometry.angle e₀ (e₀ + e₁) = π / 4 := by
  have hc : cos (InnerProductGeometry.angle e₀ (e₀ + e₁)) = cos (π / 4) := by
    rw [cos_angle, inner_e₀_diag, norm_e₀, norm_diag, cos_pi_div_four, one_mul]
    field_simp
    exact (sq_sqrt (by norm_num)).symm
  exact injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨by positivity, by linarith [pi_pos]⟩ hc

/-! ## Pythagoras (`PythagorasOnSymbolLengths.v`, `PythagoreanTriangle.v`) -/

/-- ORACLE: PythagorasOnSymbolLengths.v : master_pythagoras_on_symbol_lengths -- **strengthened**:
  in every Euclidean affine space, a triangle with sides `3, 4, 5` has a right angle opposite the
  side `5` (converse of Pythagoras). -/
theorem right_angle_345 {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {p₁ p₂ p₃ : P}
    (h₁₂ : dist p₁ p₂ = 3) (h₃₂ : dist p₃ p₂ = 4) (h₁₃ : dist p₁ p₃ = 5) :
    ∠ p₁ p₂ p₃ = π / 2 := by
  rw [← dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two, h₁₂, h₃₂, h₁₃]; norm_num

/-- ORACLE: PythagoreanTriangle.v : no_smaller_pythagorean_triple, triple_345_minimal -- every
  triple with positive legs has hypotenuse at least `5`. -/
theorem no_smaller_pythagorean_triple (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 + b ^ 2 = c ^ 2) : 5 ≤ c := by
  rw [Nat.pow_two, Nat.pow_two, Nat.pow_two] at h
  have key : ∀ c, c < 5 → ∀ a, a < c → ∀ b, b < c → 0 < a → 0 < b → a * a + b * b ≠ c * c := by
    decide
  rcases Nat.lt_or_ge c 5 with hc | hc
  · have hac : a < c := Nat.lt_of_not_le fun hca => by
      have := Nat.mul_le_mul hca hca; have := Nat.mul_pos hb hb; omega
    have hbc : b < c := Nat.lt_of_not_le fun hcb => by
      have := Nat.mul_le_mul hcb hcb; have := Nat.mul_pos ha ha; omega
    exact absurd h (key c hc a hac b hbc ha hb)
  · exact hc

/-- ORACLE: PythagorasOnSymbolLengths.v : euclidean_triple -- **strengthened**: Rocq proves the
  identity over ℕ for `m > n`; it holds over ℤ for all `m, n`. -/
theorem euclid_parametrisation (m n : ℤ) :
    PythagoreanTriple (m ^ 2 - n ^ 2) (2 * m * n) (m ^ 2 + n ^ 2) := by
  unfold PythagoreanTriple; ring

/-- The converse, claimed in Rocq comments only: every integer Pythagorean triple is a multiple of
  Euclid's form (mathlib's classification). -/
theorem pythagorean_classification {x y z : ℤ} (h : PythagoreanTriple x y z) :
    ∃ k m n : ℤ, (x = k * (m ^ 2 - n ^ 2) ∧ y = k * (2 * m * n) ∨
        x = k * (2 * m * n) ∧ y = k * (m ^ 2 - n ^ 2)) ∧
      (z = k * (m ^ 2 + n ^ 2) ∨ z = -k * (m ^ 2 + n ^ 2)) :=
  PythagoreanTriple.classification.1 h

/-! ## `InverseDistance.v` -/

/-- ORACLE: InverseDistance.v : gap_sq -- **corrected**: the squared gap `(a − b)²` is not a metric,
  as the file's comment (`:71`) claims: `d(0, 2) = 4 > 2 = d(0, 1) + d(1, 2)`. -/
theorem gap_sq_not_metric : ¬ ∀ a b c : ℤ, (a - c) ^ 2 ≤ (a - b) ^ 2 + (b - c) ^ 2 :=
  fun h => absurd (h 0 1 2) (by decide)

/-- ORACLE: InverseDistance.v : diff_sq_formula, gap_sq_recovery -- `(2i+1)² − (2i)² = 4i + 1`
  recovers `i`; and `4i + 1` is a perfect square exactly when `i = m(m+1)` (the file's comment at
  `:211`, unproved there). -/
theorem square_four_mul_add_one_iff (i : ℕ) : IsSquare (4 * i + 1) ↔ ∃ m, i = m * (m + 1) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · exfalso
      have h4 : 4 * i + 1 = 4 * (m * m) := by rw [hk]; ring
      omega
    · exact ⟨m, by nlinarith⟩
  · rintro ⟨m, rfl⟩
    exact ⟨2 * m + 1, by ring⟩

/-! ## `QuotientRemainderGeometry.v` -/

/-- ORACLE: QuotientRemainderGeometry.v : triadic_division_decomposition -- **strengthened**:
  quotient and remainder are unique. -/
theorem div_mod_unique {a b q r : ℕ} (h : q * b + r = a) (hr : r < b) : q = a / b ∧ r = a % b := by
  have hb : 0 < b := by omega
  subst h
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hr, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-! ## Euclid I and Playfair (`triadic_euclidean_geometry.v`) -/

/-- ORACLE: triadic_euclidean_geometry.v : E1_within_i_plane -- Admitted there (and independent of
  that file's axioms); here: the line through two points contains both. -/
theorem line_through {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]
    (p q : P) : p ∈ line[k, p, q] ∧ q ∈ line[k, p, q] :=
  ⟨left_mem_affineSpan_pair k p q, right_mem_affineSpan_pair k p q⟩

/-- ORACLE: triadic_euclidean_geometry.v : i_plane_parallel_postulate -- an `Axiom` there; here
  **Playfair's axiom** in every affine space: through each point there is exactly one subspace
  parallel to a given nonempty one. -/
theorem playfair {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]
    (s : AffineSubspace k P) (hs : s ≠ ⊥) (p : P) :
    ∃! s' : AffineSubspace k P, s'.Parallel s ∧ p ∈ s' := by
  refine ⟨AffineSubspace.mk' p s.direction, ⟨?_, AffineSubspace.self_mem_mk' _ _⟩, ?_⟩
  · rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot,
      AffineSubspace.direction_mk']
    refine ⟨rfl, ?_⟩
    constructor
    · intro h
      exact absurd (h ▸ AffineSubspace.self_mem_mk' p s.direction) (AffineSubspace.notMem_bot k V p)
    · intro h; exact absurd h hs
  · rintro t ⟨ht, hp⟩
    refine AffineSubspace.ext_of_direction_eq ?_ ⟨p, hp, AffineSubspace.self_mem_mk' _ _⟩
    rw [ht.direction_eq, AffineSubspace.direction_mk']

/-! ## `metricpole.v`: the contraction `z ↦ z(1 + i)/2` -/

/-- The map of `metricpole.v:98`. -/
noncomputable def poleMap (z : ℂ) : ℂ := z * ((1 + Complex.I) / 2)

theorem norm_pole_factor : ‖(1 + Complex.I) / 2‖ < 1 := by
  rw [norm_div, Complex.norm_two]
  have : ‖1 + Complex.I‖ = √2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp; norm_num
  rw [this, div_lt_one (by norm_num)]
  have := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [sqrt_nonneg 2]

/-- ORACLE: metricpole.v : tensor_step -- the geometric reading in the comment at `:98`
  ("fixed points: `z = 0` or the diagonal") is **corrected**: `0` is the only fixed point. -/
theorem metricpole_fixed_iff (z : ℂ) : poleMap z = z ↔ z = 0 := by
  constructor
  · intro h
    have hc : (1 + Complex.I) / 2 ≠ 1 := by
      intro h1
      have := congrArg Complex.im h1
      simp at this
    by_contra hz
    exact hc (mul_left_cancel₀ hz (by rw [mul_one]; exact h))
  · rintro rfl; simp [poleMap]

/-- Every orbit of `z ↦ z(1 + i)/2` converges to the pole `0`. -/
theorem metricpole_orbit_tendsto (z : ℂ) :
    Filter.Tendsto (fun n : ℕ => poleMap^[n] z) Filter.atTop (nhds 0) := by
  have hit : ∀ n : ℕ, poleMap^[n] z = z * ((1 + Complex.I) / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, poleMap, pow_succ, mul_assoc]
  simp_rw [hit]
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm_pole_factor).const_mul z

/-! ## `DiamondMetric.v` -/

/-- ORACLE: DiamondMetric.v : center_is_fixed_point, half_step_is_unique -- the center is the
  only fixed point of the point reflection through it (Rocq proves only that it is one). -/
theorem pointReflection_fixed_iff (c x : EuclideanSpace ℝ (Fin 2)) :
    AffineEquiv.pointReflection ℝ c x = x ↔ x = c :=
  AffineEquiv.pointReflection_fixed_iff_of_module ℝ

end TDLean.Geometry.Euclid
