/-
  TDLean.Spectral.FordCircles

  ORACLE: spectral-theory/FordCircles.v

  WHAT IS PROVED. For integers `a, b, c, d` with `b, d > 0`, put (over `ℚ`)
  `fx a b = a / b`, `fr b = 1 / (2 b²)`, the squared centre distance
  `dist_sq a b c d = (fx a b - fx c d)² + (fr b - fr d)²` and `radsum b d = fr b + fr d`.
  * `ford_identity`: `dist_sq = radsum² + ((ad - bc)² - 1) / (b² d²)` (exact, by `field_simp`).
  * `ford_tangent`: `ad - bc = ±1 → dist_sq = radsum²`;
    `ford_no_overlap`: `ad ≠ bc → radsum² ≤ dist_sq`;
    `ford_disjoint`: `|ad - bc| ≥ 2 → radsum² < dist_sq`; bundled in `ford_circles`.
  * Added: the converse of tangency, `ford_tangent_iff` (`dist_sq = radsum² ↔ (ad-bc)² = 1`),
    which the Rocq header asserts ("⟺") but never proves.

  MATHLIB IDENTIFICATIONS. The rational identities are transported to the Euclidean plane
  `EuclideanSpace ℝ (Fin 2)`: `fordCentre a b = (a/b, 1/(2b²))`, and
  `dist_fordCentre_sq` shows `dist (fordCentre a b) (fordCentre c d) ^ 2 = dist_sq a b c d`.
  Consequently the honest geometric statements are proved with mathlib's metric API:
  * `ford_balls_disjoint`: distinct fractions (`ad ≠ bc`) give disjoint open discs
    (`Metric.ball_disjoint_ball`);
  * `ford_tangent_dist`: Farey neighbours (`ad - bc = ±1`) have `dist = r₁ + r₂`
    (external tangency in the genuine Euclidean metric).

  FINDINGS. All Rocq statements are true and say what they claim (over `ℚ`, `Qeq` = `=`).
  Reducedness of `p/q` is never assumed, and none is needed: the identity holds for every
  `b, d ≠ 0`, and `ad - bc = ±1` forces both fractions to be reduced anyway. `ford_no_overlap`
  for unreduced representatives of the same rational (e.g. `1/2`, `2/4`) is simply not covered
  (`ad = bc`), consistent with the hypothesis. The Rocq `injZ_*`/`detQ` helper lemmas are
  casting facts (`Int.cast_pos`, `Int.cast_sub`/`Int.cast_mul`).
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TDLean.Spectral.FordCircles

/-- ORACLE: spectral-theory/FordCircles.v : fx. The abscissa `a / b` of the Ford circle centre. -/
def fx (a b : ℤ) : ℚ := (a : ℚ) / b

/-- ORACLE: spectral-theory/FordCircles.v : fr. The radius `1 / (2 b²)`. -/
def fr (b : ℤ) : ℚ := 1 / (2 * ((b : ℚ) * b))

/-- ORACLE: spectral-theory/FordCircles.v : dist_sq. Squared distance between the centres. -/
def dist_sq (a b c d : ℤ) : ℚ :=
  (fx a b - fx c d) * (fx a b - fx c d) + (fr b - fr d) * (fr b - fr d)

/-- ORACLE: spectral-theory/FordCircles.v : radsum. -/
def radsum (b d : ℤ) : ℚ := fr b + fr d

/-- ORACLE: spectral-theory/FordCircles.v : injZ_pos. -/
theorem injZ_pos (b : ℤ) (hb : 0 < b) : (0 : ℚ) < b := by exact_mod_cast hb

/-- ORACLE: spectral-theory/FordCircles.v : injZ_nz. -/
theorem injZ_nz (b : ℤ) (hb : 0 < b) : (b : ℚ) ≠ 0 := (injZ_pos b hb).ne'

/-- ORACLE: spectral-theory/FordCircles.v : detQ. -/
theorem detQ (a b c d : ℤ) :
    (a : ℚ) * d - (b : ℚ) * c = ((a * d - b * c : ℤ) : ℚ) := by push_cast; ring

/-- ORACLE: spectral-theory/FordCircles.v : ford_identity.
`dist² = (r₁ + r₂)² + ((ad - bc)² - 1) / (b² d²)`. -/
theorem ford_identity (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d) :
    dist_sq a b c d = radsum b d * radsum b d
      + (((a * d - b * c : ℤ) : ℚ) * ((a * d - b * c : ℤ) : ℚ) - 1)
        / ((b : ℚ) * b * ((d : ℚ) * d)) := by
  have hb' := injZ_nz b hb
  have hd' := injZ_nz d hd
  unfold dist_sq radsum fx fr
  push_cast
  field_simp
  ring

private theorem den_pos (b d : ℤ) (hb : 0 < b) (hd : 0 < d) :
    (0 : ℚ) < (b : ℚ) * b * ((d : ℚ) * d) := by
  have := injZ_pos b hb; have := injZ_pos d hd; positivity

/-- ORACLE: spectral-theory/FordCircles.v : ford_tangent. Farey neighbours: `dist² = (r₁+r₂)²`. -/
theorem ford_tangent (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    dist_sq a b c d = radsum b d * radsum b d := by
  rw [ford_identity a b c d hb hd]
  rcases hdet with h | h <;> rw [h] <;> norm_num

/-- ORACLE: spectral-theory/FordCircles.v : ford_no_overlap. -/
theorem ford_no_overlap (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d) (hne : a * d ≠ b * c) :
    radsum b d * radsum b d ≤ dist_sq a b c d := by
  rw [ford_identity a b c d hb hd]
  have hD : (1 : ℤ) ≤ (a * d - b * c) * (a * d - b * c) := by
    have : a * d - b * c ≠ 0 := sub_ne_zero.mpr hne
    nlinarith [mul_self_pos.mpr this, Int.one_le_abs this, abs_mul_abs_self (a * d - b * c)]
  have hD' : (1 : ℚ) ≤ ((a * d - b * c : ℤ) : ℚ) * ((a * d - b * c : ℤ) : ℚ) := by
    exact_mod_cast hD
  have := den_pos b d hb hd
  have : 0 ≤ (((a * d - b * c : ℤ) : ℚ) * ((a * d - b * c : ℤ) : ℚ) - 1)
      / ((b : ℚ) * b * ((d : ℚ) * d)) := div_nonneg (by linarith) this.le
  linarith

/-- ORACLE: spectral-theory/FordCircles.v : ford_disjoint. -/
theorem ford_disjoint (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d) (hdet : 2 ≤ |a * d - b * c|) :
    radsum b d * radsum b d < dist_sq a b c d := by
  rw [ford_identity a b c d hb hd]
  have hD : (4 : ℤ) ≤ (a * d - b * c) * (a * d - b * c) := by
    nlinarith [abs_mul_abs_self (a * d - b * c), abs_nonneg (a * d - b * c)]
  have hD' : (4 : ℚ) ≤ ((a * d - b * c : ℤ) : ℚ) * ((a * d - b * c : ℤ) : ℚ) := by
    exact_mod_cast hD
  have := den_pos b d hb hd
  have : 0 < (((a * d - b * c : ℤ) : ℚ) * ((a * d - b * c : ℤ) : ℚ) - 1)
      / ((b : ℚ) * b * ((d : ℚ) * d)) := div_pos (by linarith) this
  linarith

/-- ORACLE: spectral-theory/FordCircles.v : ford_circles. The four statements bundled. -/
theorem ford_circles :
    (∀ a b c d : ℤ, 0 < b → 0 < d →
      dist_sq a b c d = radsum b d * radsum b d
        + (((a * d - b * c : ℤ) : ℚ) * ((a * d - b * c : ℤ) : ℚ) - 1)
          / ((b : ℚ) * b * ((d : ℚ) * d))) ∧
    (∀ a b c d : ℤ, 0 < b → 0 < d → (a * d - b * c = 1 ∨ a * d - b * c = -1) →
      dist_sq a b c d = radsum b d * radsum b d) ∧
    (∀ a b c d : ℤ, 0 < b → 0 < d → a * d ≠ b * c →
      radsum b d * radsum b d ≤ dist_sq a b c d) ∧
    (∀ a b c d : ℤ, 0 < b → 0 < d → 2 ≤ |a * d - b * c| →
      radsum b d * radsum b d < dist_sq a b c d) :=
  ⟨ford_identity, ford_tangent, ford_no_overlap, ford_disjoint⟩

/-- Converse of `ford_tangent` (claimed as "⟺" in the Rocq header, not proved there):
the squared centre distance equals `(r₁ + r₂)²` iff `ad - bc = ±1`. -/
theorem ford_tangent_iff (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d) :
    dist_sq a b c d = radsum b d * radsum b d ↔ a * d - b * c = 1 ∨ a * d - b * c = -1 := by
  refine ⟨fun h => ?_, ford_tangent a b c d hb hd⟩
  rw [ford_identity a b c d hb hd] at h
  have hden := (den_pos b d hb hd).ne'
  have h1 : ((a * d - b * c : ℤ) : ℚ) * ((a * d - b * c : ℤ) : ℚ) - 1 = 0 := by
    have : (((a * d - b * c : ℤ) : ℚ) * ((a * d - b * c : ℤ) : ℚ) - 1)
        / ((b : ℚ) * b * ((d : ℚ) * d)) = 0 := by linarith
    rcases div_eq_zero_iff.mp this with h | h
    · exact h
    · exact absurd h hden
  have h2 : (a * d - b * c) * (a * d - b * c) = 1 := by
    have : ((a * d - b * c : ℤ) : ℚ) * ((a * d - b * c : ℤ) : ℚ) = 1 := by linarith
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h | h
  · exact Or.inl h
  · exact Or.inr h

/-! ## The genuine Euclidean picture -/

/-- Centre `(a / b, 1 / (2 b²))` of the Ford circle at `a / b`, in the Euclidean plane. -/
noncomputable def fordCentre (a b : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((fx a b : ℚ) : ℝ), ((fr b : ℚ) : ℝ)]

/-- The Euclidean squared distance of two Ford centres is the Rocq `dist_sq` (cast to `ℝ`). -/
theorem dist_fordCentre_sq (a b c d : ℤ) :
    dist (fordCentre a b) (fordCentre c d) ^ 2 = ((dist_sq a b c d : ℚ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [fordCentre, Fin.sum_univ_two, dist_sq, Real.dist_eq, sq_abs]
  ring

private theorem radsum_real_nonneg (b d : ℤ) : (0 : ℝ) ≤ ((radsum b d : ℚ) : ℝ) := by
  have : (0 : ℚ) ≤ radsum b d := by
    unfold radsum fr
    have h1 : (0 : ℚ) ≤ (b : ℚ) * b := mul_self_nonneg _
    have h2 : (0 : ℚ) ≤ (d : ℚ) * d := mul_self_nonneg _
    positivity
  exact_mod_cast this

/-- Distinct fractions (`ad ≠ bc`, `b, d > 0`) have disjoint open Ford discs in `ℝ²`. -/
theorem ford_balls_disjoint (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d) (hne : a * d ≠ b * c) :
    Disjoint (Metric.ball (fordCentre a b) ((fr b : ℚ) : ℝ))
      (Metric.ball (fordCentre c d) ((fr d : ℚ) : ℝ)) := by
  apply Metric.ball_disjoint_ball
  have h := ford_no_overlap a b c d hb hd hne
  have h' : ((radsum b d : ℚ) : ℝ) ^ 2 ≤ dist (fordCentre a b) (fordCentre c d) ^ 2 := by
    rw [dist_fordCentre_sq, sq]; exact_mod_cast h
  have := (pow_le_pow_iff_left₀ (radsum_real_nonneg b d) dist_nonneg two_ne_zero).mp h'
  simpa [radsum] using this

/-- Farey neighbours (`ad - bc = ±1`): the Euclidean centre distance is exactly `r₁ + r₂`,
i.e. the Ford circles are externally tangent. -/
theorem ford_tangent_dist (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    dist (fordCentre a b) (fordCentre c d) = ((fr b : ℚ) : ℝ) + ((fr d : ℚ) : ℝ) := by
  have h := ford_tangent a b c d hb hd hdet
  have h' : dist (fordCentre a b) (fordCentre c d) ^ 2 = ((radsum b d : ℚ) : ℝ) ^ 2 := by
    rw [dist_fordCentre_sq, h]; push_cast; ring
  have := (sq_eq_sq₀ dist_nonneg (radsum_real_nonneg b d)).mp h'
  rw [this, radsum]; push_cast; ring

end TDLean.Spectral.FordCircles
