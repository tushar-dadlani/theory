/-
  TDLean.Spectral.XMomentMajorant

  ORACLE: spectral-theory/XMomentMajorant.v

  WHAT IS PROVED. All 9 Rocq results and the definition `Cm`. Majorants for the family
  `w^i e^{−w}` (`w = πk²u`, `k = n + 1`, `0 ≤ i ≤ 4`):
  * `wpow_half_gen`: `w^i e^{−w/2} ≤ (2i)^i` (`i ≥ 1`, `w ≥ 0`), from `v e^{−v} ≤ 1` at
    `v = w/(2i)`; `wpow_half`: `≤ Cm i = 1, 2, 16, 216, 4096` for `i = 0, …, 4`;
  * `mterm_geo_bound` (M-test input): `(πk²u)^i e^{−πk²u} ≤ Cm i · (e^{−π/4})ⁿ` for `u ≥ 1/2`;
  * `joint_shift`, `exp_quad_lb` (`1 + x + x²/4 ≤ eˣ`), `joint_shift_slack`
    (`bx − a(eˣ − 1) ≤ s` once `(b − a)² ≤ as`), and the joint bound with the `e^{x/4}` weight
    `(aeˣ)^i e^{−aeˣ} e^{x/4} ≤ a^i e^{−a} e^s` (`mterm_joint_at0`, slack-free form
    `mterm_joint_at0_clean` when `i + 1/4 ≤ a`).

  BEYOND ROCQ.
  * `summable_mterm`: the M-test conclusion, `Σₙ (πk²u)^i e^{−πk²u}` converges (`u ≥ 1/2`).
  * `exp_quad_lb_of_ge`: `1 + x + x²/4 ≤ eˣ` holds for all `x ≥ −2` (not only `x ≥ 0`).
  * The numerical claims of the comments, at `a = π`: the clean case covers `i ≤ 2`
    (`clean_two`) and fails at `i = 3` (`clean_fails_three`: `π < 3 + 1/4`); the slacks
    `s = 1/100` at `i = 3` and `s = 1/2` at `i = 4` are admissible (`slack_three`,
    `slack_four`).

  FINDINGS. All true as stated, none vacuous. The Stirling-number description of the
  polynomials `P0 … P4` is commentary, not a Rocq statement. The hypothesis `0 ≤ w` of
  `wpow_half_gen` is needed (`w = −10`, `i = 2` fails); `1 ≤ i` is not (`i = 0` reads `≤ 1`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ExpEnclosure
import TDLean.Spectral.ThetaTailBounds
import TDLean.Spectral.CertifiedPi
import TDLean.Spectral.ThetaDerivMajorant

namespace TDLean.Spectral.XMomentMajorant

open Real Filter Topology

/-- ORACLE: spectral-theory/XMomentMajorant.v : Cm.
`(2i)^i` for `i ≤ 4` (`1, 2, 16, 216, 4096`), `4096` beyond. -/
def Cm : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 16
  | 3 => 216
  | _ => 4096

/-- ORACLE: spectral-theory/XMomentMajorant.v : Cm_pos. -/
theorem Cm_pos (i : ℕ) : 0 < Cm i := by
  unfold Cm; split <;> norm_num

/-- ORACLE: spectral-theory/XMomentMajorant.v : wpow_half_gen.
`w^i e^{−w/2} ≤ (2i)^i` for `i ≥ 1`, `w ≥ 0`. -/
theorem wpow_half_gen (i : ℕ) (w : ℝ) (hi : 1 ≤ i) (hw : 0 ≤ w) :
    w ^ i * Real.exp (-(w / 2)) ≤ (2 * (i : ℝ)) ^ i := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  set v := w / (2 * (i : ℝ)) with hv_def
  have hv : 0 ≤ v := by positivity
  have h1 : v * Real.exp (-v) ≤ 1 := ThetaDerivMajorant.v_exp_neg_v v hv
  have h0 : 0 ≤ v * Real.exp (-v) := mul_nonneg hv (Real.exp_pos _).le
  have hpow : (v * Real.exp (-v)) ^ i ≤ 1 := pow_le_one₀ h0 h1
  have hw_eq : w = 2 * (i : ℝ) * v := by rw [hv_def]; field_simp
  have hexp : Real.exp (-v) ^ i = Real.exp (-(w / 2)) := by
    rw [← Real.exp_nat_mul, hw_eq]; congr 1; ring
  have key : w ^ i * Real.exp (-(w / 2)) = (2 * (i : ℝ)) ^ i * (v * Real.exp (-v)) ^ i := by
    rw [mul_pow v, hexp, ← mul_assoc, ← mul_pow, ← hw_eq]
  rw [key]
  have hc : 0 < (2 * (i : ℝ)) ^ i := by positivity
  nlinarith

/-- ORACLE: spectral-theory/XMomentMajorant.v : wpow_half.
`w^i e^{−w/2} ≤ Cm i` for `i ≤ 4`, `w ≥ 0`. -/
theorem wpow_half (i : ℕ) (w : ℝ) (hi : i ≤ 4) (hw : 0 ≤ w) :
    w ^ i * Real.exp (-(w / 2)) ≤ Cm i := by
  interval_cases i
  · simp only [pow_zero, one_mul, Cm]
    exact Real.exp_le_one_iff.2 (by linarith)
  all_goals
    refine (wpow_half_gen _ w (by norm_num) hw).trans (le_of_eq ?_)
    norm_num [Cm]

/-- ORACLE: spectral-theory/XMomentMajorant.v : mterm_geo_bound.
`(πk²u)^i e^{−πk²u} ≤ Cm i · (e^{−π/4})ⁿ` (`k = n + 1`, `i ≤ 4`, `u ≥ 1/2`). -/
theorem mterm_geo_bound (i : ℕ) (u : ℝ) (n : ℕ) (hi : i ≤ 4) (hu : 2⁻¹ ≤ u) :
    (π * ((n + 1 : ℕ) : ℝ) ^ 2 * u) ^ i * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * u))
      ≤ Cm i * Real.exp (-(π / 4)) ^ n := by
  have hpi := Real.pi_pos
  set w := π * ((n + 1 : ℕ) : ℝ) ^ 2 * u with hw_def
  have hu0 : (0 : ℝ) < u := by linarith
  have hw : 0 ≤ w := by rw [hw_def]; positivity
  have hsplit : Real.exp (-w) = Real.exp (-(w / 2)) * Real.exp (-(w / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hpoly := wpow_half i w hi hw
  have hgeo : Real.exp (-(w / 2)) ≤ Real.exp (-(π / 4)) ^ n :=
    ThetaDerivMajorant.exp_half_geo u n hu
  have he : 0 < Real.exp (-(w / 2)) := Real.exp_pos _
  rw [hsplit, ← mul_assoc]
  calc w ^ i * Real.exp (-(w / 2)) * Real.exp (-(w / 2))
      ≤ Cm i * Real.exp (-(w / 2)) := mul_le_mul_of_nonneg_right hpoly he.le
    _ ≤ Cm i * Real.exp (-(π / 4)) ^ n := mul_le_mul_of_nonneg_left hgeo (Cm_pos i).le

/-- Beyond Rocq: the M-test conclusion. `Σₙ (πk²u)^i e^{−πk²u}` converges for `u ≥ 1/2`. -/
theorem summable_mterm (i : ℕ) (u : ℝ) (hi : i ≤ 4) (hu : 2⁻¹ ≤ u) :
    Summable fun n : ℕ =>
      (π * ((n + 1 : ℕ) : ℝ) ^ 2 * u) ^ i * Real.exp (-(π * ((n + 1 : ℕ) : ℝ) ^ 2 * u)) := by
  have hq := (summable_geometric_of_lt_one (Real.exp_pos _).le
    ThetaDerivMajorant.dtheta_ratio_lt1).mul_left (Cm i)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => mterm_geo_bound i u n hi hu) hq
  have : (0 : ℝ) < u := by linarith
  positivity

/-- ORACLE: spectral-theory/XMomentMajorant.v : joint_shift.
`bx ≤ a(eˣ − 1)` for `x ≥ 0`, `0 ≤ b ≤ a`. -/
theorem joint_shift (a b x : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b) (hba : b ≤ a) :
    b * x ≤ a * (Real.exp x - 1) := by
  have hex := Real.add_one_le_exp x
  nlinarith

/-- Beyond Rocq: `1 + x + x²/4 ≤ eˣ` for every `x ≥ −2`. -/
theorem exp_quad_lb_of_ge (x : ℝ) (hx : -2 ≤ x) : 1 + x + x ^ 2 / 4 ≤ Real.exp x := by
  have hh := Real.add_one_le_exp (x / 2)
  have hp : 0 ≤ x / 2 + 1 := by linarith
  have hsq : (x / 2 + 1) ^ 2 ≤ Real.exp (x / 2) ^ 2 := pow_le_pow_left₀ hp hh 2
  rw [← Real.exp_nat_mul] at hsq
  rw [show ((2 : ℕ) : ℝ) * (x / 2) = x by push_cast; ring] at hsq
  nlinarith

/-- ORACLE: spectral-theory/XMomentMajorant.v : exp_quad_lb. `1 + x + x²/4 ≤ eˣ`, `x ≥ 0`. -/
theorem exp_quad_lb (x : ℝ) (hx : 0 ≤ x) : 1 + x + x ^ 2 / 4 ≤ Real.exp x :=
  exp_quad_lb_of_ge x (by linarith)

/-- ORACLE: spectral-theory/XMomentMajorant.v : joint_shift_slack.
`bx − a(eˣ − 1) ≤ s` for `a > 0`, `x, s ≥ 0`, `(b − a)² ≤ as`. -/
theorem joint_shift_slack (a b s x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (_hs : 0 ≤ s)
    (hbas : (b - a) ^ 2 ≤ a * s) : b * x - a * (Real.exp x - 1) ≤ s := by
  have hex := exp_quad_lb x hx
  have hsq : 0 ≤ (a * x - 2 * (b - a)) ^ 2 := sq_nonneg _
  have hdiv : b * x - a * (x + x ^ 2 / 4) ≤ s := by
    have hkey : (b * x - a * (x + x ^ 2 / 4)) * (4 * a)
        = 4 * (b - a) ^ 2 - (a * x - 2 * (b - a)) ^ 2 := by ring
    have h4 : (b * x - a * (x + x ^ 2 / 4)) * (4 * a) ≤ s * (4 * a) := by nlinarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  nlinarith

/-- `(aeˣ)^i e^{−aeˣ} e^{x/4} = a^i · exp((i + 1/4)x − aeˣ)`. -/
theorem mterm_collect (i : ℕ) (a x : ℝ) :
    (a * Real.exp x) ^ i * Real.exp (-(a * Real.exp x)) * Real.exp (4⁻¹ * x)
      = a ^ i * Real.exp (((i : ℝ) + 4⁻¹) * x - a * Real.exp x) := by
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- ORACLE: spectral-theory/XMomentMajorant.v : mterm_joint_at0.
`(aeˣ)^i e^{−aeˣ} e^{x/4} ≤ a^i e^{−a} e^s` for `x ≥ 0`, `a > 0`, `s ≥ 0`,
`(i + 1/4 − a)² ≤ as`. -/
theorem mterm_joint_at0 (i : ℕ) (a s x : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hs : 0 ≤ s)
    (hslack : ((i : ℝ) + 4⁻¹ - a) ^ 2 ≤ a * s) :
    (a * Real.exp x) ^ i * Real.exp (-(a * Real.exp x)) * Real.exp (4⁻¹ * x)
      ≤ a ^ i * Real.exp (-a) * Real.exp s := by
  rw [mterm_collect, mul_assoc, ← Real.exp_add]
  have H := joint_shift_slack a ((i : ℝ) + 4⁻¹) s x ha hx hs hslack
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

/-- ORACLE: spectral-theory/XMomentMajorant.v : mterm_joint_at0_clean.
`(aeˣ)^i e^{−aeˣ} e^{x/4} ≤ a^i e^{−a}` once `i + 1/4 ≤ a`. -/
theorem mterm_joint_at0_clean (i : ℕ) (a x : ℝ) (hx : 0 ≤ x) (ha : 0 < a)
    (hle : (i : ℝ) + 4⁻¹ ≤ a) :
    (a * Real.exp x) ^ i * Real.exp (-(a * Real.exp x)) * Real.exp (4⁻¹ * x)
      ≤ a ^ i * Real.exp (-a) := by
  rw [mterm_collect]
  have H := joint_shift a ((i : ℝ) + 4⁻¹) x hx (by positivity) hle
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

/-! ## Beyond Rocq: the comments' numerics at `a = π` -/

/-- The clean case covers `i = 2` at `a = π`: `2 + 1/4 ≤ π`. -/
theorem clean_two : (2 : ℝ) + 4⁻¹ ≤ π := by linarith [Real.pi_gt_d2]

/-- …and fails at `i = 3`: `π < 3 + 1/4`. -/
theorem clean_fails_three : π < (3 : ℝ) + 4⁻¹ := by linarith [Real.pi_lt_d2]

/-- The slack `s = 1/100` is admissible at `i = 3`, `a = π`. -/
theorem slack_three : ((3 : ℝ) + 4⁻¹ - π) ^ 2 ≤ π * (1 / 100) := by
  nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]

/-- The slack `s = 1/2` is admissible at `i = 4`, `a = π`. -/
theorem slack_four : ((4 : ℝ) + 4⁻¹ - π) ^ 2 ≤ π * (1 / 2) := by
  nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]

end TDLean.Spectral.XMomentMajorant
