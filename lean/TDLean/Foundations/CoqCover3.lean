/-
  TDLean.Foundations.CoqCover3 -- the unnamed results of `00-foundations/projective_genesis.v`
  and `00-foundations/SpaceAsHom.v`.

  Honest summary. `projective_genesis.v`'s "genesis" (Part I) is a three-constructor type
  `Null | Fixed | Witness`, two inductive relations with one or three constructors, and their
  inversion lemmas; its three "axioms" are provable (the constructors). Part II is the unit
  equilateral triangle (`R/r = 2`, `√3`, `√2`, angles summing to `π`), Part III the mediant
  `3/2` of `1/1, 2/1` and `log(3/2)`. Its three Admitted results are all **true** and proved
  here: `pi_as_limit` and `pi_is_unique_closure` (the inscribed-polygon perimeter converges to
  the circumference, and to nothing else -- from `Polygon.ngon_limit`), and `x − x³/6 < sin x`
  for every `x > 0` (by monotonicity; mathlib only has `x − x³/4` on `(0, 1]`).
  `π` is of course assumed (it is mathlib's `π`, as it was Coq's `PI`); "π emerges from ∅" is a
  banner, not a theorem.

  `SpaceAsHom.v` is literal tables over `Zone`, `TowerDepth`, `PhysTheory` plus physics axioms
  about uninterpreted `Parameter`s. Its one axiom with a checkable content,
  `shared_kernel_no_unification`, is provable (the only pair of distinct theories at the same
  depth is GR/QM, whose depth has kernel size 1), so `GR_QM_cannot_unify_at_D_third` needs no
  axiom.
-/
import TDLean.Symbols.Polygon
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

namespace TDLean.Foundations.CoqCover3

open Real

/-! ## `projective_genesis.v`, Part I -/
namespace ProjectiveGenesis

inductive Genesis | Null | Fixed | Witness
  deriving DecidableEq

inductive Reflects : Genesis → Genesis → Prop
  | nullNull : Reflects .Null .Null
  | nullFixed : Reflects .Null .Fixed
  | nullWitness : Reflects .Null .Witness

def imageOfNull (g : Genesis) : Prop := Reflects .Null g ∧ g ≠ .Null

inductive Projects : Genesis → Genesis → Genesis → Prop
  | mk : Projects .Null .Fixed .Witness

/-- The three modules' `metric_origin` / `metric_unit` (all equal to `Fixed` / `Witness`). -/
def metricOrigin : Genesis := .Fixed
def metricUnit : Genesis := .Witness

/-- Part I, all three "proofs" (Distinction, Reflection, Projection): constructor
distinctness, exhaustion, and inversion of the two relations. The modules' axioms
(`distinction_generates_*`, `reflection_generates`, `projection_generates`) are provable.
ORACLE: 00-foundations/projective_genesis.v : genesis_dec fixed_and_witness_distinct null_is_unique_generator generation_is_total simultaneous_generation metric_is_nontrivial distinction_is_self_sealing observer_observed_distinct null_self_reflects reflection_is_directed witness_does_not_reflect reflection_is_total fixed_is_image witness_is_image reflection_is_self_sealing source_shadow_distinct null_is_unique_projector fixed_is_unique_source witness_is_unique_shadow projection_is_deterministic projection_is_self_sealing metrics_are_identical -/
theorem genesis_tables :
    (∀ a b : Genesis, a = b ∨ a ≠ b) ∧ Genesis.Fixed ≠ .Witness ∧
    (∀ g : Genesis, g ≠ .Null → g = .Fixed ∨ g = .Witness) ∧
    (∀ g : Genesis, g = .Null ∨ g = .Fixed ∨ g = .Witness) ∧
    ((Genesis.Null ≠ .Fixed) ↔ (Genesis.Null ≠ .Witness)) ∧ metricOrigin ≠ metricUnit ∧
    (Genesis.Fixed ≠ .Witness → Genesis.Null ≠ .Fixed → Genesis.Null ≠ .Witness →
      ∃ a b c : Genesis, a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧
    Reflects .Null .Null ∧ (∀ g, ¬ Reflects .Fixed g) ∧ (∀ g, ¬ Reflects .Witness g) ∧
    (∀ g, Reflects .Null g) ∧ imageOfNull .Fixed ∧ imageOfNull .Witness ∧
    ((∃ g, imageOfNull g) → ∃ a b, a ≠ b ∧ imageOfNull a ∧ imageOfNull b) ∧
    (∀ a b c, Projects a b c → a = .Null) ∧ (∀ a b c, Projects a b c → b = .Fixed) ∧
    (∀ a b c, Projects a b c → c = .Witness) ∧
    (∀ b c b' c', Projects .Null b c → Projects .Null b' c' → b = b' ∧ c = c') ∧
    (Projects .Null .Fixed .Witness → Genesis.Fixed ≠ .Witness →
      ∃ s t : Genesis, s ≠ t ∧ s ≠ .Null ∧ t ≠ .Null) := by
  have hF : imageOfNull .Fixed := ⟨.nullFixed, by decide⟩
  have hW : imageOfNull .Witness := ⟨.nullWitness, by decide⟩
  refine ⟨fun a b => (decEq a b).em, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF, hW, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · decide
  · intro g hg; cases g <;> simp_all
  · intro g; cases g <;> simp
  · exact ⟨fun _ => by decide, fun _ => by decide⟩
  · decide
  · intro h1 h2 h3; exact ⟨.Null, .Fixed, .Witness, h2, h1, h3⟩
  · exact .nullNull
  · intro g h; nomatch h
  · intro g h; nomatch h
  · intro g; cases g
    exacts [.nullNull, .nullFixed, .nullWitness]
  · intro _; exact ⟨.Fixed, .Witness, by decide, hF, hW⟩
  · intro _ _ _ h; cases h; rfl
  · intro _ _ _ h; cases h; rfl
  · intro _ _ _ h; cases h; rfl
  · intro _ _ _ _ h h'; cases h; cases h'; exact ⟨rfl, rfl⟩
  · intro _ _; exact ⟨.Fixed, .Witness, by decide, by decide, by decide⟩

end ProjectiveGenesis

/-! ## `projective_genesis.v`, Parts II–III -/
namespace ProjectiveGeometry

def unit : ℝ := 1
def P1x : ℝ := 0
def P1y : ℝ := 0
def P2x : ℝ := 1
def P2y : ℝ := 0
noncomputable def P3x : ℝ := 1 / 2
noncomputable def P3y : ℝ := √3 / 2
def distSq (x1 y1 x2 y2 : ℝ) : ℝ := (x2 - x1) ^ 2 + (y2 - y1) ^ 2
noncomputable def Mx : ℝ := (P1x + P2x) / 2
noncomputable def My : ℝ := (P1y + P2y) / 2
noncomputable def height : ℝ := P3y - My
noncomputable def diagonal : ℝ := √2
noncomputable def angle60 : ℝ := π / 3
noncomputable def Rcirc : ℝ := √3 / 3
noncomputable def rIn : ℝ := √3 / 6
noncomputable def ngonPerimeter (n : ℕ) (rad : ℝ) : ℝ := 2 * n * rad * sin (π / n)
noncomputable def circumference : ℝ := 2 * π * Rcirc

theorem sqrt3_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem sqrt3_pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)

/-- The unit equilateral triangle and its circles.
ORACLE: 00-foundations/projective_genesis.v : unit_positive unit_nonzero side_P1_P2 side_P1_P3 side_P2_P3 equilateral_triangle midpoint_is_half height_is_sqrt3_over2 diagonal_squared sum_of_angles R_circum_positive r_in_positive circumradius_twice_inradius first_witness_returns -/
theorem triangle_facts :
    unit > 0 ∧ unit ≠ 0 ∧ distSq P1x P1y P2x P2y = 1 ∧ distSq P1x P1y P3x P3y = 1 ∧
    distSq P2x P2y P3x P3y = 1 ∧ (Mx = 1 / 2 ∧ My = 0) ∧ height = √3 / 2 ∧ diagonal ^ 2 = 2 ∧
    angle60 + angle60 + angle60 = π ∧ Rcirc > 0 ∧ rIn > 0 ∧ Rcirc / rIn = 2 ∧
    Rcirc / rIn = unit * 2 := by
  have h3 := sqrt3_sq
  have hp := sqrt3_pos
  have hq : Rcirc / rIn = 2 := by unfold Rcirc rIn; field_simp; ring
  refine ⟨by norm_num [unit], by norm_num [unit], by norm_num [distSq, P1x, P1y, P2x, P2y],
    ?_, ?_, ⟨by norm_num [Mx, P1x, P2x], by norm_num [My, P1y, P2y]⟩,
    by simp [height, My, P1y, P2y, P3y], by simp [diagonal], by unfold angle60; ring,
    by unfold Rcirc; positivity, by unfold rIn; positivity, hq, by rw [hq]; norm_num [unit]⟩
  · unfold distSq P1x P1y P3x P3y; linear_combination h3 / 4
  · unfold distSq P2x P2y P3x P3y; linear_combination h3 / 4

/-- `pi_as_limit` (Admitted in Rocq): the inscribed `n`-gon's perimeter tends to the
circumference. From `Symbols.Polygon.ngon_limit`.
ORACLE: 00-foundations/projective_genesis.v : pi_as_limit -/
theorem pi_as_limit (ε : ℝ) (hε : ε > 0) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |ngonPerimeter n Rcirc - circumference| < ε := by
  have hR : 0 < Rcirc := triangle_facts.2.2.2.2.2.2.2.2.2.1
  obtain ⟨N, hN⟩ := TDLean.Symbols.Polygon.ngon_limit (ε / (2 * Rcirc)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have e : ngonPerimeter n Rcirc - circumference = (2 * Rcirc) * (n * sin (π / n) - π) := by
    unfold ngonPerimeter circumference; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Rcirc)]
  calc 2 * Rcirc * |n * sin (π / n) - π| < 2 * Rcirc * (ε / (2 * Rcirc)) :=
        mul_lt_mul_of_pos_left h (by positivity)
    _ = ε := by field_simp

/-- `pi_is_unique_closure` (Admitted in Rocq): limits are unique.
ORACLE: 00-foundations/projective_genesis.v : pi_is_unique_closure -/
theorem pi_is_unique_closure (c : ℝ)
    (h : ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |ngonPerimeter n Rcirc - 2 * c * Rcirc| < ε) :
    c = π := by
  have hR : 0 < Rcirc := triangle_facts.2.2.2.2.2.2.2.2.2.1
  by_contra hne
  have hne' : 2 * c * Rcirc - circumference ≠ 0 := fun e => hne (by
    have : c * (2 * Rcirc) = π * (2 * Rcirc) := by unfold circumference at e; linarith
    exact mul_right_cancel₀ (by positivity) this)
  have hd := abs_pos.2 hne'
  obtain ⟨N1, h1⟩ := h _ (half_pos hd)
  obtain ⟨N2, h2⟩ := pi_as_limit _ (half_pos hd)
  have a1 := h1 (max N1 N2) (le_max_left _ _)
  have a2 := h2 (max N1 N2) (le_max_right _ _)
  have t := abs_sub_le (2 * c * Rcirc) (ngonPerimeter (max N1 N2) Rcirc) circumference
  rw [abs_sub_comm (2 * c * Rcirc) (ngonPerimeter (max N1 N2) Rcirc)] at t
  linarith

/-- ORACLE: 00-foundations/projective_genesis.v : system_closure -/
theorem system_closure :
    unit > 0 ∧ distSq P1x P1y P2x P2y = 1 ∧ distSq P1x P1y P3x P3y = 1 ∧
    distSq P2x P2y P3x P3y = 1 ∧ Mx = 1 / 2 ∧ angle60 + angle60 + angle60 = π ∧
    diagonal ^ 2 = 2 ∧ Rcirc / rIn = 2 ∧
    (∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |ngonPerimeter n Rcirc - circumference| < ε) := by
  obtain ⟨h1, -, h3, h4, h5, ⟨h6, -⟩, -, h8, h9, -, -, h12, -⟩ := triangle_facts
  exact ⟨h1, h3, h4, h5, h6, h9, h8, h12, pi_as_limit⟩

def mediant (f g : ℕ × ℕ) : ℕ × ℕ := (f.1 + g.1, f.2 + g.2)
def fareyFixed : ℕ × ℕ := (1, 1)
def fareyWitness : ℕ × ℕ := (2, 1)
def fareyFirstMediant : ℕ × ℕ := mediant fareyFixed fareyWitness
noncomputable def logUnit : ℝ := Real.log (3 / 2)
def sbOrder (level : ℕ) : ℕ := 2 ^ (level + 1)
noncomputable def oddFactorialStep (k : ℕ) : ℝ := Real.log ((2 * k) * (2 * k + 1) : ℕ) / logUnit

theorem logUnit_pos : logUnit > 0 := Real.log_pos (by norm_num)

theorem sb_order_unbounded (M : ℕ) : ∃ k, M < sbOrder k := ⟨M, by
  unfold sbOrder
  induction M with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega⟩

/-- Farey mediant, `log(3/2)`, Stern–Brocot orders.
ORACLE: 00-foundations/projective_genesis.v : first_mediant_is_3_2 mediant_between_seeds log_unit_positive diagonal_metric_additive sb_doubling sb_order_unbounded exp_log_unit_is_mediant odd_factorial_step_positive odd_steps_increasing -/
theorem farey_facts :
    fareyFirstMediant = (3, 2) ∧ ((1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2) ∧ logUnit > 0 ∧
    (∀ n : ℕ, (n : ℝ) * logUnit = Real.log ((3 / 2) ^ n)) ∧
    (∀ k, sbOrder (k + 1) = 2 * sbOrder k) ∧ (∀ M, ∃ k, M < sbOrder k) ∧
    Real.exp logUnit = 3 / 2 ∧
    (∀ k : ℕ, k ≥ 1 → oddFactorialStep k > 0) ∧
    (∀ k : ℕ, k ≥ 1 → oddFactorialStep k < oddFactorialStep (k + 1)) := by
  refine ⟨rfl, by norm_num, logUnit_pos, fun n => by rw [Real.log_pow]; rfl,
    fun k => by unfold sbOrder; ring, sb_order_unbounded,
    Real.exp_log (by norm_num), fun k hk => ?_, fun k hk => ?_⟩
  · unfold oddFactorialStep
    refine div_pos (Real.log_pos ?_) logUnit_pos
    have : 2 ≤ (2 * k) * (2 * k + 1) := by nlinarith
    exact_mod_cast (show 1 < (2 * k) * (2 * k + 1) by omega)
  · unfold oddFactorialStep
    refine div_lt_div_of_pos_right (Real.log_lt_log ?_ ?_) logUnit_pos
    · exact_mod_cast (show 0 < (2 * k) * (2 * k + 1) by positivity)
    · exact_mod_cast (show (2 * k) * (2 * k + 1) < (2 * (k + 1)) * (2 * (k + 1) + 1) by nlinarith)

/-- `sin x < x` for `x > 0` (mathlib `Real.sin_lt`).
ORACLE: 00-foundations/projective_genesis.v : sin_upper -/
theorem sin_upper (x : ℝ) (hx : 0 < x) : sin x < x := Real.sin_lt hx

/-- `x − x³/6 < sin x` for every `x > 0` (Admitted twice in Rocq): `sin y − y + y³/6` has
derivative `cos y − 1 + y²/2 > 0` for `y ≠ 0`.
ORACLE: 00-foundations/projective_genesis.v : sin_taylor_lower sin_taylor_lower_closed -/
theorem sin_taylor_lower (x : ℝ) (hx : 0 < x) : x - x ^ 3 / 6 < sin x := by
  let f : ℝ → ℝ := fun y => sin y - y + y ^ 3 / 6
  have hd : ∀ y, HasDerivAt f (cos y - 1 + y ^ 2 / 2) y := fun y => by
    have := ((hasDerivAt_sin y).sub (hasDerivAt_id y)).add ((hasDerivAt_pow 3 y).div_const 6)
    convert this using 1
    simp; ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hd y).deriv]
      have := one_sub_sq_div_two_lt_cos (ne_of_gt (show (0 : ℝ) < y from hy))
      linarith
  have := hmono (Set.left_mem_Ici) (Set.mem_Ici.2 hx.le) hx
  simp only [f, sin_zero] at this
  linarith

/-- ORACLE: 00-foundations/projective_genesis.v : alternating_remainder_sin -/
theorem alternating_remainder_sin (x : ℝ) (hx : 0 < x) : x - x ^ 3 / 6 < sin x ∧ sin x < x :=
  ⟨sin_taylor_lower x hx, sin_upper x hx⟩

/-- The squeeze `π − π³/(6n²) < n sin(π/n) < π`.
ORACLE: 00-foundations/projective_genesis.v : ngon_upper_bound ngon_lower_bound -/
theorem ngon_bounds (n : ℕ) (hn : n ≥ 1) :
    (n : ℝ) * sin (π / n) < π ∧ π - π ^ 3 / (6 * (n : ℝ) ^ 2) < n * sin (π / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 < π / n := div_pos pi_pos hn'
  constructor
  · calc (n : ℝ) * sin (π / n) < n * (π / n) := mul_lt_mul_of_pos_left (sin_upper _ hx) hn'
      _ = π := by field_simp
  · calc π - π ^ 3 / (6 * (n : ℝ) ^ 2) = n * (π / n - (π / n) ^ 3 / 6) := by field_simp <;> ring
      _ < n * sin (π / n) := mul_lt_mul_of_pos_left (sin_taylor_lower _ hx) hn'

/-- ORACLE: 00-foundations/projective_genesis.v : farey_diagonal_indexes_pi -/
theorem farey_diagonal_indexes_pi :
    fareyFixed = (1, 1) ∧ fareyWitness = (2, 1) ∧ fareyFirstMediant = (3, 2) ∧ logUnit > 0 ∧
    (∀ M, ∃ k, M < sbOrder k) ∧
    (∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |n * sin (π / n) - π| < ε) :=
  ⟨rfl, rfl, rfl, logUnit_pos, sb_order_unbounded, TDLean.Symbols.Polygon.ngon_limit⟩

/-- ORACLE: 00-foundations/projective_genesis.v : projective_genesis_complete -/
theorem projective_genesis_complete :
    ProjectiveGenesis.Genesis.Fixed ≠ .Witness ∧ unit > 0 ∧ distSq P1x P1y P2x P2y = 1 ∧
    Rcirc / rIn = 2 ∧ logUnit > 0 ∧ fareyFirstMediant = (3, 2) ∧
    (∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |n * sin (π / n) - π| < ε) :=
  ⟨by decide, triangle_facts.1, triangle_facts.2.2.1, triangle_facts.2.2.2.2.2.2.2.2.2.2.2.1,
    logUnit_pos, rfl, TDLean.Symbols.Polygon.ngon_limit⟩

/-- ORACLE: 00-foundations/projective_genesis.v : taylor_farey_correspondence -/
theorem taylor_farey_correspondence :
    Real.exp logUnit = 3 / 2 ∧ (∀ x : ℝ, 0 < x → x - x ^ 3 / 6 < sin x) ∧
    (∀ x : ℝ, 0 < x → sin x < x) ∧
    (∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |n * sin (π / n) - π| < ε) :=
  ⟨Real.exp_log (by norm_num), sin_taylor_lower, sin_upper, TDLean.Symbols.Polygon.ngon_limit⟩

/-- ORACLE: 00-foundations/projective_genesis.v : projective_genesis_final -/
theorem projective_genesis_final :
    ProjectiveGenesis.Genesis.Fixed ≠ .Witness ∧ unit > 0 ∧ Rcirc / rIn = 2 ∧
    fareyFirstMediant = (3, 2) ∧ logUnit > 0 ∧ Real.exp logUnit = 3 / 2 ∧
    (∀ x : ℝ, 0 < x → x - x ^ 3 / 6 < sin x) ∧
    (∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |n * sin (π / n) - π| < ε) :=
  ⟨by decide, triangle_facts.1, triangle_facts.2.2.2.2.2.2.2.2.2.2.2.1, rfl, logUnit_pos,
    Real.exp_log (by norm_num), sin_taylor_lower, TDLean.Symbols.Polygon.ngon_limit⟩

end ProjectiveGeometry

/-! ## `SpaceAsHom.v` -/
namespace SpaceAsHom

inductive Zone | Cause | Observer | Effect
  deriving DecidableEq
inductive Depth | one | half | third | zero
  deriving DecidableEq

def kernelSize : Depth → ℕ | .one => 1 | .half => 1 | .third => 1 | .zero => 0

inductive Sig | Spacelike | Timelike
  deriving DecidableEq

def minkowskiSig : ℕ → Sig | 0 => .Timelike | _ + 1 => .Spacelike
def sigZone : Sig → Zone | .Timelike => .Observer | .Spacelike => .Effect

inductive PhysTheory | Newtonian | SpecialR | GeneralR | Quantum | Unified
  deriving DecidableEq

def physDepth : PhysTheory → Depth
  | .Newtonian => .one | .SpecialR => .half | .GeneralR => .third | .Quantum => .third
  | .Unified => .zero

structure BlackHole where
  interior : Zone
  exterior : Zone
  horizon : Zone
  singDepth : Depth

def standardBH : BlackHole := ⟨.Cause, .Effect, .Observer, .zero⟩
def classicalBHKernel : ℕ := 0
def quantumBHKernel : ℕ := 1
def physPnp (t : PhysTheory) : ℕ := match kernelSize (physDepth t) with | 0 => 1 | _ + 1 => 0

/-- The literal tables of the file.
ORACLE: 00-foundations/SpaceAsHom.v : zones_disjoint fixed_point_empty_kernel all_others_nonempty time_is_observer_zone space_is_effect_zone minus_sign_is_zone_boundary GR_QM_same_depth GR_kernel_one unified_kernel_zero one_step_to_unification horizon_is_observer interior_is_cause singularity_is_vanishing_point bh_zones_distinct hawking_is_kernel_leaking sig_forced_by_light unified_at_vanishing_point others_below_vanishing kernels_collapse_at_unified -/
theorem space_tables :
    (Zone.Cause ≠ .Observer ∧ Zone.Cause ≠ .Effect ∧ Zone.Observer ≠ .Effect) ∧
    kernelSize .zero = 0 ∧ (kernelSize .one = 1 ∧ kernelSize .half = 1 ∧ kernelSize .third = 1) ∧
    sigZone (minkowskiSig 0) = .Observer ∧ (∀ n, sigZone (minkowskiSig (n + 1)) = .Effect) ∧
    (sigZone (minkowskiSig 0) = .Observer ∧ sigZone (minkowskiSig 1) = .Effect ∧
      minkowskiSig 0 ≠ minkowskiSig 1) ∧
    physDepth .GeneralR = physDepth .Quantum ∧ kernelSize (physDepth .GeneralR) = 1 ∧
    kernelSize (physDepth .Unified) = 0 ∧
    kernelSize (physDepth .GeneralR) - kernelSize (physDepth .Unified) = 1 ∧
    standardBH.horizon = .Observer ∧ standardBH.interior = .Cause ∧
    kernelSize standardBH.singDepth = 0 ∧
    (standardBH.interior ≠ standardBH.horizon ∧ standardBH.horizon ≠ standardBH.exterior) ∧
    (classicalBHKernel = 0 ∧ quantumBHKernel = 1 ∧ quantumBHKernel - classicalBHKernel = 1) ∧
    physPnp .Unified = 1 ∧
    (physPnp .Newtonian = 0 ∧ physPnp .SpecialR = 0 ∧ physPnp .GeneralR = 0 ∧
      physPnp .Quantum = 0) ∧
    (kernelSize (physDepth .Newtonian) > kernelSize (physDepth .Unified) ∧
      kernelSize (physDepth .SpecialR) > kernelSize (physDepth .Unified) ∧
      kernelSize (physDepth .GeneralR) > kernelSize (physDepth .Unified) ∧
      kernelSize (physDepth .Quantum) > kernelSize (physDepth .Unified)) :=
  ⟨by decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl, ⟨rfl, rfl, by decide⟩, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, by decide, ⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, by decide⟩

/-- The file's axiom `shared_kernel_no_unification` is a theorem: the only distinct theories
at a common depth are GR and QM, at a depth of kernel size 1.
ORACLE: 00-foundations/SpaceAsHom.v : shared_kernel_no_unification -/
theorem shared_kernel_no_unification (t1 t2 : PhysTheory) (h : physDepth t1 = physDepth t2)
    (hne : t1 ≠ t2) :
    ¬ ∃ t3, physDepth t3 = physDepth t1 ∧ kernelSize (physDepth t3) = 0 := by
  rintro ⟨t3, h3, h0⟩
  cases t1 <;> cases t2 <;> cases t3 <;> simp_all [physDepth, kernelSize]

/-- Proved by evaluation; the Rocq proof goes through the axiom.
ORACLE: 00-foundations/SpaceAsHom.v : GR_QM_cannot_unify_at_D_third -/
theorem GR_QM_cannot_unify_at_D_third :
    ¬ ∃ t3, physDepth t3 = .third ∧ kernelSize (physDepth t3) = 0 := by
  rintro ⟨t3, h3, h0⟩; rw [h3] at h0; exact absurd h0 (by decide)

end SpaceAsHom

end TDLean.Foundations.CoqCover3
