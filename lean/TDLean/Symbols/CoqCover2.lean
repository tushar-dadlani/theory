/-
  TDLean.Symbols.CoqCover2 -- the unnamed results of `01-symbol-point/` over the reals:
  `OriginPassage.v`, `UnitProperties.v`, `VanishingPoint.v`, `VanishingFixedIso.v`.

  * `OriginPassage.v` posits `Parameter tower_coord` with four axioms (in `[0,1]`, starts at
    the system's coordinate, non-increasing, tends to `0`). Here they are the fields of a
    structure `TowerCoord`, every theorem is proved for an arbitrary one, and
    `TowerCoord.trivial` shows the axioms are realisable (coordinate, then `0` forever).
    So the file is consistent, and says nothing about formal systems: the tower ignores
    the kernel and domain entirely.
  * `UnitProperties.v`: "unit property A" holds for *every* system (excluded middle:
    `unitA_every_system`), so the seven Millennium "unit property" theorems carry no
    information about the problems; the Parameters and the `*_unit_question` axioms
    (instances of excluded middle) are not needed. The YM "involution" is the identity, so
    "unit property B" for YM holds at every coordinate. The coordinate facts are literal
    arithmetic (`φ − 1`, `0.178`, …); `hodge_coord_is_fixed` (an Axiom there) is proved.
  * `VanishingPoint.v`, `VanishingFixedIso.v`: `(0,1]` vs `[0,1]` and a `Partial` type;
    almost everything is definitional. `full_circle`'s three hypotheses are unused.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TDLean.Symbols.CoqCover2

/-! ### `OriginPassage.v` -/

/-- `OriginPassage.v : godel_involution`. -/
def invol (s : ℝ) : ℝ := 1 - s

/-- `OriginPassage.v : FormalSystemG`. -/
structure FormalSystemG where
  g_coord : ℝ
  g_in_01 : 0 ≤ g_coord ∧ g_coord ≤ 1
  g_kernel : ℕ → Prop
  g_domain : ℕ → Prop

/-- `OriginPassage.v`'s `Parameter tower_coord` with its four axioms
  (`tower_in_01`, `tower_starts`, `tower_decreases`, `tower_limit_is_origin`). -/
structure TowerCoord where
  tc : FormalSystemG → ℕ → ℝ
  tower_in_01 : ∀ F n, 0 ≤ tc F n ∧ tc F n ≤ 1
  tower_starts : ∀ F, tc F 0 = F.g_coord
  tower_decreases : ∀ F n, tc F (n + 1) ≤ tc F n
  tower_limit_is_origin : ∀ F (eps : ℝ), eps > 0 → ∃ N : ℕ, ∀ n, n ≥ N → tc F n < eps

/-- The axioms of `OriginPassage.v` are realisable: start at the coordinate, then `0`. -/
def TowerCoord.trivial : TowerCoord where
  tc F n := if n = 0 then F.g_coord else 0
  tower_in_01 F n := by
    by_cases h : n = 0
    · simp only [h, if_true]; exact F.g_in_01
    · simp only [h, if_false]; norm_num
  tower_starts _ := rfl
  tower_decreases F n := by
    by_cases h : n = 0
    · simp only [h, if_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      exact F.g_in_01.1
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, h]; rfl
  tower_limit_is_origin _ eps he := ⟨1, fun n hn => by
    simp only [show n ≠ 0 by omega, if_false]; exact he⟩

/-- `OriginPassage.v : path_passes_through`. -/
def PassesThrough (P : ℕ → ℝ) (target : ℝ) : Prop :=
  ∀ eps : ℝ, eps > 0 → ∃ n : ℕ, |P n - target| < eps

/-- The results of `OriginPassage.v`, for every realisation of its axioms.
  ORACLE: 01-symbol-point/OriginPassage.v : endpoints_are_dual involution_is_involutive every_system_in_01 tower_starts_at_system_coord tower_converges_to_origin origin_is_universal_attractor all_paths_share_origin wall_never_reached wall_distance_from_origin every_path_through_origin no_finite_path_reaches_wall dual_converges_to_wall half_is_self_dual ORIGIN_PASSAGE -/
theorem originPassage (T : TowerCoord) :
    (invol 0 = 1 ∧ invol 1 = 0 ∧ invol (1 / 2) = 1 / 2) ∧
    (∀ s, invol (invol s) = s) ∧
    (∀ F : FormalSystemG, 0 ≤ F.g_coord ∧ F.g_coord ≤ 1) ∧
    (∀ F, T.tc F 0 = F.g_coord) ∧
    (∀ F (eps : ℝ), eps > 0 → ∃ N : ℕ, ∀ n, n ≥ N → T.tc F n < eps) ∧
    (∀ F G (eps : ℝ), eps > 0 → ∃ N : ℕ, ∀ n, n ≥ N → T.tc F n < eps ∧ T.tc G n < eps) ∧
    (∀ F G (eps : ℝ), eps > 0 → ∃ N : ℕ, ∀ n, n ≥ N → |T.tc F n - T.tc G n| < eps) ∧
    (∀ F : FormalSystemG, F.g_coord < 1 → ∀ n, T.tc F n < 1) ∧
    |(1 : ℝ) - 0| = 1 ∧
    (∀ F, PassesThrough (T.tc F) 0) ∧
    (∀ F : FormalSystemG, F.g_coord < 1 → ∀ n, |T.tc F n - 1| > 0) ∧
    (∀ F (eps : ℝ), eps > 0 → ∃ N : ℕ, ∀ n, n ≥ N → |invol (T.tc F n) - 1| < eps) ∧
    invol (1 / 2) = 1 / 2 := by
  have attr : ∀ F G (eps : ℝ), eps > 0 → ∃ N : ℕ, ∀ n, n ≥ N →
      T.tc F n < eps ∧ T.tc G n < eps := by
    intro F G eps he
    obtain ⟨NF, hF⟩ := T.tower_limit_is_origin F eps he
    obtain ⟨NG, hG⟩ := T.tower_limit_is_origin G eps he
    exact ⟨max NF NG, fun n hn => ⟨hF n (le_of_max_le_left hn), hG n (le_of_max_le_right hn)⟩⟩
  have wall : ∀ F : FormalSystemG, F.g_coord < 1 → ∀ n, T.tc F n < 1 := by
    intro F h n
    induction n with
    | zero => rw [T.tower_starts]; exact h
    | succ n ih => exact lt_of_le_of_lt (T.tower_decreases F n) ih
  refine ⟨⟨by norm_num [invol], by norm_num [invol], by norm_num [invol]⟩,
    fun s => by simp [invol], fun F => F.g_in_01, T.tower_starts, T.tower_limit_is_origin,
    attr, ?_, wall, by norm_num, ?_, ?_, ?_, by norm_num [invol]⟩
  · intro F G eps he
    obtain ⟨N, hN⟩ := attr F G eps he
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    have := (T.tower_in_01 F n).1
    have := (T.tower_in_01 G n).1
    rw [abs_sub_lt_iff]; constructor <;> linarith
  · intro F eps he
    obtain ⟨N, hN⟩ := T.tower_limit_is_origin F eps he
    refine ⟨N, ?_⟩
    rw [sub_zero, abs_of_nonneg (T.tower_in_01 F N).1]
    exact hN N le_rfl
  · intro F h n
    have := wall F h n
    rw [gt_iff_lt, abs_pos]; linarith
  · intro F eps he
    obtain ⟨N, hN⟩ := T.tower_limit_is_origin F eps he
    refine ⟨N, fun n hn => ?_⟩
    have h0 := (T.tower_in_01 F n).1
    have h1 := hN n hn
    rw [invol, show 1 - T.tc F n - 1 = -T.tc F n by ring, abs_neg, abs_of_nonneg h0]
    exact h1

/-! ### `UnitProperties.v` -/

/-- `UnitProperties.v : on_geodesic`. -/
def OnGeodesic (c : ℝ) : Prop := 0 ≤ c ∧ c ≤ 1

/-- `UnitProperties.v : SystemAtCoord`. -/
structure SystemAtCoord where
  coord : ℝ
  coord_ok : OnGeodesic coord
  kernel : ℕ → Prop
  domain : ℕ → Prop

/-- `UnitProperties.v : is_unit_property_A`. -/
def UnitA (S : SystemAtCoord) : Prop :=
  ∃ answer : Prop, (answer → ∀ p, ¬ S.kernel p) ∧ (¬ answer → ∃ p, S.kernel p)

/-- **"Unit property A" holds for every system** (take `answer := ∀ p, ¬ kernel p`; the
  second clause is classical de Morgan). So `poincare_is_unit_property` and the five
  `*_is_unit_property_A` theorems hold for any kernel whatsoever, without the file's
  Parameters and `*_unit_question` axioms (which are instances of excluded middle).
  ORACLE: 01-symbol-point/UnitProperties.v : poincare_is_unit_property ym_is_unit_property_A rh_is_unit_property_A bsd_is_unit_property_A hodge_is_unit_property_A pvsnp_is_unit_property_A -/
theorem unitA_every_system (S : SystemAtCoord) : UnitA S :=
  ⟨∀ p, ¬ S.kernel p, fun h => h, fun h => Classical.byContradiction fun hn =>
    h fun p hp => hn ⟨p, hp⟩⟩

/-- `UnitProperties.v : c_Hodge = (1 + √5)/2 − 1`. -/
noncomputable def cHodge : ℝ := (1 + Real.sqrt 5) / 2 - 1

theorem sqrt5_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

/-- `UnitProperties.v : Axiom hodge_coord_is_fixed`, proved: `1/(1 + (φ − 1)) = φ − 1`. -/
theorem hodge_coord_is_fixed : 1 / (1 + cHodge) = cHodge := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  unfold cHodge
  rw [div_eq_iff (by nlinarith)]
  nlinarith

/-- The coordinate facts of `UnitProperties.v` (literal arithmetic on `0, 1/3, 1/2, φ − 1, 1,
  0.178`). The YM "involution" is the identity, so `ym_is_unit_property_B` is `c = c`.
  ORACLE: 01-symbol-point/UnitProperties.v : all_on_geodesic poincare_at_unit ym_is_unit_property_B ym_on_geodesic rh_coord_is_self_dual rh_on_geodesic bsd_shares_rh_coord bsd_on_geodesic hodge_on_geodesic pvsnp_on_geodesic pvsnp_at_wall ns_on_geodesic ns_coord_not_self_dual ns_not_at_unit ns_not_at_wall ym_not_just_regularity solution_order_is_unit_order -/
theorem unit_coords :
    (OnGeodesic 0 ∧ OnGeodesic (1 / 3) ∧ OnGeodesic (1 / 2) ∧ OnGeodesic (1 / 2) ∧
      OnGeodesic cHodge ∧ OnGeodesic 1 ∧ OnGeodesic 0.178) ∧
    (0 : ℝ) = 0 ∧ (fun c : ℝ => c) (1 / 3) = 1 / 3 ∧ (1 : ℝ) - 1 / 2 = 1 / 2 ∧
    (1 / 2 : ℝ) = 1 / 2 ∧ (1 : ℝ) = 1 ∧
    (1 : ℝ) - 0.178 ≠ 0.178 ∧ (0.178 : ℝ) ≠ 0 ∧ (0.178 : ℝ) ≠ 1 ∧
    ((fun c : ℝ => c) (1 / 3) = 1 / 3 ∧ (1 / 3 : ℝ) ≠ 0.178) ∧
    ((0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) = 1 / 2 ∧ 1 / 2 < cHodge ∧
      cHodge < 1 ∧ (0 : ℝ) < 0.178 ∧ (0.178 : ℝ) < 1 / 3 ∧ (0.178 : ℝ) ≠ 0 ∧
      (0.178 : ℝ) ≠ 1 / 3) := by
  obtain ⟨h2, h3⟩ := sqrt5_bounds
  have hh1 : 1 / 2 < cHodge := by unfold cHodge; linarith
  have hh2 : cHodge < 1 := by unfold cHodge; linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ⟨by linarith, hh2.le⟩, ?_, ?_⟩, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_,
    ⟨rfl, ?_⟩, ⟨?_, ?_, rfl, hh1, hh2, ?_, ?_, ?_, ?_⟩⟩ <;> norm_num [OnGeodesic]

/-- `UnitProperties.v : MILLENNIUM_UNIT_PROPERTIES`, with the Parameter kernels of the YM,
  RH, BSD and Hodge systems arbitrary.
  ORACLE: 01-symbol-point/UnitProperties.v : MILLENNIUM_UNIT_PROPERTIES -/
theorem millennium_unit_properties (kYM kRH kBSD kH : ℕ → Prop) (hYM : OnGeodesic (1 / 3))
    (hRH : OnGeodesic (1 / 2)) (hH : OnGeodesic cHodge) (hP : OnGeodesic 1) :
    (OnGeodesic 0 ∧ OnGeodesic (1 / 3) ∧ OnGeodesic (1 / 2) ∧ OnGeodesic (1 / 2) ∧
      OnGeodesic cHodge ∧ OnGeodesic 1 ∧ OnGeodesic 0.178) ∧
    (1 : ℝ) - 1 / 2 = 1 / 2 ∧ 1 / (1 + cHodge) = cHodge ∧
    UnitA ⟨1 / 3, hYM, kYM, fun _ => True⟩ ∧ UnitA ⟨1 / 2, hRH, kRH, fun _ => True⟩ ∧
    UnitA ⟨1 / 2, hRH, kBSD, fun _ => True⟩ ∧ UnitA ⟨cHodge, hH, kH, fun _ => True⟩ ∧
    UnitA ⟨1, hP, fun _ => True, fun _ => True⟩ ∧
    (1 : ℝ) - 0.178 ≠ 0.178 ∧ (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 / 2 ∧ 1 / 2 < cHodge ∧
    cHodge < 1 := by
  obtain ⟨hg, -, -, h3, -, -, -, -, -, -, ⟨-, -, -, h4, h5, -⟩⟩ := unit_coords
  exact ⟨hg, h3, hodge_coord_is_fixed, unitA_every_system _, unitA_every_system _,
    unitA_every_system _, unitA_every_system _, unitA_every_system _,
    by norm_num, by norm_num, by norm_num, h4, h5⟩

/-! ### `VanishingPoint.v` and `VanishingFixedIso.v` -/

/-- `GeometryInterval.v : affine_interval = (0,1]`. -/
def Affine (x : ℝ) : Prop := 0 < x ∧ x ≤ 1
/-- `GeometryInterval.v : projective_interval = [0,1]`. -/
def Projective (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

/-- `CategoryInterval.v : Partial`. -/
inductive Partial (A : Type) where
  | defined : A → Partial A
  | undefined : Partial A

/-- `VanishingPoint.v : partial_to_real` (`vanishing_point = 0`). -/
def partialToReal : Partial ℝ → ℝ
  | .defined x => x
  | .undefined => 0

/-- `VanishingPoint.v : self_apply`. -/
def selfApply (f : Partial ℝ → Partial ℝ) : Partial ℝ :=
  f (.defined (partialToReal (f .undefined)))

/-- `VanishingPoint.v : omega_combinator`. -/
def omega : Partial ℝ → Partial ℝ := fun _ => .undefined

/-- The definitional results of `VanishingPoint.v` (all hold by unfolding).
  ORACLE: 01-symbol-point/VanishingPoint.v : bottom_is_vanishing_point defined_is_affine partial_maps_to_projective self_apply_bottom omega_diverges omega_is_vanishing bottom_fixed_point vanishing_point_is_fixed domain_bottom_eq_geometric_vanishing -/
theorem vanishingPoint_defs :
    partialToReal .undefined = 0 ∧
    (∀ x, Affine x → partialToReal (.defined x) = x ∧ Affine (partialToReal (.defined x))) ∧
    (∀ p : Partial ℝ, (match p with | .defined x => Affine x | .undefined => True) →
      Projective (partialToReal p)) ∧
    (∀ f : Partial ℝ → Partial ℝ, f .undefined = .undefined →
      partialToReal (f .undefined) = 0) ∧
    selfApply omega = .undefined ∧ partialToReal (selfApply omega) = 0 ∧
    (∀ f : Partial ℝ → Partial ℝ, f .undefined = .undefined →
      f (f .undefined) = f .undefined) := by
  refine ⟨rfl, fun x h => ⟨rfl, h⟩, ?_, fun f h => by rw [h]; rfl, rfl, rfl,
    fun f h => by rw [h, h]⟩
  intro p hp
  cases p with
  | defined x => exact ⟨hp.1.le, hp.2⟩
  | undefined => exact ⟨le_rfl, zero_le_one⟩

/-- `0` separates `(0,1]` from `[0,1]`, and is the only point that does.
  `full_circle`'s three hypotheses (predicate extensionality, `in_interval_conj =
  in_interval_alt`, `affine ≠ projective`) are not used. `propositional_neq` is the logic
  lemma `Q → ¬P → P ≠ Q`.
  ORACLE: 01-symbol-point/VanishingPoint.v : obstruction_at_vanishing_point obstruction_is_complement_at_zero vanishing_point_separates_affine_projective propositional_neq vanishing_separates extensionality_detects_vanishing vanishing_point_witnesses_nonequality constructive_witness full_circle circle_closes -/
theorem vanishingPoint_separation :
    (¬ Affine 0 ↔ ¬ Affine 0) ∧ ¬ Affine 0 ∧ Affine 0 ≠ Projective 0 ∧
    (∀ P Q : Prop, Q → ¬ P → P ≠ Q) ∧
    ((∀ x, Affine x ↔ Projective x) → False) ∧ (∃ x, ¬ (Affine x ↔ Projective x)) ∧
    (∃ x, x = partialToReal .undefined ∧ Projective x ∧ ¬ Affine x ∧
      ∀ y, y ≠ x → (Affine y ↔ Projective y)) := by
  have na : ¬ Affine 0 := fun h => lt_irrefl _ h.1
  have p0 : Projective 0 := ⟨le_rfl, zero_le_one⟩
  have neq : ∀ P Q : Prop, Q → ¬ P → P ≠ Q := fun P Q hq hp e => hp (e ▸ hq)
  refine ⟨Iff.rfl, na, neq _ _ p0 na, neq, fun h => na ((h 0).2 p0), ⟨0, fun h => na (h.2 p0)⟩,
    ⟨0, rfl, p0, na, fun y hy => ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨lt_of_le_of_ne h.1 hy.symm, h.2⟩⟩⟩⟩

/-- `1/n → 0`, the content of `both_are_limits_of_inv_n` (both faces are `0`). -/
theorem inv_nat_tendsto_zero (eps : ℝ) (he : eps > 0) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N → n ≥ 1 → |(n : ℝ)⁻¹ - 0| < eps := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / eps)
  refine ⟨N, fun n hn h1 => ?_⟩
  have hn' : (1 / eps) < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hpos : (0 : ℝ) < n := by exact_mod_cast h1
  rw [sub_zero, abs_of_pos (inv_pos.2 hpos)]
  rw [div_lt_iff₀ he] at hn'
  rw [inv_lt_iff_one_lt_mul₀ hpos]; linarith

/-- The results of `VanishingFixedIso.v`. The "three faces" are the number `0` three times;
  no isomorphism of pointed structures is constructed (`pointed_iso_*` are definitional).
  ORACLE: 01-symbol-point/VanishingFixedIso.v : three_faces_equal geometric_absorption domain_absorption fixedpoint_absorption both_are_limits_of_inv_n both_absorb_paradox pointed_iso_basepoint pointed_iso_absorption unique_absorbing_real unique_absorbing_partial canonical_isomorphism -/
theorem vanishingFixedIso :
    ((0 : ℝ) = 0 ∧ partialToReal .undefined = 0) ∧
    (∀ x, Affine x → ∀ c : ℝ, 0 < c → c < 1 → |c * x - 0| < |x - 0|) ∧
    (∀ f : Partial ℝ → Partial ℝ, f .undefined = .undefined →
      partialToReal (f .undefined) = 0) ∧
    (∀ f : ℝ → ℝ, (∀ x, Affine x → Affine (f x)) → (∀ x, Affine x → |f x| < |x|) →
      ∀ x, Affine x → |f x - 0| < |x - 0|) ∧
    (∀ eps : ℝ, eps > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → n ≥ 1 → |(n : ℝ)⁻¹ - 0| < eps) ∧
    (¬ Affine 0 ∧ selfApply omega = .undefined) ∧
    (∀ x, Projective x → ¬ Affine x → (∀ y, y ≠ x → (Affine y ↔ Projective y)) → x = 0) ∧
    (∀ p : Partial ℝ, (∀ x, p ≠ .defined x) → p = .undefined) ∧
    (∃! x : ℝ, Projective x ∧ ¬ Affine x ∧ x = partialToReal .undefined) := by
  have na : ¬ Affine 0 := fun h => lt_irrefl _ h.1
  have uniq : ∀ x, Projective x → ¬ Affine x → x = 0 := fun x hp ha =>
    le_antisymm (not_lt.1 fun h => ha ⟨h, hp.2⟩) hp.1
  refine ⟨⟨rfl, rfl⟩, ?_, fun f h => by rw [h]; rfl, fun f _ h x hx => by simpa using h x hx,
    inv_nat_tendsto_zero, ⟨na, rfl⟩, fun x hp ha _ => uniq x hp ha, ?_,
    ⟨0, ⟨⟨le_rfl, zero_le_one⟩, na, rfl⟩, fun y hy => uniq y hy.1 hy.2.1⟩⟩
  · intro x hx c hc0 hc1
    rw [sub_zero, sub_zero, abs_of_pos (mul_pos hc0 hx.1), abs_of_pos hx.1]
    nlinarith [hx.1]
  · intro p hp
    cases p with
    | defined x => exact (hp x rfl).elim
    | undefined => rfl

/-- `VanishingFixedIso.v : both_unique_completion`: adding `p` to `(0,1]` gives `[0,1]` only
  for `p = 0`; a `Partial` value that is no `Defined x` is `Undefined`.
  ORACLE: 01-symbol-point/VanishingFixedIso.v : both_unique_completion -/
theorem both_unique_completion :
    (∀ p : ℝ, (fun x => Affine x ∨ x = p) = Projective → p = 0) ∧
    (∀ p : Partial ℝ, (∀ x, p ≠ .defined x) → p = .undefined) := by
  refine ⟨fun p h => ?_, vanishingFixedIso.2.2.2.2.2.2.2.1⟩
  have := congrFun h 0
  have h0 : Projective 0 := ⟨le_rfl, zero_le_one⟩
  rw [← this] at h0
  rcases h0 with h0 | h0
  · exact (lt_irrefl _ h0.1).elim
  · exact h0.symm

end TDLean.Symbols.CoqCover2
