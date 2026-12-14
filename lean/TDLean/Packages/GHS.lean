/-
  TDLean.Packages.GHS -- the GHS package (`packages/GHS/`): one involution, one finite
  squaring table, and a "meta-theorem" that is provable because it says nothing.

  ORACLE: packages/GHS/InvolutionEquivalence.v, packages/GHS/Core.v,
          packages/GHS/RiemannHypothesis.v, packages/GHS/Triple.v

  WHAT THE ROCQ FILES PROVE.
  * `InvolutionEquivalence.v`: `t ↦ 1 − t` is an involution of ℝ with unique fixed point ½;
    every "Millennium problem" is assigned this same involution by definition
    (`problem_involution _ := canonical_inv`), so `all_problems_isomorphic` is the identity
    isomorphism. `affine_isomorphic_to_canonical` is equally vacuous: `affine_inv_space c` is
    *defined* to be `canonical_inv`, ignoring `c`.
  * `Core.v`: records `FormalSystem`, `Geodesic`, `Bridge`, `GHSTriple`, with
    `Axiom GHS_MetaTheorem` ("every problem has a triple whose self-dual map fixes ½"),
    described as "the central conjecture of GHS … implies all millennium problems". The
    records carry no constraint that rules out the trivial bridge (identity up/down maps, a
    constant geodesic), so the axiom is a theorem (`ghs_metaTheorem` below), and therefore
    implies nothing. `UnitPerturbation` is `Admitted`; its obligation
    (`0 ≤ t ≤ 1 → 0 ≤ t + ε ≤ 1`) is false at `t = 1` for every `ε > 0`.
  * `RiemannHypothesis.v`: a seven-letter table `sym7_compose`; `RH_symbolic` says that the
    values of `s ↦ s ∘ s` with two or more preimages are `I_in` and `I_out`. It is a
    fibre count of a finite map, unrelated to ζ. The table is not associative (44 failing
    triples) and `I_in` is not an identity (`I_in ∘ N_in = I_in`); its comment "Sym3 is flat"
    refers to the 3-letter table, which is `({0, ±1}, ×)` (`gForward_eq_mul`).
  * `Triple.v`: depths in `(0, 1] ∩ ℚ`; the zone partition is trichotomy on ℚ.

  HERE. The honest statements: an isomorphism of involutions maps fixed points to fixed
  points (mathlib's `Function.Semiconj.mapsTo_fixedPoints`); the affine involution
  `x ↦ c − x` IS conjugate to `t ↦ 1 − t` by the scaling `t ↦ c t` (absent in Rocq, which
  substitutes the canonical space); the meta-theorem holds trivially; `UnitPerturbation`'s
  obligation is refuted; the RH table is a decidable fibre count.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.DeriveFintype
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Packages.GHS

/-! ## `InvolutionEquivalence.v` -- one involution -/

/-- ORACLE: packages/GHS/InvolutionEquivalence.v : self_dual -/
def selfDual (t : ℝ) : ℝ := 1 - t

/-- ORACLE: packages/GHS/InvolutionEquivalence.v : self_dual_involution -/
theorem selfDual_involutive : Function.Involutive selfDual := fun t => by
  simp [selfDual]

/-- ORACLE: packages/GHS/InvolutionEquivalence.v : self_dual_in_01 -/
theorem selfDual_mapsTo : Set.MapsTo selfDual (Set.Icc 0 1) (Set.Icc 0 1) :=
  fun t ⟨h0, h1⟩ => ⟨by simp [selfDual]; linarith, by simp [selfDual]; linarith⟩

/-- ORACLE: packages/GHS/InvolutionEquivalence.v : self_dual_unique_fixed_point -/
theorem selfDual_fixed_iff (t : ℝ) : Function.IsFixedPt selfDual t ↔ t = 1 / 2 := by
  unfold Function.IsFixedPt selfDual
  constructor <;> intro h <;> linarith

/-- The affine involution `x ↦ c − x`.
  ORACLE: packages/GHS/InvolutionEquivalence.v : affine_inv, affine_inv_involution -/
def affineInv (c x : ℝ) : ℝ := c - x

/-- ORACLE: packages/GHS/InvolutionEquivalence.v : affine_inv_unique_fixed_point -/
theorem affineInv_fixed_iff (c x : ℝ) : Function.IsFixedPt (affineInv c) x ↔ x = c / 2 := by
  unfold Function.IsFixedPt affineInv
  constructor <;> intro h <;> linarith

/-- An intertwiner maps fixed points to fixed points: mathlib's
  `Function.Semiconj.mapsTo_fixedPoints`, for any types.
  ORACLE: packages/GHS/InvolutionEquivalence.v : fixed_point_preserved -/
theorem fixed_point_preserved {α β : Type*} {σ : α → α} {τ : β → β} {f : α → β}
    (h : Function.Semiconj f σ τ) {t : α} (ht : Function.IsFixedPt σ t) :
    Function.IsFixedPt τ (f t) :=
  h.mapsTo_fixedPoints ht

/-- **The true affine statement** (absent in Rocq, whose `affine_inv_space c` is defined to
  be the canonical space, so `affine_isomorphic_to_canonical` is the identity): for
  `c ≠ 0` the scaling `t ↦ c t` is a bijection of ℝ that conjugates `t ↦ 1 − t` to
  `x ↦ c − x`, maps `[0, 1]` onto `[0, c]` (for `c > 0`) and ½ to `c / 2`.
  ORACLE: packages/GHS/InvolutionEquivalence.v : affine_isomorphic_to_canonical,
  affine_lens_intertwines, affine_lens_maps_fixed_point, lens_intertwines -/
theorem affine_conj (c : ℝ) (hc : 0 < c) :
    Function.Semiconj (fun t => c * t) selfDual (affineInv c) ∧
    Function.Bijective (fun t : ℝ => c * t) ∧
    (fun t => c * t) '' Set.Icc 0 1 = Set.Icc 0 c ∧
    c * (1 / 2) = c / 2 := by
  refine ⟨fun t => by simp [selfDual, affineInv]; ring, ?_, ?_, by ring⟩
  · refine ⟨fun a b h => by simpa [hc.ne'] using h, fun y => ⟨y / c, by field_simp⟩⟩
  · ext y
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨y / c, ⟨by positivity, ?_⟩, by field_simp⟩
      rw [div_le_one hc]; exact h1

/-- ORACLE: packages/GHS/InvolutionEquivalence.v : MillenniumProblem -/
inductive MillenniumProblem
  | poincare | riemannHypothesis | yangMills | birchSD | navierStokes | hodgeConj | pvsNP
  deriving DecidableEq

/-- ORACLE: packages/GHS/InvolutionEquivalence.v : native_involution -/
def nativeInvolution : MillenniumProblem → ℝ → ℝ
  | .birchSD => affineInv 2
  | _ => selfDual

/-- ORACLE: packages/GHS/InvolutionEquivalence.v : lens -/
def lens : MillenniumProblem → ℝ → ℝ
  | .birchSD => fun t => 2 * t
  | _ => id

/-- Every native involution is conjugate to the canonical one by its lens, and the lens is
  a bijection. This is all of `millennium_problems_are_one_involution` that is not a
  definition unfolding.
  ORACLE: packages/GHS/InvolutionEquivalence.v : native_involution_is_involution,
  lens_intertwines, lens_round_trip, lens_inv_round_trip,
  millennium_problems_are_one_involution -/
theorem lens_conj (p : MillenniumProblem) :
    Function.Involutive (nativeInvolution p) ∧
    Function.Semiconj (lens p) selfDual (nativeInvolution p) ∧
    Function.Bijective (lens p) := by
  cases p <;> first
    | exact ⟨fun x => by simp [nativeInvolution, affineInv],
        (affine_conj 2 two_pos).1, (affine_conj 2 two_pos).2.1⟩
    | exact ⟨selfDual_involutive, fun _ => rfl, Function.bijective_id⟩

/-! ## `Core.v` -- the GHS meta-theorem is provable -/

/-- ORACLE: packages/GHS/Core.v : FormalSystem (the field `fs_consistent : True` dropped) -/
structure FormalSystem where
  order : ℝ
  Statements : Type
  proofs : Statements → Prop

/-- ORACLE: packages/GHS/Core.v : GeodesicPoint -/
structure GeodesicPoint (F G : FormalSystem) where
  param : ℝ
  bounded : 0 ≤ param ∧ param ≤ 1
  system : FormalSystem
  order_eq : system.order = F.order + param * (G.order - F.order)

/-- ORACLE: packages/GHS/Core.v : Geodesic -/
structure Geodesic (F G : FormalSystem) where
  source : FormalSystem
  target : FormalSystem
  point : ℝ → GeodesicPoint F G
  source_eq : source = F
  target_eq : target = G

/-- ORACLE: packages/GHS/Core.v : HomGG (the field `hgg_continuous : True` dropped) -/
structure HomGG (F G : FormalSystem) (_γ : Geodesic F G) where
  map : ℝ → ℝ
  preserves : ∀ t, 0 ≤ t ∧ t ≤ 1 → 0 ≤ map t ∧ map t ≤ 1

/-- ORACLE: packages/GHS/Core.v : SelfDualMap -/
def selfDualMap (F G : FormalSystem) (γ : Geodesic F G) : HomGG F G γ where
  map := selfDual
  preserves _ ht := selfDual_mapsTo ht

/-- ORACLE: packages/GHS/Core.v : self_dual_fixed_point -/
theorem self_dual_fixed_point (F G : FormalSystem) (γ : Geodesic F G) :
    (selfDualMap F G γ).map (1 / 2) = 1 / 2 :=
  (selfDual_fixed_iff _).2 rfl

/-- **`UnitPerturbation` (Admitted in Rocq) is false**: its obligation is that `t ↦ t + ε`
  maps `[0, 1]` into itself, which fails at `t = 1` for every `ε > 0`. So no `HomGG` has
  `map = (· + ε)`.
  ORACLE: packages/GHS/Core.v : UnitPerturbation -/
theorem unitPerturbation_false (ε : ℝ) (hε : 0 < ε) (F G : FormalSystem) (γ : Geodesic F G) :
    ¬ ∃ h : HomGG F G γ, h.map = fun t => t + ε := by
  rintro ⟨h, hm⟩
  have := (h.preserves 1 ⟨zero_le_one, le_rfl⟩).2
  rw [hm] at this
  linarith

/-- ORACLE: packages/GHS/Core.v : Bridge -/
structure Bridge (F G : FormalSystem) where
  geodesic : Geodesic F G
  up : F.Statements → G.Statements
  down : G.Statements → F.Statements
  invertible : ∀ s, down (up s) = s

/-- ORACLE: packages/GHS/Core.v : MathProblem -/
structure MathProblem where
  system : FormalSystem
  statement : system.Statements
  gapOrder : ℝ
  Target : Type

/-- ORACLE: packages/GHS/Core.v : GHSTriple -/
structure GHSTriple (P : MathProblem) where
  F : FormalSystem
  delta : ℝ
  B : Bridge P.system F

/-- The constant geodesic at `F` (parameter 0). -/
def constGeodesic (F : FormalSystem) : Geodesic F F where
  source := F
  target := F
  point _ := ⟨0, ⟨le_rfl, zero_le_one⟩, F, by ring⟩
  source_eq := rfl
  target_eq := rfl

/-- **`Axiom GHS_MetaTheorem` is a theorem**, witnessed by the trivial triple: `F(N+1) := F(N)`,
  identity bridge, constant geodesic. The records constrain nothing that would exclude it,
  so the "central conjecture of GHS" (which the file says "implies all millennium problems")
  holds for every problem whatsoever and carries no information.
  ORACLE: packages/GHS/Core.v : GHS_MetaTheorem -/
theorem ghs_metaTheorem (P : MathProblem) :
    ∃ T : GHSTriple P, ∃ t : ℝ, t = 1 / 2 ∧
      (selfDualMap P.system T.F T.B.geodesic).map t = t :=
  ⟨⟨P.system, 0, ⟨constGeodesic _, id, id, fun _ => rfl⟩⟩, 1 / 2, rfl,
    self_dual_fixed_point _ _ _⟩

/-! ## `RiemannHypothesis.v` -- a finite fibre count -/

/-- ORACLE: packages/GHS/RiemannHypothesis.v : Sym3 -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym3 :=
  ⟨Sym3.enumList, fun x => List.mem_of_getElem? (Sym3.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: packages/GHS/RiemannHypothesis.v : g_forward -/
def gForward : Sym3 → Sym3 → Sym3
  | .I, x => x
  | x, .I => x
  | .N, .N => .I
  | .F, _ => .F
  | _, .F => .F

/-- The embedding `I ↦ 1, N ↦ −1, F ↦ 0`. -/
def Sym3.toInt : Sym3 → ℤ
  | .I => 1 | .N => -1 | .F => 0

/-- The 3-letter table is multiplication on `{0, ±1} ⊂ ℤ` (so associative, commutative,
  with identity `I`); same table as `Symbols.Triangle.Sym3`.
  ORACLE: packages/GHS/RiemannHypothesis.v : RIEMANN_HYPOTHESIS_SYMBOLIC (item 8),
  forward_diagonal_nonzero -/
theorem gForward_eq_mul (a b : Sym3) : (gForward a b).toInt = a.toInt * b.toInt := by
  cases a <;> cases b <;> decide

/-- ORACLE: packages/GHS/RiemannHypothesis.v : Sym7 -/
inductive Sym7 | Iin | Nin | Fin | Map | Iout | Nout | Fout
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym7 :=
  ⟨Sym7.enumList, fun x => List.mem_of_getElem? (Sym7.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: packages/GHS/RiemannHypothesis.v : sym7_compose, verbatim (first match wins) -/
def compose7 : Sym7 → Sym7 → Sym7
  | .Iin, .Iin => .Iin | .Nin, .Nin => .Iin | .Fin, .Fin => .Fin
  | .Iout, .Iout => .Iout | .Nout, .Nout => .Iout | .Fout, .Fout => .Fout
  | .Map, .Map => .Iin
  | .Map, .Iin => .Iout | .Map, .Nin => .Nout | .Map, .Fin => .Fout
  | .Map, .Iout => .Iin | .Map, .Nout => .Nin | .Map, .Fout => .Fin
  | .Fin, _ => .Fin | _, .Fin => .Fin
  | .Fout, _ => .Fout | _, .Fout => .Fout
  | _, _ => .Iin

/-- ORACLE: packages/GHS/RiemannHypothesis.v : diag_value -/
def diag (s : Sym7) : Sym7 := compose7 s s

/-- ORACLE: packages/GHS/RiemannHypothesis.v : inverse_zero -/
def InverseZero (t : Sym7) : Prop := ∃ a b, a ≠ b ∧ diag a = t ∧ diag b = t

instance : DecidablePred InverseZero := fun _ => by unfold InverseZero; infer_instance

/-- The honest content of `RH_symbolic` and the master theorem: the fibres of the squaring
  map `s ↦ s ∘ s` are `{I_in, N_in, Map} ↦ I_in`, `{I_out, N_out} ↦ I_out`, `{F_in}`,
  `{F_out}`; so the values hit at least twice are exactly `I_in, I_out`. A finite count,
  confirmed; it has no relation to ζ.
  ORACLE: packages/GHS/RiemannHypothesis.v : RH_symbolic, RIEMANN_HYPOTHESIS_SYMBOLIC,
  classify_zeros, I_in_is_inverse_zero, I_out_is_inverse_zero, F_in_not_inverse_zero,
  F_out_not_inverse_zero, all_zeros_on_identity_axis -/
theorem inverseZero_iff (t : Sym7) : InverseZero t ↔ t = .Iin ∨ t = .Iout := by
  revert t; decide

/-- ORACLE: packages/GHS/RiemannHypothesis.v : zero_multiplicity, classify_zeros -/
theorem fibre_cards :
    (Finset.univ.filter (fun s => diag s = .Iin)).card = 3 ∧
    (Finset.univ.filter (fun s => diag s = .Iout)).card = 2 ∧
    (Finset.univ.filter (fun s => diag s = .Fin)).card = 1 ∧
    (Finset.univ.filter (fun s => diag s = .Fout)).card = 1 := by
  decide

/-- The 7-letter table is not associative and `I_in` is not a left identity (not stated in
  Rocq; its "flat/curved" comments allude to it).
  ORACLE: packages/GHS/RiemannHypothesis.v : sym7_compose -/
theorem compose7_not_assoc :
    compose7 (compose7 .Iin .Map) .Fin ≠ compose7 .Iin (compose7 .Map .Fin) ∧
    compose7 .Iin .Nin ≠ .Nin := by
  decide

/-- ORACLE: packages/GHS/RiemannHypothesis.v : all_on_critical_line -/
theorem all_on_critical_line (s : Sym7) : diag s = s ∨ diag s = .Iin ∨ diag s = .Iout := by
  cases s <;> decide

/-! ## `Triple.v` -- depths in `(0, 1]` -/

/-- ORACLE: packages/GHS/Triple.v : Depth -/
abbrev Depth := {q : ℚ // 0 < q ∧ q ≤ 1}

/-- ORACLE: packages/GHS/Triple.v : tower -/
def tower (n : ℕ) : Depth :=
  ⟨1 / (n + 2), by positivity, by
    rw [div_le_one (by positivity)]; have : (0 : ℚ) ≤ n := n.cast_nonneg; linarith⟩

/-- ORACLE: packages/GHS/Triple.v : Triple -/
structure Triple where
  effect : Depth
  observer : Depth
  cause : Depth
  effect_above : observer.1 ≤ effect.1
  cause_eq : cause.1 = observer.1

/-- The zone partition is trichotomy in ℚ.
  ORACLE: packages/GHS/Triple.v : zone_partition, zone_exclusive -/
theorem zone_partition (t : Triple) (d : Depth) :
    (t.observer.1 ≤ d.1 ∨ d.1 < t.observer.1) ∧ ¬ (t.observer.1 ≤ d.1 ∧ d.1 < t.observer.1) :=
  ⟨le_or_gt _ _, fun ⟨h1, h2⟩ => absurd h1 (not_le.2 h2)⟩

/-- ORACLE: packages/GHS/Triple.v : shared_observer_shared_cause, observer_is_boundary -/
theorem shared_observer_shared_cause (t₁ t₂ : Triple) (h : t₁.observer.1 = t₂.observer.1) :
    t₁.cause.1 = t₂.cause.1 := by
  rw [t₁.cause_eq, t₂.cause_eq, h]

end TDLean.Packages.GHS
