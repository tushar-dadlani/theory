/-
  TDLean.Millennium.CoqCover3 -- unnamed results of `millennium-problems/` about finite tables and
  the obstruction "classification" (phase 2 of the Coq migration).

  Files: `ObstructionGroup.v`, `ObstructionClassification.v`, `ObstructionAudit.v`,
  `SevenMillennium.v`, `OctonionMillennium.v`, `triadic_riemannian_geometry.v`.

  **None of these results is about the Millennium problems themselves.**

  * `SevenMillennium.v` and `OctonionMillennium.v` are hand-written tables on a 7- or 8-element type
    whose constructors are *named* after the problems; every result is a table lookup
    (`decide` here). The "octonion" table is commutative and squares units to `+e₀`
    (`Millennium.OctonionTable`), so it is not the octonions.
  * `ObstructionAudit.v`'s "classification" assigns each problem a level and an "axiom count" by
    hand; its count theorems are `reflexivity` on that list. Its "collapse" theorems are about
    placeholders from `06-synthesis/CrossVerify.v` (`qft_to_cs _ := TerminalCS`,
    `ord_vanishing_at_1 := ec_rank`, `no_blowup v := ∀ t ≥ 0, t < t + 1`, a Hodge body `True`).
    Its "P ≠ NP" is `Axiom P_ne_NP : Prop` with `Axiom p_ne_np_in_framework : P_ne_NP`: an
    uninterpreted proposition asserted true.
  * `ObstructionGroup.v`'s `sha_of_system` is an uninterpreted `Axiom`; the results are stated here
    for an arbitrary assignment `sha : ClosedSystem → ShaGroup` (with the file's
    `sha_trivial_iff_terminal` as an explicit hypothesis where used).
  * `triadic_riemannian_geometry.v`'s proved results (the file is inconsistent through three false
    Admitted lemmas: `Millennium.TriadicMetric`) are true of its definitions, which are 3-valued tags
    and case tables, not Riemannian geometry; they are ported over `TriadicMetric`'s transcription
    with `R := ℝ`.

  Tier L1 or below (`propext`, `Classical.choice`, `Quot.sound`), as the rest of `Millennium`.
-/
import TDLean.Spectral.KappaInvariant
import TDLean.Millennium.OctonionTable
import TDLean.Millennium.TriadicMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TDLean.Core.ListDecide

namespace TDLean.Millennium.CoqCover3

open TDLean.Spectral.KappaInvariant

/-! ### `ObstructionGroup.v` -/

/-- `ObstructionGroup.v : ShaGroup` (an abelian group with decidable equality, as a record). -/
structure ShaGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  decEq : DecidableEq carrier
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero

/-- `ObstructionGroup.v : sha_is_finite`. -/
def ShaGroup.IsFinite (G : ShaGroup) : Prop := ∃ l : List G.carrier, ∀ x, x ∈ l

/-- `ObstructionGroup.v : sha_is_trivial`. -/
def ShaGroup.IsTrivial (G : ShaGroup) : Prop := ∀ x : G.carrier, x = G.zero

/-- `ObstructionGroup.v : sha_is_infinite`. -/
def ShaGroup.IsInfinite (G : ShaGroup) : Prop := ¬ G.IsFinite

/-- An infinite group is not trivial (`[0]` lists a trivial group); "infinite → not finite" is the
  definition. `ObstructionClassification.v : infinite_obstruction_not_trivial` and
  `ObstructionAudit.v : pvsnp_axiom_chain` are this lemma at `sha_of_system C` /
  `sha_of_system np_cs` (uninterpreted `Axiom`s); `infinite_discrete_irreducible` returns its
  hypothesis under two unused premises. `pvsnp_full_chain` is modus ponens for an arbitrary
  proposition (`CrossVerify.v : Axiom P_ne_NP : Prop`): **no P vs NP content**.
  ORACLE: millennium-problems/ObstructionGroup.v : sha_infinite_implies_not_trivial sha_infinite_implies_not_finite
  ORACLE: millennium-problems/ObstructionClassification.v : infinite_obstruction_not_trivial infinite_discrete_irreducible
  ORACLE: millennium-problems/ObstructionAudit.v : pvsnp_axiom_chain pvsnp_full_chain -/
theorem sha_facts :
    (∀ G : ShaGroup, G.IsInfinite → ¬ G.IsTrivial) ∧
    (∀ G : ShaGroup, G.IsInfinite → ¬ G.IsFinite) ∧
    (∀ (sha : ClosedSystem → ShaGroup) C, (sha C).IsInfinite →
      (kappa C > 0 → (sha C).IsInfinite) ∧ (∀ t, kappa C = t → (sha C).IsInfinite)) ∧
    (∀ (G : ShaGroup) (P : Prop), (¬ G.IsTrivial → P) → G.IsInfinite → P) := by
  have key : ∀ G : ShaGroup, G.IsInfinite → ¬ G.IsTrivial := fun G hinf htriv =>
    hinf ⟨[G.zero], fun x => by rw [htriv x]; exact List.mem_singleton_self _⟩
  exact ⟨key, fun _ h => h, fun _ _ h => ⟨fun _ => h, fun _ _ => h⟩,
    fun G _ hb hinf => hb (key G hinf)⟩

/-- `ObstructionGroup.v : sha_terminal_trivial`, with `Axiom sha_trivial_iff_terminal` as an
  explicit hypothesis on an arbitrary assignment `sha` (the identity is a kappa morphism).
  ORACLE: millennium-problems/ObstructionGroup.v : sha_terminal_trivial -/
theorem sha_terminal_trivial (sha : ClosedSystem → ShaGroup)
    (hsha : ∀ C, (sha C).IsTrivial ↔ Nonempty (CSKappaMorphism C TerminalCS)) :
    (sha TerminalCS).IsTrivial :=
  (hsha TerminalCS).2 ⟨csk_id TerminalCS⟩

/-! ### `ObstructionClassification.v` -/

/-- `kappa C > 0` (`KappaInvariant.kappa_pos`, which the file calls "Level 0 is always
  resolvable"); every positive real is the kappa of some closed system (geometry `t`, `N = 1`),
  in particular `½`. `ObstructionAudit.v : ym_collapse_inevitable` is `cs_Delta C > 0` at
  `qft_to_cs T := TerminalCS` (here for every `C`, `KappaInvariant.cs_Delta_pos`): it is
  **not** a mass gap.
  ORACLE: millennium-problems/ObstructionClassification.v : positivity_always_resolvable exact_value_constructible half_constructible
  ORACLE: millennium-problems/ObstructionAudit.v : ym_collapse_inevitable -/
theorem kappa_facts :
    (∀ C, kappa C > 0) ∧ (∀ t : ℝ, t > 0 → ∃ C, kappa C = t) ∧ (∃ C, kappa C = 1 / 2) ∧
    (∀ C, cs_Delta C > 0) := by
  have ex : ∀ t : ℝ, t > 0 → ∃ C, kappa C = t := fun t ht =>
    ⟨⟨Unit, 1, 1, t, one_pos, one_pos, ht⟩, by simp [kappa]⟩
  exact ⟨kappa_pos, ex, ex _ (by norm_num), cs_Delta_pos⟩

/-- `ObstructionClassification.v : ObstructionLevel`. -/
inductive ObstructionLevel | posLevel | exactValue | knownTheorem | infiniteDiscrete
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum ObstructionLevel :=
  ⟨ObstructionLevel.enumList, fun x => List.mem_of_getElem? (ObstructionLevel.enumList_getElem?_ctorIdx_eq x)⟩

open ObstructionLevel

/-- `ObstructionClassification.v : level_leq`. -/
def levelLeq : ObstructionLevel → ObstructionLevel → Bool
  | posLevel, _ => true
  | exactValue, posLevel => false
  | exactValue, _ => true
  | knownTheorem, posLevel => false
  | knownTheorem, exactValue => false
  | knownTheorem, _ => true
  | infiniteDiscrete, infiniteDiscrete => true
  | infiniteDiscrete, _ => false

/-- `ObstructionClassification.v : expected_axiom_count` (hand-assigned numbers). -/
def expectedAxiomCount : ObstructionLevel → ℕ
  | posLevel => 0
  | exactValue => 1
  | knownTheorem => 1
  | infiniteDiscrete => 3

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- The order of the four hand-named levels, and monotonicity of the hand-assigned "axiom
  counts" along it: a finite table.
  ORACLE: millennium-problems/ObstructionClassification.v : positivity_lt_exact exact_lt_infinite positivity_lt_infinite axiom_count_monotone -/
theorem level_table :
    (levelLeq posLevel exactValue ∧ posLevel ≠ exactValue) ∧
    (levelLeq exactValue infiniteDiscrete ∧ exactValue ≠ infiniteDiscrete) ∧
    (levelLeq posLevel infiniteDiscrete ∧ posLevel ≠ infiniteDiscrete) ∧
    (∀ l₁ l₂, levelLeq l₁ l₂ = true → l₁ ≠ l₂ → expectedAxiomCount l₁ ≤ expectedAxiomCount l₂) := by
  decide

end

/-! ### `ObstructionAudit.v` -/

/-- `ObstructionAudit.v : all_classified`, keeping the hand-assigned fields
  `(cp_name, cp_level, cp_axiom_count)` (the statements and evidence are placeholders). -/
def allClassified : List (ℕ × ObstructionLevel × ℕ) :=
  [(1, posLevel, 0), (2, exactValue, 1), (3, knownTheorem, 1), (4, posLevel, 0),
   (5, posLevel, 0), (6, infiniteDiscrete, 3), (7, posLevel, 0)]

/-- `ObstructionAudit.v : level_to_nat`. -/
def levelToNat : ObstructionLevel → ℕ
  | posLevel => 0 | exactValue => 1 | knownTheorem => 2 | infiniteDiscrete => 3

/-- **A hand-written table**, not a classification theorem: the counts of each label, the
  "axiom counts" (`boundary_sharpness`, `axiom_count_monotone_instances`) and the summary list
  are read off the literal list above.
  ORACLE: millennium-problems/ObstructionAudit.v : four_positivity_collapses one_exact_value one_known_theorem one_infinite_discrete boundary_sharpness axiom_count_monotone_instances classification_summary_correct -/
theorem audit_table :
    (allClassified.filter (fun p => p.2.1 = posLevel)).length = 4 ∧
    (allClassified.filter (fun p => p.2.1 = exactValue)).length = 1 ∧
    (allClassified.filter (fun p => p.2.1 = knownTheorem)).length = 1 ∧
    (allClassified.filter (fun p => p.2.1 = infiniteDiscrete)).length = 1 ∧
    allClassified.map (fun p => p.2.2) = [0, 1, 1, 0, 0, 3, 0] ∧
    (0 < 1 ∧ 1 < 3) ∧
    allClassified.map (fun p => (p.1, levelToNat p.2.1, p.2.2)) =
      [(1, 0, 0), (2, 1, 1), (3, 2, 1), (4, 0, 0), (5, 0, 0), (6, 3, 3), (7, 0, 0)] := by
  decide

/-- `ObstructionAudit.v : ns_collapse_inevitable` unfolds `CrossVerify.v`'s placeholder
  `no_blowup v := ∀ t ≥ 0, t < t + 1`: **not Navier–Stokes regularity**.
  ORACLE: millennium-problems/ObstructionAudit.v : ns_collapse_inevitable -/
theorem ns_collapse_inevitable : ∀ t : ℝ, 0 ≤ t → t < t + 1 := fun t _ => by linarith

/-! ### `SevenMillennium.v` -/

/-- `SevenMillennium.v : MillenniumProblem` (seven labels). -/
inductive MP | yangMills | riemann | navierStokes | poincare | pvsNP | hodge | bsd
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum MP :=
  ⟨MP.enumList, fun x => List.mem_of_getElem? (MP.enumList_getElem?_ctorIdx_eq x)⟩

open MP

/-- `SevenMillennium.v : Role`. -/
inductive Role | domain | diagonal | codomain
  deriving DecidableEq

/-- `SevenMillennium.v : problem_role`. -/
def role : MP → Role
  | yangMills | riemann | navierStokes => .domain
  | poincare => .diagonal
  | pvsNP | hodge | bsd => .codomain

/-- `SevenMillennium.v : SymDim`. -/
inductive SymDim | dI | dN | dF
  deriving DecidableEq

/-- `SevenMillennium.v : problem_dim`. -/
def dim : MP → SymDim
  | yangMills | poincare | pvsNP => .dI
  | riemann | hodge => .dN
  | navierStokes | bsd => .dF

/-- `SevenMillennium.v : problem_status` (Poincaré `Solved`, the rest `Open`, by hand). -/
def solved : MP → Bool
  | poincare => true
  | _ => false

/-- `SevenMillennium.v : millennium_compose`, verbatim. -/
def compose : MP → MP → MP
  | yangMills, yangMills => yangMills
  | riemann, riemann => yangMills
  | navierStokes, navierStokes => navierStokes
  | pvsNP, pvsNP => pvsNP
  | hodge, hodge => pvsNP
  | bsd, bsd => bsd
  | poincare, poincare => yangMills
  | poincare, yangMills => pvsNP
  | poincare, riemann => hodge
  | poincare, navierStokes => bsd
  | poincare, pvsNP => yangMills
  | poincare, hodge => riemann
  | poincare, bsd => navierStokes
  | navierStokes, _ => navierStokes
  | _, navierStokes => navierStokes
  | bsd, _ => bsd
  | _, bsd => bsd
  | _, _ => yangMills

/-- `SevenMillennium.v : in_role` over the literal list of the seven labels. -/
def allMP : List MP := [yangMills, riemann, navierStokes, poincare, pvsNP, hodge, bsd]

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- **A table of labels.** Every result of `SevenMillennium.v` is a lookup in hand-written
  functions on a seven-constructor type: "Poincaré resolves to Yang–Mills", "Riemann ∘ Riemann =
  Yang–Mills", "solving a domain problem gives a codomain one" etc. are entries of
  `millennium_compose`, which encodes no mathematics of the problems. Checked by `decide`.
  ORACLE: millennium-problems/SevenMillennium.v : exactly_seven seven_problems domain_count diagonal_count codomain_count three_plus_one_plus_three dim_I_both_sides dim_N_both_sides dim_F_both_sides one_solved six_open solved_is_diagonal diagonal_is_solved domain_all_open codomain_all_open poincare_resolved millennium_bridge millennium_inverse riemann_resolves hodge_resolves ns_confined bsd_confined solve_domain_gives_codomain solve_codomain_gives_domain SEVEN_MILLENNIUM_PROBLEMS -/
theorem seven_table :
    (∀ p : MP, p ∈ allMP) ∧ allMP.length = 7 ∧
    (allMP.filter (fun p => role p = .domain)).length = 3 ∧
    (allMP.filter (fun p => role p = .diagonal)).length = 1 ∧
    (allMP.filter (fun p => role p = .codomain)).length = 3 ∧ 3 + 1 + 3 = 7 ∧
    (dim yangMills = .dI ∧ dim pvsNP = .dI) ∧ (dim riemann = .dN ∧ dim hodge = .dN) ∧
    (dim navierStokes = .dF ∧ dim bsd = .dF) ∧
    (allMP.filter solved).length = 1 ∧ (allMP.filter (fun p => !solved p)).length = 6 ∧
    role poincare = .diagonal ∧ solved poincare = true ∧
    (solved yangMills = false ∧ solved riemann = false ∧ solved navierStokes = false) ∧
    (solved pvsNP = false ∧ solved hodge = false ∧ solved bsd = false) ∧
    compose poincare poincare = yangMills ∧
    (compose poincare yangMills = pvsNP ∧ compose poincare riemann = hodge ∧
      compose poincare navierStokes = bsd) ∧
    (compose poincare pvsNP = yangMills ∧ compose poincare hodge = riemann ∧
      compose poincare bsd = navierStokes) ∧
    compose riemann riemann = yangMills ∧ compose hodge hodge = pvsNP ∧
    compose navierStokes navierStokes = navierStokes ∧ compose bsd bsd = bsd ∧
    (∀ d, role d = .domain → ∃ c, role c = .codomain ∧ compose poincare d = c) ∧
    (∀ c, role c = .codomain → ∃ d, role d = .domain ∧ compose poincare c = d) := by
  decide

end

/-! ### `OctonionMillennium.v` (on `OctonionTable.octMulRocq`, `eᵢ ↦ i`) -/

open TDLean.Millennium.OctonionTable (octMulRocq rocqLines)

/-- **A table, not the octonions** (`OctonionTable`: commutative, squares units to `+e₀`, 28 pairs
  undefined). The eight units, `is_real`, the seven listed lines, the squares, the unit `e₀`, the
  "bridge" entries named after Millennium problems (`ym_pvsnp_share_line_with_bsd`, …), and the
  record `OCTONION_MILLENNIUM` (whose `non_assoc` field is `OctonionTable.genuine_non_assoc`, true
  only through the `_ => e₀` fallback) are lookups, checked by `decide`.
  ORACLE: millennium-problems/OctonionMillennium.v : eight_oct_units only_e0_is_real seven_oct_lines poincare_self_adjoint all_imaginaries_self_inverse e0_is_identity ym_pvsnp_share_line_with_bsd rh_hodge_share_line_with_bsd poincare_bridges_ns_bsd poincare_bridges_hodge_pvsnp poincare_is_bridge_solved OCTONION_MILLENNIUM -/
theorem octonion_table :
    (∀ u : Fin 8, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7) ∧
    (∀ u : Fin 8, decide (u = 0) = true ↔ u = 0) ∧
    rocqLines.length = 7 ∧
    (∀ u : Fin 8, octMulRocq u u = 0) ∧
    (∀ u : Fin 8, octMulRocq 0 u = u ∧ octMulRocq u 0 = u) ∧
    octMulRocq (octMulRocq 1 4) 2 ≠ octMulRocq 1 (octMulRocq 4 2) ∧
    (octMulRocq 1 5 = 7 ∨ octMulRocq 1 5 = 0) ∧ (octMulRocq 2 6 = 7 ∨ octMulRocq 2 6 = 0) ∧
    octMulRocq 4 3 = 7 ∧ octMulRocq 4 6 = 5 ∧ octMulRocq 4 4 = 0 := by
  decide

/-! ### `triadic_riemannian_geometry.v` (over `TriadicMetric`, `R := ℝ`) -/

section Triadic
open TDLean.Millennium.TriadicMetric
open TDLean.Millennium.TriadicMetric.TVal TDLean.Millennium.TriadicMetric.TReal

theorem tmul_comm' (x y : TReal) : tmul x y = tmul y x := by
  cases x <;> cases y <;> simp [tmul, mul_comm]

/-- `triadic_riemannian_geometry.v : tmetric_sym` (from commutativity of `R`'s product, one of the
  file's ring axioms) and `cross_phase_metric_omega` (a case of the definition).
  ORACLE: millennium-problems/triadic_riemannian_geometry.v : tmetric_sym cross_phase_metric_omega -/
theorem tmetric_facts :
    (∀ v w : TTangent, tmetric v w = tmetric w v) ∧
    (∀ v w : TTangent, v.tphase = I → w.tphase = N → tmetric v w = tF) := by
  refine ⟨fun v w => ?_, fun v w hv hw => by simp [tmetric, hv, hw]⟩
  rcases v with ⟨⟨a, b⟩, p⟩
  rcases w with ⟨⟨c, d⟩, q⟩
  cases p <;> cases q <;> simp only [tmetric, tmul_comm' a c, tmul_comm' b d]

/-- `triadic_riemannian_geometry.v : triadic_ricci`. -/
def triadicRicci (v w : TTangent) : TReal :=
  match v.tphase, w.tphase with
  | F, _ => tF
  | _, F => tF
  | I, N => tF
  | N, I => tF
  | I, I => tmetric v w
  | N, N => tmetric v w

/-- `triadic_riemannian_geometry.v : ricci_off_diagonal_omega`, `triadic_ricci_sym`.
  ORACLE: millennium-problems/triadic_riemannian_geometry.v : ricci_off_diagonal_omega triadic_ricci_sym -/
theorem ricci_facts :
    (∀ v w : TTangent, v.tphase = I → w.tphase = N → triadicRicci v w = tF) ∧
    (∀ v w : TTangent, triadicRicci v w = triadicRicci w v) := by
  refine ⟨fun v w hv hw => by simp [triadicRicci, hv, hw], fun v w => ?_⟩
  have h := tmetric_facts.1 v w
  unfold triadicRicci
  cases hv : v.tphase <;> cases hw : w.tphase <;> simp [h]

/-- `triadic_riemannian_geometry.v : TGeodesic`, with coordinates and layers of both ends. -/
structure TGeo where
  gtype : GeodesicType
  start : (TReal × TReal) × Layer
  stop : (TReal × TReal) × Layer

/-- `triadic_riemannian_geometry.v : treal_sub`. -/
def tsub (x y : TReal) : TReal :=
  tadd x (match y with | tI r => tI (-r) | tN r => tN (-r) | tF => tF)

/-- `triadic_riemannian_geometry.v : geodesic_length`. -/
def geodesicLength (g : TGeo) : TReal :=
  match g.gtype with
  | .iGeo | .nGeo =>
    tadd (tmul (tsub g.stop.1.1 g.start.1.1) (tsub g.stop.1.1 g.start.1.1))
      (tmul (tsub g.stop.1.2 g.start.1.2) (tsub g.stop.1.2 g.start.1.2))
  | .omegaGeo | .flipGeo => tF

/-- `triadic_riemannian_geometry.v : flip_tangent_phase`. -/
def flipPhase (v : TTangent) : TTangent :=
  ⟨v.vec, match v.tphase with | I => N | N => I | F => F⟩

/-- `triadic_riemannian_geometry.v : parallel_transport`: the identity or a phase flip, by type. -/
def transport (g : GeodesicType) (v : TTangent) : TTangent :=
  match g with
  | .iGeo | .nGeo => v
  | .omegaGeo | .flipGeo => flipPhase v

/-- `triadic_riemannian_geometry.v : scalar_curvature` (`TRealI R0` on the layers `I`, `N`). -/
def scalarCurvature : Layer → TReal
  | .LI | .LN => tI 0
  | .LF => tF

/-- `triadic_riemannian_geometry.v : sectional_curvature` (pairs of `TReal`). -/
def sectionalCurvature (v w : TTangent) : TReal × TReal :=
  match v.tphase, w.tphase with
  | I, I => (tI 0, tI 0)
  | N, N => (tI 0, tI 0)
  | _, _ => (tI 0, tF)

/-- **Not Riemannian geometry**: each statement is a case of a definition. `omega_geodesic_length`
  is a match arm; "parallel transport" swaps the tag `I ↔ N` (`omega_transport_flips`), twice is
  the identity (`double_omega_transport_identity`, `omega_holonomy_Z2`: the "`ℤ/2` holonomy" is
  `flip ∘ flip = id` on a 3-element type); `layers_same_curvature_phase` compares two literal
  `TRealI R0`; `omega_vacuum_all_geodesics_omega` is a case split whose hypotheses are unused;
  `cross_phase_dual_curvature` / `dual_curvature_is_core_axiom` read the match arm
  `(TRealI R0, TRealF)` ("simultaneously flat and infinitely curved" is a pair of two tags).
  ORACLE: millennium-problems/triadic_riemannian_geometry.v : omega_geodesic_length i_transport_identity omega_transport_flips double_omega_transport_identity omega_holonomy_Z2 layers_same_curvature_phase omega_vacuum_all_geodesics_omega cross_phase_dual_curvature dual_curvature_is_core_axiom -/
theorem triadic_facts :
    (∀ g : TGeo, g.gtype = .omegaGeo → geodesicLength g = tF) ∧
    (∀ v : TTangent, transport .iGeo v = v) ∧
    (∀ v : TTangent, v.tphase = I → (transport .omegaGeo v).tphase = N) ∧
    (∀ v : TTangent, (transport .omegaGeo (transport .omegaGeo v)).tphase = v.tphase) ∧
    (∀ v : TTangent, v.tphase = I → (transport .omegaGeo v).tphase = N ∧
      (transport .omegaGeo (transport .omegaGeo v)).tphase = I) ∧
    phase (scalarCurvature .LI) = phase (scalarCurvature .LN) ∧
    (∀ g : TGeo, geodesicLength g = tF → g.gtype = .omegaGeo ∨ g.gtype = .flipGeo ∨
      (g.gtype = .iGeo ∧ geodesicLength g = tF) ∨ (g.gtype = .nGeo ∧ geodesicLength g = tF)) ∧
    (∀ v w : TTangent, v.tphase = I → w.tphase = N → sectionalCurvature v w = (tI 0, tF)) := by
  refine ⟨fun g h => by simp [geodesicLength, h], fun _ => rfl,
    fun v h => by simp [transport, flipPhase, h], fun v => ?_, fun v h => ?_, rfl,
    fun g hl => ?_, fun v w hv hw => by simp [sectionalCurvature, hv, hw]⟩
  · simp only [transport, flipPhase]; cases v.tphase <;> rfl
  · simp [transport, flipPhase, h]
  · cases hg : g.gtype
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

end Triadic

end TDLean.Millennium.CoqCover3
