/-
  TDLean.Symbols.CoqCover60 -- unnamed results of `05-higher-symbols/`: `top_down_tower.v`,
  `L6_InitVerification.v`, `ExtraTurnLevel.v`, `TheoryTower.v`, `Sym9_global_invariant.v`,
  `Sym9_derived_invariant.v`, `SevenSymbolBridge.v`.

  Verdicts (rows in `docs/migration/dispositions/05-higher-symbols.tsv`):
  * TABLE: finite table facts, one `decide` theorem per Coq file, over the existing ports
    (`HigherTables.Sym5/compose5/embed5to7`, `HigherTables.TSym7/phi/diag7`,
    `Packages.GHS.Sym3/gForward`, `Packages.GHS.Sym7/compose7`). The Sym9 files' `apply_map`
    and `SevenSymbolBridge.v`'s `sym7_compose` are verbatim the GHS table `compose7`
    (`applyMap_eq_compose7`). `Sym9_derived_invariant.v` is byte-identical to
    `Sym9_global_invariant.v`; both are named on the same theorems.
  * COVERED: `TheoryTower.v` results restated from `Symbols.TheoryTower` (the existing ORACLE
    lines there wrap, so the script missed `depth_total_order` and
    `godel_extension_strictly_stronger`).
  * PORTED: `ExtraTurnLevel.v` half-step facts (on `HigherCounts.TRot`, level `I = false`),
    `L6_InitVerification.v` decidability.
  Vacuous results (literal arithmetic, `x = x`, `∃ t, e = t`, `True ↔ True`, a disjunction
  listing every constructor) are recorded NOT-PORTED in the dispositions, not restated.

  Tier: L1 (at most `propext`, `Classical.choice`, `Quot.sound`).
-/
import TDLean.Symbols.HigherTables
import TDLean.Symbols.HigherCounts
import TDLean.Symbols.TheoryTower
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Symbols.CoqCover60

open TDLean.Symbols.HigherTables
open TDLean.Packages.GHS (Sym3 gForward Sym7 compose7)

/-! ## `top_down_tower.v` -/

/-- ORACLE: 05-higher-symbols/top_down_tower.v : is_resolved -/
def isResolved : TSym7 → Bool
  | .Yi | .Mi | .Oi | .Mf => true
  | .Xi | .Hi | .Sl => false

/-- ORACLE: 05-higher-symbols/top_down_tower.v : to_sym3 -/
def toSym3 : TSym7 → Sym3
  | .Yi | .Oi => .I
  | .Xi | .Hi | .Sl => .N
  | .Mi | .Mf => .F

/-- The table facts of the descent: `phi` preserves resolvedness (both ways, since it is an
  involution), and the `Sym3` shadows of the diagonal values.
  ORACLE: 05-higher-symbols/top_down_tower.v : L8_constrains_L7 L8_paired_resolution L5_constrains_L3 -/
theorem top_down_tables :
    ((isResolved .Yi = true ∧ isResolved (phi .Yi) = true) ∧
      (isResolved .Mi = true ∧ isResolved (phi .Mi) = true) ∧
      (isResolved .Xi = false ∧ isResolved (phi .Xi) = false)) ∧
    (∀ s, isResolved s = false → isResolved (phi s) = false) ∧
    (∀ s, isResolved (phi s) = isResolved s) ∧
    (toSym3 (diag7 .Xi) = .I ∧ toSym3 (diag7 .Hi) = .I ∧ toSym3 (diag7 .Yi) = .I ∧
      toSym3 (diag7 .Mi) = .F ∧ toSym3 (diag7 .Mf) = .F) := by
  decide

/-! ## `L6_InitVerification.v` -/

open TDLean.Symbols.HigherCounts in
/-- The two decidability lemmas, for the transcribed records (`HigherCounts.InitFile`); each
  is an instance of `Decidable.em` for a conjunction of `ℕ`/`Bool` equalities.
  ORACLE: 05-higher-symbols/L6_InitVerification.v : reference_consistency_decidable kernel_honesty_decidable -/
theorem init_decidable (i : InitFile) :
    ((i.product.companyRef = i.company.id ∧ i.employee.companyRef = i.company.id ∧
        i.technology.companyRef = i.company.id ∧ i.technology.productRef = i.product.id) ∨
      ¬ (i.product.companyRef = i.company.id ∧ i.employee.companyRef = i.company.id ∧
        i.technology.companyRef = i.company.id ∧ i.technology.productRef = i.product.id)) ∧
    ((i.company.unknownKernel = true ∧ i.product.unknownKernel = true ∧
        i.technology.unknownKernel = true) ∨
      ¬ (i.company.unknownKernel = true ∧ i.product.unknownKernel = true ∧
        i.technology.unknownKernel = true)) :=
  ⟨Decidable.em _, Decidable.em _⟩

open TDLean.Symbols.HigherCounts in
/-- `well_formed_decidable` (Admitted in Rocq "for brevity"): `WellFormed` is a decidable
  conjunction of `ℕ`/`Bool` (in)equalities.
  ORACLE: 05-higher-symbols/L6_InitVerification.v : well_formed_decidable -/
theorem well_formed_decidable (i : InitFile) : WellFormed i ∨ ¬ WellFormed i := by
  unfold WellFormed; exact Decidable.em _

/-! ## `ExtraTurnLevel.v` (level `LvlI = false`, `LvlN = true`) -/

open TDLean.Symbols.HigherCounts in
/-- ORACLE: 05-higher-symbols/ExtraTurnLevel.v : half_step_rot -/
def halfStep (r : TRot) : TRot := ⟨r.angle, !r.level⟩

open TDLean.Symbols.HigherCounts in
/-- The half-step is an involution without fixed points; `(θ mod 360, N) ≠ (0, I)`; a
  rotation is `rot_id` iff its angle is `0` and its level `I`.
  ORACLE: 05-higher-symbols/ExtraTurnLevel.v : classical_turn_not_enough two_half_steps_return level_is_independent_of_angle identity_needs_both every_rotation_has_partner half_step_order_two -/
theorem half_step_facts :
    halfStep ⟨0, false⟩ ≠ ⟨0, false⟩ ∧
    halfStep (halfStep ⟨0, false⟩) = ⟨0, false⟩ ∧
    (∀ θ : ℕ, (⟨θ % 360, true⟩ : TRot) ≠ ⟨0, false⟩) ∧
    (∀ r : TRot, r = ⟨0, false⟩ ↔ r.angle = 0 ∧ r.level = false) ∧
    (∀ r : TRot, ∃ r', r' = halfStep r ∧ r' ≠ r) ∧
    (∀ r : TRot, halfStep (halfStep r) = r ∧ halfStep r ≠ r) := by
  have hne : ∀ r : TRot, halfStep r ≠ r := by
    rintro ⟨a, l⟩ h
    cases l <;> simp [halfStep] at h
  have hinv : ∀ r : TRot, halfStep (halfStep r) = r := by
    rintro ⟨a, l⟩; cases l <;> rfl
  refine ⟨hne _, hinv _, fun θ h => ?_, fun r => ?_, fun r => ⟨_, rfl, hne r⟩,
    fun r => ⟨hinv r, hne r⟩⟩
  · exact Bool.noConfusion (TRot.mk.inj h).2
  · obtain ⟨a, l⟩ := r
    constructor
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; simp only at h1 h2; subst h1; subst h2; rfl

/-! ## `TheoryTower.v` -/

open TDLean.Packages.Stratum TDLean.Symbols.TheoryTower in
/-- Sound embeddings are reflexive and transitive, so a chain of three composes (the
  `TheoryTower` record's other fields are not needed); every theory has exactly one depth,
  one of the four.
  ORACLE: 05-higher-symbols/TheoryTower.v : embedding_refl embedding_trans tower_compose_embedding theory_depth_unique all_theories_in_tower -/
theorem embedding_facts :
    (∀ T, SoundEmbedding T T) ∧
    (∀ T₁ T₂ T₃, SoundEmbedding T₁ T₂ → SoundEmbedding T₂ T₃ → SoundEmbedding T₁ T₃) ∧
    (∀ T₁ T₂ T₃ T₄, SoundEmbedding T₁ T₂ → SoundEmbedding T₂ T₃ → SoundEmbedding T₃ T₄ →
      SoundEmbedding T₁ T₄) ∧
    (∀ T : FormalTheory, ∃! d, T.depth = d) ∧
    (∀ T : FormalTheory, T.depth = .zero ∨ T.depth = .third ∨ T.depth = .half ∨
      T.depth = .one) := by
  refine ⟨fun _ _ h => h, fun _ _ _ h₁ h₂ P hP => h₂ P (h₁ P hP),
    fun _ _ _ _ h₁ h₂ h₃ P hP => h₃ P (h₂ P (h₁ P hP)), fun T => ⟨T.depth, rfl, fun _ h => h.symm⟩,
    fun T => ?_⟩
  cases T.depth <;> simp

open TDLean.Packages.Stratum TDLean.Symbols.TheoryTower in
/-- Restatement of `depthLt_strict_total` and `extension_extends` (their ORACLE lines wrap).
  `recursive_derivation` is the conjunction of these with `embedding_facts`.
  ORACLE: 05-higher-symbols/TheoryTower.v : depth_total_order godel_extension_strictly_stronger recursive_derivation -/
theorem tower_cover :
    (∀ a b : Depth, a = b ∨ depthLt a b ∨ depthLt b a) ∧
    (∀ T : FormalTheory, ∃! d, T.depth = d) ∧
    (∀ G : GodelSystem, ∀ P, CauseProof G P → EffectProof (godelExtension G) P) ∧
    (∀ G : GodelSystem, ∀ P, EffectProof G P → EffectProof (godelExtension G) P) ∧
    (∀ T₁ T₂ T₃, SoundEmbedding T₁ T₂ → SoundEmbedding T₂ T₃ → SoundEmbedding T₁ T₃) ∧
    (∀ d, ¬ depthLt d d) :=
  ⟨depthLt_strict_total.2.2, embedding_facts.2.2.2.1,
    fun G P => (extension_extends G P).2, fun G P => (extension_extends G P).1,
    embedding_facts.2.1, depthLt_strict_total.1⟩

/-! ## `Sym9_global_invariant.v` = `Sym9_derived_invariant.v` -/

/-- ORACLE: 05-higher-symbols/Sym9_global_invariant.v : L1 -/
inductive L1 | existsSym
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum L1 :=
  ⟨L1.enumList, fun x => List.mem_of_getElem? (L1.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: 05-higher-symbols/Sym9_global_invariant.v : compose_L1 -/
def composeL1 (_ _ : L1) : L1 := .existsSym

/-- ORACLE: 05-higher-symbols/Sym9_global_invariant.v : metric -/
inductive L5 | Y | M | O | H | X
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum L5 :=
  ⟨L5.enumList, fun x => List.mem_of_getElem? (L5.enumList_getElem?_ctorIdx_eq x)⟩

open L5 in
/-- ORACLE: 05-higher-symbols/Sym9_global_invariant.v : metric, verbatim (first match wins) -/
def metric : L5 → L5 → L5
  | Y, s => s | s, Y => s
  | M, _ => M | _, M => M
  | O, O => Y | H, H => Y | X, X => O
  | O, H => X | H, O => X
  | O, X => H | X, O => H
  | H, X => O | X, H => O

/-- ORACLE: 05-higher-symbols/Sym9_global_invariant.v : apply_map, verbatim -/
def applyMap : Sym7 → Sym7 → Sym7
  | .Iin, .Iin => .Iin | .Nin, .Nin => .Iin | .Fin, .Fin => .Fin
  | .Iout, .Iout => .Iout | .Nout, .Nout => .Iout | .Fout, .Fout => .Fout
  | .Map, .Map => .Iin
  | .Map, .Iin => .Iout | .Map, .Nin => .Nout | .Map, .Fin => .Fout
  | .Map, .Iout => .Iin | .Map, .Nout => .Nin | .Map, .Fout => .Fin
  | .Fin, _ => .Fin | _, .Fin => .Fin
  | .Fout, _ => .Fout | _, .Fout => .Fout
  | _, _ => .Iin

/-- ORACLE: 05-higher-symbols/Sym9_global_invariant.v : energy_L7 -/
def energyL7 : Sym7 → ℕ
  | .Iin => 0 | .Nin => 1 | .Fin => 3 | .Map => 1 | .Iout => 0 | .Nout => 1 | .Fout => 3

/-- `apply_map` is the GHS table `compose7`. -/
theorem applyMap_eq_compose7 : applyMap = compose7 := by
  funext a b; cases a <;> cases b <;> rfl

/-- The L1/L3/L5/L7/L9 table facts of the "forced" tower. `L3` is `GHS.gForward` (the sign
  table; associativity is `L3_flat`); `metric` is not associative; `apply_map Map` swaps
  in/out; the energies sum to `9` with domain = codomain = `4`.
  ORACLE: 05-higher-symbols/Sym9_global_invariant.v : L1_unique L1_idempotent L3_law_I L3_law_N L3_law_F L3_flat L3_exhaustive L3_cannot_measure_distance L5_curved L5_singularity L7_map_involution L7_map_nontrivial L7_bijection L7_closed L9_closure L9_conservation L9_cosmological ODD_TOWER_FORCED
  ORACLE: 05-higher-symbols/Sym9_derived_invariant.v : L1_unique L1_idempotent L3_law_I L3_law_N L3_law_F L3_exhaustive L3_cannot_measure_distance L5_curved L5_singularity L7_map_involution L7_map_nontrivial L7_bijection L7_closed L9_closure L9_conservation L9_cosmological -/
theorem sym9_tables :
    (∀ s : L1, s = .existsSym) ∧ composeL1 .existsSym .existsSym = .existsSym ∧
    (gForward .I .I = .I ∧ gForward .N .N = .I ∧ gForward .F .F = .F) ∧
    (∀ a b c, gForward (gForward a b) c = gForward a (gForward b c)) ∧
    (∀ s : Sym3, s = .I ∨ s = .N ∨ s = .F) ∧
    gForward (gForward .N .N) .I = gForward .N (gForward .N .I) ∧
    metric (metric .X .H) .O ≠ metric .X (metric .H .O) ∧
    (∀ s, metric .M s = .M) ∧
    applyMap .Map .Map = .Iin ∧ Sym7.Map ≠ .Iin ∧
    (applyMap .Map .Iin = .Iout ∧ applyMap .Map .Nin = .Nout ∧ applyMap .Map .Fin = .Fout ∧
      applyMap .Map .Iout = .Iin ∧ applyMap .Map .Nout = .Nin ∧ applyMap .Map .Fout = .Fin) ∧
    (∑ s, energyL7 s = 9) ∧
    energyL7 .Iin + energyL7 .Nin + energyL7 .Fin =
      energyL7 .Iout + energyL7 .Nout + energyL7 .Fout ∧
    energyL7 .Map = 1 := by
  decide

/-! ## `SevenSymbolBridge.v` -/

/-- ORACLE: 05-higher-symbols/SevenSymbolBridge.v : embed3to7_in -/
def embed3to7In : Sym3 → Sym7 | .I => .Iin | .N => .Nin | .F => .Fin
/-- ORACLE: 05-higher-symbols/SevenSymbolBridge.v : embed3to7_out -/
def embed3to7Out : Sym3 → Sym7 | .I => .Iout | .N => .Nout | .F => .Fout

/-- ORACLE: 05-higher-symbols/SevenSymbolBridge.v : SymRole -/
inductive SymRole | InSpace | InSubspace | IsGap
  deriving DecidableEq

/-- ORACLE: 05-higher-symbols/SevenSymbolBridge.v : sym7_role -/
def sym7Role : Sym7 → SymRole
  | .Iin | .Nin | .Fin => .InSpace
  | .Map => .IsGap
  | .Iout | .Nout | .Fout => .InSubspace

/-- ORACLE: 05-higher-symbols/SevenSymbolBridge.v : resolve7 -/
def resolve7 : Sym7 → Sym7
  | .Iin => .Iin | .Nin => .Iin | .Fin => .Fin | .Map => .Iin
  | .Iout => .Iin | .Nout => .Iin | .Fout => .Fin

/-- ORACLE: 05-higher-symbols/SevenSymbolBridge.v : sym3_from_dim -/
def sym3FromDim : Sym7 → Sym3
  | .Iin | .Iout => .I | .Nin | .Nout => .N | .Fin | .Fout => .F | .Map => .I

/-- ORACLE: 05-higher-symbols/SevenSymbolBridge.v : correspondence_5to3 -/
def corr5to3 : Sym5 → Sym3
  | .Y => .I | .M => .F | .X => .N | .O => .I | .H => .N

/-- The table facts of the bridge (`sym7_compose` is `compose7`). Note `X_resolves_5` says
  `X·X = X` in `compose5`, while `N_resolves_7` says `N_in ∘ N_in = I_in`: the embedding
  `X ↦ N_in` does not respect squaring (`HigherTables.embed5to7_not_hom`).
  ORACLE: 05-higher-symbols/SevenSymbolBridge.v : embed5to7_range F_out_is_M_image Y_idempotent_5 I_in_idempotent_7 M_absorbs_5 F_in_absorbs_domain X_resolves_5 N_resolves_7 embed3to7_in_injective embed3to7_out_injective domain_codomain_disjoint gap_distinct_from_dims topos_covers_sym7 gap_in_space_not_sub non_gap_in_space_or_sub map_not_fixed map_resolves resolved_are_fixed resolution_idempotent limit_has_two_values every_sym7_has_dim sym5_dimensions round_trip_5_7_3 -/
theorem bridge_tables :
    (embed5to7 .Y = .Iin ∧ embed5to7 .M = .Fin ∧ embed5to7 .X = .Nin ∧
      embed5to7 .O = .Iout ∧ embed5to7 .H = .Nout) ∧
    compose7 .Map .Fin = .Fout ∧
    compose5 .Y .Y = .Y ∧ compose7 .Iin .Iin = .Iin ∧ (∀ s, compose5 .M s = .M) ∧
    (compose7 .Fin .Iin = .Fin ∧ compose7 .Fin .Nin = .Fin ∧ compose7 .Fin .Fin = .Fin) ∧
    compose5 .X .X = .X ∧ compose7 .Nin .Nin = .Iin ∧
    Function.Injective embed3to7In ∧ Function.Injective embed3to7Out ∧
    (∀ a b, embed3to7In a ≠ embed3to7Out b) ∧
    ((∀ s, embed3to7In s ≠ .Map) ∧ (∀ s, embed3to7Out s ≠ .Map)) ∧
    (∀ s, (∃ d, embed3to7In d = s) ∨ s = .Map ∨ (∃ d, embed3to7Out d = s)) ∧
    (sym7Role .Map = .IsGap ∧ SymRole.IsGap ≠ .InSubspace) ∧
    (∀ s, s ≠ .Map → sym7Role s = .InSpace ∨ sym7Role s = .InSubspace) ∧
    compose7 .Map .Map ≠ .Map ∧
    compose7 (compose7 .Map .Map) (compose7 .Map .Map) = compose7 .Map .Map ∧
    (∀ s, compose7 (resolve7 s) (resolve7 s) = resolve7 s) ∧
    (∀ s, resolve7 (resolve7 s) = resolve7 s) ∧
    (∀ s, resolve7 s = .Iin ∨ resolve7 s = .Fin) ∧
    (∀ s, sym3FromDim s = .I ∨ sym3FromDim s = .N ∨ sym3FromDim s = .F) ∧
    (corr5to3 .Y = .I ∧ corr5to3 .M = .F ∧ corr5to3 .X = .N ∧ corr5to3 .O = .I ∧
      corr5to3 .H = .N) ∧
    (∀ s, sym3FromDim (embed5to7 s) = corr5to3 s) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, fun a b h => ?_, fun a b h => ?_, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  · cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  · cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

end TDLean.Symbols.CoqCover60
