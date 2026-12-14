/-
  TDLean.Symbols.CoqCover10 -- the unnamed results of `02-symbol-line/`.

  Every Coq result of `02-symbol-line/` that no earlier ORACLE line named gets a checked
  counterpart here (disposition rows: `docs/migration/dispositions/02-symbol-line.tsv`).

  * `set2sym.v`: the `Sym2` table facts and `set2_master` (TABLE, `decide`).
  * `HalfBakedKernel.v`: the `InfoSystem` record transcribed over `ℚ` (PORTED). Two names
    overclaim: `half_step_until_kernel_empty` is a disjunction always decided by its right
    branch, and `half_step_dichotomy` holds because the limit kernel is `False` by definition.
  * `HalfRayCone.v`: the XOR facts (TABLE). The "forward" and "infinity" count literals
    (`1,2,2,2` and `2,2,2,1`) are **derived** here as fibre sizes: forward = the projection
    `(a,b,c) ↦ (a,b)` restricted to the seven Fano points, infinity = the same after translating
    by the apex `(1,1,1)` (`fwdCount`, `infCount`, `fiber_counts`). The angle/curvature lemmas
    restate literal definitions and are not ported.
  * `HalfStepImplications.v`: the three-symbol and `{I, N}` tables (TABLE); morphisms with a
    phase tag, the deck involution, the "mirror" (PORTED, verbatim records).
  * `HalfStepRecovery.v`: the single routes to ½ are instances of
    `Line.half_step_uniquely_determined` / `Line.half_step_in_R` (COVERED).
  * `VariableEncodingPerStep.v`, `encoding_any_symbol.v` (and its byte-identical copy
    `encoding_any_symbol_variant.v`), `encoding_any_sym_same_same.v`: covered by
    `Line.encode*`, `Line.encode_decode_with_fuel`, `Refutations.encodeRel`.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as the rest of `Symbols`.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TDLean.Symbols.Line
import TDLean.Symbols.Square
import TDLean.Symbols.Refutations
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Symbols.CoqCover10

/-! ## `set2sym.v` -/

section Set2
open TDLean.Symbols.Line

/-- The `Sym2` table and the Boolean identities of `set2sym.v`.
  ORACLE: 02-symbol-line/set2sym.v : set2_two_symbols set2_distinct set2_total set2_zero_is_OR_identity set2_one_is_AND_identity set2_zero_absorbs_AND set2_closed -/
theorem set2_table :
    (∃ a b : Sym2, a ≠ b) ∧ Sym2.S_zero ≠ Sym2.S_one ∧
      (∀ s : Sym2, s = .S_zero ∨ s = .S_one) ∧
      (∀ b : Bool, (false || b) = b) ∧ (∀ b : Bool, (true && b) = b) ∧
      (∀ b : Bool, (false && b) = false) ∧
      (∀ a b : Sym2, Sym2.compose2 a b = .S_zero ∨ Sym2.compose2 a b = .S_one) := by
  decide

/-- `set2_master`, verbatim (its last conjunct is `1 + 1 = 2`).
  ORACLE: 02-symbol-line/set2sym.v : set2_master -/
theorem set2_master :
    (∃ a b : Sym2, a ≠ b) ∧ Sym2.S_zero ≠ Sym2.S_one ∧
      ((false || true) = true ∧ (true && false) = false) ∧
      (Sym2.S_zero ≠ Sym2.S_one ∧ (∀ s : Sym2, s = .S_zero ∨ s = .S_one) ∧
        (∀ s₁ s₂ s₃ : Sym2, s₁ = s₂ ∨ s₂ = s₃ ∨ s₁ = s₃)) ∧
      (∀ a b : Sym2, Sym2.compose2 a b = .S_zero ∨ Sym2.compose2 a b = .S_one) ∧
      (1 + 1 = 2) := by
  decide

end Set2

/-! ## `HalfBakedKernel.v` -/

/-- `HalfBakedKernel.v : InfoSystem`, verbatim. -/
structure InfoSystem where
  domain : ℕ → Prop
  kernel : ℕ → Prop
  kernel_subset : ∀ p, kernel p → domain p

namespace InfoSystem

/-- `kernel_empty`. -/
def KernelEmpty (F : InfoSystem) : Prop := ∀ p, ¬ F.kernel p

/-- `witnesses_half_step`. -/
def WitnessesHalfStep (F : InfoSystem) (d : ℕ → ℚ) (p : ℕ) : Prop :=
  F.kernel p ∧ d p = 1 - d p

/-- `reflection_symmetric`. -/
def ReflectionSymmetric (F : InfoSystem) (d : ℕ → ℚ) : Prop :=
  ∃ p, F.kernel p ∧ d p = 1 - d p

/-- `step`, verbatim. -/
def step (F : InfoSystem) : InfoSystem :=
  ⟨fun p => F.domain p ∨ F.kernel p, fun p => F.kernel p ∧ ¬ F.domain p,
   fun _ h => Or.inr h.1⟩

/-- `tower`, verbatim. -/
def tower (F0 : InfoSystem) : ℕ → InfoSystem
  | 0 => F0
  | n + 1 => step (tower F0 n)

/-- `tower_limit`, verbatim: the kernel is `False` by definition. -/
def towerLimit (F0 : InfoSystem) : InfoSystem :=
  ⟨fun p => ∃ n, (tower F0 n).domain p, fun _ => False, fun _ h => h.elim⟩

/-- ORACLE: 02-symbol-line/HalfBakedKernel.v : witness_is_at_half -/
theorem witness_is_at_half (F : InfoSystem) (d : ℕ → ℚ) (p : ℕ)
    (h : F.WitnessesHalfStep d p) : d p = 1 / 2 := by
  have := h.2; linarith

/-- ORACLE: 02-symbol-line/HalfBakedKernel.v : half_step_baked_in -/
theorem half_step_baked_in (F : InfoSystem) (d : ℕ → ℚ) (h : F.ReflectionSymmetric d) :
    ∃ p, F.kernel p ∧ d p = 1 / 2 := by
  obtain ⟨p, hk, he⟩ := h
  exact ⟨p, hk, by linarith⟩

/-- Same statement; the disjunction is always settled by its right branch (no case split on
  the kernel happens), so the name's "until" carries no content.
  ORACLE: 02-symbol-line/HalfBakedKernel.v : half_step_until_kernel_empty -/
theorem half_step_until_kernel_empty (F : InfoSystem) (d : ℕ → ℚ) :
    F.KernelEmpty ∨ (F.ReflectionSymmetric d → ∃ p, F.kernel p ∧ d p = 1 / 2) :=
  Or.inr (half_step_baked_in F d)

/-- Same statement; both halves hold because `tower_limit`'s kernel is `False` by definition.
  ORACLE: 02-symbol-line/HalfBakedKernel.v : half_step_dichotomy -/
theorem half_step_dichotomy (F0 : InfoSystem) (d : ℕ → ℚ) :
    (∀ p, ¬ (towerLimit F0).kernel p) ∧ (∀ p, ¬ (towerLimit F0).WitnessesHalfStep d p) :=
  ⟨fun _ h => h, fun _ h => h.1⟩

end InfoSystem

/-! ## `HalfRayCone.v` -/

section HalfRay
open TDLean.Symbols.Refutations (xb pFwd v2xor)
open TDLean.Symbols.Square (V3 Cell proj)

/-- `HalfRayCone.v : v3_xor`, verbatim on `ℕ³` (bits via `Refutations.xb`). -/
def v3xor (u v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (xb u.1 v.1, xb u.2.1 v.2.1, xb u.2.2 v.2.2)

/-- `complement d = v3_xor d FP_Map`. -/
def complement (d : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := v3xor d (1, 1, 1)

/-- The XOR table of `HalfRayCone.v` (`FP_I_in = (1,0,0)`, `FP_N_in = (0,1,0)`,
  `FP_F_in = (0,0,1)`, `FP_Map = (1,1,1)`, `FP_I_out = (1,1,0)`, `FP_N_out = (0,1,1)`,
  `FP_F_out = (1,0,1)`, `DIAG = (1,1)`).
  ORACLE: 02-symbol-line/HalfRayCone.v : fano_pair_1 fano_pair_2 fano_pair_3 pair_xor_is_map_1 pair_xor_is_map_2 pair_xor_is_map_3 pair_cells_xor_to_diag_1 pair_cells_xor_to_diag_2 pair_cells_xor_to_diag_3 map_self_contributes_to_diag diag_without_map three_antipodal_pairs -/
theorem halfRay_xor_table :
    (complement (0, 0, 1) = (1, 1, 0) ∧ complement (1, 0, 0) = (0, 1, 1) ∧
      complement (0, 1, 0) = (1, 0, 1)) ∧
    (v3xor (0, 0, 1) (1, 1, 0) = (1, 1, 1) ∧ v3xor (1, 0, 0) (0, 1, 1) = (1, 1, 1) ∧
      v3xor (0, 1, 0) (1, 0, 1) = (1, 1, 1)) ∧
    (v2xor (pFwd (0, 0, 1)) (pFwd (1, 1, 0)) = (1, 1) ∧
      v2xor (pFwd (1, 0, 0)) (pFwd (0, 1, 1)) = (1, 1) ∧
      v2xor (pFwd (0, 1, 0)) (pFwd (1, 0, 1)) = (1, 1)) ∧
    pFwd (1, 1, 1) = (1, 1) ∧
    (pFwd (1, 1, 0) = (1, 1) ∧ pFwd (1, 0, 0) ≠ (1, 1) ∧ pFwd (0, 1, 0) ≠ (1, 1) ∧
      pFwd (0, 0, 1) ≠ (1, 1) ∧ pFwd (0, 1, 1) ≠ (1, 1) ∧ pFwd (1, 0, 1) ≠ (1, 1)) := by
  decide

/-- Forward count over a cell: Fano points (nonzero vectors of `𝔽₂³`) projecting onto it. -/
def fwdCount (c : Cell) : ℕ := (Finset.univ.filter fun v : V3 => v ≠ 0 ∧ proj v = c).card

/-- Infinity count: the same after reflecting through the apex `(1,1,1)`. -/
def infCount (c : Cell) : ℕ :=
  (Finset.univ.filter fun v : V3 => v ≠ 0 ∧ proj (v + (1, 1, 1)) = c).card

/-- The literals `fwd_count_* = 1,2,2,2` and `inf_count_* = 2,2,2,1` of `HalfRayCone.v:200-209`
  are fibre sizes (`ZERO, REAL, IMAG, DIAG = (0,0), (1,0), (0,1), (1,1)`). -/
theorem fiber_counts :
    fwdCount (0, 0) = 1 ∧ fwdCount (1, 0) = 2 ∧ fwdCount (0, 1) = 2 ∧ fwdCount (1, 1) = 2 ∧
      infCount (0, 0) = 2 ∧ infCount (1, 0) = 2 ∧ infCount (0, 1) = 2 ∧ infCount (1, 1) = 1 := by
  decide

/-- The half-ray relations, with the counts derived rather than written down.
  `half_ray_preserved_every_level` quantifies over a level `N` it never uses.
  ORACLE: 02-symbol-line/HalfRayCone.v : half_ray_diag half_ray_zero dead_zones_equal total_diag_rays cone_fractions half_ray_preserved_every_level -/
theorem half_ray_counts :
    (fwdCount (1, 1) = 2 ∧ infCount (1, 1) = 1 ∧ fwdCount (1, 1) = 2 * infCount (1, 1)) ∧
    (fwdCount (0, 0) = 1 ∧ infCount (0, 0) = 2 ∧ infCount (0, 0) = 2 * fwdCount (0, 0)) ∧
    (fwdCount (1, 0) = infCount (1, 0) ∧ fwdCount (0, 1) = infCount (0, 1)) ∧
    fwdCount (1, 1) + infCount (1, 1) = 3 ∧
    (fwdCount (1, 1) * 3 = 2 * (fwdCount (1, 1) + infCount (1, 1)) ∧
      infCount (1, 1) * 3 = 1 * (fwdCount (1, 1) + infCount (1, 1))) ∧
    (∀ N : ℕ, N ≥ 1 → 2 * (fwdCount (1, 1) - 1) = 2 * infCount (1, 1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := fiber_counts
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact ⟨by decide, by decide, by decide, by decide, by decide, fun _ _ => rfl⟩

/-- The summary conjunction; its numerology conjuncts (`6 + 1 = 7`, the angles `0 < 45 < 180`,
  `45 = (0 + 90) / 2`, `3 · 2 = 6`) are literal arithmetic.
  ORACLE: 02-symbol-line/HalfRayCone.v : half_ray_cone_equation -/
theorem half_ray_cone_equation :
    (v3xor (0, 0, 1) (1, 1, 0) = (1, 1, 1) ∧ v3xor (1, 0, 0) (0, 1, 1) = (1, 1, 1) ∧
      v3xor (0, 1, 0) (1, 0, 1) = (1, 1, 1)) ∧
    (v2xor (pFwd (0, 0, 1)) (pFwd (1, 1, 0)) = (1, 1) ∧
      v2xor (pFwd (1, 0, 0)) (pFwd (0, 1, 1)) = (1, 1) ∧
      v2xor (pFwd (0, 1, 0)) (pFwd (1, 0, 1)) = (1, 1)) ∧
    (fwdCount (1, 1) = 2 ∧ infCount (1, 1) = 1 ∧ fwdCount (1, 1) = 2 * infCount (1, 1)) ∧
    (fwdCount (0, 0) = 1 ∧ infCount (0, 0) = 2 ∧ infCount (0, 0) = 2 * fwdCount (0, 0)) ∧
    (fwdCount (1, 0) = infCount (1, 0) ∧ fwdCount (0, 1) = infCount (0, 1)) ∧
    fwdCount (1, 1) + infCount (1, 1) = 3 ∧ (6 + 1 = 7) ∧ (6 = 6) ∧
    ((0 : ℕ) < 45 ∧ (45 : ℕ) < 180 ∧ (45 : ℕ) = (0 + 90) / 2) ∧ (3 * 2 = 6) := by
  obtain ⟨-, x1, x2, -⟩ := halfRay_xor_table
  obtain ⟨c1, c2, c3, c4, _⟩ := half_ray_counts
  exact ⟨x1, x2, c1, c2, c3, c4, by decide, rfl, by decide, rfl⟩

end HalfRay

/-! ## `HalfStepImplications.v` -/

/-- `HalfStepImplications.v : Sym`, verbatim. -/
inductive Sym | I_s | N_s | F_s
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym :=
  ⟨Sym.enumList, fun x => List.mem_of_getElem? (Sym.enumList_getElem?_ctorIdx_eq x)⟩

namespace Sym

/-- `op`, verbatim. -/
def op : Sym → Sym → Sym
  | I_s, x => x
  | x, I_s => x
  | N_s, N_s => I_s
  | F_s, _ => F_s
  | _, F_s => F_s

/-- `flip_phase`, verbatim. -/
def flip : Sym → Sym
  | I_s => N_s
  | N_s => I_s
  | F_s => F_s

end Sym

/-- The three-symbol table and the `{I, N}` group axioms (`IN = Line.IN`).
  ORACLE: 02-symbol-line/HalfStepImplications.v : half_step_law I_left_id I_right_id N_self_inverse IN_assoc IN_left_id IN_right_id IN_inverses -/
theorem halfStep_table :
    Sym.op .N_s .N_s = .I_s ∧ (∀ x, Sym.op .I_s x = x) ∧ (∀ x, Sym.op x .I_s = x) ∧
      (∀ a b c : Line.IN, Line.IN.op a (Line.IN.op b c) = Line.IN.op (Line.IN.op a b) c) ∧
      (∀ x, Line.IN.op .elt_I x = x) ∧ (∀ x, Line.IN.op x .elt_I = x) ∧
      (∀ x, ∃ y, Line.IN.op x y = .elt_I ∧ Line.IN.op y x = .elt_I) := by
  decide

/-- `Mor A B`: a function with a phase tag, verbatim. -/
structure Mor (A B : Type*) where
  arrow : A → B
  ph : Sym

/-- `half_step`: flip the phase, keep the arrow. -/
def Mor.halfStep {A B : Type*} (f : Mor A B) : Mor A B := ⟨f.arrow, Sym.flip f.ph⟩

/-- `id_I`, `id_N`. -/
def idI (A : Type*) : Mor A A := ⟨id, .I_s⟩
def idN (A : Type*) : Mor A A := ⟨id, .N_s⟩

/-- `TPoint X`: a point with a phase in `{I, N}`; `half_step_pt` multiplies the phase by `N`. -/
structure TPoint (X : Type*) where
  loc : X
  pphase : Line.IN

def TPoint.halfStep {X : Type*} (p : TPoint X) : TPoint X := ⟨p.loc, Line.IN.op p.pphase .elt_N⟩

/-- `TProp`: a proposition with a phase; `mirror` multiplies the phase by `N`. -/
structure TProp where
  underlying : Prop
  proofPhase : Line.IN

def TProp.mirror (P : TProp) : TProp := ⟨P.underlying, Line.IN.op P.proofPhase .elt_N⟩

/-- The phase-tag structures of `HalfStepImplications.v` (verbatim statements). The deck
  transformation is free and of order 2, so every fibre of `TPoint X → X` has two points.
  ORACLE: 02-symbol-line/HalfStepImplications.v : half_step_involution id_I_id_N_same_arrow id_I_id_N_distinct_phase half_step_swaps_identities deck_involution deck_free fiber_size_two mirror_involution mirror_same_prop mirror_flips_phase -/
theorem halfStep_tags :
    (∀ (A B : Type) (f : Mor A B), f.halfStep.halfStep = f) ∧
    (∀ A : Type, (idI A).arrow = (idN A).arrow) ∧ (∀ A : Type, (idI A).ph ≠ (idN A).ph) ∧
    (∀ A : Type, (idI A).halfStep = idN A ∧ (idN A).halfStep = idI A) ∧
    (∀ (X : Type) (p : TPoint X), p.halfStep.halfStep = p) ∧
    (∀ (X : Type) (p : TPoint X), p.halfStep ≠ p) ∧
    (∀ (X : Type) (x : X), ∃ p₁ p₂ : TPoint X,
      p₁ ≠ p₂ ∧ p₁.loc = x ∧ p₂.loc = x ∧ p₁.halfStep = p₂) ∧
    (∀ P : TProp, P.mirror.mirror = P) ∧ (∀ P : TProp, P.mirror.underlying = P.underlying) ∧
    (∀ P : TProp, P.mirror.proofPhase ≠ P.proofPhase) := by
  refine ⟨?_, fun _ => rfl, fun _ h => (by cases h), fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_,
    fun _ => rfl, ?_⟩
  · rintro A B ⟨a, p⟩; cases p <;> rfl
  · rintro X ⟨x, p⟩; cases p <;> rfl
  · rintro X ⟨x, p⟩ h; cases p <;> cases congrArg TPoint.pphase h
  · intro X x; exact ⟨⟨x, .elt_I⟩, ⟨x, .elt_N⟩, fun h => (by cases congrArg TPoint.pphase h),
      rfl, rfl, rfl⟩
  · rintro ⟨u, p⟩; cases p <;> rfl
  · rintro ⟨u, p⟩ h; cases p <;> cases h

/-- `half_step_unification`, verbatim.
  ORACLE: 02-symbol-line/HalfStepImplications.v : half_step_unification -/
theorem half_step_unification :
    Line.IN.op .elt_N .elt_N = .elt_I ∧
    (∀ (A B : Type) (f : Mor A B), f.halfStep.halfStep = f) ∧
    (∀ (X : Type) (p : TPoint X), p.halfStep.halfStep = p ∧ p.halfStep ≠ p) ∧
    (∀ P : TProp, P.mirror.mirror = P ∧ P.mirror.underlying = P.underlying) :=
  have h := halfStep_tags
  ⟨rfl, h.1, fun X p => ⟨h.2.2.2.2.1 X p, h.2.2.2.2.2.1 X p⟩,
   fun P => ⟨h.2.2.2.2.2.2.2.1 P, h.2.2.2.2.2.2.2.2.1 P⟩⟩

/-! ## `HalfStepRecovery.v`: each route is an instance of `Line.half_step_uniquely_determined` -/

/-- Literal checks. ORACLE: 02-symbol-line/HalfStepRecovery.v : half_is_reflection_fixed diagonal_normalized unit_interval_mean -/
theorem halfStepRecovery_literals :
    (1 / 2 : ℚ) = 1 - 1 / 2 ∧ (45 / 90 : ℚ) = 1 / 2 ∧ ((0 + 1) / 2 : ℚ) = 1 / 2 := by
  norm_num

private theorem half_q : (1 / 2 : ℚ) = (0 + 1) / 2 := by norm_num

/-- ORACLE: 02-symbol-line/HalfStepRecovery.v : self_inverse_step -/
theorem self_inverse_step (x : ℚ) (h : x + x = 1) : x = 1 / 2 := by
  have := Line.half_step_uniquely_determined (1 / 2) x (1 / 2) (1 / 2) (1 / 2)
    (by norm_num) h half_q half_q (by norm_num)
  exact this.2.1.trans (this.2.2.1.trans (this.2.2.2.1.trans this.2.2.2.2))

/-- ORACLE: 02-symbol-line/HalfStepRecovery.v : spectral_zero -/
theorem spectral_zero (x : ℚ) (h : 2 * x - 1 = 0) : x = 1 / 2 :=
  (Line.half_step_uniquely_determined (1 / 2) (1 / 2) (1 / 2) (1 / 2) x
    (by norm_num) (by norm_num) half_q half_q h).2.2.2.2

private theorem refl_half (s : ℚ) (h : s = 1 - s) : s = 1 / 2 := by
  have := Line.half_step_uniquely_determined s (1 / 2) (1 / 2) (1 / 2) (1 / 2)
    h (by norm_num) half_q half_q (by norm_num)
  exact this.1.trans (this.2.1.trans (this.2.2.1.trans (this.2.2.2.1.trans this.2.2.2.2)))

/-- ORACLE: 02-symbol-line/HalfStepRecovery.v : half_step_unique -/
theorem half_step_unique (s t : ℚ) (hs : s = 1 - s) (ht : t = 1 - t) : s = t :=
  (refl_half s hs).trans (refl_half t ht).symm

/-- ORACLE: 02-symbol-line/HalfStepRecovery.v : bisector_of_axes -/
theorem bisector_of_axes (a b : ℚ) (ha : a = 0) (hb : b = 1) : (a + b) / 2 = 1 / 2 := by
  subst ha hb; norm_num

/-- The three real routes, from `Line.half_step_in_R`.
  ORACLE: 02-symbol-line/HalfStepRecovery.v : reflection_fixed_point_R self_inverse_step_R spectral_zero_R -/
theorem halfStep_R (x : ℝ) :
    (x = 1 - x → x = 1 / 2) ∧ (x + x = 1 → x = 1 / 2) ∧ (2 * x - 1 = 0 → x = 1 / 2) :=
  ⟨fun h => Line.half_step_in_R x (.inl h), fun h => Line.half_step_in_R x (.inr (.inl h)),
   fun h => Line.half_step_in_R x (.inr (.inr h))⟩

/-! ## `VariableEncodingPerStep.v` -/

/-- `nth_bit`, verbatim. -/
def nthBit (n : ℕ) : ℕ → ℕ
  | 0 => n % 2
  | k + 1 => nthBit (n / 2) k

/-- ORACLE: 02-symbol-line/VariableEncodingPerStep.v : single_level_round_trip -/
theorem single_level_round_trip (r i : ℕ) (hi : i ≤ 1) :
    (2 * r + i) / 2 = r ∧ (2 * r + i) % 2 = i :=
  Line.halfstep_encoding_perfect r i hi

theorem nthBit_le (n k : ℕ) : nthBit n k ≤ 1 := by
  induction k generalizing n with
  | zero => exact Nat.le_of_lt_succ (Nat.mod_lt n two_pos)
  | succ k ih => exact ih _

/-- ORACLE: 02-symbol-line/VariableEncodingPerStep.v : bit_0 bit_1 nth_bit_bounded variable_encoding_per_step -/
theorem variable_encoding_per_step (n : ℕ) :
    (∀ k, nthBit n k ≤ 1) ∧ nthBit n 0 = n % 2 ∧ nthBit n 1 = n / 2 % 2 ∧
      (∀ fuel, n < 2 ^ fuel → Line.decodeMulti (Line.encodeWithFuel fuel n) = n) :=
  ⟨nthBit_le n, rfl, rfl, fun f h => Line.encode_decode_with_fuel f n h⟩

/-! ## `encoding_any_symbol.v` (= `encoding_any_symbol_variant.v`, byte-identical) -/

/-- ORACLE: 02-symbol-line/encoding_any_symbol.v : integer_and_halfstep_disjoint encoding_no_collision encoding_covers_2n
  ORACLE: 02-symbol-line/encoding_any_symbol_variant.v : integer_and_halfstep_disjoint encoding_no_collision encoding_covers_2n -/
theorem encoding_any_symbol_facts :
    (∀ h : ℕ, (h % 2 == 0) = true ↔ (h % 2 == 1) = false) ∧
    (∀ s₁ s₂ r₁ r₂ : ℕ, r₁ ≠ r₂ → Line.encode r₁ (s₁ % 2) ≠ Line.encode r₂ (s₂ % 2)) ∧
    (∀ n : ℕ, ((List.range (2 * n)).map fun k => k).length = 2 * n) := by
  refine ⟨fun h => ?_, fun s₁ s₂ r₁ r₂ hr he => hr ?_,
    fun n => by rw [List.length_map, List.length_range]⟩
  · rcases Nat.mod_two_eq_zero_or_one h with h0 | h0 <;> rw [h0] <;> decide
  · exact (Line.encode_injective r₁ r₂ _ _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
      (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) he).1

/-! ## `encoding_any_sym_same_same.v` -/

section SameSame
open TDLean.Foundations.Tables (Sym2 law2)
open TDLean.Symbols.Refutations (encodeRel)

/-- ORACLE: 02-symbol-line/encoding_any_sym_same_same.v : same_symbol_different_positions encoding_encodes_relations_not_symbols -/
theorem same_same_facts :
    (∀ r : ℕ, encodeRel r .Zero .Zero ≠ encodeRel r .One .Zero) ∧
    (∀ (r : ℕ) (a b : Sym2), encodeRel r a b =
      2 * r + (match law2 a b with | .One => 1 | .Zero => 0)) :=
  ⟨fun r h => by
    simp only [encodeRel, TDLean.Foundations.Tables.infoBit, law2] at h; omega,
   fun _ _ _ => rfl⟩

end SameSame

end TDLean.Symbols.CoqCover10
