/-
  TDLean.Symbols.CoqCover11 -- the unnamed results of `04-symbol-square/` (all files except
  `triadic_complex_numbers.v`, which is `CoqCover12`).

  * `set4sym.v`: the `Sym4`/`Cell` tables, the axis swap, the metric, the prism (TABLE). The
    "standing wave" literals of `set4_is_square` are derived as fibre counts
    (`CoqCover10.fwdCount`, `infCount`). `set4_only_DIAG_on_diagonal` overclaims: it is a
    disjunction proved by its right branch, and `ZERO` is on the diagonal too
    (`set4_ZERO_also_diagonal`).
  * `DegenerateFace.v`: face/symbol tables (TABLE); the counts `7` and `4` are derived
    (`fano_square_counts`: seven Fano points, four cells).
  * `InfinityThroughApex.v`: the landing table (TABLE). **Two more false statements**:
    `holographic_invariant` is proved in Rocq from the Admitted, false
    `combined_always_xor_diag`, and the master theorem `infinity_through_apex` contains it and the
    false `apex_transform_involution` as conjuncts; both fail at `d = (2, 0, 0)`
    (`holographic_invariant_false`, `infinity_through_apex_false`). True over `𝔽₂`:
    `Refutations.apex_mod_two`.
  * `CircleToSquare_3to7_Morphism.v`: injectivity/disjointness of the unfolding, the `ℤ/3`
    rotation table, the `sym7_compose` facts (TABLE). `unfolding_functor` states no functor.
  * `diagonal_comparator.v`: **`fixed_iff_diag` (Admitted) is false**: the "swap" `T` is the
    identity, so `T p = p` always while `diag (0, 1)` fails (`fixed_iff_diag_false`).
    `swap_involution` holds only because `T` is the identity.
  * `zero_degenerate.v`: `zero_is_bottom` (Aborted in Rocq) is **false** (`zero_is_bottom_false`);
    `pred_zero_is_degenerate` (Admitted) is true classically (proved here).

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TDLean.Symbols.CoqCover10
import TDLean.Core.ListDecide

namespace TDLean.Symbols.CoqCover11

open TDLean.Symbols.Refutations (xb pFwd v2xor throughApex)

/-! ## `set4sym.v` -/

/-- `Sym4`, verbatim. -/
inductive Sym4 | S_F | S_I | S_N | S_Div
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym4 :=
  ⟨Sym4.enumList, fun x => List.mem_of_getElem? (Sym4.enumList_getElem?_ctorIdx_eq x)⟩

/-- `Cell`, verbatim. -/
inductive Cell | ZERO | REAL | IMAG | DIAG
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Cell :=
  ⟨Cell.enumList, fun x => List.mem_of_getElem? (Cell.enumList_getElem?_ctorIdx_eq x)⟩

namespace Cell

/-- `cell_to_pt`. -/
def toPt : Cell → ℕ × ℕ
  | ZERO => (0, 0) | REAL => (1, 0) | IMAG => (0, 1) | DIAG => (1, 1)

/-- `swap_cell`. -/
def swap : Cell → Cell
  | ZERO => ZERO | REAL => IMAG | IMAG => REAL | DIAG => DIAG

/-- `rotate_by_i`. -/
def rot : ℕ → Cell → Cell
  | 0, c => c
  | n + 1, c => swap (rot n c)

/-- `cell_dist_sq`. -/
def distSq (a b : Cell) : ℕ :=
  let dx := if a.toPt.1 = b.toPt.1 then 0 else 1
  let dy := if a.toPt.2 = b.toPt.2 then 0 else 1
  dx * dx + dy * dy

/-- `prism` on `ℕ³`, verbatim. -/
def prism (v : ℕ × ℕ × ℕ) : Cell :=
  match v.1, v.2.1 with
  | 0, 0 => ZERO
  | 1, 0 => REAL
  | 0, 1 => IMAG
  | _, _ => DIAG

/-- `cell_xor`, verbatim. -/
def xor : Cell → Cell → Cell
  | ZERO, c => c
  | c, ZERO => c
  | DIAG, DIAG => ZERO
  | REAL, IMAG => DIAG
  | IMAG, REAL => DIAG
  | REAL, REAL => ZERO
  | IMAG, IMAG => ZERO
  | DIAG, REAL => IMAG
  | REAL, DIAG => IMAG
  | DIAG, IMAG => REAL
  | IMAG, DIAG => REAL

/-- `P_inf d = prism (v3_xor d FP_Map)`. -/
def pInf (d : ℕ × ℕ × ℕ) : Cell := prism (CoqCover10.v3xor d (1, 1, 1))

end Cell

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2); not
-- around `apex_table`, whose `Fin 2` quantifier is decided axiom-free by the core instance
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- The finite tables of `set4sym.v` (`on_diagonal p := p.1 = p.2`).
  ORACLE: 04-symbol-square/set4sym.v : set4_four_symbols set4_all_distinct set4_four_cells set4_square_cardinality set4_DIAG_on_diagonal set4_only_DIAG_on_diagonal set4_ZERO_also_diagonal set4_off_diagonal set4_swap_cell_involution set4_diagonal_cells_fixed set4_offdiag_cells_swap set4_i_squared set4_metric_REAL_IMAG set4_metric_ZERO_DIAG set4_metric_ZERO_REAL set4_diagonal_equidistant -/
theorem set4_table :
    (∀ s : Sym4, s = .S_F ∨ s = .S_I ∨ s = .S_N ∨ s = .S_Div) ∧
    (Sym4.S_F ≠ .S_I ∧ Sym4.S_I ≠ .S_N ∧ Sym4.S_F ≠ .S_N ∧ Sym4.S_F ≠ .S_Div ∧
      Sym4.S_I ≠ .S_Div ∧ Sym4.S_N ≠ .S_Div) ∧
    (∀ c : Cell, c = .ZERO ∨ c = .REAL ∨ c = .IMAG ∨ c = .DIAG) ∧
    [Cell.ZERO, .REAL, .IMAG, .DIAG].length = 4 ∧
    Cell.DIAG.toPt.1 = Cell.DIAG.toPt.2 ∧
    (Cell.ZERO.toPt.1 = Cell.ZERO.toPt.2 ∨ Cell.REAL.toPt.1 ≠ Cell.REAL.toPt.2 ∧
      Cell.IMAG.toPt.1 ≠ Cell.IMAG.toPt.2 ∧ Cell.DIAG.toPt.1 = Cell.DIAG.toPt.2) ∧
    Cell.ZERO.toPt.1 = Cell.ZERO.toPt.2 ∧
    (Cell.REAL.toPt.1 ≠ Cell.REAL.toPt.2 ∧ Cell.IMAG.toPt.1 ≠ Cell.IMAG.toPt.2) ∧
    (∀ c : Cell, c.swap.swap = c) ∧
    (Cell.ZERO.swap = .ZERO ∧ Cell.DIAG.swap = .DIAG) ∧
    (Cell.REAL.swap = .IMAG ∧ Cell.IMAG.swap = .REAL) ∧
    (Cell.rot 2 .REAL = .REAL ∧ Cell.rot 2 .IMAG = .IMAG ∧ Cell.rot 2 .ZERO = .ZERO ∧
      Cell.rot 2 .DIAG = .DIAG) ∧
    Cell.distSq .REAL .IMAG = 2 ∧ Cell.distSq .ZERO .DIAG = 2 ∧ Cell.distSq .ZERO .REAL = 1 ∧
    Cell.distSq .ZERO .DIAG = Cell.distSq .REAL .IMAG := by
  decide

/-- The prism of the seven Fano points (`FP_Fin = (0,0,1)`, `FP_Iin = (1,0,0)`,
  `FP_Fout = (1,0,1)`, `FP_Nin = (0,1,0)`, `FP_Nout = (0,1,1)`, `FP_Map = (1,1,1)`,
  `FP_Iout = (1,1,0)`).
  ORACLE: 04-symbol-square/set4sym.v : set4_prism_ZERO set4_prism_REAL1 set4_prism_REAL2 set4_prism_IMAG1 set4_prism_IMAG2 set4_prism_DIAG1 set4_prism_DIAG2 -/
theorem set4_prism_table :
    Cell.prism (0, 0, 1) = .ZERO ∧ Cell.prism (1, 0, 0) = .REAL ∧
      Cell.prism (1, 0, 1) = .REAL ∧ Cell.prism (0, 1, 0) = .IMAG ∧
      Cell.prism (0, 1, 1) = .IMAG ∧ Cell.prism (1, 1, 1) = .DIAG ∧
      Cell.prism (1, 1, 0) = .DIAG := by
  decide

/-- `set4_is_square`, with the standing-wave literals (`fwd_ZERO = 1`, `fwd_DIAG = 2`,
  `inf_ZERO = 2`, `inf_DIAG = 1`) replaced by the fibre counts they are.
  ORACLE: 04-symbol-square/set4sym.v : set4_is_square -/
theorem set4_is_square :
    (Sym4.S_F ≠ .S_I ∧ Sym4.S_I ≠ .S_N ∧ Sym4.S_F ≠ .S_N ∧ Sym4.S_F ≠ .S_Div ∧
      Sym4.S_I ≠ .S_Div ∧ Sym4.S_N ≠ .S_Div) ∧
    (∀ p : ℕ × ℕ, p.swap.swap = p) ∧ (∀ p : ℕ × ℕ, p.swap = p ↔ p.1 = p.2) ∧
    [Cell.ZERO, .REAL, .IMAG, .DIAG].length = 4 ∧
    Cell.DIAG.toPt.1 = Cell.DIAG.toPt.2 ∧
    (Cell.REAL.toPt.1 ≠ Cell.REAL.toPt.2 ∧ Cell.IMAG.toPt.1 ≠ Cell.IMAG.toPt.2) ∧
    (∀ c : Cell, c.swap.swap = c) ∧
    (Cell.prism (1, 1, 1) = .DIAG ∧ Cell.prism (0, 0, 1) = .ZERO) ∧
    (Cell.xor (Cell.prism (1, 1, 1)) (Cell.pInf (1, 1, 1)) = .DIAG ∧
      Cell.xor (Cell.prism (0, 0, 1)) (Cell.pInf (0, 0, 1)) = .DIAG) ∧
    (CoqCover10.fwdCount (1, 1) > CoqCover10.infCount (1, 1) ∧
      CoqCover10.fwdCount (0, 0) < CoqCover10.infCount (0, 0) ∧
      CoqCover10.fwdCount (1, 1) - CoqCover10.infCount (1, 1) =
        CoqCover10.infCount (0, 0) - CoqCover10.fwdCount (0, 0)) ∧
    (1 * 7 = 7 * 1) := by
  obtain ⟨h0, -, -, h3, h4, -, -, h7⟩ := CoqCover10.fiber_counts
  rw [h0, h3, h4, h7]
  refine ⟨by decide, fun _ => rfl, TDLean.Symbols.Refutations.swap_fixed_iff_diag, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩

/-! ## `DegenerateFace.v` -/

/-- `PyramidFace`, verbatim. -/
inductive Face | FI | FN | IN | Base
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Face :=
  ⟨Face.enumList, fun x => List.mem_of_getElem? (Face.enumList_getElem?_ctorIdx_eq x)⟩

/-- `face_symbol`, verbatim (`Sym3` of `DegenerateFace.v` is `CoqCover10.Sym`). -/
def faceSymbol : Face → Option CoqCover10.Sym
  | .FI => some .I_s | .FN => some .N_s | .IN => some .N_s | .Base => none

open CoqCover10.Sym in
/-- The face and `tri_op` tables (`is_degenerate f := f = Base`, `is_visible f := f ≠ Base`,
  `tri_op = CoqCover10.Sym.op`, `f_image s = tri_op F s`). `base_is_vanishing_face` is the
  conjunction of the record's four fields.
  ORACLE: 04-symbol-square/DegenerateFace.v : one_degenerate_face three_visible_faces f_absorbs_left f_absorbs_right base_sees_itself f_image_constant f_endomorphism_collapses base_is_vanishing_face degenerate_has_no_symbol visible_faces_have_symbols f_self_observation_consistent f_self_observation_trivial -/
theorem degenerateFace_table :
    (Face.Base = .Base ∧ Face.FI ≠ .Base ∧ Face.FN ≠ .Base ∧ Face.IN ≠ .Base) ∧
    (Face.FI ≠ .Base ∧ Face.FN ≠ .Base ∧ Face.IN ≠ .Base ∧ ¬ Face.Base ≠ .Base) ∧
    (∀ s, op F_s s = F_s) ∧ (∀ s, op s F_s = F_s) ∧ op F_s F_s = F_s ∧
    (∀ s, op F_s s = F_s) ∧ (∀ a b, op F_s a = op F_s b) ∧
    (¬ Face.Base ≠ .Base ∧ op F_s F_s = F_s ∧ (∀ a b, op F_s a = op F_s b) ∧
      ∀ f : Face, f = .Base → f = .Base) ∧
    faceSymbol .Base = none ∧
    (faceSymbol .FI ≠ none ∧ faceSymbol .FN ≠ none ∧ faceSymbol .IN ≠ none) ∧
    op F_s F_s = F_s ∧ (∀ s, op (op F_s s) F_s = F_s) := by
  decide

open CoqCover10.Sym in
/-- ORACLE: 04-symbol-square/DegenerateFace.v : observer_absorbs_self -/
theorem observer_absorbs_self (observe : CoqCover10.Sym → CoqCover10.Sym)
    (_ : observe F_s = F_s) (s : CoqCover10.Sym) : op F_s (observe s) = F_s := by
  cases observe s <;> rfl

/-- The counts behind `fano_point_count := 7` and `square_point_count := 4`: seven Fano points
  (nonzero vectors of `𝔽₂³`), four cells. With them, `7 ≠ 4`, `7 - 4 = 3`, `4 + 3 = 7`.
  ORACLE: 04-symbol-square/DegenerateFace.v : base_not_fano fano_minus_square_is_faces four_plus_three_is_seven -/
theorem fano_square_counts :
    (Finset.univ.filter fun v : Square.V3 => v ≠ 0).card = 7 ∧ Fintype.card Cell = 4 ∧
      Fintype.card Cell ≠ (Finset.univ.filter fun v : Square.V3 => v ≠ 0).card ∧
      (Finset.univ.filter fun v : Square.V3 => v ≠ 0).card - Fintype.card Cell = 3 ∧
      Fintype.card Cell + ((Finset.univ.filter fun v : Square.V3 => v ≠ 0).card -
        Fintype.card Cell) = (Finset.univ.filter fun v : Square.V3 => v ≠ 0).card := by
  decide

open CoqCover10.Sym in
/-- `fourth_face_is_degenerate`, verbatim but with the counts derived.
  ORACLE: 04-symbol-square/DegenerateFace.v : fourth_face_is_degenerate -/
theorem fourth_face_is_degenerate :
    Face.Base = .Base ∧ (∀ f : Face, f = .Base → f = .Base) ∧ faceSymbol .Base = none ∧
    (∀ f : Face, f ≠ .Base → faceSymbol f ≠ none) ∧ op F_s F_s = F_s ∧
    (∀ a b, op F_s a = op F_s b) ∧
    Fintype.card Cell ≠ (Finset.univ.filter fun v : Square.V3 => v ≠ 0).card ∧
    Fintype.card Cell + 3 = (Finset.univ.filter fun v : Square.V3 => v ≠ 0).card := by
  decide

/-! ## `InfinityThroughApex.v` (on `ℕ³`, as in Rocq) -/

/-- `apex_landing d = P_fwd (through_apex d)`. -/
def apexLanding (d : ℕ × ℕ × ℕ) : ℕ × ℕ := pFwd (throughApex d)

/-- `has_double_zero`, `has_double_diag` over the seven Fano points. -/
def allFano : List (ℕ × ℕ × ℕ) :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, 1, 0), (0, 1, 1), (1, 0, 1)]

/-- `P_fwd` is linear, and the apex landing is `P_fwd` shifted by `DIAG` (both hold on all of
  `ℕ³`, since `xb x 1` and `v2_xor _ (1,1)` agree bitwise by definition).
  ORACLE: 04-symbol-square/InfinityThroughApex.v : prism_linear_xor apex_rotates_by_diag -/
theorem apex_linear (u v d : ℕ × ℕ × ℕ) :
    pFwd (CoqCover10.v3xor u v) = v2xor (pFwd u) (pFwd v) ∧
      apexLanding d = v2xor (pFwd d) (1, 1) := ⟨rfl, rfl⟩

end

/-- The landing table, bands and swaps (`ZERO, REAL, IMAG, DIAG = (0,0), (1,0), (0,1), (1,1)`).
  ORACLE: 04-symbol-square/InfinityThroughApex.v : inf_I_in inf_N_in inf_F_in inf_Map inf_I_out inf_N_out inf_F_out zero_diag_swap diag_zero_swap real_imag_swap imag_real_swap diag_inv_00 diag_inv_01 diag_inv_10 diag_inv_11 inf_bands_correct inf_band_total F_in_is_unique_infinity_critical finite_infinity_duality no_double_zero no_double_diag -/
theorem apex_table :
    (apexLanding (1, 0, 0) = (0, 1) ∧ apexLanding (0, 1, 0) = (1, 0) ∧
      apexLanding (0, 0, 1) = (1, 1) ∧ apexLanding (1, 1, 1) = (0, 0) ∧
      apexLanding (1, 1, 0) = (0, 0) ∧ apexLanding (0, 1, 1) = (1, 0) ∧
      apexLanding (1, 0, 1) = (0, 1)) ∧
    (pFwd (0, 0, 1) = (0, 0) ∧ apexLanding (0, 0, 1) = (1, 1)) ∧
    (pFwd (1, 1, 1) = (1, 1) ∧ apexLanding (1, 1, 1) = (0, 0)) ∧
    (pFwd (1, 0, 0) = (1, 0) ∧ apexLanding (1, 0, 0) = (0, 1)) ∧
    (pFwd (0, 1, 0) = (0, 1) ∧ apexLanding (0, 1, 0) = (1, 0)) ∧
    (∀ a b : Fin 2, v2xor (v2xor (a.val, b.val) (1, 1)) (1, 1) = (a.val, b.val)) ∧
    ((∀ p ∈ [((1 : ℕ), (1 : ℕ), (1 : ℕ)), (1, 1, 0)], apexLanding p = (0, 0)) ∧
      (∀ p ∈ [((0 : ℕ), (1 : ℕ), (0 : ℕ)), (0, 1, 1)], apexLanding p = (1, 0)) ∧
      (∀ p ∈ [((1 : ℕ), (0 : ℕ), (0 : ℕ)), (1, 0, 1)], apexLanding p = (0, 1)) ∧
      (∀ p ∈ [((0 : ℕ), (0 : ℕ), (1 : ℕ))], apexLanding p = (1, 1))) ∧
    (2 + 2 + 2 + 1 = 7) ∧
    (allFano.filter fun d => apexLanding d = (1, 1)) = [(0, 0, 1)] ∧
    ((pFwd (0, 0, 1) = (0, 0) ∧ pFwd (1, 1, 1) = (1, 1)) ∧
      (apexLanding (0, 0, 1) = (1, 1) ∧ apexLanding (1, 1, 1) = (0, 0)) ∧
      (v2xor (pFwd (0, 0, 1)) (1, 1) = apexLanding (0, 0, 1) ∧
        v2xor (pFwd (1, 1, 1)) (1, 1) = apexLanding (1, 1, 1))) ∧
    (allFano.filter fun d => pFwd d = (0, 0) ∧ apexLanding d = (0, 0)) = [] ∧
    (allFano.filter fun d => pFwd d = (1, 1) ∧ apexLanding d = (1, 1)) = [] := by
  decide

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2); not
-- around `apex_table`, whose `Fin 2` quantifier is decided axiom-free by the core instance
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- `holographic_invariant` (proved in Rocq from the Admitted `combined_always_xor_diag`) is
  false at `d = (2, 0, 0)`.
  ORACLE: 04-symbol-square/InfinityThroughApex.v : holographic_invariant -/
theorem holographic_invariant_false :
    ¬ ∀ d : ℕ × ℕ × ℕ, v2xor (pFwd d) (apexLanding d) = (1, 1) :=
  TDLean.Symbols.Refutations.combined_always_xor_diag_false

/-- The master theorem `infinity_through_apex` is false: its fifth and ninth conjuncts are
  `apex_transform_involution` and `holographic_invariant`.
  ORACLE: 04-symbol-square/InfinityThroughApex.v : infinity_through_apex -/
theorem infinity_through_apex_false :
    ¬ ((∀ d, apexLanding d = v2xor (pFwd d) (1, 1)) ∧
      (∀ d, apexLanding (throughApex d) = pFwd d) ∧
      (∀ d, v2xor (pFwd d) (apexLanding d) = (1, 1))) :=
  fun h => holographic_invariant_false h.2.2

/-! ## `CircleToSquare_3to7_Morphism.v` -/

/-- `Sym3` (`I_sym, N_sym, F_sym`), `Sym7`, `Rot3`, verbatim. -/
inductive S3 | I | N | F
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum S3 :=
  ⟨S3.enumList, fun x => List.mem_of_getElem? (S3.enumList_getElem?_ctorIdx_eq x)⟩

inductive S7 | I_in | N_in | F_in | Map | I_out | N_out | F_out
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum S7 :=
  ⟨S7.enumList, fun x => List.mem_of_getElem? (S7.enumList_getElem?_ctorIdx_eq x)⟩

inductive Rot3 | R0 | R1 | R2
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Rot3 :=
  ⟨Rot3.enumList, fun x => List.mem_of_getElem? (Rot3.enumList_getElem?_ctorIdx_eq x)⟩

def unfoldDomain : S3 → S7 | .I => .I_in | .N => .N_in | .F => .F_in
def unfoldCodomain : S3 → S7 | .I => .I_out | .N => .N_out | .F => .F_out

def rotApply : Rot3 → S3 → S3
  | .R0, x => x
  | .R1, .I => .N | .R1, .N => .F | .R1, .F => .I
  | .R2, .I => .F | .R2, .N => .I | .R2, .F => .N

def rotCompose : Rot3 → Rot3 → Rot3
  | .R0, x => x
  | x, .R0 => x
  | .R1, .R1 => .R2
  | .R1, .R2 => .R0
  | .R2, .R1 => .R0
  | .R2, .R2 => .R1

/-- `sym7_compose`, verbatim (first matching clause wins, as in Rocq). -/
def sym7Compose : S7 → S7 → S7
  | .Map, .I_in => .I_out
  | .Map, .F_in => .F_out
  | .I_in, x => x
  | x, .I_in => x
  | .F_in, _ => .F_in
  | _, .F_in => .F_in
  | .N_in, .N_in => .I_in
  | .Map, .Map => .I_in
  | .Map, .N_in => .N_out
  | .Map, .I_out => .I_in
  | .Map, .N_out => .N_in
  | .Map, .F_out => .F_in
  | .I_out, x => x
  | .N_out, .N_out => .I_out
  | .F_out, _ => .F_out
  | _, _ => .I_in

/-- The unfolding and rotation tables; `observer_denom n := n + 1`. `unfolding_functor`
  states no functor: it lists that each unfolded triple has three distinct entries, the middle
  one `Map`, and that `Map ∘ domain = codomain`.
  ORACLE: 04-symbol-square/CircleToSquare_3to7_Morphism.v : unfold_domain_injective unfold_codomain_injective domain_codomain_disjoint map_not_domain map_not_codomain rot3_identity rot3_cyclic rot3_closed unfolding_functor -/
theorem circleToSquare_table :
    (∀ a b, unfoldDomain a = unfoldDomain b → a = b) ∧
    (∀ a b, unfoldCodomain a = unfoldCodomain b → a = b) ∧
    (∀ a b, unfoldDomain a ≠ unfoldCodomain b) ∧ (∀ s, S7.Map ≠ unfoldDomain s) ∧
    (∀ s, S7.Map ≠ unfoldCodomain s) ∧ (∀ s, rotApply .R0 s = s) ∧
    (∀ s, rotApply .R1 (rotApply .R1 (rotApply .R1 s)) = s) ∧
    (∀ a b, rotCompose a b = .R0 ∨ rotCompose a b = .R1 ∨ rotCompose a b = .R2) ∧
    ((∀ s, ∃ d m c : S7, (unfoldDomain s, S7.Map, unfoldCodomain s) = (d, m, c) ∧
        d ≠ m ∧ m ≠ c ∧ d ≠ c) ∧
      (∀ s : S3, (unfoldDomain s, S7.Map, unfoldCodomain s).2.1 = .Map) ∧
      (∀ s, unfoldCodomain s ≠ unfoldDomain s) ∧ (1 + 1 = 2) ∧
      (∀ s, sym7Compose .Map (unfoldDomain s) = unfoldCodomain s)) := by
  decide

/-- The `observer_denom n = n + 1` facts.
  ORACLE: 04-symbol-square/CircleToSquare_3to7_Morphism.v : phonon_descends phonon_never_zero one_phonon_is_half phonon_tower_coincide phonons_discrete -/
theorem phonon_facts :
    (∀ n : ℕ, n + 1 + 1 > n + 1) ∧ (∀ n : ℕ, n + 1 ≥ 1) ∧ 1 + 1 = 2 ∧
      (∀ n : ℕ, n + 1 = n + 1) ∧ (∀ n m : ℕ, n + 1 = m + 1 ↔ n = m) :=
  ⟨fun _ => Nat.lt_succ_self _, fun n => Nat.succ_pos n, rfl, fun _ => rfl,
   fun _ _ => Nat.succ_inj⟩

/-- ORACLE: 04-symbol-square/CircleToSquare_3to7_Morphism.v : circle_to_square_morphism -/
theorem circle_to_square_morphism :
    (∀ s : S3, s = .I ∨ s = .N ∨ s = .F) ∧
    (∀ s : S7, s = .I_in ∨ s = .N_in ∨ s = .F_in ∨ s = .Map ∨ s = .I_out ∨ s = .N_out ∨
      s = .F_out) ∧
    (∀ s : S3, ∃ d c : S7, unfoldDomain s = d ∧ unfoldCodomain s = c ∧ sym7Compose .Map d = c) ∧
    sym7Compose .Map .Map = .I_in ∧ (1 + 1 = 2) ∧ (∀ n m : ℕ, n + 1 = m + 1 → n = m) :=
  ⟨by decide, by decide, by decide, rfl, rfl, fun _ _ h => Nat.succ_inj.1 h⟩

/-! ## `diagonal_comparator.v` -/

/-- ORACLE: 04-symbol-square/diagonal_comparator.v : fixed_iff_diag -- false: `T` is the
  identity, so the left side always holds, and `(0, 1)` is off the diagonal. -/
theorem fixed_iff_diag_false :
    ¬ ∀ p : ℕ × ℕ, TDLean.Symbols.Refutations.T p = p ↔ p.1 = p.2 := fun h =>
  absurd ((h (0, 1)).1 rfl) (by decide)

/-- True, because `T` is the identity (it is not the swap its name suggests).
  ORACLE: 04-symbol-square/diagonal_comparator.v : swap_involution -/
theorem swap_involution (p : ℕ × ℕ) :
    TDLean.Symbols.Refutations.T (TDLean.Symbols.Refutations.T p) = p := rfl

/-! ## `zero_degenerate.v` (`in_interval_conj x := 0 < x ∧ x ≤ 1`) -/

/-- ORACLE: 04-symbol-square/zero_degenerate.v : zero_not_in_interval pred_zero_inter_interval_is_empty zero_strictly_below_interval -/
theorem zero_degenerate_facts :
    ¬ ((0 : ℝ) < 0 ∧ (0 : ℝ) ≤ 1) ∧
    (fun x : ℝ => x = 0 ∧ (0 < x ∧ x ≤ 1)) = (fun _ => False) ∧
    ¬ ∀ x : ℝ, (0 < x ∧ x ≤ 1) → x = 0 := by
  refine ⟨fun h => lt_irrefl _ h.1, funext fun x => propext ⟨fun ⟨h0, h1, _⟩ => ?_, False.elim⟩,
    fun h => ?_⟩
  · subst h0; exact lt_irrefl _ h1
  · have := h (1 / 2) ⟨by norm_num, by norm_num⟩; norm_num at this

/-- `zero_is_bottom` (Aborted in Rocq): `{0} ∩ P ⊆ ∅` for every `P` -- false at `P = ⊤`.
  ORACLE: 04-symbol-square/zero_degenerate.v : zero_is_bottom -/
theorem zero_is_bottom_false :
    ¬ ∀ P : ℝ → Prop, ∀ x : ℝ, x = 0 ∧ P x → False := fun h => h (fun _ => True) 0 ⟨rfl, trivial⟩

/-- `pred_zero_is_degenerate` (Admitted in Rocq), proved classically: `{0} ∩ P` is `∅` or `{0}`.
  ORACLE: 04-symbol-square/zero_degenerate.v : pred_zero_is_degenerate -/
theorem pred_zero_is_degenerate (P : ℝ → Prop) :
    (fun x => x = 0 ∧ P x) = (fun x => x = 0 ∧ False) ∨ (fun x => x = 0 ∧ P x) = (· = 0) := by
  by_cases h : P 0
  · exact .inr (funext fun x => propext ⟨And.left, fun hx => ⟨hx, hx ▸ h⟩⟩)
  · exact .inl (funext fun x => propext ⟨fun ⟨hx, hp⟩ => ⟨hx, h (hx ▸ hp)⟩, fun ⟨_, f⟩ => f.elim⟩)

end

end TDLean.Symbols.CoqCover11
