/-
  TDLean.Symbols.HigherTables -- the composition tables of `05-higher-symbols/`: what they
  are, and which of the claims made about them hold.

  ORACLE: 05-higher-symbols/SelfSimilarTower.v, 05-higher-symbols/SevenSymbolBridge.v,
          05-higher-symbols/SevenSymbolInvariant.v, 05-higher-symbols/full_9sym_invariant.v,
          05-higher-symbols/Sym9_derived_invariant.v, 05-higher-symbols/Sym9_global_invariant.v,
          05-higher-symbols/top_down_tower.v, 05-higher-symbols/PyramidFanoFixed.v,
          05-higher-symbols/UniversalSearch_L10.v

  WHAT THE ROCQ FILES PROVE. Entries of small hand-written tables, by `reflexivity`:
  * `compose5` on `{Y, O, M, H, X}` (copied verbatim into `SelfSimilarTower.v`,
    `SevenSymbolBridge.v`, `full_9sym_invariant.v`). Here: `Y` is a two-sided identity, `M`
    a two-sided zero, all five elements are idempotent, and the table is neither
    commutative nor associative (`compose5_facts`). Its "levels" are the same table
    (`Sym5_L1 := Sym5`), so every "at every level n" theorem quantifies over an unused `n`.
  * the 3-letter sign table (`dim_compose`, `field`, `field_op`, Sym9's `L3`), already in
    `Symbols.Triangle` / `Spectral.OddTower`. The honest content of "L3 is forced"
    (`Sym9_*:3`) is `three_element_monoids`: with `0` absorbing and `1` neutral there are
    exactly three tables on three elements, one per value of `a·a ∈ {0, 1, a}`, and all
    three are commutative monoids. The sign table is the case `a·a = 1`.
  * `full_9sym_invariant.v:61 L5_missing_F_out` (Admitted): **false** at `s = Y`
    (`L5_missing_F_out_false`); the true statement is that a two-sided zero is unique.
  * "homomorphic" embeddings of `compose5` into a 7-letter table: neither
    `SevenSymbolBridge.v`'s `embed5to7` nor `full_9sym_invariant.v`'s tag map is a
    homomorphism (`embed5to7_not_hom`, `l5_to_l7_not_hom`).
  * `top_down_tower.v`: `energy`, `is_resolved`, `to_sym3` are invariant under the in↔out
    involution `phi`; "domain energy = codomain energy" is the instance of
    `sum_image_involution`. `diag7` is not `phi`-equivariant (`diag7_not_equivariant`).
  * `PyramidFanoFixed.v`: the banner "each face is a complete Fano plane PG(2,2)" is
    **false** for the file's own `fano_lines`: two points lie on two common lines, two
    others on none (`pyramid_lines_not_fano`).
  * `SevenSymbolInvariant.v`: `gi_conj` is the identity map, and the comment "conjugation
    swaps the real and imaginary parts" is false; in `GaussianInt` conjugation fixes
    exactly the reals, and the swap is `z ↦ i · z̄`, fixing exactly the diagonal
    (`gaussian_swap`).
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import TDLean.Packages.GHS
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Symbols.HigherTables

/-! ## `compose5` -/

/-- ORACLE: 05-higher-symbols/SelfSimilarTower.v : Sym5 -/
inductive Sym5 | Y | O | M | H | X
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym5 :=
  ⟨Sym5.enumList, fun x => List.mem_of_getElem? (Sym5.enumList_getElem?_ctorIdx_eq x)⟩

open Sym5 in
/-- ORACLE: 05-higher-symbols/SelfSimilarTower.v : compose5, verbatim (identical in
  SevenSymbolBridge.v and full_9sym_invariant.v) -/
def compose5 : Sym5 → Sym5 → Sym5
  | Y, Y => Y | O, O => O | M, M => M | H, H => H | X, X => X
  | M, _ => M | _, M => M
  | H, Y => H | Y, H => H
  | H, O => M | O, H => Y
  | O, Y => O | Y, O => O
  | X, Y => X | Y, X => X
  | X, H => O | H, X => M
  | X, O => H | O, X => M

/-- What the table is: `Y` a two-sided identity, `M` a two-sided zero, every element
  idempotent, not commutative, not associative (`(X·H)·O ≠ X·(H·O)`).
  ORACLE: 05-higher-symbols/SelfSimilarTower.v : level0_idempotents, absorption_invariant,
  nonassoc_invariant, compose_invariant_across_levels, idempotents_at_every_level,
  master_self_similarity -/
theorem compose5_facts :
    (∀ s, compose5 .Y s = s ∧ compose5 s .Y = s) ∧
    (∀ s, compose5 .M s = .M ∧ compose5 s .M = .M) ∧
    (∀ s, compose5 s s = s) ∧
    compose5 .H .O ≠ compose5 .O .H ∧
    compose5 (compose5 .X .H) .O ≠ compose5 .X (compose5 .H .O) := by
  decide

/-- `L5_missing_F_out` (Admitted in Rocq: "the only symbol that is both F_in and F_out is
  M") is **false**: `M` absorbs on both sides for every `s`, so the hypotheses hold at
  `s = Y ≠ M`. Unused by the file's master theorem; the file's banner says "Zero Admitted".
  ORACLE: 05-higher-symbols/full_9sym_invariant.v : L5_missing_F_out -/
theorem L5_missing_F_out_false :
    ¬ ∀ s, compose5 .M s = .M → compose5 s .M = .M → s = .M := by
  intro h; exact absurd (h .Y rfl rfl) (by decide)

/-- The true statement behind it: a two-sided zero of any magma is unique.
  ORACLE: 05-higher-symbols/full_9sym_invariant.v : M_is_both_sides -/
theorem two_sided_zero_unique {α : Type*} (op : α → α → α) {z z' : α}
    (hz : ∀ s, op z s = z) (hz' : ∀ s, op s z' = z') : z = z' :=
  (hz z').symm.trans (hz' z)

/-! ## Three-element monoids with zero -- the honest "L3 is forced" -/

/-- On `{0, 1, a}` (`a = 2`) with `0` absorbing and `1` neutral, the only free entry is
  `a·a = s`. -/
def tbl (s x y : Fin 3) : Fin 3 :=
  if x = 0 ∨ y = 0 then 0 else if x = 1 then y else if y = 1 then x else s

/-- **Absent in Rocq** (whose `Sym9_*.v` claims "each level is the ONLY structure" but
  states no uniqueness): every operation on three elements with `0` absorbing and `1`
  neutral is `tbl (a·a)`, and all three such tables are commutative and associative. The
  sign table `{I, N, F}` is `tbl 1` (`gForward_eq_tbl`).
  ORACLE: 05-higher-symbols/Sym9_derived_invariant.v : L3_flat, ODD_TOWER_FORCED -/
theorem three_element_monoids :
    (∀ op : Fin 3 → Fin 3 → Fin 3, (∀ x, op 0 x = 0) → (∀ x, op x 0 = 0) →
      (∀ x, op 1 x = x) → (∀ x, op x 1 = x) → op = tbl (op 2 2)) ∧
    (∀ s x y z, tbl s (tbl s x y) z = tbl s x (tbl s y z)) ∧
    (∀ s x y, tbl s x y = tbl s y x) := by
  refine ⟨fun op h0l h0r h1l h1r => ?_, by decide, by decide⟩
  funext x y
  -- explicit cases (`fin_cases` goes through `Fin.fintype`, which uses choice)
  obtain ⟨_ | _ | _ | x, hx⟩ := x <;> obtain ⟨_ | _ | _ | y, hy⟩ := y <;>
    first
    | exact absurd hx (by omega) | exact absurd hy (by omega)
    | exact (h0l _).trans rfl | exact (h0r _).trans rfl
    | exact (h1l _).trans rfl | exact (h1r _).trans rfl | rfl

/-- `F ↦ 0, I ↦ 1, N ↦ 2`. -/
def sym3ToFin : TDLean.Packages.GHS.Sym3 → Fin 3
  | .F => 0 | .I => 1 | .N => 2

/-- The sign table is the case `a·a = 1`.
  ORACLE: 05-higher-symbols/SevenSymbolInvariant.v : dim_compose -/
theorem gForward_eq_tbl (a b : TDLean.Packages.GHS.Sym3) :
    sym3ToFin (TDLean.Packages.GHS.gForward a b) = tbl 1 (sym3ToFin a) (sym3ToFin b) := by
  cases a <;> cases b <;> decide

/-! ## The 5 → 7 "embeddings" are not homomorphisms -/

open TDLean.Packages.GHS (Sym7 compose7) in
/-- ORACLE: 05-higher-symbols/SevenSymbolBridge.v : embed5to7 -/
def embed5to7 : Sym5 → Sym7
  | .Y => .Iin | .M => .Fin | .X => .Nin | .O => .Iout | .H => .Nout

open TDLean.Packages.GHS (Sym7 compose7) in
/-- `SevenSymbolBridge.v` Part 4 says the embedding "preserves the critical algebraic
  properties"; it is not a homomorphism into `sym7_compose` (here `GHS.compose7`, the same
  table): `Y·O = O ↦ I_out`, but `I_in ∘ I_out = I_in`.
  ORACLE: 05-higher-symbols/SevenSymbolBridge.v : embed5to7_injective, SEVEN_SYMBOL_BRIDGE -/
theorem embed5to7_not_hom :
    Function.Injective embed5to7 ∧
    embed5to7 (compose5 .Y .O) ≠ compose7 (embed5to7 .Y) (embed5to7 .O) := by
  refine ⟨fun a b h => ?_, by decide⟩
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- `full_9sym_invariant.v`'s title says "HOMOMORPHIC INVARIANT", but its tag map
  `L5 → L5F` (`Y ↦ fY, …, X ↦ fX`) does not respect the tables: `X·X = X` in `compose5`,
  while its `compose7 fX fX = fY` (table entry "N∘N = I"). Stated with the two table
  entries as hypotheses, so no 49-entry table is transcribed for one counterexample.
  ORACLE: 05-higher-symbols/full_9sym_invariant.v : compose7 -/
theorem l5_to_l7_not_hom {L5F : Type} (fY fX : L5F) (hne : fX ≠ fY)
    (c7 : L5F → L5F → L5F) (hXX : c7 fX fX = fY) (tag : Sym5 → L5F) (htX : tag .X = fX) :
    tag (compose5 .X .X) ≠ c7 (tag .X) (tag .X) := by
  rw [show compose5 .X .X = .X from rfl, htX, hXX]; exact hne

/-! ## `top_down_tower.v` -- invariance under an involution -/

/-- **The general statement** behind `L9_constrains_L8`, `L9_conservation`: if `σ` is an
  involution and `f ∘ σ = f`, then `f` has the same sum over `D` and over `σ(D)`.
  ORACLE: 05-higher-symbols/top_down_tower.v : L9_constrains_L8, TOP_DOWN_DESCENT -/
theorem sum_image_involution {α M : Type*} [DecidableEq α] [AddCommMonoid M] {σ : α → α}
    (hσ : Function.Involutive σ) (f : α → M) (hf : ∀ x, f (σ x) = f x) (D : Finset α) :
    ∑ x ∈ D.image σ, f x = ∑ x ∈ D, f x := by
  rw [Finset.sum_image (fun x _ y _ h => hσ.injective h)]
  exact Finset.sum_congr rfl fun x _ => hf x

/-- ORACLE: 05-higher-symbols/top_down_tower.v : Sym7 -/
inductive TSym7 | Yi | Mi | Oi | Hi | Xi | Mf | Sl
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum TSym7 :=
  ⟨TSym7.enumList, fun x => List.mem_of_getElem? (TSym7.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: 05-higher-symbols/top_down_tower.v : energy -/
def energy : TSym7 → ℕ
  | .Yi => 0 | .Mi => 3 | .Oi => 0 | .Hi => 1 | .Xi => 1 | .Mf => 3 | .Sl => 1

/-- ORACLE: 05-higher-symbols/top_down_tower.v : phi -/
def phi : TSym7 → TSym7
  | .Yi => .Oi | .Xi => .Hi | .Mi => .Mf | .Oi => .Yi | .Hi => .Xi | .Mf => .Mi | .Sl => .Sl

/-- ORACLE: 05-higher-symbols/top_down_tower.v : diag7 -/
def diag7 : TSym7 → TSym7
  | .Yi => .Yi | .Xi => .Yi | .Mi => .Mi | .Oi => .Oi | .Hi => .Oi | .Mf => .Mf | .Sl => .Yi

theorem phi_involutive : Function.Involutive phi := by intro x; cases x <;> rfl

/-- Domain energy = codomain energy (= 4), as an instance of `sum_image_involution`; total 9.
  ORACLE: 05-higher-symbols/top_down_tower.v : L9_constrains_L8, L9_total,
  L8_paired_resolution -/
theorem energy_balanced :
    ∑ x ∈ ({.Yi, .Xi, .Mi} : Finset TSym7).image phi, energy x =
      ∑ x ∈ ({.Yi, .Xi, .Mi} : Finset TSym7), energy x ∧
    ∑ x, energy x = 9 :=
  ⟨sum_image_involution phi_involutive energy (by decide) _, by decide⟩

/-- `diag7` (squaring) does not commute with `phi`: `diag7 (phi Sl) = diag7 Sl = Yi`, but
  `phi (diag7 Sl) = Oi`.
  ORACLE: 05-higher-symbols/top_down_tower.v : L7_constrains_L5 -/
theorem diag7_not_equivariant : diag7 (phi .Sl) ≠ phi (diag7 .Sl) := by decide

/-! ## `PyramidFanoFixed.v` -- the "Fano face" is not a Fano plane -/

/-- ORACLE: 05-higher-symbols/PyramidFanoFixed.v : FanoPoint -/
inductive FanoPoint | Iin | Nin | Fin | Map | Iout | Nout | Fout
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum FanoPoint :=
  ⟨FanoPoint.enumList, fun x => List.mem_of_getElem? (FanoPoint.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: 05-higher-symbols/PyramidFanoFixed.v : fano_lines, verbatim -/
def fanoLines : List (List FanoPoint) :=
  [[.Map, .Iin, .Iout], [.Map, .Nin, .Nout], [.Map, .Fin, .Fout], [.Iin, .Nin, .Fin],
   [.Iout, .Nout, .Fout], [.Iin, .Nout, .Fout], [.Nin, .Iout, .Fout]]

/-- Number of the file's lines through both `p` and `q`. -/
def linesThrough (p q : FanoPoint) : ℕ := (fanoLines.filter (fun l => p ∈ l ∧ q ∈ l)).length

/-- **The banner claim "each face is a complete Fano plane PG(2,2)" is false** for the
  file's own lines: in a projective plane every two distinct points lie on exactly one
  line, but `N_out, F_out` lie on two and `F_in, I_out` on none; `F_out` lies on four lines.
  ORACLE: 05-higher-symbols/PyramidFanoFixed.v : pyramid_fano_fixed_solid,
  seven_fano_lines -/
theorem pyramid_lines_not_fano :
    linesThrough .Nout .Fout = 2 ∧ linesThrough .Fin .Iout = 0 ∧
    (fanoLines.filter (fun l => FanoPoint.Fout ∈ l)).length = 4 := by
  decide

/-- ORACLE: 05-higher-symbols/PyramidFanoFixed.v : face_map -/
def faceMap : FanoPoint → FanoPoint
  | .Iin => .Iout | .Nin => .Nout | .Fin => .Fout | .Map => .Map
  | .Iout => .Iin | .Nout => .Nin | .Fout => .Fin

/-- ORACLE: 05-higher-symbols/PyramidFanoFixed.v : face_map_involution,
  apex_is_unique_fixed_point -/
theorem faceMap_involution :
    Function.Involutive faceMap ∧ ∀ p, faceMap p = p ↔ p = .Map :=
  ⟨fun p => by cases p <;> rfl, by decide⟩

/-! ## `SevenSymbolInvariant.v` -- the reflection of the Gaussian integers -/

/-- The axis swap `a + bi ↦ b + ai`. -/
def gSwap (z : GaussianInt) : GaussianInt := ⟨z.im, z.re⟩

/-- In `ℤ[i]`: conjugation fixes exactly the reals (it does not "swap real and imaginary
  parts", as `SevenSymbolInvariant.v:200` says; its `gi_conj` is the identity map); the
  swap is `z ↦ i · z̄`, an involution preserving the norm, fixing exactly the diagonal.
  ORACLE: 05-higher-symbols/SevenSymbolInvariant.v : gi_conj, conj_involution,
  conj_preserves_norm, swap_involution, fixed_iff_diagonal -/
theorem gaussian_swap (z : GaussianInt) :
    (star z = z ↔ z.im = 0) ∧ gSwap z = ⟨0, 1⟩ * star z ∧ gSwap (gSwap z) = z ∧
    (gSwap z).norm = z.norm ∧ (gSwap z = z ↔ z.re = z.im) := by
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · constructor
    · intro h; have := congrArg Zsqrtd.im h; simp at this; omega
    · intro h; ext <;> simp [h]
  · ext <;> simp [gSwap]
  · simp [gSwap, Zsqrtd.norm_def]; ring
  · constructor
    · intro h; have := congrArg Zsqrtd.re h; simp [gSwap] at this; exact this.symm
    · intro h; ext <;> simp [gSwap, h]

end TDLean.Symbols.HigherTables
