/-
  TDLean.ARC.Kleisli -- the "three triadic monads" and the "Kleisli search" solver.

  ORACLE: arc-agi/ARC2_TriadicCategory.v, arc-agi/ARC2_KleisliSearch.v

  WHAT THE ROCQ FILES DO.
  * `ARC2_TriadicCategory.v`: the category of grids and functions (laws of `∘`); three
    monads `T_F = list`, `T_N = option`, `T_I A = A × A` with `bind_I (x, y) k =
    (fst (k x), snd (k y))`, all three laws proved; distinctness by cardinalities over
    `unit`. The banner's "KEY THEOREM" ("every ARC2 task factors uniquely through the three
    monads as a Kleisli composition") is never stated: `arc_pipeline g := eta_I (eta_N
    (F_stage g))` never uses `N_stage`, and the master theorem's pipeline clause is
    `∃ r, arc_pipeline g = r`.
  * `ARC2_KleisliSearch.v`: `kleisli_solver` looks the test up among the demo inputs
    (`I_apply`) and otherwise applies a colour table read off the FIRST demo (`F_law`).
    The "N-axis" check `N_apply` is computed and then discarded: both branches of its
    `match` return the same value. Its guarantees are totality (`∃ g, f t = g`), demo
    recovery by lookup, and a step bound.

  HERE.
  * `T_I` is the reader monad `Bool → ·` (`diagEquiv`, `diag_bind_eq`), and it is given a
    lawful `Monad` instance; `list` and `option` are Lean's own.
  * The solver equals lookup-else-first-demo-colour-table (`kleisliSolver_eq`): the N-axis
    is dead code. It reproduces every demo exactly when the demo list is functional
    (`kleisliSolver_demos`), which is memorisation, and it fails on a one-demo flip task
    (`kleisliSolver_flip_false`).
  * Absent in Rocq: the colour table does recover a cell-local recolouring from its demo
    (`fLaw_cell_local`). Rocq's `dedup_assoc` keeps the LAST occurrence of a key, not the
    first as its comment says (`dedupAssoc_keeps_last`).
-/
import TDLean.ARC.Grid
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

namespace TDLean.ARC.Kleisli

open TDLean.ARC

/-! ## `ARC2_TriadicCategory.v` -- the diagonal monad -/

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : TI -/
def Diag (A : Type) : Type := A × A

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : eta_I -/
def Diag.pure {A : Type} (a : A) : Diag A := (a, a)

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : bind_I -/
def Diag.bind {A B : Type} (m : Diag A) (k : A → Diag B) : Diag B := ((k m.1).1, (k m.2).2)

/-- `T_I A ≃ (Bool → A)`. ORACLE: arc-agi/ARC2_TriadicCategory.v : TI -/
def diagEquiv (A : Type) : Diag A ≃ (Bool → A) where
  toFun m b := if b then m.1 else m.2
  invFun f := (f true, f false)
  left_inv _ := rfl
  right_inv f := funext fun b => by cases b <;> rfl

/-- `bind_I` is the reader monad's bind under `diagEquiv`: "the diagonal monad" is the
  reader monad on `Bool`. Absent in Rocq.
  ORACLE: arc-agi/ARC2_TriadicCategory.v : bind_I, eta_I -/
theorem diag_bind_eq {A B : Type} (m : Diag A) (k : A → Diag B) :
    (diagEquiv B (Diag.bind m k) = fun b => diagEquiv B (k (diagEquiv A m b)) b) ∧
    (diagEquiv A (Diag.pure (m.1)) = fun _ => m.1) := by
  constructor <;> funext b <;> cases b <;> rfl

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v -- auxiliary to this port -/
instance : Monad Diag where
  pure := Diag.pure
  bind := Diag.bind

/-- The three laws, as a `LawfulMonad` instance.
  ORACLE: arc-agi/ARC2_TriadicCategory.v : bind_I_left_id, bind_I_right_id, bind_I_assoc,
  Monad_I -/
instance : LawfulMonad Diag := LawfulMonad.mk'
  (id_map := fun _ => rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun _ _ _ => rfl)

/-- The list ("F") and option ("N") binds satisfy the monad laws: Lean's own.
  ORACLE: arc-agi/ARC2_TriadicCategory.v : bind_F_left_id, bind_F_right_id, bind_F_assoc,
  bind_N_left_id, bind_N_right_id, bind_N_assoc -/
theorem list_option_laws {A B C : Type} (a : A) (m : List A) (k : A → List B) (h : B → List C)
    (o : Option A) (k' : A → Option B) (h' : B → Option C) :
    [a].flatMap k = k a ∧ m.flatMap (fun x => [x]) = m ∧
      (m.flatMap k).flatMap h = m.flatMap (fun x => (k x).flatMap h) ∧
      (some a).bind k' = k' a ∧ o.bind some = o ∧
      (o.bind k').bind h' = o.bind (fun x => (k' x).bind h') := by
  refine ⟨by simp, by simp, by simp [List.flatMap_assoc], rfl, by cases o <;> rfl,
    by cases o <;> rfl⟩

/-- Distinctness over `Unit`: `|T_I unit| = 1`, `|T_N unit| = 2`, `T_F unit` infinite.
  ORACLE: arc-agi/ARC2_TriadicCategory.v : TI_unit_singleton, TN_unit_two,
  TF_unit_unbounded, TF_neq_TN_witness -/
theorem carriers_distinct :
    Fintype.card (Unit × Unit) = 1 ∧ Fintype.card (Option Unit) = 2 ∧
      Function.Injective (fun n => List.replicate n ()) :=
  ⟨rfl, rfl, fun m n h => by simpa using congrArg List.length h⟩

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : enumerate, row_to_cells -/
def rowCells (r : Nat) : Nat → List Nat → List (Nat × Nat × Nat)
  | _, [] => []
  | j, x :: xs => (r, j, x) :: rowCells r (j + 1) xs

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : F_stage, grid_to_cells_aux -/
def fStage : Nat → Grid → List (Nat × Nat × Nat)
  | _, [] => []
  | r, row :: g => rowCells r 0 row ++ fStage (r + 1) g

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v -- auxiliary to this port -/
theorem rowCells_length (r j : Nat) (xs : List Nat) : (rowCells r j xs).length = xs.length := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih => simp [rowCells, ih]

/-- The F-stage lists one cell per entry. Absent in Rocq (which has `F_stage [] = []`).
  ORACLE: arc-agi/ARC2_TriadicCategory.v : F_stage_empty -/
theorem fStage_length (r : Nat) (g : Grid) : (fStage r g).length = (g.map List.length).sum := by
  induction g generalizing r with
  | nil => rfl
  | cons row g ih => simp [fStage, rowCells_length, ih]

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : law_solves -/
def LawSolves (l : Grid → Grid) (ds : List NatDemo) : Prop := ∀ p ∈ ds, l p.1 = p.2

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : law_solves_b -/
def lawSolvesB (l : Grid → Grid) (ds : List NatDemo) : Bool :=
  ds.all fun p => gridEqb (l p.1) p.2

/-- The Boolean check decides the Prop. Absent in Rocq.
  ORACLE: arc-agi/ARC2_KleisliSearch.v : law_solves_b -/
theorem lawSolvesB_iff (l : Grid → Grid) (ds : List NatDemo) :
    lawSolvesB l ds = true ↔ LawSolves l ds := by
  simp [lawSolvesB, LawSolves, gridEqb_iff]

/-! ## `ARC2_KleisliSearch.v` -- the solver -/

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : frule_lookup -/
def fruleLookup : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, v) :: rs, c => if k == c then some v else fruleLookup rs c

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : zip_rows -/
def zipRows : List Nat → List Nat → List (Nat × Nat)
  | x :: xs, y :: ys => (x, y) :: zipRows xs ys
  | _, _ => []

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : zip_grids -/
def zipGrids : Grid → Grid → List (Nat × Nat)
  | r :: rs, s :: ss => zipRows r s ++ zipGrids rs ss
  | _, _ => []

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : dedup_assoc -/
def dedupAssoc : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k, v) :: rest =>
      match fruleLookup (dedupAssoc rest) k with
      | some _ => dedupAssoc rest
      | none => (k, v) :: dedupAssoc rest

/-- The comment "keeping first occurrence" is wrong: the last one is kept.
  ORACLE: arc-agi/ARC2_KleisliSearch.v : dedup_assoc -/
theorem dedupAssoc_keeps_last : dedupAssoc [(1, 2), (1, 3)] = [(1, 3)] := by decide

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : F_search_one -/
def fSearchOne (p : NatDemo) : List (Nat × Nat) := dedupAssoc (zipGrids p.1 p.2)

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : F_search -/
def fSearch : List NatDemo → List (Nat × Nat)
  | [] => []
  | p :: _ => fSearchOne p

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : apply_frule -/
def applyFrule (r : List (Nat × Nat)) (c : Nat) : Nat := (fruleLookup r c).getD c

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : apply_frule_grid, apply_frule_row, F_law -/
def fLaw (ds : List NatDemo) (g : Grid) : Grid := g.map (List.map (applyFrule (fSearch ds)))

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : grid_dims -/
def gridDims (g : Grid) : Nat × Nat := (g.length, gridCols g)

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : N_search, N_search_one -/
def nSearch : List NatDemo → (Nat × Nat) × (Nat × Nat)
  | [] => ((0, 0), (0, 0))
  | p :: _ => (gridDims p.1, gridDims p.2)

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : N_apply -/
def nApply (rule : (Nat × Nat) × (Nat × Nat)) (g : Grid) : Option (Nat × Nat) :=
  if gridDims g = rule.1 then some rule.2 else none

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : N_search_recovers_input_dims -/
theorem nApply_first (p : NatDemo) (rest : List NatDemo) :
    nApply (nSearch (p :: rest)) p.1 = some (gridDims p.2) := by
  simp [nApply, nSearch]

/-- `I_apply` is `demo_lookup` (same recursion).
  ORACLE: arc-agi/ARC2_KleisliSearch.v : kleisli_solver, I_apply, I_search -/
def kleisliSolver (ds : List NatDemo) (g : Grid) : Grid :=
  match demoLookup ds g with
  | some go => go
  | none =>
      let f := fLaw ds g
      match nApply (nSearch ds) g with
      | some _ => f
      | none => f

/-- The N-axis check is dead code: the solver is lookup, else the first demo's colour table.
  ORACLE: arc-agi/ARC2_KleisliSearch.v : kleisli_solver -/
theorem kleisliSolver_eq (ds : List NatDemo) (g : Grid) :
    kleisliSolver ds g = (demoLookup ds g).getD (fLaw ds g) := by
  unfold kleisliSolver
  cases demoLookup ds g <;> simp only [Option.getD_some, Option.getD_none]
  cases nApply (nSearch ds) g <;> rfl

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v -- auxiliary to this port -/
theorem demoLookup_mem : ∀ {ds : List NatDemo} {g go : Grid},
    demoLookup ds g = some go → (g, go) ∈ ds
  | [], _, _, h => by simp [demoLookup] at h
  | (gi, go') :: rest, g, go, h => by
      unfold demoLookup at h
      split_ifs at h with hg
      · cases h; rw [(gridEqb_iff _ _).1 hg]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (demoLookup_mem h)

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v -- auxiliary to this port -/
theorem demoLookup_isSome : ∀ {ds : List NatDemo} {g go : Grid},
    (g, go) ∈ ds → (demoLookup ds g).isSome
  | [], _, _, h => by simp at h
  | (gi, go') :: rest, g, go, h => by
      unfold demoLookup
      split_ifs with hg
      · rfl
      · rcases List.mem_cons.1 h with e | e
        · exact absurd ((gridEqb_iff _ _).2 (Prod.mk.inj e).1) hg
        · exact demoLookup_isSome e

/-- On a functional demo list (no input with two outputs) the solver reproduces every demo;
  this is memorisation. ORACLE: arc-agi/ARC2_KleisliSearch.v : solver_recovers_demos,
  solver_correct_on_first_demo, I_apply_recovers_demo_match, I_search_total_on_demos,
  KLEISLI_SEARCH_OK -/
theorem kleisliSolver_demos {ds : List NatDemo}
    (hfun : ∀ p ∈ ds, ∀ q ∈ ds, p.1 = q.1 → p.2 = q.2) :
    ∀ p ∈ ds, kleisliSolver ds p.1 = p.2 := by
  intro p hp
  rw [kleisliSolver_eq]
  obtain ⟨go, hgo⟩ := Option.isSome_iff_exists.1 (demoLookup_isSome (g := p.1) (go := p.2) hp)
  rw [hgo, Option.getD_some]
  exact hfun _ (demoLookup_mem hgo) p hp rfl

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : solver_correct_on_first_demo -/
theorem kleisliSolver_first (p : NatDemo) (rest : List NatDemo) :
    kleisliSolver (p :: rest) p.1 = p.2 := by
  rw [kleisliSolver_eq]; simp [demoLookup, gridEqb_refl]

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : solver_empty_demos_is_identity, F_law_empty_is_id -/
theorem kleisliSolver_nil (g : Grid) : kleisliSolver [] g = g := by
  have h : applyFrule [] = id := funext fun _ => rfl
  rw [kleisliSolver_eq]
  simp [demoLookup, fLaw, fSearch, h]

/-- The solver does not generalise a one-demo horizontal flip.
  ORACLE: arc-agi/ARC2_KleisliSearch.v : KLEISLI_SEARCH_OK -/
theorem kleisliSolver_flip_false :
    kleisliSolver [([[1, 2]], [[2, 1]])] [[3, 4]] ≠ flipH [[3, 4]] := by decide

/-! ### The colour table recovers a cell-local recolouring (absent in Rocq) -/

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v -- auxiliary to this port -/
theorem fruleLookup_dedup_mem : ∀ {xs : List (Nat × Nat)} {c v : Nat},
    fruleLookup (dedupAssoc xs) c = some v → (c, v) ∈ xs
  | [], _, _, h => by simp [dedupAssoc, fruleLookup] at h
  | (k, w) :: rest, c, v, h => by
      unfold dedupAssoc at h
      split at h
      · exact List.mem_cons_of_mem _ (fruleLookup_dedup_mem h)
      · unfold fruleLookup at h
        split_ifs at h with hk
        · cases h; rw [beq_iff_eq.1 hk]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (fruleLookup_dedup_mem h)

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v -- auxiliary to this port -/
theorem fruleLookup_dedup_isSome : ∀ {xs : List (Nat × Nat)} {c v : Nat},
    (c, v) ∈ xs → (fruleLookup (dedupAssoc xs) c).isSome
  | [], _, _, h => absurd h List.not_mem_nil
  | (k, w) :: rest, c, v, h => by
      unfold dedupAssoc
      rcases List.mem_cons.1 h with e | e
      · cases e
        split
        · next _ hs => rw [hs]; rfl
        · simp only [fruleLookup, (beq_iff_eq.2 rfl : (k == k) = true), ↓reduceIte,
            Option.isSome_some]
      · have ih := fruleLookup_dedup_isSome e
        split
        · exact ih
        · unfold fruleLookup
          split_ifs
          · rfl
          · exact ih

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v -- auxiliary to this port -/
theorem zipRows_map (f : Nat → Nat) (r : List Nat) :
    zipRows r (r.map f) = r.map fun x => (x, f x) := by
  induction r with
  | nil => rfl
  | cons x xs ih => simp [zipRows, ih]

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v -- auxiliary to this port -/
theorem zipGrids_map (f : Nat → Nat) (g : Grid) :
    zipGrids g (g.map (List.map f)) = g.flatMap fun r => r.map fun x => (x, f x) := by
  induction g with
  | nil => rfl
  | cons r rs ih => simp [zipGrids, zipRows_map, ih]

/-- If the first demo's output is a cell-wise recolouring `f` of its input, the colour table
  read off it reproduces that output. ORACLE: arc-agi/ARC2_KleisliSearch.v : F_search_one,
  zip_grids_diag, zip_rows_diag -/
theorem fLaw_cell_local (f : Nat → Nat) (gi : Grid) (rest : List NatDemo) :
    fLaw ((gi, gi.map (List.map f)) :: rest) gi = gi.map (List.map f) := by
  simp only [fLaw, fSearch, fSearchOne, zipGrids_map]
  apply List.map_congr_left
  intro r hr
  apply List.map_congr_left
  intro x hx
  have hmem : (x, f x) ∈ gi.flatMap (fun r => r.map fun x => (x, f x)) :=
    List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨x, hx, rfl⟩⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (fruleLookup_dedup_isSome hmem)
  have := fruleLookup_dedup_mem hv
  obtain ⟨_, _, he⟩ := List.mem_flatMap.1 this
  obtain ⟨y, _, hy⟩ := List.mem_map.1 he
  simp only [Prod.mk.injEq] at hy
  obtain ⟨rfl, rfl⟩ := hy
  simp [applyFrule, hv]

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : I_apply_steps -/
def lookupSteps : List NatDemo → Grid → Nat
  | [], _ => 1
  | (gi, _) :: rest, g => if gridEqb g gi then 1 else 1 + lookupSteps rest g

/-- ORACLE: arc-agi/ARC2_KleisliSearch.v : I_apply_steps_bound, solver_step_bound -/
theorem lookupSteps_le (ds : List NatDemo) (g : Grid) : lookupSteps ds g ≤ 1 + ds.length := by
  induction ds with
  | nil => simp [lookupSteps]
  | cons p ds ih =>
      obtain ⟨gi, go⟩ := p
      simp only [lookupSteps, List.length_cons]
      split_ifs <;> omega

end TDLean.ARC.Kleisli
