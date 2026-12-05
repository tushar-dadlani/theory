/-
  TDLean.Topology3D.Pachner -- bistellar (Pachner) moves on list-coded 3-complexes, `PLEquiv`, and a
  checker for move sequences (M2).

  Moves (each checks its preconditions and returns the result in canonical form: tetrahedra sorted,
  the tetrahedron list lex-sorted):
  * `m14 t`: subdivide the tetrahedron `t` by the new vertex `n` (1–4 move);
  * `m41 q`: the vertex `n-1` has star the cone on `∂q`, `q` not a tetrahedron: replace the star by `q`
    (4–1 move; the removed vertex is the last one, so the vertex set stays `0 … n-2`);
  * `m23 f d e`: tetrahedra `f ∪ {d}`, `f ∪ {e}`, edge `de` absent: replace by the three tetrahedra
    `de ∪ g`, `g` an edge of `f` (2–3 move);
  * `m32 [d, e] f`: the edge `de` has exactly the three tetrahedra `de ∪ g`, `g` an edge of `f`, and the
    triangle `f` is absent: replace by `f ∪ {d}`, `f ∪ {e}` (3–2 move);
  * `swap i j`: relabel by the transposition `(i j)` (isomorphism);
  * `sort`: put into canonical form.

  `PLEquiv` is the reflexive–transitive closure of one move. The moves come in inverse pairs (1–4/4–1,
  2–3/3–2, swap/swap), so on canonical complexes this is an equivalence relation; we use only the
  reflexive–transitive closure, which is what certificates produce.
-/
import TDLean.Topology3D.Homology

namespace TDLean.Topology3D

/-- Canonical form of a list of simplices. -/
def canon (fs : List (List Nat)) : List (List Nat) := sortL (fs.map sortN)

/-- Equality test on lists of simplices. -/
def eqLL : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | s :: ss, t :: ts => eqL s t && eqLL ss ts
  | _, _ => false

theorem eqLL_iff : ∀ (a b : List (List Nat)), eqLL a b = true ↔ a = b
  | [], [] => by simp [eqLL]
  | [], _ :: _ => by simp [eqLL]
  | _ :: _, [] => by simp [eqLL]
  | s :: ss, t :: ts => by
    simp only [eqLL, Bool.and_eq_true, eqL_iff, eqLL_iff ss ts, List.cons.injEq]

/-- A bistellar move (or relabelling). -/
inductive Move
  | m14 (t : List Nat)
  | m41 (q : List Nat)
  | m23 (f : List Nat) (d e : Nat)
  | m32 (de : List Nat) (f : List Nat)
  | swap (i j : Nat)
  | sort

/-- The transposition `(i j)`. -/
def transp (i j x : Nat) : Nat := if x == i then j else if x == j then i else x

/-- `de ∪ g` for the edges `g` of the triangle `f`. -/
def aroundEdge (d e : Nat) (f : List Nat) : List (List Nat) :=
  (subs 2 f).map (fun g => sortN (d :: e :: g))

/-- Apply a move, checking its preconditions. -/
def applyMove : Move → Cx → Option Cx
  | .m14 t, T =>
    if memL t T.facets && t.length == 4 then
      some ⟨T.n + 1, canon (removeL t T.facets ++ (subs 3 t).map (insN T.n))⟩
    else none
  | .m41 q, T =>
    let v := T.n - 1
    let st := T.star v
    if decide (0 < T.n) && q.length == 4 && incr q && q.all (fun x => decide (x < v)) &&
        eqLL (canon st) (canon ((subs 3 q).map (insN v))) && !memL q T.facets then
      some ⟨v, canon (q :: removeAllL st T.facets)⟩
    else none
  | .m23 f d e, T =>
    let A := insN d f
    let B := insN e f
    if f.length == 3 && incr f && d != e && !memN d f && !memN e f && memL A T.facets && memL B T.facets &&
        T.degree [d, e] == 0 then
      some ⟨T.n, canon (removeAllL [A, B] T.facets ++ aroundEdge d e f)⟩
    else none
  | .m32 de f, T =>
    match de with
    | [d, e] =>
      let st := T.facets.filter (subN [d, e])
      if f.length == 3 && incr f && d != e && !memN d f && !memN e f &&
          eqLL (canon st) (canon (aroundEdge d e f)) && T.degree f == 0 then
        some ⟨T.n, canon (removeAllL st T.facets ++ [insN d f, insN e f])⟩
      else none
    | _ => none
  | .swap i j, T =>
    if decide (i < T.n) && decide (j < T.n) then
      some ⟨T.n, canon (T.facets.map (List.map (transp i j)))⟩
    else none
  | .sort, T => some ⟨T.n, canon T.facets⟩

/-- One Pachner move (or relabelling). -/
def PLStep (T T' : Cx) : Prop := ∃ m : Move, applyMove m T = some T'

/-- PL equivalence: the reflexive–transitive closure of `PLStep`. -/
inductive PLEquiv : Cx → Cx → Prop
  | refl (T : Cx) : PLEquiv T T
  | tail {T U V : Cx} : PLEquiv T U → PLStep U V → PLEquiv T V

theorem PLEquiv.trans {T U V : Cx} (h1 : PLEquiv T U) (h2 : PLEquiv U V) : PLEquiv T V := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact PLEquiv.tail ih hs

theorem PLEquiv.single {T U : Cx} (h : PLStep T U) : PLEquiv T U := PLEquiv.tail (PLEquiv.refl T) h

/-- Run a move sequence. -/
def runMoves : Cx → List Move → Option Cx
  | T, [] => some T
  | T, m :: ms =>
    match applyMove m T with
    | some U => runMoves U ms
    | none => none

theorem runMoves_sound : ∀ (T : Cx) (ms : List Move) (U : Cx), runMoves T ms = some U → PLEquiv T U
  | T, [], U, h => by simp only [runMoves, Option.some.injEq] at h; subst h; exact PLEquiv.refl T
  | T, m :: ms, U, h => by
    simp only [runMoves] at h
    split at h
    · rename_i V hV
      exact PLEquiv.trans (PLEquiv.single ⟨m, hV⟩) (runMoves_sound V ms U h)
    · simp at h

/-- Equality test on complexes. -/
def eqCx (T U : Cx) : Bool := T.n == U.n && eqLL T.facets U.facets

theorem eqCx_iff (T U : Cx) : eqCx T U = true ↔ T = U := by
  obtain ⟨n, fs⟩ := T
  obtain ⟨m, gs⟩ := U
  simp only [eqCx, Bool.and_eq_true, beq_iff_eq, eqLL_iff, Cx.mk.injEq]

/-- **Checker for a Pachner certificate**: running `ms` from `T` gives exactly `U`. -/
def checkPL (T : Cx) (ms : List Move) (U : Cx) : Bool :=
  match runMoves T ms with
  | some V => eqCx V U
  | none => false

theorem checkPL_sound (T : Cx) (ms : List Move) (U : Cx) (h : checkPL T ms U = true) : PLEquiv T U := by
  unfold checkPL at h
  split at h
  · rename_i V hV
    have := (eqCx_iff V U).1 h
    subst this
    exact runMoves_sound T ms V hV
  · simp at h

end TDLean.Topology3D
