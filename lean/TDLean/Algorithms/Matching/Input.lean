/-
  TDLean.Algorithms.Matching.Input -- building markets and matchings from plain lists, and
  explaining instability.

  * `Prefs.ofLists? n props recvs`: preference lists as `List (List Nat)` (row `i` = agent `i`'s
    list, favourite first). Returns `some P` exactly when every row is a permutation of
    `0, …, n-1`; the rankings are computed as positions in the lists and the four inverse laws
    of `Prefs` are checked by finite search, so the result carries its proofs.
  * `Matching.ofList? l`: an assignment `[w₀, w₁, …]` (proposer `i` gets `wᵢ`) as a `Matching`,
    if it is a bijection (`Matching.ofFun?`).
  * `checkList P l`: the stability checker on a plain list (`checkMatching`).
  * `blockingPairs P μ`: all blocking pairs, listed (empty iff `μ` is stable,
    `blockingPairs_nil_iff`).
-/
import TDLean.Algorithms.Matching.Basic

namespace TDLean.Algorithms.Matching

/-- `v` as an element of `Fin n`, or the default `d` if `v ≥ n`. -/
def finOr {n : Nat} (v : Nat) (d : Fin n) : Fin n := if h : v < n then ⟨v, h⟩ else d

/-- Position of `v` in a list (its length if absent). -/
def posOf (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x = v then 0 else posOf v xs + 1

/-- `k`-th entry of row `m`, as a function `Fin n → Fin n → Fin n`. -/
def listFn {n : Nat} (rows : List (List Nat)) (m k : Fin n) : Fin n :=
  finOr ((rows.getD m.val []).getD k.val 0) m

/-- Position of `w` in row `m`. -/
def rankFn {n : Nat} (rows : List (List Nat)) (m w : Fin n) : Fin n :=
  finOr (posOf w.val (rows.getD m.val [])) m

/-- The two inverse laws for one side, as a Boolean check. -/
def inverseCheck {n : Nat} (L R : Fin n → Fin n → Fin n) : Bool :=
  allFin (fun m => allFin (fun k => decide (R m (L m k) = k))) &&
    allFin (fun m => allFin (fun w => decide (L m (R m w) = w)))

theorem inverseCheck_spec {n : Nat} {L R : Fin n → Fin n → Fin n} (h : inverseCheck L R = true) :
    (∀ m k, R m (L m k) = k) ∧ (∀ m w, L m (R m w) = w) := by
  unfold inverseCheck at h
  cases h1 : allFin (fun m => allFin (fun k => decide (R m (L m k) = k)))
  · rw [h1] at h; exact nomatch h
  · cases h2 : allFin (fun m => allFin (fun w => decide (L m (R m w) = w)))
    · rw [h1, h2] at h; exact nomatch h
    · exact ⟨fun m k => of_decide_eq_true ((allFin_iff _).1 ((allFin_iff _).1 h1 m) k),
             fun m w => of_decide_eq_true ((allFin_iff _).1 ((allFin_iff _).1 h2 m) w)⟩

/-- Preferences from lists (favourite first); `none` unless every row is a permutation. -/
def Prefs.ofLists? (n : Nat) (props recvs : List (List Nat)) : Option (Prefs n) :=
  if hp : inverseCheck (n := n) (listFn props) (rankFn props) = true then
    if hr : inverseCheck (n := n) (listFn recvs) (rankFn recvs) = true then
      some { pList := listFn props, pRank := rankFn props,
             rList := listFn recvs, rRank := rankFn recvs,
             pRank_pList := (inverseCheck_spec hp).1, pList_pRank := (inverseCheck_spec hp).2,
             rRank_rList := (inverseCheck_spec hr).1, rList_rRank := (inverseCheck_spec hr).2 }
    else none
  else none

/-- An assignment as a function (entries out of range become `m` itself). -/
def assignFn {n : Nat} (l : List Nat) (m : Fin n) : Fin n := finOr (l.getD m.val 0) m

/-- An assignment `[w₀, w₁, …]` as a `Matching`, if it is a bijection. -/
def Matching.ofList? {n : Nat} (l : List Nat) : Option (Matching n) := Matching.ofFun? (assignFn l)

/-- Run the stability checker on a plain list. -/
def checkList {n : Nat} (P : Prefs n) (l : List Nat) : Bool := checkMatching P (assignFn l)

/-- If `checkList` accepts a list, it describes a stable perfect matching. -/
theorem checkList_sound {n : Nat} (P : Prefs n) (l : List Nat) (h : checkList P l = true) :
    ∃ μ : Matching n, (∀ m, μ.pr m = assignFn l m) ∧ Stable P μ :=
  checkMatching_sound P _ h

/-- The whole check from plain lists: the preference lists are valid, and the assignment `l` is
a stable perfect matching for them. Closed instances can be proved by `decide`. -/
def checkLists (n : Nat) (props recvs : List (List Nat)) (l : List Nat) : Bool :=
  match (Prefs.ofLists? n props recvs : Option (Prefs n)) with
  | some P => checkList P l
  | none => false

theorem checkLists_sound {n : Nat} {props recvs : List (List Nat)} {l : List Nat}
    (h : checkLists n props recvs l = true) :
    ∃ P : Prefs n, Prefs.ofLists? n props recvs = some P ∧
      ∃ μ : Matching n, (∀ m, μ.pr m = assignFn l m) ∧ Stable P μ := by
  unfold checkLists at h
  cases hP : (Prefs.ofLists? n props recvs : Option (Prefs n)) with
  | none => rw [hP] at h; exact nomatch h
  | some P =>
    rw [hP] at h
    exact ⟨P, rfl, checkList_sound P l h⟩

/-- All blocking pairs `(m, w)` of `μ`. -/
def blockingPairs {n : Nat} (P : Prefs n) (μ : Matching n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun m =>
    ((List.finRange n).filter fun w => blocksB P μ m w).map fun w => (m, w)

/-- `List.filter_eq_nil_iff` without `Classical.choice`. -/
theorem filter_nil_iff' {α : Type} (p : α → Bool) : ∀ l : List α, l.filter p = [] ↔ ∀ x, x ∈ l → p x = false
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | a :: l => by
    have ih := filter_nil_iff' p l
    cases ha : p a with
    | false =>
      rw [List.filter, ha]
      exact ⟨fun h x hx => by
        cases hx with
        | head => exact ha
        | tail _ hx => exact ih.1 h x hx,
        fun h => ih.2 fun x hx => h x (List.Mem.tail _ hx)⟩
    | true =>
      rw [List.filter, ha]
      exact ⟨fun h => (nomatch h), fun h => by have := h a (List.Mem.head _); rw [ha] at this; exact nomatch this⟩
/-- `List.flatMap_eq_nil_iff`, by hand. -/
theorem flatMap_nil_iff' {α β : Type} (f : α → List β) : ∀ l : List α, l.flatMap f = [] ↔ ∀ x, x ∈ l → f x = []
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | a :: l => by
    have ih := flatMap_nil_iff' f l
    rw [List.flatMap_cons, List.append_eq_nil_iff]
    exact ⟨fun ⟨h1, h2⟩ x hx => by
        cases hx with
        | head => exact h1
        | tail _ hx => exact ih.1 h2 x hx,
      fun h => ⟨h a (List.Mem.head _), ih.2 fun x hx => h x (List.Mem.tail _ hx)⟩⟩

theorem blockingPairs_nil_iff {n : Nat} (P : Prefs n) (μ : Matching n) :
    blockingPairs P μ = [] ↔ Stable P μ := by
  unfold blockingPairs Stable
  rw [flatMap_nil_iff']
  constructor
  · intro h m w hb
    have h1 := h m (List.mem_finRange m)
    rw [List.map_eq_nil_iff, filter_nil_iff'] at h1
    have := h1 w (List.mem_finRange w)
    rw [(blocksB_iff P μ m w).2 hb] at this
    exact nomatch this
  · intro h m _
    rw [List.map_eq_nil_iff, filter_nil_iff']
    intro w _
    cases hb : blocksB P μ m w
    · rfl
    · exact absurd ((blocksB_iff P μ m w).1 hb) (h m w)

/-- The proposer side of a matching as a plain list. -/
def Matching.toList {n : Nat} (μ : Matching n) : List Nat := (List.finRange n).map fun m => (μ.pr m).val

end TDLean.Algorithms.Matching
