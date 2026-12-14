/-
  TDLean.ARC.Period6 -- the "6-period decomposition" of an ARC transform.

  ORACLE: arc-agi/arc_6period.v

  WHAT THE ROCQ FILE PROVES. The header says it "proves that the endofunctor Phi decomposes
  as Embed ∘ Merge ∘ Phase_odd ∘ Phase_even ∘ Order ∘ Count ... and the composition theorem is
  proved". There is no such theorem: `phi_6period` is DEFINED as that composite, and
  `phi_6period_natural` concludes `True`. The two geometric steps are `Parameter`s
  (`hull_positions`, `shadow_positions`), so `phi_6period` is a scheme, not a transform; here
  they are explicit arguments (`PhaseRules`), never asserted. `count_step` filters the empty
  list (dead code, constantly 0). What Rocq does prove, and is ported:
  * `order_separates_phases_by_f2`: in `order_step`, `EvenMulti` entries have even colour
    and `OddMulti` entries odd colour;
  * `embed_preserves_seeds`: cells not listed keep their input colour.

  HERE, in addition (absent in Rocq): `order_step` is a permutation of the entry list
  (`order_step_perm`), so ordering loses and adds nothing, and on a 1×1 grid the scheme with
  any phase rules returns the input (`phi_one_cell`, with background 0 and colour 0).
-/
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Basic

namespace TDLean.ARC.Period6

/-- ORACLE: arc-agi/arc_6period.v : Color -/
abbrev Color := Fin 10

/-- ORACLE: arc-agi/arc_6period.v : Pos -/
abbrev Pos (n m : ℕ) := Fin n × Fin m

/-- ORACLE: arc-agi/arc_6period.v : Grid -/
abbrev Grid (n m : ℕ) := Pos n m → Color

/-- ORACLE: arc-agi/arc_6period.v : Role -/
inductive Role | evenMulti | oddMulti | singleSeed
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/arc_6period.v : ColorEntry -/
structure ColorEntry where
  color : Color
  count : ℕ
  role : Role
  deriving DecidableEq

/-- ORACLE: arc-agi/arc_6period.v : FinGrid -/
structure FinGrid (n m : ℕ) where
  grid : Grid n m
  allPos : List (Pos n m)
  allPos_complete : ∀ p, p ∈ allPos
  bg : Color

/-- ORACLE: arc-agi/arc_6period.v : seed_positions -/
def seedPositions {n m : ℕ} (G : FinGrid n m) (c : Color) : List (Pos n m) :=
  G.allPos.filter (fun p => G.grid p = c ∧ G.grid p ≠ G.bg)

/-- ORACLE: arc-agi/arc_6period.v : count_seeds -/
def countSeeds {n m : ℕ} (G : FinGrid n m) (c : Color) : ℕ := (seedPositions G c).length

/-- ORACLE: arc-agi/arc_6period.v : assign_role, f2_of_color -/
def assignRole (c : Color) : ℕ → Option Role
  | 0 => none
  | 1 => some .singleSeed
  | _ + 2 => if c.val % 2 = 0 then some .evenMulti else some .oddMulti

/-- ORACLE: arc-agi/arc_6period.v : assign_role_even -/
theorem assignRole_even {c : Color} {k : ℕ} (h : assignRole c k = some .evenMulti) :
    c.val % 2 = 0 ∧ 2 ≤ k := by
  match k, h with
  | _ + 2, h => simp only [assignRole] at h; split at h <;> simp_all

/-- ORACLE: arc-agi/arc_6period.v : assign_role_odd -/
theorem assignRole_odd {c : Color} {k : ℕ} (h : assignRole c k = some .oddMulti) :
    c.val % 2 = 1 ∧ 2 ≤ k := by
  match k, h with
  | _ + 2, h => simp only [assignRole] at h; split at h <;> simp_all

/-- ORACLE: arc-agi/arc_6period.v : all_colors -/
def allColors : List Color := List.finRange 10

/-- ORACLE: arc-agi/arc_6period.v : make_entry -/
def makeEntry (cc : Color → ℕ) (c : Color) : Option ColorEntry :=
  (assignRole c (cc c)).map (fun r => ⟨c, cc c, r⟩)

/-- `filter_map` is `List.filterMap`. ORACLE: arc-agi/arc_6period.v : all_entries, filter_map -/
def allEntries (cc : Color → ℕ) : List ColorEntry := allColors.filterMap (makeEntry cc)

/-- ORACLE: arc-agi/arc_6period.v : order_step -/
def orderStep (cc : Color → ℕ) : List ColorEntry :=
  (allEntries cc).filter (·.role = .evenMulti) ++ (allEntries cc).filter (·.role = .oddMulti) ++
    (allEntries cc).filter (·.role = .singleSeed)

/-- ORACLE: arc-agi/arc_6period.v -- auxiliary to this port -/
theorem allEntries_role {cc : Color → ℕ} {e : ColorEntry} (h : e ∈ allEntries cc) :
    assignRole e.color (cc e.color) = some e.role := by
  obtain ⟨c, _, hc⟩ := List.mem_filterMap.1 h
  simp only [makeEntry, Option.map_eq_some_iff] at hc
  obtain ⟨r, hr, rfl⟩ := hc
  exact hr

/-- ORACLE: arc-agi/arc_6period.v : order_separates_phases_by_f2 -/
theorem order_separates_phases_by_f2 (cc : Color → ℕ) :
    (∀ e ∈ orderStep cc, e.role = .evenMulti → e.color.val % 2 = 0) ∧
    (∀ e ∈ orderStep cc, e.role = .oddMulti → e.color.val % 2 = 1) := by
  constructor <;> intro e he hr <;>
  · have hall : e ∈ allEntries cc := by
      simp only [orderStep, List.mem_append, List.mem_filter] at he
      rcases he with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
    have := allEntries_role hall
    rw [hr] at this
    first
    | exact (assignRole_even this).1
    | exact (assignRole_odd this).1

/-- The three role filters of `orderStep` together permute any list (core lemmas only). -/
private theorem filter3_perm : ∀ l : List ColorEntry,
    (l.filter (·.role = .evenMulti) ++ l.filter (·.role = .oddMulti) ++
      l.filter (·.role = .singleSeed)).Perm l
  | [] => .nil
  | a :: l => by
    have ih := filter3_perm l
    have hf : ¬ (false = true) := Bool.false_ne_true
    rcases a with ⟨c, k, r⟩
    cases r
    · rw [List.filter_cons_of_pos (by rfl), List.filter_cons_of_neg (by exact hf),
        List.filter_cons_of_neg (by exact hf), List.cons_append, List.cons_append]
      exact ih.cons _
    · rw [List.filter_cons_of_neg (by exact hf), List.filter_cons_of_pos (by rfl),
        List.filter_cons_of_neg (by exact hf), List.append_assoc, List.cons_append]
      exact List.perm_middle.trans (List.Perm.cons _ (by rw [← List.append_assoc]; exact ih))
    · rw [List.filter_cons_of_neg (by exact hf), List.filter_cons_of_neg (by exact hf),
        List.filter_cons_of_pos (by rfl)]
      exact List.perm_middle.trans (ih.cons _)

/-- The ordering step is a permutation of the entries. Absent in Rocq.
  ORACLE: arc-agi/arc_6period.v : order_step -/
theorem order_step_perm (cc : Color → ℕ) : (orderStep cc).Perm (allEntries cc) := by
  unfold orderStep
  exact filter3_perm _

/-- The two `Parameter`s of the Rocq file, as an explicit, unasserted interface.
  ORACLE: arc-agi/arc_6period.v : hull_positions, shadow_positions -/
structure PhaseRules where
  hull : ∀ {n m : ℕ}, List (Pos n m) → List (Pos n m)
  shadow : ∀ {n m : ℕ}, Pos n m → List (Pos n m) → List (Pos n m)

/-- ORACLE: arc-agi/arc_6period.v : PositionedEntry -/
structure PositionedEntry (n m : ℕ) where
  color : Color
  positions : List (Pos n m)

/-- ORACLE: arc-agi/arc_6period.v : phase_even -/
def phaseEven (R : PhaseRules) {n m : ℕ} (G : FinGrid n m) (seq : List ColorEntry) :
    List (PositionedEntry n m) :=
  seq.filterMap fun e =>
    match e.role with
    | .evenMulti => some ⟨e.color, R.hull (seedPositions G e.color)⟩
    | _ => none

/-- ORACLE: arc-agi/arc_6period.v : phase_odd -/
def phaseOdd (R : PhaseRules) {n m : ℕ} (G : FinGrid n m) (seq : List ColorEntry)
    (ev : List (PositionedEntry n m)) : List (PositionedEntry n m) :=
  ev ++ seq.filterMap fun e =>
    match e.role with
    | .oddMulti => some ⟨e.color, R.hull (seedPositions G e.color)⟩
    | .singleSeed =>
        match seedPositions G e.color with
        | [p] => some ⟨e.color, R.shadow p (ev.flatMap (·.positions))⟩
        | _ => none
    | .evenMulti => none

/-- ORACLE: arc-agi/arc_6period.v : merge_step -/
def mergeStep {n m : ℕ} (ps : List (PositionedEntry n m)) : List (Pos n m × Color) :=
  ps.flatMap fun e => e.positions.map fun p => (p, e.color)

/-- ORACLE: arc-agi/arc_6period.v : embed_step -/
def embedStep {n m : ℕ} (G : FinGrid n m) (cells : List (Pos n m × Color)) : Grid n m :=
  fun p => match cells.find? (fun pc => pc.1 = p) with
    | some (_, c) => c
    | none => G.grid p

/-- ORACLE: arc-agi/arc_6period.v : embed_preserves_seeds -/
theorem embed_preserves_seeds {n m : ℕ} (G : FinGrid n m) (cells : List (Pos n m × Color))
    (p : Pos n m) (hp : p ∉ cells.map Prod.fst) : embedStep G cells p = G.grid p := by
  unfold embedStep
  rw [List.find?_eq_none.2]
  intro x hx
  simp only [decide_eq_true_eq]
  rintro rfl
  exact hp (List.mem_map_of_mem hx)

/-- The composite. It is a definition: Rocq's "decomposition theorem" is this line.
  ORACLE: arc-agi/arc_6period.v : phi_6period, phi_6period_natural -/
def phi (R : PhaseRules) {n m : ℕ} (G : FinGrid n m) : Grid n m :=
  let seq := orderStep (countSeeds G)
  embedStep G (mergeStep (phaseOdd R G seq (phaseEven R G seq)))

/-- On the 1×1 all-background grid the scheme returns the input for any phase rules.
  ORACLE: arc-agi/arc_6period.v -- auxiliary to this port -/
def oneCell : FinGrid 1 1 := ⟨fun _ => 0, [(0, 0)], fun p => by
  rcases p with ⟨a, b⟩; simp [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b], 0⟩

/-- ORACLE: arc-agi/arc_6period.v : phi_6period -/
theorem phi_one_cell (R : PhaseRules) : phi R oneCell = oneCell.grid := by
  funext p
  have : countSeeds oneCell = fun _ => 0 := by
    funext c; simp [countSeeds, seedPositions, oneCell]
  simp only [phi, this]
  rfl

end TDLean.ARC.Period6
