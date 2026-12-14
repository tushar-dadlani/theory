/-
  TDLean.ARC.Derivation -- the "seven-symbol" function derivation of
  `ARC2_FunctionDerivation.v` and its N-axis upgrade `ARC2_NAxisFunctionDerivation.v`.

  ORACLE: arc-agi/ARC2_FunctionDerivation.v, arc-agi/ARC2_NAxisFunctionDerivation.v

  WHAT THE ROCQ FILES PROVE.
  * `ARC2_FunctionDerivation.v` packs a demo `(g_in, g_out)` into a nine-slot record
    (`SevenSymbol`) and defines `derived_f s g := if g = g_in then g_out else F-rule(g)`,
    where the F-rule is the colour map read off the cell-by-cell zip of the demo. Its
    "FUNDAMENTAL THEOREM" `derive_function_recovers_demo` holds because the first branch IS
    a lookup of the demo: it is circular. `derived_f` reads three of the nine slots
    (`I_in`, `I_out`, `map_F`); the other six ("N-projection", "Map /" involutions) are
    never used. The multi-demo `derive_multi` is shown to recover only the FIRST demo.
  * `ARC2_NAxisFunctionDerivation.v` inserts an "N-rule" between lookup and F-rule, chosen
    by `detect_family`. Its test "recolor only" compares dimensions only, so on every demo
    whose input and output have the same shape the N-rule fires and the F-rule is dead code
    (`nrule_fires_same_shape`); the "size filter" family is a top-left crop, not a
    component filter (`size_filter_is_crop`).

  HERE.
  * The circular theorems are ported (`deriveFunction_recovers_demo`).
  * Absent in Rocq: what the F-rule actually does. On a demo that IS a recolouring
    `g_out = σ g_in`, the derived function is `σ` on every grid whose colours occur in
    `g_in` (`deriveFunction_recolor`), and `derive_multi` recovers EVERY demo of a
    functional demo set (`deriveMulti_recovers`; Rocq: first only).
  * Corrections by evaluation: a flip demo is not generalised (`flip_not_generalised`), and
    the N-axis "upgrade" loses the two-colour recolouring that the F-rule got right
    (`naxis_loses_recolor`).
-/
import TDLean.ARC.Grid

namespace TDLean.ARC.Derivation

open TDLean.ARC

/-! ## `ARC2_FunctionDerivation.v` -/

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : FRule -/
abbrev FRule := List (Nat × Nat)

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : frule_lookup -/
def fruleLookup : FRule → Nat → Option Nat
  | [], _ => none
  | (k, v) :: rs, c => if k == c then some v else fruleLookup rs c

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : frule_apply -/
def fruleApply (r : FRule) (c : Nat) : Nat := (fruleLookup r c).getD c

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : zip_rows -/
def zipRows : List Nat → List Nat → List (Nat × Nat)
  | x :: xs, y :: ys => (x, y) :: zipRows xs ys
  | _, _ => []

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : zip_grids -/
def zipGrids : Grid → Grid → List (Nat × Nat)
  | r1 :: rs1, r2 :: rs2 => zipRows r1 r2 ++ zipGrids rs1 rs2
  | _, _ => []

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : dedup_assoc -/
def dedupAssoc : List (Nat × Nat) → FRule
  | [] => []
  | (k, v) :: rest =>
      match fruleLookup (dedupAssoc rest) k with
      | some _ => dedupAssoc rest
      | none => (k, v) :: dedupAssoc rest

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : derive_F_rule -/
def deriveFRule (gIn gOut : Grid) : FRule := dedupAssoc (zipGrids gIn gOut)

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : apply_frule_grid, apply_frule_row -/
def applyFruleGrid (r : FRule) (g : Grid) : Grid := g.map (List.map (fruleApply r))

/-- Rocq's `derive_function g_in g_out = derived_f (derive_seven g_in g_out)`, with the three
  record slots that `derived_f` reads unfolded (`I_in = (g_in, g_in)`, `I_out = (g_out, g_out)`,
  `map_F = derive_F_rule g_in g_out`).
  ORACLE: arc-agi/ARC2_FunctionDerivation.v : derive_function, derived_f, derive_seven -/
def deriveFunction (gIn gOut : Grid) (g : Grid) : Grid :=
  if gridEqb g gIn then gOut else applyFruleGrid (deriveFRule gIn gOut) g

/-- Circular: the first branch is the lookup of the demo.
  ORACLE: arc-agi/ARC2_FunctionDerivation.v : derive_function_recovers_demo,
  derive_function_self_pair_id -/
theorem deriveFunction_recovers_demo (gIn gOut : Grid) : deriveFunction gIn gOut gIn = gOut := by
  simp [deriveFunction, gridEqb_refl]

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v -- auxiliary to this port -/
theorem zipRows_map (σ : Nat → Nat) (r : List Nat) :
    zipRows r (r.map σ) = r.map (fun c => (c, σ c)) := by
  induction r with
  | nil => rfl
  | cons x xs ih => simp [zipRows, ih]

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v -- auxiliary to this port -/
theorem zipGrids_map (σ : Nat → Nat) (g : Grid) :
    zipGrids g (g.map (List.map σ)) = (g.map (List.map (fun c => (c, σ c)))).flatten := by
  induction g with
  | nil => rfl
  | cons r rs ih => simp [zipGrids, zipRows_map, ih]

/-- `(n == n) = true` on `Nat` without `BEq.rfl` (whose instance path uses `Classical.choice`). -/
private theorem nat_beq_self (n : Nat) : (n == n) = true := beq_iff_eq.2 rfl

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v -- auxiliary to this port -/
theorem lookup_dedup (σ : Nat → Nat) :
    ∀ xs : List (Nat × Nat), (∀ p ∈ xs, p.2 = σ p.1) → ∀ c,
      fruleLookup (dedupAssoc xs) c = if c ∈ xs.map Prod.fst then some (σ c) else none
  | [], _, c => by simp only [dedupAssoc, fruleLookup, List.map_nil, List.not_mem_nil, ↓reduceIte]
  | (k, v) :: rest, h, c => by
      have hv : v = σ k := h (k, v) (by simp)
      have ih := lookup_dedup σ rest (fun p hp => h p (List.mem_cons_of_mem _ hp))
      simp only [dedupAssoc, ih k]
      by_cases hk : k ∈ rest.map Prod.fst
      · simp only [hk, if_true, ih c, List.map_cons, List.mem_cons]
        by_cases hc : c = k
        · subst hc; simp only [hk, ↓reduceIte, or_self]
        · simp only [hc, false_or]
      · simp only [hk, if_false, fruleLookup, ih c, List.map_cons, List.mem_cons]
        by_cases hc : k = c
        · subst hc
          simp only [nat_beq_self, ↓reduceIte, hv, List.mem_map, Prod.exists, exists_and_right,
            exists_eq_right, true_or]
        · have : c ≠ k := fun e => hc e.symm
          simp only [beq_iff_eq, hc, if_false, this, false_or]

/-- On a recolouring demo `g_out = σ g_in`, the derived function is `σ` on every other grid
  whose colours all occur in `g_in`. Absent in Rocq (which proves only the demo lookup).
  ORACLE: arc-agi/ARC2_FunctionDerivation.v : derive_F_rule, apply_frule_grid -/
theorem deriveFunction_recolor (σ : Nat → Nat) (gIn g : Grid)
    (hcol : ∀ r ∈ g, ∀ c ∈ r, c ∈ gIn.flatten) :
    deriveFunction gIn (gIn.map (List.map σ)) g = g.map (List.map σ) := by
  have hl : ∀ c ∈ gIn.flatten, fruleApply (deriveFRule gIn (gIn.map (List.map σ))) c = σ c := by
    intro c hc
    have hkeys : ((gIn.map (List.map (fun c => (c, σ c)))).flatten).map Prod.fst = gIn.flatten := by
      simp [List.map_flatten, Function.comp_def]
    have hall : ∀ p ∈ (gIn.map (List.map (fun c => (c, σ c)))).flatten, p.2 = σ p.1 := by
      intro p hp
      obtain ⟨l, hl, hp⟩ := List.mem_flatten.1 hp
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hl
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hp
      rfl
    rw [fruleApply, deriveFRule, zipGrids_map, lookup_dedup σ _ hall, hkeys]
    simp [hc]
  unfold deriveFunction
  split
  · rename_i h; rw [(gridEqb_iff _ _).1 h]
  · simp only [applyFruleGrid]
    exact List.map_congr_left (fun r hr => List.map_congr_left (fun c hc => hl c (hcol r hr c hc)))

/-- The F-rule does not generalise a geometric demo: from `[[1,2]] ↦ [[2,1]]` (a flip) it
  sends `[[1,1]]` to `[[2,2]]`, while the flip fixes `[[1,1]]`. Rocq's header: "f IS the
  seven-symbol decomposition of the (in, out) pair".
  ORACLE: arc-agi/ARC2_FunctionDerivation.v : derive_function -/
theorem flip_not_generalised :
    deriveFunction [[1, 2]] [[2, 1]] [[1, 1]] = [[2, 2]] ∧ flipH [[1, 1]] = [[1, 1]] := by
  decide

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : frule_merge -/
def fruleMerge : FRule → FRule → FRule
  | r1, [] => r1
  | r1, (k, v) :: rs =>
      match fruleLookup r1 k with
      | some _ => fruleMerge r1 rs
      | none => fruleMerge ((k, v) :: r1) rs

/-- Rocq's accumulator is `(FRule, NRule, IRule)`; the N-slot (`nrule_merge n1 n2 := n2`) is
  never read by `derive_multi` and is dropped.
  ORACLE: arc-agi/ARC2_FunctionDerivation.v : combine_one, derive_one, irule_merge -/
def combineOne (acc : FRule × List NatDemo) (p : NatDemo) : FRule × List NatDemo :=
  (fruleMerge acc.1 (deriveFRule p.1 p.2), acc.2 ++ [p])

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : derive_rules, empty_rules, derive_rules_empty -/
def deriveRules (demos : List NatDemo) : FRule × List NatDemo := demos.foldl combineOne ([], [])

/-- Rocq's `irule_lookup` is `demo_lookup` (`TDLean.ARC.demoLookup`).
  ORACLE: arc-agi/ARC2_FunctionDerivation.v : derive_multi, irule_lookup, extract_I, extract_F -/
def deriveMulti (demos : List NatDemo) (g : Grid) : Grid :=
  match demoLookup (deriveRules demos).2 g with
  | some go => go
  | none => applyFruleGrid (deriveRules demos).1 g

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : combine_fold_preserves_irule_prefix -/
theorem foldl_combine_snd (demos : List NatDemo) :
    ∀ acc : FRule × List NatDemo, (demos.foldl combineOne acc).2 = acc.2 ++ demos := by
  induction demos with
  | nil => intro acc; simp
  | cons d ds ih => intro acc; simp [List.foldl, ih, combineOne]

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v -- auxiliary to this port -/
theorem deriveRules_snd (demos : List NatDemo) : (deriveRules demos).2 = demos := by
  simp [deriveRules, foldl_combine_snd]

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : derive_multi_recovers_first_demo,
  irule_lookup_head -/
theorem deriveMulti_recovers_first (p : NatDemo) (rest : List NatDemo) :
    deriveMulti (p :: rest) p.1 = p.2 := by
  simp [deriveMulti, deriveRules_snd, demoLookup, gridEqb_refl]

/-- EVERY demo is recovered when no two demos share an input with different outputs
  (Rocq: the first demo only).
  ORACLE: arc-agi/ARC2_FunctionDerivation.v : derive_multi_recovers_first_demo -/
theorem deriveMulti_recovers (demos : List NatDemo) {gi go : Grid} (hmem : (gi, go) ∈ demos)
    (hfun : ∀ p ∈ demos, p.1 = gi → p.2 = go) : deriveMulti demos gi = go := by
  have key : demoLookup demos gi = some go := by
    induction demos with
    | nil => simp at hmem
    | cons d ds ih =>
        obtain ⟨a, b⟩ := d
        by_cases h : gridEqb gi a = true
        · have ha := (gridEqb_iff _ _).1 h
          have hb : b = go := hfun (a, b) (by simp) ha.symm
          simp [demoLookup, h, hb]
        · have hne : (gi, go) ≠ (a, b) := by
            intro e; apply h; rw [Prod.mk.injEq] at e; rw [e.1]; exact gridEqb_refl _
          have hm : (gi, go) ∈ ds := by
            rcases List.mem_cons.1 hmem with e | e
            · exact absurd e hne
            · exact e
          simp only [demoLookup, Bool.not_eq_true] at h ⊢
          rw [h]; exact ih hm (fun p hp => hfun p (List.mem_cons_of_mem _ hp))
  simp [deriveMulti, deriveRules_snd, key]

/-! ## `ARC2_NAxisFunctionDerivation.v` -/

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : count_filled, count_filled_row -/
def countFilled (g : Grid) : Nat := (g.flatten.filter (fun c => c != 0)).length

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : recolor_grid, recolor_row -/
def recolorGrid (a b : Nat) (g : Grid) : Grid := g.map (List.map (fun c => if c == a then b else c))

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : recolor_grid_eq -/
theorem recolorGrid_self (a : Nat) (g : Grid) : recolorGrid a a g = g := by
  simp only [recolorGrid]
  conv_rhs => rw [← List.map_id g]
  refine List.map_congr_left (fun r _ => ?_)
  conv_rhs => rw [← List.map_id r]
  refine List.map_congr_left (fun c _ => ?_)
  by_cases h : c = a
  · rw [if_pos (beq_iff_eq.2 h), h]; rfl
  · rw [if_neg (fun e => h (beq_iff_eq.1 e))]; rfl

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : NRuleFamily -/
inductive NRuleFamily
  | preserve | recolorOnly | countDelta | sizeFilter | unknown
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : test_recolor_only (dimensions only) -/
def testRecolorOnly (gIn gOut : Grid) : Bool :=
  (gridRows gIn == gridRows gOut) && (gridCols gIn == gridCols gOut)

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : test_size_filter -/
def testSizeFilter (gIn gOut : Grid) : Bool :=
  decide (gridRows gOut < gridRows gIn) || decide (gridCols gOut < gridCols gIn)

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : detect_family, test_preserve,
  test_count_delta -/
def detectFamily (gIn gOut : Grid) : NRuleFamily :=
  if gridEqb gIn gOut then .preserve
  else if testSizeFilter gIn gOut then .sizeFilter
  else if countFilled gIn != countFilled gOut then .countDelta
  else if testRecolorOnly gIn gOut then .recolorOnly
  else .unknown

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : colors_in, colors_in_row -/
def colorsIn (g : Grid) : List Nat := g.flatten.filter (fun c => c != 0)

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : count_eq -/
def countEq (c : Nat) (xs : List Nat) : Nat := (xs.filter (fun x => x == c)).length

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : most_freq_aux -/
def mostFreqAux (best bestCount : Nat) : List Nat → List Nat → Nat
  | [], _ => best
  | x :: rs, full =>
      if bestCount < countEq x full then mostFreqAux x (countEq x full) rs full
      else mostFreqAux best bestCount rs full

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : most_frequent -/
def mostFrequent : List Nat → Nat
  | [] => 0
  | x :: xs => mostFreqAux x (countEq x (x :: xs)) (x :: xs) (x :: xs)

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : primary_color -/
def primaryColor (g : Grid) : Nat := mostFrequent (colorsIn g)

/-- The dimension fields of Rocq's `NRule` that `apply_N_rule` reads (`rows_out`,
  `cols_out`); the remaining four are recorded but never read.
  ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : NRule, derive_N_rule -/
structure NRule where
  family : NRuleFamily
  rowsOut : Nat
  colsOut : Nat
  primaryIn : Nat
  primaryOut : Nat

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : derive_N_rule -/
def deriveNRule (gIn gOut : Grid) : NRule :=
  ⟨detectFamily gIn gOut, gridRows gOut, gridCols gOut, primaryColor gIn, primaryColor gOut⟩

/-- Rocq's `take` is `List.take`.
  ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : crop_grid, take -/
def cropGrid (rows cols : Nat) (g : Grid) : Grid := (g.map (List.take cols)).take rows

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : apply_N_rule -/
def applyNRule (r : NRule) (g : Grid) : Option Grid :=
  match r.family with
  | .preserve => some g
  | .recolorOnly => some (recolorGrid r.primaryIn r.primaryOut g)
  | .countDelta => some (recolorGrid r.primaryIn r.primaryOut g)
  | .sizeFilter => some (cropGrid r.rowsOut r.colsOut g)
  | .unknown => none

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : derive_function, derived_f -/
def deriveFunctionN (gIn gOut : Grid) (g : Grid) : Grid :=
  if gridEqb g gIn then gOut
  else match applyNRule (deriveNRule gIn gOut) g with
    | some g' => g'
    | none => applyFruleGrid (deriveFRule gIn gOut) g

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : detect_family_self, derive_N_rule_self,
  self_pair_is_I_phase -/
theorem detectFamily_self (g : Grid) : detectFamily g g = .preserve := by
  simp [detectFamily, gridEqb_refl]

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : apply_N_self, apply_preserve_is_id,
  N_preserve_fires_anywhere -/
theorem applyNRule_self (g h : Grid) : applyNRule (deriveNRule g g) h = some h := by
  simp [applyNRule, deriveNRule, detectFamily_self]

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : apply_recolor_only_self -/
theorem apply_recolor_only_self (r : NRule) (g : Grid) (h1 : r.family = .recolorOnly)
    (h2 : r.primaryIn = r.primaryOut) : applyNRule r g = some g := by
  simp [applyNRule, h1, h2, recolorGrid_self]

/-- Circular, as in `ARC2_FunctionDerivation.v`.
  ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : derive_function_recovers_demo,
  derive_function_self_id, demo_input_takes_I_path -/
theorem deriveFunctionN_recovers_demo (gIn gOut : Grid) : deriveFunctionN gIn gOut gIn = gOut := by
  simp [deriveFunctionN, gridEqb_refl]

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : self_demo_applies_to_any_grid -/
theorem self_demo_applies (gDemo g : Grid) : deriveFunctionN gDemo gDemo g = g := by
  unfold deriveFunctionN
  split
  · rename_i h; exact ((gridEqb_iff _ _).1 h).symm
  · simp [applyNRule_self]

/-- On a demo whose input and output have the same shape, the N-rule always fires, so the
  F-rule branch is dead code ("recolor only" tests dimensions only). Absent in Rocq.
  ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : test_recolor_only, derived_f -/
theorem nrule_fires_same_shape (gIn gOut g : Grid) (hr : gridRows gIn = gridRows gOut)
    (hc : gridCols gIn = gridCols gOut) : (applyNRule (deriveNRule gIn gOut) g).isSome := by
  have hs : testSizeFilter gIn gOut = false := by
    simp only [testSizeFilter, hr, Nat.lt_irrefl, decide_false, hc, Bool.or_self]
  have ht : testRecolorOnly gIn gOut = true := by
    simp only [testRecolorOnly, hr, nat_beq_self, hc, Bool.and_self]
  simp only [applyNRule, deriveNRule, detectFamily, hs, ht]
  split_ifs <;> rfl

/-- The upgrade loses what the F-rule got right: on the two-colour recolouring demo
  `[[1,2]] ↦ [[3,4]]`, the F-rule sends `[[2,1]]` to `[[4,3]]`; the N-axis derivation
  recolours only the primary colour and returns `[[2,3]]`. A flip demo is read as a
  recolouring.
  ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : derive_function, apply_N_rule -/
theorem naxis_loses_recolor :
    deriveFunction [[1, 2]] [[3, 4]] [[2, 1]] = [[4, 3]] ∧
      deriveFunctionN [[1, 2]] [[3, 4]] [[2, 1]] = [[2, 3]] ∧
      deriveFunctionN [[1, 2]] [[2, 1]] [[1, 1, 2]] = [[2, 2, 2]] := by
  decide

/-- "Size filter" ("keeps only components of certain sizes, e.g. keep largest") is a top-left
  crop: from the demo `[[0,0],[0,5]] ↦ [[5]]` it sends `[[0,0],[0,7]]` to `[[0]]`.
  ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : NR_SizeFilter, crop_grid -/
theorem size_filter_is_crop :
    detectFamily [[0, 0], [0, 5]] [[5]] = .sizeFilter ∧
      deriveFunctionN [[0, 0], [0, 5]] [[5]] [[0, 0], [0, 7]] = [[0]] := by
  decide

end TDLean.ARC.Derivation
