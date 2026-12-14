/-
  TDLean.ARC.Gauge -- `arc-agi/ColorGauge.v`: colour maps acting cellwise on grids.

  ORACLE: arc-agi/ColorGauge.v

  WHAT THE ROCQ FILE PROVES. A colour map is a list `σ` read as `c ↦ nth c σ c`;
  `gauge_action σ` applies it to every cell; "Axiom 8" (`axiom_gauge_equivariance`) is a
  `Definition`, never asserted or used. Two lemmas are `Admitted`:
  * `gauge_action_compose` (`:166`): functoriality for ALL lists and ALL cells. False:
    the composite is truncated to ten entries, so a cell `≥ 10` separates the two sides
    when a list is longer than ten (`gauge_action_compose_false`). The file's own GAP
    comment says as much. True when both lists have length `≤ 10`, in particular for
    permutations (`gauge_action_compose`).
  * `gauge_unit_unique` (`:233`): False even for two permutations: the constant
    structural part `fun _ => []` is colour-blind and makes every unit fit
    (`gauge_unit_unique_false`). True for every colour that occurs in an output of the
    structural part (`gauge_unit_unique`).
  The one closed theorem, `gauge_preserves_dimension`, is `10 - k ≤ 10`.

  HERE, ALSO. The identity list is a permutation (`idMap_isPerm`; Rocq's "Identity is a
  unit" proves only its length), and every D₄ grid transform is colour-blind
  (`transpose_colorBlind`, `d4_colorBlind`), which is the non-vacuous content of the
  "T_struct" half of Axiom 8. The fuel comment "order divides n_colors" is false
  (`colorOrder_three_cycle`).
-/
import TDLean.ARC.Grid

namespace TDLean.ARC.Gauge

open TDLean.ARC

/-- ORACLE: arc-agi/ColorGauge.v : n_colors -/
def nColors : Nat := 10

/-- ORACLE: arc-agi/ColorGauge.v : ColorMap -/
abbrev ColorMap := List Nat

/-- ORACLE: arc-agi/ColorGauge.v : id_map, id_map_aux -/
def idMap : ColorMap := List.range nColors

/-- ORACLE: arc-agi/ColorGauge.v : apply_color -/
def applyColor (σ : ColorMap) (c : Nat) : Nat := σ.getD c c

/-- ORACLE: arc-agi/ColorGauge.v : compose_map -/
def composeMap (σ₁ σ₂ : ColorMap) : ColorMap :=
  (List.range nColors).map (fun c => applyColor σ₁ (applyColor σ₂ c))

/-- ORACLE: arc-agi/ColorGauge.v : is_permutation, count_occurrences -/
def IsPermutation (σ : ColorMap) : Prop :=
  σ.length = nColors ∧ ∀ c < nColors, σ.count c = 1

/-- ORACLE: arc-agi/ColorGauge.v -- auxiliary to this port -/
instance (σ : ColorMap) : Decidable (IsPermutation σ) := by
  unfold IsPermutation; infer_instance

/-- The identity map is a unit (Rocq proves only its length).
  ORACLE: arc-agi/ColorGauge.v : id_map_length -/
theorem idMap_isPerm : IsPermutation idMap := by decide

/-- `List.getD_eq_getElem` through core lemmas only (the mathlib proof uses `Classical.choice`). -/
private theorem getD_eq_getElem' {α : Type} (l : List α) (d : α) {n : Nat} (h : n < l.length) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- `getD_eq_default'` through core lemmas only. -/
private theorem getD_eq_default' {α : Type} (l : List α) (d : α) {n : Nat} (h : l.length ≤ n) :
    l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- ORACLE: arc-agi/ColorGauge.v : gauge_id_cell -/
theorem applyColor_idMap (c : Nat) : applyColor idMap c = c := by
  unfold applyColor idMap
  by_cases h : c < nColors
  · rw [getD_eq_getElem' _ _ (by simpa using h)]; simp
  · rw [getD_eq_default' _ _ (by simp; omega)]

/-- ORACLE: arc-agi/ColorGauge.v : gauge_action -/
def gaugeAction (σ : ColorMap) (g : Grid) : Grid := g.map (List.map (applyColor σ))

/-- ORACLE: arc-agi/ColorGauge.v -- auxiliary to this port -/
theorem applyColor_composeMap {σ₁ σ₂ : ColorMap} (h₁ : σ₁.length ≤ nColors)
    (h₂ : σ₂.length ≤ nColors) (c : Nat) :
    applyColor (composeMap σ₁ σ₂) c = applyColor σ₁ (applyColor σ₂ c) := by
  unfold applyColor composeMap
  by_cases h : c < nColors
  · rw [getD_eq_getElem' _ _ (by simpa using h)]; simp [applyColor]
  · rw [getD_eq_default' _ _ (by simp; omega), getD_eq_default' σ₂ _ (by omega),
      getD_eq_default' σ₁ _ (by omega)]

/-- Functoriality, for colour maps of length `≤ 10` (permutations included).
  ORACLE: arc-agi/ColorGauge.v : gauge_action_compose -/
theorem gauge_action_compose {σ₁ σ₂ : ColorMap} (h₁ : σ₁.length ≤ nColors)
    (h₂ : σ₂.length ≤ nColors) (g : Grid) :
    gaugeAction (composeMap σ₁ σ₂) g = gaugeAction σ₁ (gaugeAction σ₂ g) := by
  simp [gaugeAction, Function.comp_def, applyColor_composeMap h₁ h₂]

/-- The Admitted statement is false: an eleven-entry map sends the cell `10` to `0`, but
  the ten-entry composite leaves it at `10`.
  ORACLE: arc-agi/ColorGauge.v : gauge_action_compose -/
theorem gauge_action_compose_false :
    ¬ ∀ (σ₁ σ₂ : ColorMap) (g : Grid),
      gaugeAction (composeMap σ₁ σ₂) g = gaugeAction σ₁ (gaugeAction σ₂ g) := by
  intro h
  have := h [5] (idMap ++ [0]) [[10]]
  revert this; decide

/-- ORACLE: arc-agi/ColorGauge.v : Transform -/
abbrev Transform := Grid → Grid

/-- ORACLE: arc-agi/ColorGauge.v : color_blind -/
def ColorBlind (T : Transform) : Prop := ∀ σ g, T (gaugeAction σ g) = gaugeAction σ (T g)

/-- ORACLE: arc-agi/ColorGauge.v : gauge_decomposition -/
def GaugeDecomposition (T Ts : Transform) (σ : ColorMap) : Prop := ∀ g, T g = gaugeAction σ (Ts g)

/-- "Axiom 8", a definition in Rocq, never asserted; kept as a predicate here.
  ORACLE: arc-agi/ColorGauge.v : axiom_gauge_equivariance -/
def AxiomGaugeEquivariance (T : Transform) : Prop :=
  ∃ Ts σ, IsPermutation σ ∧ ColorBlind Ts ∧ GaugeDecomposition T Ts σ

/-- The swap of colours 0 and 1.
  ORACLE: arc-agi/ColorGauge.v -- auxiliary to this port -/
def swap01 : ColorMap := [1, 0, 2, 3, 4, 5, 6, 7, 8, 9]

/-- `gauge_unit_unique` is false, even for two permutations: the constant structural part
  `fun _ => []` is colour-blind and decomposes `T := fun _ => []` with any unit.
  ORACLE: arc-agi/ColorGauge.v : gauge_unit_unique -/
theorem gauge_unit_unique_false :
    ¬ ∀ (T Ts₁ Ts₂ : Transform) (s₁ s₂ : ColorMap),
      GaugeDecomposition T Ts₁ s₁ → GaugeDecomposition T Ts₂ s₂ →
      ColorBlind Ts₁ → ColorBlind Ts₂ → (∀ g, Ts₁ g = Ts₂ g) →
      ∀ c < nColors, applyColor s₁ c = applyColor s₂ c := by
  intro h
  have := h (fun _ => []) (fun _ => []) (fun _ => []) idMap swap01
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) 0
    (by decide)
  revert this; decide

/-- ORACLE: arc-agi/ColorGauge.v -- auxiliary to this port -/
theorem swap01_isPerm : IsPermutation swap01 := by decide

/-- The true version: the units agree on every colour that occurs in some output of the
  common structural part. ORACLE: arc-agi/ColorGauge.v : gauge_unit_unique -/
theorem gauge_unit_unique {T Ts : Transform} {s₁ s₂ : ColorMap}
    (h₁ : GaugeDecomposition T Ts s₁) (h₂ : GaugeDecomposition T Ts s₂)
    {g : Grid} {r : List Nat} (hr : r ∈ Ts g) {c : Nat} (hc : c ∈ r) :
    applyColor s₁ c = applyColor s₂ c := by
  have e : gaugeAction s₁ (Ts g) = gaugeAction s₂ (Ts g) := (h₁ g).symm.trans (h₂ g)
  exact List.map_inj_left.1 (List.map_inj_left.1 e r hr) c hc

/-! ## The D₄ transforms are colour-blind -/

/-- ORACLE: arc-agi/ColorGauge.v -- auxiliary to this port -/
theorem gauge_eq_map (σ : ColorMap) (g : Grid) :
    gaugeAction σ g = g.map (List.map (applyColor σ)) := rfl

/-- ORACLE: arc-agi/ColorGauge.v -- auxiliary to this port -/
theorem heads_map (f : Nat → Nat) : ∀ g : Grid, heads (g.map (List.map f)) = (heads g).map f
  | [] => rfl
  | [] :: rs => by simp [heads, heads_map f rs]
  | (c :: r) :: rs => by simp [heads, heads_map f rs]

/-- ORACLE: arc-agi/ColorGauge.v -- auxiliary to this port -/
theorem tails_map (f : Nat → Nat) :
    ∀ g : Grid, tails (g.map (List.map f)) = (tails g).map (List.map f)
  | [] => rfl
  | [] :: rs => by simp [tails, tails_map f rs]
  | (c :: r) :: rs => by simp [tails, tails_map f rs]

/-- ORACLE: arc-agi/ColorGauge.v -- auxiliary to this port -/
theorem transposeAux_map (f : Nat → Nat) :
    ∀ (k : Nat) (g : Grid), transposeAux k (g.map (List.map f)) =
      (transposeAux k g).map (List.map f)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, r :: rs => by
      have e := heads_map f (r :: rs)
      have e' := tails_map f (r :: rs)
      simp only [List.map_cons] at e e' ⊢
      rw [transposeAux, transposeAux, e, e', List.length_map]
      split_ifs
      · rfl
      · rw [transposeAux_map f k]; rfl

/-- ORACLE: arc-agi/ColorGauge.v : color_blind -/
theorem transpose_colorBlind : ColorBlind transpose := by
  intro σ g
  unfold transpose
  have : gridCols (gaugeAction σ g) = gridCols g := by cases g <;> simp [gaugeAction, gridCols]
  rw [this, gauge_eq_map, transposeAux_map]; rfl

/-- Every D₄ transform is colour-blind, so each `σ ∘ t` with `t ∈ D₄` and `σ` a unit
  satisfies Axiom 8. ORACLE: arc-agi/ColorGauge.v : color_blind, axiom_gauge_equivariance -/
theorem d4_colorBlind : ∀ t ∈ d4, ColorBlind t := by
  have hH : ColorBlind flipH := fun σ g => by
    simp [flipH, gaugeAction, Function.comp_def, List.map_reverse]
  have hV : ColorBlind flipV := fun σ g => by simp [flipV, gaugeAction, List.map_reverse]
  have hR : ColorBlind rotate180 := fun σ g => by unfold rotate180; rw [hH, hV]
  have hT := transpose_colorBlind
  intro t ht
  simp only [d4, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ => rfl
  · exact hH
  · exact hV
  · exact fun σ g => by unfold rotate90; rw [hT, hH]
  · exact hR
  · exact fun σ g => by unfold rotate270; rw [hT, hV]
  · exact hT
  · exact fun σ g => by simp only; rw [hT, hR]

/-! ## Orders and the one closed theorem -/

/-- ORACLE: arc-agi/ColorGauge.v : color_order_aux -/
def colorOrderAux (σ : ColorMap) (c : Nat) : Nat → Nat → Nat
  | _, 0 => nColors
  | cur, f + 1 =>
      let nxt := applyColor σ cur
      if nxt = c then 1 else colorOrderAux σ c nxt f + 1

/-- ORACLE: arc-agi/ColorGauge.v : color_order -/
def colorOrder (σ : ColorMap) (c : Nat) : Nat := colorOrderAux σ c c nColors

/-- A 3-cycle has order 3, which does not divide 10 (the fuel comment "order divides
  n_colors" is false). ORACLE: arc-agi/ColorGauge.v : color_order -/
theorem colorOrder_three_cycle :
    IsPermutation [1, 2, 0, 3, 4, 5, 6, 7, 8, 9] ∧ colorOrder [1, 2, 0, 3, 4, 5, 6, 7, 8, 9] 0 = 3 ∧
      ¬ (3 ∣ nColors) := by decide

/-- ORACLE: arc-agi/ColorGauge.v : n_fixed, count_fixed_aux -/
def nFixed (σ : ColorMap) : Nat := ((List.range nColors).filter (fun c => applyColor σ c = c)).length

/-- ORACLE: arc-agi/ColorGauge.v : color_spectral_dim -/
def colorSpectralDim (σ : ColorMap) : Nat := nColors - nFixed σ

/-- Truncated subtraction; the permutation hypothesis is not used.
  ORACLE: arc-agi/ColorGauge.v : gauge_preserves_dimension -/
theorem gauge_preserves_dimension (σ : ColorMap) : colorSpectralDim σ ≤ nColors :=
  Nat.sub_le _ _

end TDLean.ARC.Gauge
