/-
  TDLean.ARC.CoqCover1 -- the unnamed results of `arc-agi/ARC2_FunctionDerivation.v` and
  `arc-agi/ARC2_NAxisFunctionDerivation.v` (phase 2 of the Coq -> Lean migration).

  Honest summary. The "seven-symbol decomposition" is a nine-field record whose fields are
  `concat g`, `(rows, cols, filled)`, `(g, g)` and three "map" slots; every "correctness"
  theorem about it is a record projection (`rfl`). The "Map /" involutions are swapping the
  two components of a pair (`map_F`, `map_I`) or two triples of fields (`map_N`); the
  "Gaussian conjugation" theorems are the same three statements again. The "fixed points of
  / are the diagonal" theorem is about `TPoint := (y, x)` and `on_diagonal := y = x`. Nothing
  here reads the six slots that `derived_f` ignores. The real content (what the F-rule
  generalises, and that it does not generalise flips) is in `TDLean.ARC.Derivation`.
  The definitions below are ported verbatim; `derived_f` is shown equal to the existing
  `Derivation.deriveFunction` / `Derivation.deriveFunctionN`.
-/
import TDLean.ARC.Derivation

namespace TDLean.ARC.CoqCover1

open TDLean.ARC TDLean.ARC.Derivation

/-! ## `ARC2_FunctionDerivation.v` -/
namespace FD

structure TPoint where
  y : Nat
  x : Nat
  deriving DecidableEq

def tSwap (p : TPoint) : TPoint := ⟨p.x, p.y⟩
def onDiagonal (p : TPoint) : Prop := p.y = p.x

def fProj (g : Grid) : List Nat := g.flatten

structure NProj where
  rows : Nat
  cols : Nat
  filled : Nat
  deriving DecidableEq

def nProj (g : Grid) : NProj := ⟨gridRows g, gridCols g, countFilled g⟩
def iProj (g : Grid) : Grid × Grid := (g, g)

structure NRule where
  rowsIn : Nat
  colsIn : Nat
  filledIn : Nat
  rowsOut : Nat
  colsOut : Nat
  filledOut : Nat
  deriving DecidableEq

def deriveNRule (gIn gOut : Grid) : NRule :=
  ⟨gridRows gIn, gridCols gIn, countFilled gIn, gridRows gOut, gridCols gOut, countFilled gOut⟩

abbrev IRule := List (Grid × Grid)
def deriveIRule (gIn gOut : Grid) : IRule := [(gIn, gOut)]

def mapF (r : FRule) : FRule := r.map (fun p => (p.2, p.1))
def mapN (n : NRule) : NRule :=
  ⟨n.rowsOut, n.colsOut, n.filledOut, n.rowsIn, n.colsIn, n.filledIn⟩
def mapI (i : IRule) : IRule := i.map (fun p => (p.2, p.1))

structure SevenSymbol where
  fIn : List Nat
  nIn : NProj
  iIn : Grid × Grid
  mapF : FRule
  mapN : NRule
  mapI : IRule
  fOut : List Nat
  nOut : NProj
  iOut : Grid × Grid

def deriveSeven (gIn gOut : Grid) : SevenSymbol :=
  ⟨fProj gIn, nProj gIn, iProj gIn, deriveFRule gIn gOut, deriveNRule gIn gOut,
    deriveIRule gIn gOut, fProj gOut, nProj gOut, iProj gOut⟩

def derivedF (s : SevenSymbol) (g : Grid) : Grid :=
  if gridEqb g s.iIn.1 then s.iOut.2 else applyFruleGrid s.mapF g

def deriveFunction' (gIn gOut : Grid) : Grid → Grid := derivedF (deriveSeven gIn gOut)

def sevenCount : Nat := 7

def deriveOne (p : Grid × Grid) : FRule × NRule × IRule :=
  (deriveFRule p.1 p.2, deriveNRule p.1 p.2, deriveIRule p.1 p.2)

def combineOne' (acc : FRule × NRule × IRule) (p : Grid × Grid) : FRule × NRule × IRule :=
  (fruleMerge acc.1 (deriveOne p).1, (deriveOne p).2.1, acc.2.2 ++ (deriveOne p).2.2)

def emptyRules : FRule × NRule × IRule := ([], ⟨0, 0, 0, 0, 0, 0⟩, [])

def deriveRules' (demos : List (Grid × Grid)) : FRule × NRule × IRule :=
  demos.foldl combineOne' emptyRules

def deriveMulti' (demos : List (Grid × Grid)) (g : Grid) : Grid :=
  match demoLookup (deriveRules' demos).2.2 g with
  | some go => go
  | none => applyFruleGrid (deriveRules' demos).1 g

/-- The record projections, all `rfl`.
  ORACLE: arc-agi/ARC2_FunctionDerivation.v : I_proj_on_diagonal derive_seven_F_in_correct derive_seven_F_out_correct derive_seven_N_in_correct derive_seven_N_out_correct derive_seven_I_in_on_diag derive_seven_I_out_on_diag seven_F_in_is_concat euclidean_I_on_diagonal -/
theorem seven_projections (gIn gOut g : Grid) :
    (iProj g).1 = (iProj g).2 ∧
    (deriveSeven gIn gOut).fIn = fProj gIn ∧ (deriveSeven gIn gOut).fOut = fProj gOut ∧
    (deriveSeven gIn gOut).nIn = nProj gIn ∧ (deriveSeven gIn gOut).nOut = nProj gOut ∧
    (deriveSeven gIn gOut).iIn.1 = (deriveSeven gIn gOut).iIn.2 ∧
    (deriveSeven gIn gOut).iOut.1 = (deriveSeven gIn gOut).iOut.2 ∧
    (deriveSeven gIn gOut).fIn = gIn.flatten ∧
    onDiagonal ⟨gIn.flatten.length, gIn.flatten.length⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : T_fixed_iff_on_diag -/
theorem tSwap_fixed_iff (p : TPoint) : tSwap p = p ↔ onDiagonal p := by
  obtain ⟨y, x⟩ := p
  simp only [tSwap, onDiagonal, TPoint.mk.injEq]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨h.symm, h⟩

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : map_F_involution gaussian_F_conjugation -/
theorem mapF_mapF (r : FRule) : mapF (mapF r) = r := by
  induction r with
  | nil => rfl
  | cons p ps ih => simp only [mapF, List.map_cons] at ih ⊢; rw [ih]

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : map_N_involution gaussian_N_conjugation -/
theorem mapN_mapN (n : NRule) : mapN (mapN n) = n := rfl

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : map_I_involution gaussian_I_conjugation -/
theorem mapI_mapI (i : IRule) : mapI (mapI i) = i := by
  induction i with
  | nil => rfl
  | cons p ps ih => simp only [mapI, List.map_cons] at ih ⊢; rw [ih]

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : map_components_involution -/
theorem map_components_involution (gIn gOut : Grid) :
    mapF (mapF (deriveSeven gIn gOut).mapF) = (deriveSeven gIn gOut).mapF ∧
    mapN (mapN (deriveSeven gIn gOut).mapN) = (deriveSeven gIn gOut).mapN ∧
    mapI (mapI (deriveSeven gIn gOut).mapI) = (deriveSeven gIn gOut).mapI :=
  ⟨mapF_mapF _, mapN_mapN _, mapI_mapI _⟩

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : derive_rules_singleton -/
theorem deriveRules_singleton (gIn gOut : Grid) :
    deriveRules' [(gIn, gOut)] =
      (fruleMerge [] (deriveFRule gIn gOut), deriveNRule gIn gOut, [] ++ deriveIRule gIn gOut) :=
  rfl

/-- The record-based `derive_function` is the existing `Derivation.deriveFunction`. -/
theorem deriveFunctionR_eq (gIn gOut g : Grid) :
    deriveFunction' gIn gOut g = Derivation.deriveFunction gIn gOut g := rfl

theorem foldl_combineR_snd (demos : List (Grid × Grid)) :
    ∀ acc : FRule × NRule × IRule, (demos.foldl combineOne' acc).2.2 = acc.2.2 ++ demos := by
  induction demos with
  | nil => intro acc; simp
  | cons d ds ih => intro acc; simp [List.foldl, ih, combineOne', deriveOne, deriveIRule]

/-- ORACLE: arc-agi/ARC2_FunctionDerivation.v : FUNCTION_DERIVATION_OK -/
theorem function_derivation_ok :
    (∀ g, ∃ fp, fProj g = fp) ∧ (∀ g, ∃ np, nProj g = np) ∧
    (∀ g, (iProj g).1 = (iProj g).2) ∧ (∀ p, tSwap (tSwap p) = p) ∧
    (∀ r, mapF (mapF r) = r) ∧ (∀ n, mapN (mapN n) = n) ∧ (∀ i, mapI (mapI i) = i) ∧
    (∀ p, tSwap p = p ↔ onDiagonal p) ∧ 3 + 1 + 3 = sevenCount ∧
    (∀ gIn gOut, deriveFunction' gIn gOut gIn = gOut) ∧
    (∀ p rest, deriveMulti' (p :: rest) p.1 = p.2) ∧ deriveRules' [] = emptyRules := by
  refine ⟨fun g => ⟨_, rfl⟩, fun g => ⟨_, rfl⟩, fun _ => rfl, fun _ => rfl, mapF_mapF,
    mapN_mapN, mapI_mapI, tSwap_fixed_iff, rfl, fun gIn gOut => ?_, fun p rest => ?_, rfl⟩
  · rw [deriveFunctionR_eq]; exact deriveFunction_recovers_demo gIn gOut
  · have h : (deriveRules' (p :: rest)).2.2 = p :: rest := by
      simp [deriveRules', foldl_combineR_snd, emptyRules, combineOne', deriveOne, deriveIRule]
    simp [deriveMulti', h, demoLookup, gridEqb_refl]

end FD

/-! ## `ARC2_NAxisFunctionDerivation.v` -/
namespace NA

inductive Sym3 | I | N | F
  deriving DecidableEq

def familyPhase : NRuleFamily → Sym3
  | .preserve => .I
  | .recolorOnly => .N
  | .countDelta => .N
  | .sizeFilter => .F
  | .unknown => .F

/-- Rocq's nine-field `NRule`. -/
structure NRule9 where
  family : NRuleFamily
  rowsIn : Nat
  colsIn : Nat
  filledIn : Nat
  rowsOut : Nat
  colsOut : Nat
  filledOut : Nat
  primaryIn : Nat
  primaryOut : Nat

def deriveNRule9 (gIn gOut : Grid) : NRule9 :=
  ⟨detectFamily gIn gOut, gridRows gIn, gridCols gIn, countFilled gIn, gridRows gOut,
    gridCols gOut, countFilled gOut, primaryColor gIn, primaryColor gOut⟩

/-- The five fields `apply_N_rule` reads. -/
def NRule9.toNRule (r : NRule9) : Derivation.NRule :=
  ⟨r.family, r.rowsOut, r.colsOut, r.primaryIn, r.primaryOut⟩

/-- Rocq's `apply_N_rule` (verbatim match on the family). -/
def applyN (r : NRule9) (g : Grid) : Option Grid :=
  match r.family with
  | .preserve => some g
  | .recolorOnly => some (recolorGrid r.primaryIn r.primaryOut g)
  | .countDelta => some (recolorGrid r.primaryIn r.primaryOut g)
  | .sizeFilter => some (cropGrid r.rowsOut r.colsOut g)
  | .unknown => none

theorem applyN_eq (r : NRule9) (g : Grid) : applyN r g = applyNRule r.toNRule g := rfl

structure SevenSymbol where
  fIn : List Nat
  nIn : FD.NProj
  iIn : Grid × Grid
  mapF : FRule
  mapN : NRule9
  mapI : FD.IRule
  fOut : List Nat
  nOut : FD.NProj
  iOut : Grid × Grid

def deriveSeven (gIn gOut : Grid) : SevenSymbol :=
  ⟨FD.fProj gIn, FD.nProj gIn, FD.iProj gIn, deriveFRule gIn gOut, deriveNRule9 gIn gOut,
    FD.deriveIRule gIn gOut, FD.fProj gOut, FD.nProj gOut, FD.iProj gOut⟩

def derivedF (s : SevenSymbol) (g : Grid) : Grid :=
  if gridEqb g s.iIn.1 then s.iOut.2
  else match applyN s.mapN g with
    | some g' => g'
    | none => applyFruleGrid s.mapF g

def deriveFunction' (gIn gOut : Grid) : Grid → Grid := derivedF (deriveSeven gIn gOut)

/-- The record-based N-axis `derive_function` is the existing `Derivation.deriveFunctionN`. -/
theorem deriveFunctionR_eq (gIn gOut g : Grid) :
    deriveFunction' gIn gOut g = deriveFunctionN gIn gOut g := rfl

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : family_phase_total -/
theorem familyPhase_total (f : NRuleFamily) :
    familyPhase f = .I ∨ familyPhase f = .N ∨ familyPhase f = .F := by
  cases f <;> simp [familyPhase]

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : detect_family_total family_classification_deterministic -/
theorem detectFamily_total (gIn gOut : Grid) :
    detectFamily gIn gOut = .preserve ∨ detectFamily gIn gOut = .recolorOnly ∨
      detectFamily gIn gOut = .countDelta ∨ detectFamily gIn gOut = .sizeFilter ∨
      detectFamily gIn gOut = .unknown := by
  cases detectFamily gIn gOut <;> simp

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : family_phase_is_triadic -/
theorem familyPhase_triadic (gIn gOut : Grid) :
    familyPhase (detectFamily gIn gOut) = .I ∨ familyPhase (detectFamily gIn gOut) = .N ∨
      familyPhase (detectFamily gIn gOut) = .F := familyPhase_total _

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : derive_N_rule_dims -/
theorem deriveNRule9_dims (gIn gOut : Grid) :
    (deriveNRule9 gIn gOut).rowsIn = gridRows gIn ∧ (deriveNRule9 gIn gOut).colsIn = gridCols gIn ∧
    (deriveNRule9 gIn gOut).rowsOut = gridRows gOut ∧
    (deriveNRule9 gIn gOut).colsOut = gridCols gOut := ⟨rfl, rfl, rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : apply_N_total -/
theorem applyN_total (r : NRule9) (g : Grid) : (∃ g', applyN r g = some g') ∨ applyN r g = none := by
  cases h : applyN r g with
  | none => exact Or.inr rfl
  | some g' => exact Or.inl ⟨g', rfl⟩

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : seven_slots_well_formed map_has_three_components -/
theorem seven_slots (gIn gOut : Grid) :
    ((deriveSeven gIn gOut).fIn = FD.fProj gIn ∧ (deriveSeven gIn gOut).nIn = FD.nProj gIn ∧
      (deriveSeven gIn gOut).iIn.1 = gIn ∧ (deriveSeven gIn gOut).iIn.2 = gIn ∧
      (deriveSeven gIn gOut).fOut = FD.fProj gOut ∧ (deriveSeven gIn gOut).nOut = FD.nProj gOut ∧
      (deriveSeven gIn gOut).iOut.1 = gOut ∧ (deriveSeven gIn gOut).iOut.2 = gOut) ∧
    ((deriveSeven gIn gOut).mapF = deriveFRule gIn gOut ∧
      (deriveSeven gIn gOut).mapN = deriveNRule9 gIn gOut ∧
      (deriveSeven gIn gOut).mapI = FD.deriveIRule gIn gOut) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_NAxisFunctionDerivation.v : N_AXIS_FUNCTION_DERIVATION_OK -/
theorem n_axis_function_derivation_ok :
    (∀ gIn gOut, (deriveSeven gIn gOut).fIn = FD.fProj gIn ∧
      (deriveSeven gIn gOut).nIn = FD.nProj gIn ∧ (deriveSeven gIn gOut).iIn.1 = gIn ∧
      (deriveSeven gIn gOut).fOut = FD.fProj gOut ∧ (deriveSeven gIn gOut).nOut = FD.nProj gOut ∧
      (deriveSeven gIn gOut).iOut.1 = gOut) ∧
    (∀ gIn gOut, (deriveSeven gIn gOut).mapF = deriveFRule gIn gOut ∧
      (deriveSeven gIn gOut).mapN = deriveNRule9 gIn gOut ∧
      (deriveSeven gIn gOut).mapI = FD.deriveIRule gIn gOut) ∧
    (∀ gIn gOut, detectFamily gIn gOut = .preserve ∨ detectFamily gIn gOut = .recolorOnly ∨
      detectFamily gIn gOut = .countDelta ∨ detectFamily gIn gOut = .sizeFilter ∨
      detectFamily gIn gOut = .unknown) ∧
    (∀ g, detectFamily g g = .preserve) ∧ (∀ g, familyPhase (detectFamily g g) = .I) ∧
    (∀ g, applyN (deriveNRule9 g g) g = some g) ∧
    (∀ gIn gOut, deriveFunction' gIn gOut gIn = gOut) ∧
    (∀ gDemo g, gridEqb g gDemo = false → deriveFunction' gDemo gDemo g = g) ∧
    3 + 1 + 3 = FD.sevenCount := by
  refine ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩,
    detectFamily_total, detectFamily_self, fun g => by rw [detectFamily_self]; rfl,
    fun g => applyNRule_self g g, fun gIn gOut => deriveFunctionN_recovers_demo gIn gOut,
    fun gDemo g _ => self_demo_applies gDemo g, rfl⟩

end NA

end TDLean.ARC.CoqCover1
