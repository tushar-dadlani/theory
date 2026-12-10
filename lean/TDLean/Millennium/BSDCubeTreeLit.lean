/-
  TDLean.Millennium.BSDCubeTreeLit -- **compact literals for the certificate tables** (term elaborators).

  The generated certificates of `x³ + y³ = p` carry their head coefficients as Braun trees (`BTM`) written out as
  `(.nd … (v) …)` syntax: one syntax node, one elaboration step and one info-tree node per entry. At heads of
  `10⁴` entries the info trees alone dominate the build: writing the module's `.ilean` took 3 of the 6 minutes
  of `BSDCubeCertF1409` (`docs/bsd_cube_frontier_model.md`, 2026-12-10 section). These elaborators read a
  string and build the same `Expr` directly, with a single info node:

  * `btmZ% "v₀ v₁ …"` : `BTM ℤ`, `btmN% "…"` : `BTM ℕ`, `btmZ3% "a,b,w a,b,w …"` : `BTM (ℤ × ℤ × ℤ)`, with
    `get i = vᵢ` (`BTM.get`: root `v₀`, left the tree of `v₁, v₃, …`, right of `v₂, v₄, …`);
  * `listZ% "v₀ v₁ …"` : `List ℤ`.

  The result is an ordinary closed term (constructors and numerals), checked by the kernel like the written-out
  literal; no proof depends on this file's meta code.
-/
import TDLean.Millennium.BSDCubeCertM1

namespace TDLean.Millennium.BSD.SX.CS.TL

open Lean Elab Term Meta

/-- The Braun tree of `xs` (fuel `f ≥ depth`), built from `lf`, `nd`. -/
def braunE {α : Type} (lf : Expr) (nd : Expr → Expr → Expr → Expr) (val : α → Expr) : ℕ → Array α → Expr
  | 0, _ => lf
  | f + 1, xs =>
    if h : 0 < xs.size then
      let odd := (List.range ((xs.size - 1 + 1) / 2)).filterMap fun i => xs[2 * i + 1]?
      let even := (List.range ((xs.size - 1) / 2)).filterMap fun i => xs[2 * i + 2]?
      nd (braunE lf nd val f odd.toArray) (val xs[0]) (braunE lf nd val f even.toArray)
    else lf

/-- An integer literal `Expr`. -/
def intE (z : ℤ) : Expr := toExpr z

/-- The words of a string literal. -/
def wordsTL (s : String) : List String := (s.splitOn " ").filter fun w => !w.isEmpty

def parseIntTL (w : String) : TermElabM ℤ :=
  match w.toInt? with
  | some z => pure z
  | none => throwError "btm literal: not an integer: {w}"

def treeE {β : Type} (α : Expr) (val : β → Expr) (xs : Array β) : Expr :=
  braunE (mkApp (mkConst ``BTM.lf) α) (fun l v r => mkApp4 (mkConst ``BTM.nd) α l v r) val (xs.size + 1) xs

syntax (name := btmZLit) "btmZ% " str : term
syntax (name := btmNLit) "btmN% " str : term
syntax (name := btmZ3Lit) "btmZ3% " str : term
syntax (name := listZLit) "listZ% " str : term

@[term_elab btmZLit] def elabBtmZ : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let xs ← (wordsTL s).mapM parseIntTL
  return treeE (mkConst ``Int) intE xs.toArray

@[term_elab btmNLit] def elabBtmN : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let xs ← (wordsTL s).mapM fun w => match w.toNat? with
    | some n => pure n
    | none => throwError "btmN% literal: not a natural number: {w}"
  return treeE (mkConst ``Nat) (fun n : ℕ => toExpr n) xs.toArray

@[term_elab btmZ3Lit] def elabBtmZ3 : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let xs ← (wordsTL s).mapM fun w => do
    match w.splitOn "," with
    | [a, b, c] => pure (← parseIntTL a, ← parseIntTL b, ← parseIntTL c)
    | _ => throwError "btmZ3% literal: not a triple: {w}"
  let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Int) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Int) (mkConst ``Int))
  return treeE ty (fun t : ℤ × ℤ × ℤ => toExpr t) xs.toArray

@[term_elab listZLit] def elabListZ : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let xs ← (wordsTL s).mapM parseIntTL
  return xs.foldr (fun z acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Int) (intE z) acc)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Int))

end TDLean.Millennium.BSD.SX.CS.TL

namespace TDLean.Millennium.BSD.SX.CS

/-! Smoke tests: the elaborated literals are the written-out ones. -/

example : (btmZ% "5 -1 2" : BTM ℤ) = BTM.nd (BTM.nd BTM.lf (-1) BTM.lf) 5 (BTM.nd BTM.lf 2 BTM.lf) := rfl

example : (btmZ% "5 -1 2 7 0 3").get 0 0 = 5 ∧ (btmZ% "5 -1 2 7 0 3").get 0 1 = -1 ∧
    (btmZ% "5 -1 2 7 0 3").get 0 2 = 2 ∧ (btmZ% "5 -1 2 7 0 3").get 0 3 = 7 ∧
    (btmZ% "5 -1 2 7 0 3").get 0 4 = 0 ∧ (btmZ% "5 -1 2 7 0 3").get 0 5 = 3 ∧
    (btmZ% "5 -1 2 7 0 3").get 0 6 = 0 := by decide +kernel

example : (btmN% "4 0 9").get 0 2 = 9 := by decide +kernel

example : (btmZ3% "1,2,3 -4,5,-6").get (0, 0, 0) 1 = (-4, 5, -6) := by decide +kernel

example : (listZ% "3 -2 1") = [3, -2, 1] := by decide +kernel

end TDLean.Millennium.BSD.SX.CS
