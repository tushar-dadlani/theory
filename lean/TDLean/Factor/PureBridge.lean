/-
  TDLean.Factor.PureBridge -- **the axiom-free core is the factor-graph layer without the quotient.**

  `TDLean.Factor.Pure` (waves 11–16) uses no axioms; `TDLean.Factor.FactorGraph` (waves 1–8) is a
  `Quotient` and uses `propext`. This file is the one place they meet; `propext` and
  `Quot.sound` enter here, `Classical.choice` nowhere.

  * `nthPrime_eq`: the two prime enumerations are the same function;
  * `toGraph v = ofNat (eval v)`, `toVec g = Pure.ofNat (eval g)` -- both layers are `ℕ⁺`, so the
    maps go through the integers; then **exponents match exactly** (`exp_toGraph`, `get_toVec`),
    since on both sides `k ≤ exponent at i ↔ pᵢ^k ∣ value`;
  * `toGraph` identifies exactly the `Pure.Eqv`-equal vectors (`toGraph_eq_iff`), and
    **`graphEquiv : FactorGraph ≃ {v // Canon v}`**: graphs are the canonical lists, the quotient
    replaced by a normal form;
  * it is a monoid map (`toGraph_mul`, `toGraph_one`, `toGraph_single`), preserves evaluation
    (`eval_toGraph`) and extension both ways (`extends_toGraph_iff`);
  * everything but `graphEquiv` is in `TDLean.Factor.PureBridgeCore` (no Mathlib), under the
    same names;
  * **`μ` agrees** (`mu_toGraph`, `muNat_eq`): the old `Int`-valued `μ` is `plus − minus` of the
    new one, and so does **Mertens** (`mertens_eq`).
-/
import TDLean.Factor.PureBridgeCore
import TDLean.Factor.EuclidBridge

namespace TDLean.Factor.PureBridge

open TDLean.Factor (FactorGraph)

/-- **Graphs are the canonical lists**: the quotient, replaced by a normal form. -/
def graphEquiv : FactorGraph ≃ {v : Pure.Vec // Pure.Canon v} where
  toFun g := ⟨Pure.norm (toVec g), Pure.canon_norm _⟩
  invFun c := toGraph c.1
  left_inv g := by
    show toGraph (Pure.norm (toVec g)) = g
    rw [(toGraph_eq_iff _ _).mpr (Pure.eqv_norm (toVec g)), toGraph_toVec]
  right_inv c := Subtype.ext (by
    show Pure.norm (toVec (toGraph c.1)) = c.1
    rw [Pure.norm_eq_of_eqv (toVec_toGraph c.1), norm_of_canon c.2])

end TDLean.Factor.PureBridge
