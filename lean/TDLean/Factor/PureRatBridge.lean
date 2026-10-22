/-
  TDLean.Factor.PureRatBridge -- **the axiom-free rationals are the `ZGraph` layer without the
  quotient.**

  `Pure.ZVec` (wave 14) is a pair `(pos, neg)` of exponent vectors with no axioms;
  `ZGraph` (wave 4) is a `Quotient` of `Int`-exponent functions. This file is where they meet;
  `propext` and `Quot.sound` enter here, `Classical.choice` nowhere.

  * `toZGraph g = embed (toGraph g.pos) · (embed (toGraph g.neg))⁻¹`, with
    **`exp (toZGraph g) i = pos_i − neg_i`** (`exp_toZGraph`); `toZVec z = (z⁺, z⁻)`;
  * `toZGraph` identifies exactly the `ZEqv`-equal pairs (`toZGraph_eq_iff`), and
    **`zgraphEquiv : ZGraph ≃ {p // ZCanon p}`**: `ℤ`-graphs are the pairs of canonical lists with
    disjoint supports -- the quotient replaced by `reduce` and `norm`;
  * a group map (`toZGraph_mul`, `toZGraph_one`, `toZGraph_reflect`) extending `toGraph`
    (`toZGraph_embed`), preserving extension both ways (`zextends_toZGraph_iff`);
  * **the reduced fractions agree**: `(ZGraph.evalQ (toZGraph g)).1 = Pure.evalQ g`
    (`evalQ_toZGraph`).
-/
import TDLean.Factor.PureBridge
import TDLean.Factor.Reflection

namespace TDLean.Factor.PureBridge

open TDLean.Factor (ZGraph FactorGraph)

/-! ### The maps -/

/-- **From the axiom-free pairs to the quotient layer**: `pos / neg`. -/
def toZGraph (g : Pure.ZVec) : ZGraph :=
  ZGraph.embed (toGraph g.pos) * (ZGraph.embed (toGraph g.neg))⁻¹

/-- **Back**: numerator and denominator parts. -/
def toZVec (z : ZGraph) : Pure.ZVec := ⟨toVec (ZGraph.posPart z), toVec (ZGraph.negPart z)⟩

/-- **Exponents match**: `exp (toZGraph g) i = pos_i − neg_i`. -/
theorem exp_toZGraph (g : Pure.ZVec) (i : Nat) :
    ZGraph.exp (toZGraph g) i = (Pure.get g.pos i : Int) - (Pure.get g.neg i : Int) := by
  rw [toZGraph, ZGraph.exp_mul', ZGraph.exp_inv', ZGraph.exp_embed, ZGraph.exp_embed,
    exp_toGraph, exp_toGraph]
  omega

theorem get_toZVec_pos (z : ZGraph) (i : Nat) : Pure.get (toZVec z).pos i = (ZGraph.exp z i).toNat := by
  show Pure.get (toVec (ZGraph.posPart z)) i = _
  rw [get_toVec, ZGraph.exp_posPart]

theorem get_toZVec_neg (z : ZGraph) (i : Nat) : Pure.get (toZVec z).neg i = (-ZGraph.exp z i).toNat := by
  show Pure.get (toVec (ZGraph.negPart z)) i = _
  rw [get_toVec, ZGraph.exp_negPart]

/-- **`toZGraph` identifies exactly the equal pairs.** -/
theorem toZGraph_eq_iff (g h : Pure.ZVec) : toZGraph g = toZGraph h ↔ Pure.ZEqv g h := by
  constructor
  · intro e i
    have := congrArg (fun z => ZGraph.exp z i) e
    simp only [exp_toZGraph] at this
    omega
  · intro e
    refine ZGraph.ext fun i => ?_
    rw [exp_toZGraph, exp_toZGraph]
    have := e i
    omega

theorem toZGraph_toZVec (z : ZGraph) : toZGraph (toZVec z) = z := ZGraph.ext fun i => by
  rw [exp_toZGraph, get_toZVec_pos, get_toZVec_neg]
  have := TDLean.Factor.toNat_sub (ZGraph.exp z i)
  omega

theorem toZVec_toZGraph (g : Pure.ZVec) : Pure.ZEqv (toZVec (toZGraph g)) g :=
  (toZGraph_eq_iff _ _).mp (toZGraph_toZVec _)

/-! ### Canonical pairs -/

/-- **A canonical pair**: both lists canonical, supports disjoint. -/
def ZCanon (p : Pure.Vec × Pure.Vec) : Prop :=
  Pure.Canon p.1 ∧ Pure.Canon p.2 ∧ ∀ i, Pure.get p.1 i = 0 ∨ Pure.get p.2 i = 0

theorem zcanon_canon (g : Pure.ZVec) : ZCanon (Pure.canon g) := by
  refine ⟨Pure.canon_norm _, Pure.canon_norm _, fun i => ?_⟩
  show Pure.get (Pure.norm (Pure.reduce g).pos) i = 0 ∨ Pure.get (Pure.norm (Pure.reduce g).neg) i = 0
  rw [Pure.get_norm, Pure.get_norm]
  exact Pure.reduce_disjoint g i

theorem canon_of_zcanon {p : Pure.Vec × Pure.Vec} (h : ZCanon p) : Pure.canon ⟨p.1, p.2⟩ = p := by
  obtain ⟨h1, h2, hd⟩ := h
  have hd' : ∀ i, Pure.get p.2 i = 0 ∨ Pure.get p.1 i = 0 := fun i => (hd i).symm
  show (Pure.norm (Pure.sub p.1 p.2), Pure.norm (Pure.sub p.2 p.1)) = p
  rw [Pure.norm_eq_of_eqv (Pure.sub_disjoint_left hd), Pure.norm_eq_of_eqv (Pure.sub_disjoint_left hd'),
    norm_of_canon h1, norm_of_canon h2]

/-- **`ℤ`-graphs are the canonical pairs**: the quotient, replaced by `reduce` and `norm`. -/
def zgraphEquiv : ZGraph ≃ {p : Pure.Vec × Pure.Vec // ZCanon p} where
  toFun z := ⟨Pure.canon (toZVec z), zcanon_canon _⟩
  invFun p := toZGraph ⟨p.1.1, p.1.2⟩
  left_inv z := by
    show toZGraph ⟨(Pure.canon (toZVec z)).1, (Pure.canon (toZVec z)).2⟩ = z
    have e : Pure.ZEqv ⟨(Pure.canon (toZVec z)).1, (Pure.canon (toZVec z)).2⟩ (toZVec z) := by
      have r := Pure.reduce_zeqv (toZVec z)
      intro i
      show Pure.get (Pure.norm (Pure.reduce (toZVec z)).pos) i + _ = _ + Pure.get (Pure.norm (Pure.reduce (toZVec z)).neg) i
      rw [Pure.get_norm, Pure.get_norm]
      exact r i
    rw [(toZGraph_eq_iff _ _).mpr e, toZGraph_toZVec]
  right_inv p := Subtype.ext (by
    show Pure.canon (toZVec (toZGraph ⟨p.1.1, p.1.2⟩)) = p.1
    rw [(Pure.zeqv_iff_canon _ _).mp (toZVec_toZGraph _), canon_of_zcanon p.2])

/-! ### Structure is preserved -/

theorem toZGraph_mul (g h : Pure.ZVec) : toZGraph (Pure.zmul g h) = toZGraph g * toZGraph h :=
  ZGraph.ext fun i => by
    rw [ZGraph.exp_mul', exp_toZGraph, exp_toZGraph, exp_toZGraph]
    show (Pure.get (Pure.mul g.pos h.pos) i : Int) - (Pure.get (Pure.mul g.neg h.neg) i : Int) = _
    rw [Pure.get_mul, Pure.get_mul]
    omega

theorem toZGraph_one : toZGraph Pure.zone = 1 := ZGraph.ext fun i => by
  rw [exp_toZGraph, ZGraph.exp_one']
  show (Pure.get [] i : Int) - (Pure.get [] i : Int) = 0
  omega

/-- **Reflection is the inverse** on both sides. -/
theorem toZGraph_reflect (g : Pure.ZVec) : toZGraph (Pure.reflect g) = ZGraph.reflect (toZGraph g) :=
  ZGraph.ext fun i => by
    show _ = ZGraph.exp (toZGraph g)⁻¹ i
    rw [ZGraph.exp_inv', exp_toZGraph, exp_toZGraph]
    show (Pure.get g.neg i : Int) - (Pure.get g.pos i : Int) = _
    omega

theorem toZGraph_embed (v : Pure.Vec) : toZGraph (Pure.embed v) = ZGraph.embed (toGraph v) :=
  ZGraph.ext fun i => by
    rw [exp_toZGraph, ZGraph.exp_embed, exp_toGraph]
    show (Pure.get v i : Int) - (Pure.get [] i : Int) = _
    rw [Pure.get_nil]
    omega

/-- **Extension is the same relation.** -/
theorem zextends_toZGraph_iff (g h : Pure.ZVec) :
    ZGraph.ZExtends (toZGraph g) (toZGraph h) ↔ Pure.ZExtends g h := by
  constructor
  · intro e i
    have := e i
    rw [exp_toZGraph, exp_toZGraph] at this
    omega
  · intro e i
    rw [exp_toZGraph, exp_toZGraph]
    have := e i
    omega

/-! ### The fractions agree -/

theorem posPart_toZGraph (g : Pure.ZVec) : ZGraph.posPart (toZGraph g) = toGraph (Pure.reduce g).pos :=
  FactorGraph.ext fun i => by
    rw [ZGraph.exp_posPart, exp_toZGraph, exp_toGraph]
    show _ = Pure.get (Pure.sub g.pos g.neg) i
    rw [Pure.get_sub]
    omega

theorem negPart_toZGraph (g : Pure.ZVec) : ZGraph.negPart (toZGraph g) = toGraph (Pure.reduce g).neg :=
  FactorGraph.ext fun i => by
    rw [ZGraph.exp_negPart, exp_toZGraph, exp_toGraph]
    show _ = Pure.get (Pure.sub g.neg g.pos) i
    rw [Pure.get_sub]
    omega

/-- **The reduced fractions agree.** -/
theorem evalQ_toZGraph (g : Pure.ZVec) : (ZGraph.evalQ (toZGraph g)).1 = Pure.evalQ g := by
  show (FactorGraph.eval (ZGraph.posPart (toZGraph g)), FactorGraph.eval (ZGraph.negPart (toZGraph g))) =
    (Pure.eval (Pure.reduce g).pos, Pure.eval (Pure.reduce g).neg)
  rw [posPart_toZGraph, negPart_toZGraph, eval_toGraph, eval_toGraph]

end TDLean.Factor.PureBridge
