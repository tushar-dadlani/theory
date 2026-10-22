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
  * **`μ` agrees** (`mu_toGraph`, `muNat_eq`): the old `Int`-valued `μ` is `plus − minus` of the
    new one, and so does **Mertens** (`mertens_eq`).
-/
import TDLean.Factor.PureMertens
import TDLean.Factor.EuclidBridge
import TDLean.Factor.Mertens

namespace TDLean.Factor.PureBridge

open TDLean.Factor (FactorGraph)
open TDLean.Factor.EuclidLoop (isPrime_iff)

/-! ### The prime enumerations agree -/

theorem nextPrime_eq (n : Nat) : Pure.nextPrime n = TDLean.Factor.nextPrime n := by
  obtain ⟨hp, hlt, hmin⟩ := Pure.nextPrime_spec n
  obtain ⟨hq, hlt'⟩ := TDLean.Factor.nextPrime_spec n
  rcases Nat.lt_trichotomy (Pure.nextPrime n) (TDLean.Factor.nextPrime n) with h | h | h
  · exact absurd ((isPrime_iff _).mp hp) (TDLean.Factor.nextPrime_least hlt h)
  · exact h
  · exact absurd ((isPrime_iff _).mpr hq) (hmin _ hlt' h)

/-- **The two enumerations of the primes are the same.** -/
theorem nthPrime_eq : ∀ i, Pure.nthPrime i = TDLean.Factor.nthPrime i
  | 0 => rfl
  | i + 1 => by
    show Pure.nextPrime (Pure.nthPrime i) = TDLean.Factor.nextPrime (TDLean.Factor.nthPrime i)
    rw [nthPrime_eq i, nextPrime_eq]

/-! ### Exponents through divisibility -/

theorem le_antisymm_of_iff {x y : Nat} (h : ∀ k, k ≤ x ↔ k ≤ y) : x = y :=
  Nat.le_antisymm ((h x).mp (Nat.le_refl x)) ((h y).mpr (Nat.le_refl y))

theorem pure_le_iff (v : Pure.Vec) (i k : Nat) :
    k ≤ Pure.get v i ↔ TDLean.Factor.nthPrime i ^ k ∣ Pure.eval v := by
  have e : Pure.eval (Pure.single i k) = TDLean.Factor.nthPrime i ^ k := by
    show Pure.evalFrom 0 (Pure.single i k) = _
    rw [Pure.evalFrom_single, Nat.zero_add, nthPrime_eq]
  rw [← e, ← Pure.extends_iff_dvd]
  constructor
  · intro h j
    by_cases hj : j = i
    · subst hj; rw [Pure.get_single_self]; exact h
    · rw [Pure.get_single_ne k hj]; exact Nat.zero_le _
  · intro h
    have := h i
    rw [Pure.get_single_self] at this
    exact this

theorem single_succ (i k : Nat) : FactorGraph.single i (k + 1) = FactorGraph.single i k * FactorGraph.single i 1 :=
  FactorGraph.ext fun j => by
    rw [FactorGraph.exp_mul', FactorGraph.exp_single, FactorGraph.exp_single, FactorGraph.exp_single]
    split <;> omega

theorem single_zero (i : Nat) : FactorGraph.single i 0 = 1 :=
  FactorGraph.ext fun j => by rw [FactorGraph.exp_single, FactorGraph.exp_one']; split <;> rfl

theorem eval_single (i : Nat) : ∀ k, FactorGraph.eval (FactorGraph.single i k) = TDLean.Factor.nthPrime i ^ k
  | 0 => by rw [single_zero, FactorGraph.eval_one, Nat.pow_zero]
  | k + 1 => by rw [single_succ, FactorGraph.eval_mul, eval_single i k, FactorGraph.eval_single_one, Nat.pow_succ]

theorem graph_le_iff (g : FactorGraph) (i k : Nat) :
    k ≤ FactorGraph.exp g i ↔ TDLean.Factor.nthPrime i ^ k ∣ FactorGraph.eval g := by
  rw [← eval_single, ← FactorGraph.extends_iff_dvd_eval]
  constructor
  · intro h j
    rw [FactorGraph.exp_single]
    split
    · subst_vars; exact h
    · exact Nat.zero_le _
  · intro h
    have := h i
    rw [FactorGraph.exp_single, if_pos rfl] at this
    exact this

/-! ### The maps -/

/-- **From the axiom-free core to the quotient layer.** -/
def toGraph (v : Pure.Vec) : FactorGraph := FactorGraph.ofNat (Pure.eval v)

/-- **Back.** -/
def toVec (g : FactorGraph) : Pure.Vec := Pure.ofNat (FactorGraph.eval g)

theorem eval_toGraph (v : Pure.Vec) : FactorGraph.eval (toGraph v) = Pure.eval v :=
  FactorGraph.eval_ofNat _ (Pure.evalFrom_pos 0 v)

theorem eval_toVec (g : FactorGraph) : Pure.eval (toVec g) = FactorGraph.eval g :=
  Pure.eval_ofNat (FactorGraph.eval_pos g)

/-- **Exponents match.** -/
theorem exp_toGraph (v : Pure.Vec) (i : Nat) : FactorGraph.exp (toGraph v) i = Pure.get v i :=
  le_antisymm_of_iff fun k => by rw [graph_le_iff, pure_le_iff, eval_toGraph]

theorem get_toVec (g : FactorGraph) (i : Nat) : Pure.get (toVec g) i = FactorGraph.exp g i :=
  le_antisymm_of_iff fun k => by rw [graph_le_iff, pure_le_iff, eval_toVec]

/-- **`toGraph` identifies exactly the equal graphs of the core.** -/
theorem toGraph_eq_iff (v w : Pure.Vec) : toGraph v = toGraph w ↔ Pure.Eqv v w :=
  ⟨fun h i => by rw [← exp_toGraph, ← exp_toGraph, h],
   fun h => FactorGraph.ext fun i => by rw [exp_toGraph, exp_toGraph, h i]⟩

theorem toGraph_toVec (g : FactorGraph) : toGraph (toVec g) = g :=
  FactorGraph.ext fun i => by rw [exp_toGraph, get_toVec]

theorem toVec_toGraph (v : Pure.Vec) : Pure.Eqv (toVec (toGraph v)) v := fun i => by
  rw [get_toVec, exp_toGraph]

theorem norm_of_canon {v : Pure.Vec} (h : Pure.Canon v) : Pure.norm v = v :=
  Pure.canon_eq (Pure.canon_norm v) h (Pure.eqv_norm v)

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

/-! ### Structure is preserved -/

theorem toGraph_mul (v w : Pure.Vec) : toGraph (Pure.mul v w) = toGraph v * toGraph w :=
  FactorGraph.ext fun i => by rw [FactorGraph.exp_mul', exp_toGraph, exp_toGraph, exp_toGraph, Pure.get_mul]

theorem toGraph_one : toGraph Pure.one = 1 := FactorGraph.ext fun i => by
  rw [exp_toGraph, FactorGraph.exp_one']; exact Pure.get_nil i

theorem toGraph_single (i k : Nat) : toGraph (Pure.single i k) = FactorGraph.single i k :=
  FactorGraph.ext fun j => by
    rw [exp_toGraph, FactorGraph.exp_single]
    split
    · subst_vars; exact Pure.get_single_self _ _
    · exact Pure.get_single_ne k (by assumption)

/-- **Extension is the same relation.** -/
theorem extends_toGraph_iff (v w : Pure.Vec) :
    FactorGraph.Extends (toGraph v) (toGraph w) ↔ Pure.Extends v w :=
  ⟨fun h i => by rw [← exp_toGraph, ← exp_toGraph]; exact h i,
   fun h i => by rw [exp_toGraph, exp_toGraph]; exact h i⟩

/-! ### Möbius and Mertens agree -/

/-- The symbols of the two INF monoids. -/
def tr : Pure.Sym → TDLean.NumberTheory.Sym3
  | .I => .I
  | .N => .N
  | .F => .F

theorem tr_mul (a b : Pure.Sym) : tr (Pure.Sym.mul a b) = TDLean.NumberTheory.Sym3.op (tr a) (tr b) := by
  cases a <;> cases b <;> rfl

theorem tr_symOf : ∀ k, tr (Pure.symOf k) = TDLean.Factor.INF.symOf k
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem prodSym_shift (f : Nat → TDLean.NumberTheory.Sym3) : ∀ n,
    TDLean.Factor.INF.prodSym f (n + 1) =
      TDLean.NumberTheory.Sym3.op (f 0) (TDLean.Factor.INF.prodSym (fun i => f (i + 1)) n)
  | 0 => by
    show TDLean.NumberTheory.Sym3.op .I (f 0) = TDLean.NumberTheory.Sym3.op (f 0) .I
    rw [TDLean.Factor.INF.op_comm]
  | n + 1 => by
    show TDLean.NumberTheory.Sym3.op (TDLean.Factor.INF.prodSym f (n + 1)) (f (n + 1)) =
      TDLean.NumberTheory.Sym3.op (f 0) (TDLean.NumberTheory.Sym3.op
        (TDLean.Factor.INF.prodSym (fun i => f (i + 1)) n) (f (n + 1)))
    rw [prodSym_shift f n, TDLean.Factor.INF.op_assoc]

theorem tr_muSym : ∀ v : Pure.Vec,
    tr (Pure.muSym v) = TDLean.Factor.INF.prodSym (fun i => TDLean.Factor.INF.symOf (Pure.get v i)) v.length
  | [] => rfl
  | a :: v => by
    show tr (Pure.Sym.mul (Pure.symOf a) (Pure.muSym v)) = _
    rw [tr_mul, tr_symOf, tr_muSym v, List.length_cons, prodSym_shift]
    rfl

theorem get_beyond : ∀ (v : Pure.Vec) (i : Nat), v.length ≤ i → Pure.get v i = 0
  | [], i, _ => Pure.get_nil i
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: v, i + 1, h => get_beyond v i (Nat.le_of_succ_le_succ h)

/-- **`μ` agrees**: the quotient layer's symbol is the core's. -/
theorem muSym_toGraph (v : Pure.Vec) : FactorGraph.muSym (toGraph v) = tr (Pure.muSym v) := by
  rw [FactorGraph.muSym_eq (n := v.length) (fun i hi => by rw [exp_toGraph]; exact get_beyond v i hi),
    tr_muSym]
  congr 1
  funext i
  rw [exp_toGraph]

/-- The value of a signed pair, `plus − minus`. -/
def toInt (p : Nat × Nat) : Int := (p.1 : Int) - (p.2 : Int)

theorem val_tr (s : Pure.Sym) : TDLean.Factor.INF.val (tr s) = toInt (Pure.val s) := by cases s <;> rfl

theorem mu_toGraph (v : Pure.Vec) : FactorGraph.mu (toGraph v) = toInt (Pure.val (Pure.muSym v)) := by
  show TDLean.Factor.INF.val (FactorGraph.muSym (toGraph v)) = _
  rw [muSym_toGraph, val_tr]

theorem toGraph_ofNat {n : Nat} (hn : 0 < n) : toGraph (Pure.ofNat n) = FactorGraph.ofNat n := by
  show FactorGraph.ofNat (Pure.eval (Pure.ofNat n)) = _
  rw [Pure.eval_ofNat hn]

/-- **`μ(n)` agrees** on positive integers. -/
theorem muNat_eq {n : Nat} (hn : 0 < n) : FactorGraph.muNat n = toInt (Pure.val (Pure.muNat n)) := by
  show FactorGraph.mu (FactorGraph.ofNat n) = _
  rw [← toGraph_ofNat hn, mu_toGraph]
  rfl

theorem toInt_padd (p q : Nat × Nat) : toInt (Pure.padd p q) = toInt p + toInt q := by
  unfold toInt Pure.padd
  push_cast
  omega

/-- **Mertens agrees**: `M(x)` of the quotient layer is `plus − minus` of the core's. -/
theorem mertens_eq : ∀ x, TDLean.Factor.mertens x = toInt (Pure.mertens x)
  | 0 => rfl
  | x + 1 => by
    show TDLean.Factor.zsum FactorGraph.muNat x + FactorGraph.muNat (x + 1) =
      toInt (Pure.padd (Pure.mertens x) (Pure.val (Pure.muNat (x + 1))))
    rw [toInt_padd, ← mertens_eq x, muNat_eq (Nat.zero_lt_succ x)]
    rfl

end TDLean.Factor.PureBridge
