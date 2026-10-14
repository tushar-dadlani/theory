/-
  TDLean.NumberTheory.AdelicCompleteness

  ORACLE: number-theory/AdelicCompleteness.v

  What the Rocq file proves. Eight elementary facts, conjoined in `ADELIC_IS_COMPLETE`:
  * a `FiniteDatum N` (a natural `< N` with its proof) has value `< N`;
  * `encoding_injective`: `datum_value d1 = datum_value d2 → encode_nat d1 = encode_nat d2`,
    which is `P → P` since `encode_nat = datum_value` (see findings);
  * `observe t a b` (increment cell `(a, b)` of a table `ℕ → ℕ → ℕ`) increments that cell
    and leaves all other cells unchanged;
  * `train_cost k n = k * n`, `step_cost k = k`, `length (step_primitives k) = k`,
    `prim_cost p = 1`, and the summed primitive cost of a step is `k` -- all by definition.
  The header's claims (1) UNIVERSAL, (2) FASTER, (3) ENERGY-EFFICIENT are not proved: no
  theorem mentions learning a function, primes, CRT, deep networks, or energy. The file
  does not use the Chinese remainder theorem at all.

  mathlib identification.
  * `FiniteDatum N ≃ Fin N` (`FiniteDatum.equivFin`), with `encode_nat = Fin.val ∘ equivFin`.
  * `observe p t a b = t + Pi.single a (Pi.single b 1)` (`observe_eq_add_single`): a count
    table is a function `ℕ → ℕ → ℕ` and an observation adds an indicator.
  * The honest bound behind `coords_logarithmic_in_modulus`: if `N` is a product of `k`
    primes then `2^k ≤ N`, hence `k ≤ Nat.log 2 N` (`coords_logarithmic_honest`, via
    `List.pow_card_le_prod`).

  Findings.
  * `encoding_injective` is mis-stated: hypothesis and conclusion are definitionally equal.
    Injectivity proper is `encoding_injective_honest : Function.Injective encode_nat`.
  * `coords_logarithmic_in_modulus` is `N = 2^k → 2^k = N` (symmetry of `=`); its comment
    ("if all primes are ≥ 2 then 2^k ≤ N, so k ≤ log₂ N") is `coords_logarithmic_honest`.
  * `step_cost_is_k`, `train_cost_linear`, `all_primitives_cost_one` restate definitions.
    `step_primitives k` is `k` copies of the constant `PrimAdd 0 1`; it does not depend on
    any data, and `prim_cost` is constant 1 by fiat, so the "cost" theorems carry no
    information about actual computation. `CountTable p` ignores `p`.
  * `no_floating_point` is the case split on a three-constructor inductive.
  * Claim (1) has an honest, easy core that the Rocq file omits: training on the graph of
    `f` over `[0, M)` produces the table `[x < M ∧ o = f x]`, from which `f` is decoded
    exactly (`train_apply`, `decode_train`). This uses no number theory.
  No `Admitted` in the Rocq file.
-/
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fin.Basic

namespace TDLean.NumberTheory.AdelicCompleteness

/-! ## Part 1: finite data -/

/-- ORACLE: AdelicCompleteness.v : FiniteDatum. -/
structure FiniteDatum (N : ℕ) where
  datum_value : ℕ
  datum_bound : datum_value < N

/-- ORACLE: AdelicCompleteness.v : encode_nat. -/
def encode_nat {N : ℕ} (d : FiniteDatum N) : ℕ := d.datum_value

/-- `FiniteDatum N` is `Fin N`. -/
def FiniteDatum.equivFin (N : ℕ) : FiniteDatum N ≃ Fin N where
  toFun d := ⟨d.datum_value, d.datum_bound⟩
  invFun i := ⟨i.val, i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem encode_nat_eq_val {N : ℕ} (d : FiniteDatum N) :
    encode_nat d = (FiniteDatum.equivFin N d).val := rfl

/-- ORACLE: number-theory/AdelicCompleteness.v : encoding_bounded. -/
theorem encoding_bounded (N : ℕ) (d : FiniteDatum N) : encode_nat d < N := d.datum_bound

/-- ORACLE: number-theory/AdelicCompleteness.v : encoding_injective. Mis-stated: hypothesis
  and conclusion are the same proposition (`encode_nat` unfolds to `datum_value`), so this
  is `P → P`. The injectivity the name claims is `encoding_injective_honest`. -/
theorem encoding_injective (N : ℕ) (d1 d2 : FiniteDatum N)
    (h : d1.datum_value = d2.datum_value) : encode_nat d1 = encode_nat d2 := h

/-- Honest injectivity: `encode_nat` is `Fin.val` transported along `equivFin`. -/
theorem encoding_injective_honest (N : ℕ) : Function.Injective (encode_nat (N := N)) :=
  fun _ _ h => (FiniteDatum.equivFin N).injective (Fin.ext h)

/-! ## Part 2: count tables -/

/-- ORACLE: AdelicCompleteness.v : CountTable. The parameter `p` is unused. -/
abbrev CountTable (_p : ℕ) : Type := ℕ → ℕ → ℕ

/-- ORACLE: AdelicCompleteness.v : empty_table. -/
def empty_table (p : ℕ) : CountTable p := fun _ _ => 0

/-- ORACLE: AdelicCompleteness.v : observe. -/
def observe (p : ℕ) (t : CountTable p) (in_r out_r : ℕ) : CountTable p :=
  fun i o => if i = in_r ∧ o = out_r then t i o + 1 else t i o

/-- ORACLE: number-theory/AdelicCompleteness.v : observe_increments. -/
theorem observe_increments (p : ℕ) (t : CountTable p) (in_r out_r : ℕ) :
    observe p t in_r out_r in_r out_r = t in_r out_r + 1 := by
  simp [observe]

/-- ORACLE: number-theory/AdelicCompleteness.v : observe_disjoint. -/
theorem observe_disjoint (p : ℕ) (t : CountTable p) (in_r out_r i o : ℕ)
    (h : i ≠ in_r ∨ o ≠ out_r) : observe p t in_r out_r i o = t i o := by
  unfold observe
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact h.elim (· rfl) (· rfl)

/-- An observation adds the indicator of the cell: `observe t a b = t + Pi.single a
  (Pi.single b 1)`. -/
theorem observe_eq_add_single (p : ℕ) (t : CountTable p) (a b : ℕ) :
    observe p t a b = t + Pi.single a (Pi.single b 1) := by
  funext i o
  by_cases hi : i = a
  · subst hi
    by_cases ho : o = b
    · subst ho; simp [observe]
    · simp [observe, ho]
  · simp [observe, hi]

/-- Training on the graph of `f` over `[0, M)` (one observation per input). Not in Rocq. -/
def train (p : ℕ) (f : ℕ → ℕ) : ℕ → CountTable p
  | 0 => empty_table p
  | M + 1 => observe p (train p f M) M (f M)

/-- The trained table is the indicator of the graph of `f` on `[0, M)`. -/
theorem train_apply (p : ℕ) (f : ℕ → ℕ) (M x o : ℕ) :
    train p f M x o = if x < M ∧ o = f x then 1 else 0 := by
  induction M with
  | zero => simp [train, empty_table]
  | succ M ih =>
    simp only [train, observe, ih]
    by_cases hx : x = M
    · subst hx; by_cases ho : o = f x <;> simp [ho]
    · have : x < M + 1 ↔ x < M := by omega
      simp [hx, this]

/-- Decode a table at input `x` with outputs in `[0, N)` as `∑ o, o · t x o`. Not in Rocq. -/
def decode {p : ℕ} (t : CountTable p) (N x : ℕ) : ℕ :=
  ∑ o ∈ Finset.range N, o * t x o

/-- Honest core of claim (1) UNIVERSAL: after one observation of each `(x, f x)`, `x < M`,
  the table decodes to `f` exactly on `[0, M)`, provided `f x < N`. No primes or CRT are
  involved. -/
theorem decode_train (p : ℕ) (f : ℕ → ℕ) (M N x : ℕ) (hx : x < M) (hf : f x < N) :
    decode (train p f M) N x = f x := by
  simp only [decode, train_apply, hx, true_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range N) (f x) (fun o => o)]
  simp [hf]

/-! ## Part 3: training cost -/

/-- ORACLE: AdelicCompleteness.v : step_cost. -/
def step_cost (k : ℕ) : ℕ := k

/-- ORACLE: number-theory/AdelicCompleteness.v : step_cost_is_k. Definitional. -/
theorem step_cost_is_k (k : ℕ) : step_cost k = k := rfl

/-- ORACLE: AdelicCompleteness.v : train_cost. -/
def train_cost (k n : ℕ) : ℕ := k * n

/-- ORACLE: number-theory/AdelicCompleteness.v : train_cost_linear. Definitional. -/
theorem train_cost_linear (k n : ℕ) : train_cost k n = k * n := rfl

/-- ORACLE: number-theory/AdelicCompleteness.v : coords_logarithmic_in_modulus. Vacuous:
  `N = 2^k → 2^k = N` is symmetry of equality. The comment's claim is
  `coords_logarithmic_honest`. -/
theorem coords_logarithmic_in_modulus (k N : ℕ) (h : N = 2 ^ k) : 2 ^ k = N := h.symm

/-- Honest version: if `N` is the product of a list of `k` primes, then `2^k ≤ N` and
  `k ≤ log₂ N`. -/
theorem coords_logarithmic_honest (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
    2 ^ l.length ≤ l.prod ∧ l.length ≤ Nat.log 2 l.prod := by
  have h : 2 ^ l.length ≤ l.prod :=
    List.pow_card_le_prod l 2 fun p hp => (hl p hp).two_le
  exact ⟨h, Nat.le_log_of_pow_le (by decide) h⟩

/-! ## Part 4: primitives -/

/-- ORACLE: AdelicCompleteness.v : Primitive. -/
inductive Primitive
  | PrimAdd : ℕ → ℕ → Primitive
  | PrimMod : ℕ → ℕ → Primitive
  | PrimEqb : ℕ → ℕ → Primitive
  deriving DecidableEq

open Primitive

/-- ORACLE: AdelicCompleteness.v : prim_cost. Constant 1 by definition. -/
def prim_cost (_p : Primitive) : ℕ := 1

/-- ORACLE: AdelicCompleteness.v : step_primitives. `k` copies of the constant
  `PrimAdd 0 1`. -/
def step_primitives (k : ℕ) : List Primitive := List.replicate k (PrimAdd 0 1)

/-- ORACLE: number-theory/AdelicCompleteness.v : step_uses_k_primitives. -/
theorem step_uses_k_primitives (k : ℕ) : (step_primitives k).length = k :=
  List.length_replicate

/-- ORACLE: number-theory/AdelicCompleteness.v : all_primitives_cost_one. Definitional. -/
theorem all_primitives_cost_one (p : Primitive) : prim_cost p = 1 := rfl

/-- ORACLE: number-theory/AdelicCompleteness.v : step_total_primitive_cost. -/
theorem step_total_primitive_cost (k : ℕ) :
    List.foldr (· + ·) 0 ((step_primitives k).map prim_cost) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [step_primitives, List.replicate_succ, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, prim_cost, Nat.add_comm]

/-- ORACLE: number-theory/AdelicCompleteness.v : no_floating_point. The case split of a
  three-constructor inductive; says nothing about hardware. -/
theorem no_floating_point (p : Primitive) :
    p = PrimAdd (match p with | PrimAdd a _ => a | _ => 0)
                (match p with | PrimAdd _ b => b | _ => 0) ∨
    p = PrimMod (match p with | PrimMod a _ => a | _ => 0)
                (match p with | PrimMod _ b => b | _ => 0) ∨
    p = PrimEqb (match p with | PrimEqb a _ => a | _ => 0)
                (match p with | PrimEqb _ b => b | _ => 0) := by
  cases p <;> simp

/-! ## Part 5: the capstone -/

/-- ORACLE: number-theory/AdelicCompleteness.v : ADELIC_IS_COMPLETE. Conjunction of the eight
  facts above. Despite the name it does not state completeness (claim (1)), speed (2) or
  energy efficiency (3); conjunct (2) is `P → P`. The honest core of (1) is `decode_train`. -/
theorem ADELIC_IS_COMPLETE :
    (∀ N (d : FiniteDatum N), encode_nat d < N) ∧
    (∀ N (d1 d2 : FiniteDatum N), d1.datum_value = d2.datum_value →
      encode_nat d1 = encode_nat d2) ∧
    (∀ p (t : CountTable p) in_r out_r,
      observe p t in_r out_r in_r out_r = t in_r out_r + 1) ∧
    (∀ p (t : CountTable p) in_r out_r i o, (i ≠ in_r ∨ o ≠ out_r) →
      observe p t in_r out_r i o = t i o) ∧
    (∀ k n, train_cost k n = k * n) ∧
    (∀ k, (step_primitives k).length = k) ∧
    (∀ p : Primitive, prim_cost p = 1) ∧
    (∀ k, List.foldr (· + ·) 0 ((step_primitives k).map prim_cost) = k) :=
  ⟨encoding_bounded, encoding_injective, observe_increments, observe_disjoint,
    train_cost_linear, step_uses_k_primitives, all_primitives_cost_one,
    step_total_primitive_cost⟩

end TDLean.NumberTheory.AdelicCompleteness
