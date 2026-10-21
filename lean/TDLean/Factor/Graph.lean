/-
  TDLean.Factor.Graph -- **factorisation graphs, certified extensions, and the two towers**.

  Implements §§3–6 of the "Certified Multiplicative Arithmetic" handoff (acceptance items A1, A2,
  A4–A7), choice-free. Representation: a graph is a finitely supported exponent function indexed by
  the *prime index* `i` (exponent of the `i`-th prime), with the support bound carried as data, taken
  modulo pointwise equality. (Mathlib's `Prime →₀ ℕ` is noncomputable and its addition uses
  `Classical.choice`; a bridge to it belongs in a separate, classical file.)

  * `FactorGraph`, `one`, `mul` (pointwise addition of exponents): a commutative monoid.
  * `Extends a b` (`∀ i, a i ≤ b i`): a partial order, and `Extends a b ↔ ∃ d, b = a * d`.
  * `CertifiedExtension`, `extendBy`, `CertifiedExtension.comp`.
  * Stages `Stage n` (support in the first `n` prime indices, any exponents): submonoids; inclusions,
    truncation `restrict n`, `restrict n (incl x) = x`, agreement on the first `n` indices only, and
    the counterexample `restrict n (single n 1) ≠ single n 1`.
  * Every graph lies in a stage (`covering`); the **universal property of the colimit**
    (`colim_lift`, `colim_lift_spec`, `colim_lift_unique`).
  * The squarefree/primorial ladder `primorial n` (P1–P5 in index form), and the **direct vs inverse
    limit distinction**: the all-ones family is compatible under truncation but is the truncation of
    no graph (`allOnes_not_graph`).

  Nothing here uses `Classical.choice`.
-/
import Mathlib.Algebra.Group.Hom.Defs

namespace TDLean.Factor

/-! ## Graphs -/

/-- A representative: exponents `e i` of the `i`-th prime, zero from `len` on. -/
structure Rep where
  e : Nat → Nat
  len : Nat
  vanish : ∀ i, len ≤ i → e i = 0

instance repSetoid : Setoid Rep where
  r a b := ∀ i, a.e i = b.e i
  iseqv := ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h1 h2 i => (h1 i).trans (h2 i)⟩

theorem rel_def {a b : Rep} (h : a ≈ b) : ∀ i, a.e i = b.e i := h

/-- **A factorisation graph**: finitely supported exponents modulo pointwise equality. -/
def FactorGraph : Type := Quotient repSetoid

namespace FactorGraph

/-- The graph of a representative. -/
abbrev mk (a : Rep) : FactorGraph := Quotient.mk repSetoid a

/-- The exponent at the `i`-th prime. -/
def exp (g : FactorGraph) (i : Nat) : Nat := Quotient.lift (fun a : Rep => a.e i) (fun _ _ h => rel_def h i) g

@[simp] theorem exp_mk (a : Rep) (i : Nat) : exp (mk a) i = a.e i := rfl

/-- Graphs are equal iff all exponents agree. -/
theorem ext {g h : FactorGraph} (H : ∀ i, exp g i = exp h i) : g = h := by
  induction g using Quotient.ind; induction h using Quotient.ind
  exact Quotient.sound H

/-- Every graph has a bound beyond which it vanishes. -/
theorem bounded (g : FactorGraph) : ∃ n, ∀ i, n ≤ i → exp g i = 0 := by
  induction g using Quotient.ind with
  | _ a => exact ⟨a.len, a.vanish⟩

/-- The identity `1`: the empty graph. -/
def one : FactorGraph := mk ⟨fun _ => 0, 0, fun _ _ => rfl⟩

/-- **Composition = multiplication**: exponents add. -/
def mulRep (a b : Rep) : Rep :=
  ⟨fun i => a.e i + b.e i, a.len + b.len, fun i h => by
    show a.e i + b.e i = 0
    rw [a.vanish i (by omega), b.vanish i (by omega)]⟩

def mul : FactorGraph → FactorGraph → FactorGraph :=
  Quotient.lift₂ (fun a b => mk (mulRep a b)) (fun _ _ _ _ h1 h2 => Quotient.sound fun i => by
    show _ + _ = _ + _; rw [rel_def h1 i, rel_def h2 i])

@[simp] theorem exp_one (i : Nat) : exp one i = 0 := rfl

@[simp] theorem exp_mul (g h : FactorGraph) (i : Nat) : exp (mul g h) i = exp g i + exp h i := by
  induction g using Quotient.ind; induction h using Quotient.ind; rfl

instance : CommMonoid FactorGraph where
  mul := mul
  one := one
  mul_assoc a b c := ext fun i => by show exp (mul (mul a b) c) i = exp (mul a (mul b c)) i; simp only [exp_mul]; omega
  one_mul a := ext fun i => by show exp (mul one a) i = exp a i; simp only [exp_mul, exp_one]; omega
  mul_one a := ext fun i => by show exp (mul a one) i = exp a i; simp only [exp_mul, exp_one]; omega
  mul_comm a b := ext fun i => by show exp (mul a b) i = exp (mul b a) i; simp only [exp_mul]; omega

@[simp] theorem exp_mul' (g h : FactorGraph) (i : Nat) : exp (g * h) i = exp g i + exp h i := exp_mul g h i
@[simp] theorem exp_one' (i : Nat) : exp (1 : FactorGraph) i = 0 := rfl

/-- The graph with exponent `k` at index `i` only. -/
def single (i k : Nat) : FactorGraph :=
  mk ⟨fun j => if j = i then k else 0, i + 1, fun j h => by
    have : j ≠ i := by omega
    simp only [this, if_false]⟩

theorem exp_single (i k j : Nat) : exp (single i k) j = if j = i then k else 0 := rfl

/-! ## Extension -/

/-- **`a` extends to `b`**: no exponent decreases. -/
def Extends (a b : FactorGraph) : Prop := ∀ i, exp a i ≤ exp b i

theorem extends_refl (a : FactorGraph) : Extends a a := fun _ => Nat.le_refl _

theorem extends_trans {a b c : FactorGraph} (hab : Extends a b) (hbc : Extends b c) : Extends a c :=
  fun i => Nat.le_trans (hab i) (hbc i)

theorem extends_antisymm {a b : FactorGraph} (hab : Extends a b) (hba : Extends b a) : a = b :=
  ext fun i => Nat.le_antisymm (hab i) (hba i)

theorem extends_mul_left (a d : FactorGraph) : Extends a (a * d) := fun i => by
  simp only [exp_mul']; omega

/-- The difference `b − a` (truncated), a graph. -/
def diffRep (b a : Rep) : Rep :=
  ⟨fun i => b.e i - a.e i, b.len, fun i h => by show b.e i - a.e i = 0; rw [b.vanish i h]; exact Nat.zero_sub _⟩

def diff (b a : FactorGraph) : FactorGraph :=
  Quotient.lift₂ (fun b a => mk (diffRep b a)) (fun _ _ _ _ h1 h2 => Quotient.sound fun i => by
    show _ - _ = _ - _; rw [rel_def h1 i, rel_def h2 i]) b a

theorem exp_diff (b a : FactorGraph) (i : Nat) : exp (diff b a) i = exp b i - exp a i := by
  induction b using Quotient.ind; induction a using Quotient.ind; rfl

/-- **Extension is divisibility in the graph monoid**: `Extends a b ↔ ∃ d, b = a * d`. -/
theorem extends_iff_dvd (a b : FactorGraph) : Extends a b ↔ ∃ d, b = a * d :=
  ⟨fun h => ⟨diff b a, ext fun i => by simp only [exp_mul', exp_diff]; have := h i; omega⟩,
    fun ⟨d, hd⟩ => hd ▸ extends_mul_left a d⟩

theorem extends_mul {a b c d : FactorGraph} (h1 : Extends a b) (h2 : Extends c d) : Extends (a * c) (b * d) :=
  fun i => by simp only [exp_mul']; exact Nat.add_le_add (h1 i) (h2 i)

/-- **A certified extension**: two graphs and a proof that no exponent decreases. -/
structure CertifiedExtension where
  before : FactorGraph
  after : FactorGraph
  preserves : Extends before after

/-- Extending by a graph `δ` (multiplying by it). -/
def extendBy (a δ : FactorGraph) : CertifiedExtension := ⟨a, a * δ, extends_mul_left a δ⟩

def CertifiedExtension.id (a : FactorGraph) : CertifiedExtension := ⟨a, a, extends_refl a⟩

/-- Composition of certified extensions. -/
def CertifiedExtension.comp (E F : CertifiedExtension) (h : E.after = F.before) : CertifiedExtension :=
  ⟨E.before, F.after, extends_trans E.preserves (h ▸ F.preserves)⟩

theorem extendBy_comp (a δ ε : FactorGraph) :
    ((extendBy a δ).comp (extendBy (a * δ) ε) rfl).after = (extendBy a (δ * ε)).after := by
  show a * δ * ε = a * (δ * ε); exact mul_assoc a δ ε

/-! ## Stages: support in the first `n` prime indices -/

/-- `g` lives over the first `n` primes. -/
def InStage (n : Nat) (g : FactorGraph) : Prop := ∀ i, n ≤ i → exp g i = 0

/-- **The `n`-th stage**: graphs over the first `n` primes, any exponents (a submonoid). -/
def Stage (n : Nat) : Type := {g : FactorGraph // InStage n g}

instance (n : Nat) : CommMonoid (Stage n) where
  mul x y := ⟨x.1 * y.1, fun i h => by simp only [exp_mul']; rw [x.2 i h, y.2 i h]⟩
  one := ⟨1, fun _ _ => rfl⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  mul_comm x y := Subtype.ext (mul_comm x.1 y.1)

/-- The inclusion of a stage. -/
def incl (n : Nat) : Stage n →* FactorGraph where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem incl_injective (n : Nat) : Function.Injective (incl n) := fun _ _ h => Subtype.ext h

/-- The transition `Stage n → Stage m`, `n ≤ m`. -/
def transition {n m : Nat} (h : n ≤ m) : Stage n →* Stage m where
  toFun x := ⟨x.1, fun i hi => x.2 i (Nat.le_trans h hi)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem incl_transition {n m : Nat} (h : n ≤ m) (x : Stage n) : incl m (transition h x) = incl n x := rfl

/-- **Covering**: every graph lies in some stage. -/
theorem covering (g : FactorGraph) : ∃ n, ∃ x : Stage n, incl n x = g :=
  let ⟨n, hn⟩ := bounded g; ⟨n, ⟨g, hn⟩, rfl⟩

/-! ## Truncation: global to local -/

def restrictRep (n : Nat) (a : Rep) : Rep :=
  ⟨fun i => if i < n then a.e i else 0, n, fun i h => by
    show (if i < n then a.e i else 0) = 0
    rw [if_neg (by omega)]⟩

/-- **Truncation** to the first `n` primes. -/
def restrict (n : Nat) (g : FactorGraph) : Stage n :=
  ⟨Quotient.lift (fun a => mk (restrictRep n a)) (fun _ _ h => Quotient.sound fun i => by
      show (if i < n then _ else 0) = (if i < n then _ else 0); rw [rel_def h i]) g, by
    induction g using Quotient.ind with
    | _ a => exact (restrictRep n a).vanish⟩

theorem exp_restrict (n : Nat) (g : FactorGraph) (i : Nat) :
    exp (restrict n g).1 i = if i < n then exp g i else 0 := by
  induction g using Quotient.ind; rfl

/-- **Truncation is a retraction on its own stage**: `restrict n (incl n x) = x`. -/
theorem restrict_incl (n : Nat) (x : Stage n) : restrict n (incl n x) = x := by
  refine Subtype.ext (ext fun i => ?_)
  rw [exp_restrict]
  by_cases h : i < n
  · rw [if_pos h]; rfl
  · rw [if_neg h, x.2 i (by omega)]

/-- It agrees with `g` on the first `n` primes … -/
theorem restrict_agree (n : Nat) (g : FactorGraph) {i : Nat} (hi : i < n) : exp (incl n (restrict n g)) i = exp g i := by
  show exp (restrict n g).1 i = _; rw [exp_restrict, if_pos hi]

/-- … **but is not a global inverse** of the inclusion. -/
theorem restrict_not_inverse (n : Nat) : incl n (restrict n (single n 1)) ≠ single n 1 := fun h => by
  have := congrArg (fun g => exp g n) h
  simp only at this
  rw [show exp (incl n (restrict n (single n 1))) n = exp (restrict n (single n 1)).1 n from rfl, exp_restrict,
    if_neg (Nat.lt_irrefl n), exp_single, if_pos rfl] at this
  exact Nat.zero_ne_one this

/-- Truncation is a monoid homomorphism. -/
def restrictHom (n : Nat) : FactorGraph →* Stage n where
  toFun := restrict n
  map_one' := Subtype.ext (ext fun i => by rw [exp_restrict]; split <;> rfl)
  map_mul' g h := Subtype.ext (ext fun i => by
    show exp (restrict n (g * h)).1 i = exp ((restrict n g).1 * (restrict n h).1) i
    rw [exp_restrict, exp_mul', exp_mul', exp_restrict, exp_restrict]
    by_cases hi : i < n
    · rw [if_pos hi, if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi, if_neg hi])

/-- Truncations are compatible. -/
theorem restrict_compat {n m : Nat} (h : n ≤ m) (g : FactorGraph) : restrict n (incl m (restrict m g)) = restrict n g := by
  refine Subtype.ext (ext fun i => ?_)
  show exp (restrict n (restrict m g).1).1 i = exp (restrict n g).1 i
  rw [exp_restrict, exp_restrict, exp_restrict]
  by_cases hi : i < n
  · rw [if_pos hi, if_pos (by omega), if_pos hi]
  · rw [if_neg hi, if_neg hi]

/-! ## The colimit: local to global -/

/-- A compatible family of homomorphisms out of the stages. -/
structure CompatFamily (M : Type) [CommMonoid M] where
  f : ∀ n, Stage n →* M
  compat : ∀ {n m : Nat} (h : n ≤ m) (x : Stage n), f m (transition h x) = f n x

variable {M : Type} [CommMonoid M]

theorem CompatFamily.indep (F : CompatFamily M) {g : FactorGraph} {n m : Nat} (hn : InStage n g) (hm : InStage m g) :
    F.f n ⟨g, hn⟩ = F.f m ⟨g, hm⟩ :=
  (F.compat (Nat.le_add_right n m) ⟨g, hn⟩).symm.trans (F.compat (Nat.le_add_left m n) ⟨g, hm⟩)

/-- **The colimit map** `FactorGraph → M`. -/
def colimFun (F : CompatFamily M) (g : FactorGraph) : M :=
  Quotient.lift (fun a : Rep => F.f a.len ⟨mk a, a.vanish⟩) (fun a b h => by
    have e : mk a = mk b := Quotient.sound h
    show F.f a.len ⟨mk a, a.vanish⟩ = F.f b.len ⟨mk b, b.vanish⟩
    have hb : InStage b.len (mk a) := e ▸ b.vanish
    exact (F.indep (g := mk a) a.vanish hb).trans (by congr 2)) g

theorem colimFun_at (F : CompatFamily M) {g : FactorGraph} {n : Nat} (hg : InStage n g) : colimFun F g = F.f n ⟨g, hg⟩ := by
  induction g using Quotient.ind with
  | _ a => exact F.indep (g := mk a) a.vanish hg

def colimLift (F : CompatFamily M) : FactorGraph →* M where
  toFun := colimFun F
  map_one' := (colimFun_at F (n := 0) (fun _ _ => rfl)).trans (F.f 0).map_one
  map_mul' g h := by
    obtain ⟨n, hn⟩ := bounded g
    obtain ⟨m, hm⟩ := bounded h
    have hn' : InStage (n + m) g := fun i hi => hn i (by omega)
    have hm' : InStage (n + m) h := fun i hi => hm i (by omega)
    have hgh : InStage (n + m) (g * h) := fun i hi => by simp only [exp_mul']; rw [hn' i hi, hm' i hi]
    rw [colimFun_at F hgh, colimFun_at F hn', colimFun_at F hm']
    exact (F.f (n + m)).map_mul ⟨g, hn'⟩ ⟨h, hm'⟩

/-- **The universal property, existence**: the colimit map restricts to each `f n`. -/
theorem colimLift_spec (F : CompatFamily M) (n : Nat) (x : Stage n) : colimLift F (incl n x) = F.f n x :=
  colimFun_at F x.2

/-- **The universal property, uniqueness.** -/
theorem colimLift_unique (F : CompatFamily M) (G : FactorGraph →* M) (hG : ∀ n x, G (incl n x) = F.f n x) :
    ∀ g, G g = colimLift F g := fun g => by
  obtain ⟨n, hn⟩ := bounded g
  exact (hG n ⟨g, hn⟩).trans (colimLift_spec F n ⟨g, hn⟩).symm

/-! ## The squarefree tower and the primorial ladder -/

/-- Every exponent is at most `1`. -/
def Squarefree (g : FactorGraph) : Prop := ∀ i, exp g i ≤ 1

/-- The squarefree stage: a set, **not** a submonoid. -/
def SqStage (n : Nat) : Type := {g : FactorGraph // InStage n g ∧ Squarefree g}

theorem sq_not_closed : Squarefree (single 0 1) ∧ ¬ Squarefree (single 0 1 * single 0 1) :=
  ⟨fun i => by rw [exp_single]; split <;> decide, fun h => by
    have := h 0; rw [exp_mul', exp_single, if_pos rfl] at this; exact absurd this (by decide)⟩

/-- Every squarefree graph lies in a squarefree stage. -/
theorem sq_covering (g : FactorGraph) (hg : Squarefree g) : ∃ n, ∃ x : SqStage n, x.1 = g :=
  let ⟨n, hn⟩ := bounded g; ⟨n, ⟨g, hn, hg⟩, rfl⟩

/-- **The primorial graph**: exponent `1` at the first `n` primes. -/
def primorial (n : Nat) : FactorGraph :=
  mk ⟨fun i => if i < n then 1 else 0, n, fun i h => by show (if i < n then 1 else 0) = 0; rw [if_neg (by omega)]⟩

theorem exp_primorial (n i : Nat) : exp (primorial n) i = if i < n then 1 else 0 := rfl

/-- (P1) -/
theorem primorial_zero : primorial 0 = 1 := ext fun i => by rw [exp_primorial, if_neg (Nat.not_lt_zero i)]; rfl

/-- (P2) -/
theorem primorial_succ (n : Nat) : primorial (n + 1) = primorial n * single n 1 := ext fun i => by
  rw [exp_mul', exp_primorial, exp_primorial, exp_single]
  by_cases h : i < n
  · rw [if_pos (by omega), if_pos h, if_neg (by omega)]
  · by_cases h' : i = n
    · rw [if_pos (by omega), if_neg h, if_pos h']
    · rw [if_neg (by omega), if_neg h, if_neg h']

/-- (P3), (P4) -/
theorem primorial_extends {n m : Nat} (h : n ≤ m) : Extends (primorial n) (primorial m) := fun i => by
  rw [exp_primorial, exp_primorial]; split <;> split <;> omega

/-- (P5): support exactly the first `n` primes, multiplicity `1`. -/
theorem primorial_stage (n : Nat) : InStage n (primorial n) ∧ Squarefree (primorial n) ∧
    ∀ i, i < n → exp (primorial n) i = 1 :=
  ⟨fun i h => by rw [exp_primorial, if_neg (by omega)], fun i => by rw [exp_primorial]; split <;> decide,
    fun i h => by rw [exp_primorial, if_pos h]⟩

/-! ## Direct limit versus projective limit -/

/-- The projective limit of truncations. -/
def ProjLim : Type := {x : ∀ n, Stage n // ∀ {n m : Nat} (h : n ≤ m), restrict n (incl m (x m)) = x n}

/-- Graphs embed in the projective limit … -/
def toProj (g : FactorGraph) : ProjLim := ⟨fun n => restrict n g, fun h => restrict_compat h g⟩

theorem toProj_injective : Function.Injective toProj := fun g h e => ext fun i => by
  have := congrArg (fun x : ProjLim => exp (x.1 (i + 1)).1 i) e
  simp only [toProj, exp_restrict, if_pos (Nat.lt_succ_self i)] at this
  exact this

/-- … the all-ones family (the primorial ladder) is compatible … -/
def allOnes : ProjLim :=
  ⟨fun n => ⟨primorial n, (primorial_stage n).1⟩, fun {n m} h => Subtype.ext (ext fun i => by
    show exp (restrict n (primorial m)).1 i = exp (primorial n) i
    rw [exp_restrict, exp_primorial, exp_primorial]
    by_cases hi : i < n
    · rw [if_pos hi, if_pos (by omega), if_pos hi]
    · rw [if_neg hi, if_neg hi])⟩

/-- … **but is not the image of any graph**: the projective limit is strictly larger. -/
theorem allOnes_not_graph : ∀ g : FactorGraph, toProj g ≠ allOnes := fun g e => by
  obtain ⟨N, hN⟩ := bounded g
  have := congrArg (fun x : ProjLim => exp (x.1 (N + 1)).1 N) e
  simp only [toProj, allOnes, exp_restrict, exp_primorial, if_pos (Nat.lt_succ_self N), hN N (Nat.le_refl N)] at this
  exact Nat.zero_ne_one this

end FactorGraph

end TDLean.Factor
