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

  The Mathlib-free part (graphs, extension, stages, truncation, the primorial ladder) is in
  `TDLean.Factor.GraphCore`; this file adds the `CommMonoid` instances, the homomorphisms and
  the limits.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Factor.GraphCore
import Mathlib.Algebra.Group.Hom.Defs

namespace TDLean.Factor

namespace FactorGraph

instance : CommMonoid FactorGraph where
  mul := mul
  one := one
  mul_assoc a b c := ext fun i => by show exp (mul (mul a b) c) i = exp (mul a (mul b c)) i; simp only [exp_mul]; omega
  one_mul a := ext fun i => by show exp (mul one a) i = exp a i; simp only [exp_mul, exp_one]; omega
  mul_one a := ext fun i => by show exp (mul a one) i = exp a i; simp only [exp_mul, exp_one]; omega
  mul_comm a b := ext fun i => by show exp (mul a b) i = exp (mul b a) i; simp only [exp_mul]; omega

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