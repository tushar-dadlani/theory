/-
  TDLean.Spectral.HopfGroupTensor

  ORACLE: spectral-theory/HopfGroupTensor.v

  WHAT IS PROVED. A list-indexed finite-sum toolkit `sumf l f = ∑_{k ∈ l} f k` (over `ℤ`) and,
  for ARBITRARY data — types `A`, `B`, boolean tests `AeqA`, `BeqB`, element lists `eltsA`,
  `eltsB`, binary operations `opA`, `opB`, elements `eA`, `eB` — the convolutions `convA`,
  `convB`, the product-data convolution `gconvGH` over `list_prod eltsA eltsB`, and the
  "tensor" convolution `tconv` on curried functions `A → B → ℤ`. All twelve Rocq results are
  transcribed: nine `sumf` lemmas (`ext`, `zero`, `add`, `scal`, `mul_const_r`, `swap`, `app`,
  `map`, `list_prod`) and the three headlines
  * `gconv_prod_tensor : gconvGH f f' (g, h) = tconv (curry f) (curry f') g h`;
  * `gunit_prod_tensor : gunitGH (g, h) = gunitA g * gunitB h`;
  * `tconv_elementary : tconv (u ⊗ v) (u' ⊗ v') g h = convA u u' g * convB v v' h`.

  MATHLIB IDENTIFICATION.
  * `sumf l f = (l.map f).sum` (`sumf_eq`); `list_prod` is `List.product` (`×ˢ`).
  * Currying is the bundled linear equivalence `LinearEquiv.curry ℤ ℤ A B :
    (A × B → ℤ) ≃ₗ[ℤ] (A → B → ℤ)`; `gconv_prod_tensor_curry` restates the headline as
    "`curryEquiv` intertwines `gconvGH` with `tconv`".
  * For a finite monoid `G` with `eltsA = univ.toList`, `AeqA = (· = ·)`, `opA = (· * ·)`,
    `convA` IS multiplication in mathlib's group algebra `MonoidAlgebra ℤ G`
    (`convA_eq_monoidAlgebra_mul`, via `MonoidAlgebra.mul_apply_antidiagonal`). Combined with
    `gconv_prod_tensor` this gives `monoidAlgebra_prod_mul_eq_tconv`: the product in
    `ℤ[G × H]`, evaluated at `(g, h)`, is `tconv` of the curried factors.

  FINDINGS. All twelve results are true as stated; none is vacuous. As the Rocq header says,
  no group axioms are used — in fact `AeqA`, `BeqB` need not be equalities and the lists may
  repeat or omit elements, so the statements are identities of finite sums, not facts about
  groups. Consequently the file does NOT construct an isomorphism `k[G×H] ≅ k[G] ⊗ k[H]` of
  algebras: there is no tensor product (`tconv` acts on `A → B → ℤ`, the uncompleted function
  space, which for finite `A`, `B` is `k[G] ⊗ k[H]` only after an identification the file
  does not make), and `gunit_prod_tensor` is a pointwise product. The headline "monoidality"
  is the intertwining identity above. Axioms: Rocq closed; Lean `gconv_prod_tensor`,
  `tconv_elementary` use only `[propext, Quot.sound]`, `gunit_prod_tensor` only `[propext]`;
  the `MonoidAlgebra` bridge reports the standard three.
-/
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

namespace TDLean.Spectral.HopfGroupTensor

/-! ## Polymorphic finite-sum toolkit -/

/-- ORACLE: spectral-theory/HopfGroupTensor.v : sumf. -/
def sumf {T : Type*} (l : List T) (f : T → ℤ) : ℤ := l.foldr (fun k acc => f k + acc) 0

theorem sumf_eq {T : Type*} (l : List T) (f : T → ℤ) : sumf l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumf] at ih ⊢; rw [ih]

/-- ORACLE: spectral-theory/HopfGroupTensor.v : sumf_ext. -/
theorem sumf_ext {T : Type*} (l : List T) (f g : T → ℤ) (h : ∀ k, k ∈ l → f k = g k) :
    sumf l f = sumf l g := by
  rw [sumf_eq, sumf_eq, List.map_congr_left h]

/-- ORACLE: spectral-theory/HopfGroupTensor.v : sumf_zero. -/
theorem sumf_zero {T : Type*} (l : List T) : sumf l (fun _ => 0) = 0 := by simp [sumf_eq]

/-- ORACLE: spectral-theory/HopfGroupTensor.v : sumf_add. -/
theorem sumf_add {T : Type*} (l : List T) (f g : T → ℤ) :
    sumf l (fun k => f k + g k) = sumf l f + sumf l g := by
  simp [sumf_eq, List.sum_map_add]

/-- ORACLE: spectral-theory/HopfGroupTensor.v : sumf_scal. -/
theorem sumf_scal {T : Type*} (l : List T) (c : ℤ) (f : T → ℤ) :
    sumf l (fun k => c * f k) = c * sumf l f := by
  simp [sumf_eq, List.sum_map_mul_left]

/-- ORACLE: spectral-theory/HopfGroupTensor.v : sumf_mul_const_r. -/
theorem sumf_mul_const_r {T : Type*} (l : List T) (f : T → ℤ) (c : ℤ) :
    sumf l (fun i => f i * c) = sumf l f * c := by
  simp [sumf_eq, List.sum_map_mul_right]

/-- ORACLE: spectral-theory/HopfGroupTensor.v : sumf_swap. -/
theorem sumf_swap {T U : Type*} (l1 : List T) (l2 : List U) (F : T → U → ℤ) :
    sumf l1 (fun i => sumf l2 (fun j => F i j)) = sumf l2 (fun j => sumf l1 (fun i => F i j)) := by
  induction l1 with
  | nil => simp [sumf_eq]
  | cons a l1 ih =>
    have : sumf (a :: l1) (fun i => sumf l2 (fun j => F i j))
        = sumf l2 (fun j => F a j) + sumf l1 (fun i => sumf l2 (fun j => F i j)) := rfl
    rw [this, ih, ← sumf_add]; rfl

/-- ORACLE: spectral-theory/HopfGroupTensor.v : sumf_app. -/
theorem sumf_app {T : Type*} (l1 l2 : List T) (f : T → ℤ) :
    sumf (l1 ++ l2) f = sumf l1 f + sumf l2 f := by
  simp [sumf_eq]

/-- ORACLE: spectral-theory/HopfGroupTensor.v : sumf_map. -/
theorem sumf_map {T U : Type*} (l : List T) (g : T → U) (f : U → ℤ) :
    sumf (l.map g) f = sumf l (fun x => f (g x)) := by
  simp [sumf_eq, Function.comp_def]

/-- ORACLE: spectral-theory/HopfGroupTensor.v : sumf_list_prod. `list_prod` is
`List.product`. -/
theorem sumf_list_prod {T U : Type*} (lT : List T) (lU : List U) (F : T × U → ℤ) :
    sumf (lT ×ˢ lU) F = sumf lT (fun a => sumf lU (fun b => F (a, b))) := by
  induction lT with
  | nil => rfl
  | cons a lT ih =>
    rw [List.product_cons, sumf_app, sumf_map, ih]; rfl

/-! ## The two convolutions and their compatibility -/

section Tensor

variable {A B : Type*} (AeqA : A → A → Bool) (BeqB : B → B → Bool)
  (eltsA : List A) (eltsB : List B) (opA : A → A → A) (opB : B → B → B) (eA : A) (eB : B)

/-- ORACLE: spectral-theory/HopfGroupTensor.v : convA. -/
def convA (a a' : A → ℤ) (g : A) : ℤ :=
  sumf eltsA fun x => sumf eltsA fun y => if AeqA (opA x y) g then a x * a' y else 0

/-- ORACLE: spectral-theory/HopfGroupTensor.v : convB. -/
def convB (b b' : B → ℤ) (h : B) : ℤ :=
  sumf eltsB fun x => sumf eltsB fun y => if BeqB (opB x y) h then b x * b' y else 0

/-- ORACLE: spectral-theory/HopfGroupTensor.v : ABeq. -/
def ABeq (p q : A × B) : Bool := AeqA p.1 q.1 && BeqB p.2 q.2

/-- ORACLE: spectral-theory/HopfGroupTensor.v : opAB. -/
def opAB (p q : A × B) : A × B := (opA p.1 q.1, opB p.2 q.2)

/-- ORACLE: spectral-theory/HopfGroupTensor.v : eltsAB. -/
def eltsAB : List (A × B) := eltsA ×ˢ eltsB

/-- ORACLE: spectral-theory/HopfGroupTensor.v : gconvGH. -/
def gconvGH (f f' : A × B → ℤ) (r : A × B) : ℤ :=
  sumf (eltsAB eltsA eltsB) fun p => sumf (eltsAB eltsA eltsB) fun q =>
    if ABeq AeqA BeqB (opAB opA opB p q) r then f p * f' q else 0

/-- ORACLE: spectral-theory/HopfGroupTensor.v : tconv. -/
def tconv (F F' : A → B → ℤ) (g : A) (h : B) : ℤ :=
  sumf eltsA fun g1 => sumf eltsA fun g2 => sumf eltsB fun h1 => sumf eltsB fun h2 =>
    if AeqA (opA g1 g2) g then (if BeqB (opB h1 h2) h then F g1 h1 * F' g2 h2 else 0) else 0

/-- ORACLE: spectral-theory/HopfGroupTensor.v : gunitA. -/
def gunitA : A → ℤ := fun g => if AeqA eA g then 1 else 0

/-- ORACLE: spectral-theory/HopfGroupTensor.v : gunitB. -/
def gunitB : B → ℤ := fun h => if BeqB eB h then 1 else 0

/-- ORACLE: spectral-theory/HopfGroupTensor.v : gunitGH. -/
def gunitGH : A × B → ℤ := fun r => if ABeq AeqA BeqB (eA, eB) r then 1 else 0

/-- ORACLE: spectral-theory/HopfGroupTensor.v : gconv_prod_tensor. Currying carries the
product-data convolution to the tensor convolution. -/
theorem gconv_prod_tensor (f f' : A × B → ℤ) (g : A) (h : B) :
    gconvGH AeqA BeqB eltsA eltsB opA opB f f' (g, h)
      = tconv AeqA BeqB eltsA eltsB opA opB (fun a b => f (a, b)) (fun a b => f' (a, b)) g h := by
  unfold gconvGH eltsAB tconv
  rw [sumf_list_prod]
  refine sumf_ext _ _ _ fun p1 _ => ?_
  rw [sumf_swap, sumf_list_prod]
  refine sumf_ext _ _ _ fun q1 _ => ?_
  rw [sumf_swap]
  refine sumf_ext _ _ _ fun p2 _ => sumf_ext _ _ _ fun q2 _ => ?_
  simp only [ABeq, opAB]
  rcases Bool.eq_false_or_eq_true (AeqA (opA p1 q1) g) with hA | hA <;>
    rcases Bool.eq_false_or_eq_true (BeqB (opB p2 q2) h) with hB | hB <;> simp [hA, hB]

/-- ORACLE: spectral-theory/HopfGroupTensor.v : gunit_prod_tensor. -/
theorem gunit_prod_tensor (g : A) (h : B) :
    gunitGH AeqA BeqB eA eB (g, h) = gunitA AeqA eA g * gunitB BeqB eB h := by
  simp only [gunitGH, gunitA, gunitB, ABeq]
  rcases Bool.eq_false_or_eq_true (AeqA eA g) with hA | hA <;>
    rcases Bool.eq_false_or_eq_true (BeqB eB h) with hB | hB <;> simp [hA, hB]

/-- ORACLE: spectral-theory/HopfGroupTensor.v : tconv_elementary. On elementary tensors,
`(u⊗v) ⋆ (u'⊗v') = (u ⋆_A u') ⊗ (v ⋆_B v')`. -/
theorem tconv_elementary (u u' : A → ℤ) (v v' : B → ℤ) (g : A) (h : B) :
    tconv AeqA BeqB eltsA eltsB opA opB (fun a b => u a * v b) (fun a b => u' a * v' b) g h
      = convA AeqA eltsA opA u u' g * convB BeqB eltsB opB v v' h := by
  unfold tconv convA convB
  rw [← sumf_mul_const_r]
  refine sumf_ext _ _ _ fun g1 _ => ?_
  rw [← sumf_mul_const_r]
  refine sumf_ext _ _ _ fun g2 _ => ?_
  rw [← sumf_scal]
  refine sumf_ext _ _ _ fun h1 _ => ?_
  rw [← sumf_scal]
  refine sumf_ext _ _ _ fun h2 _ => ?_
  cases hA : AeqA (opA g1 g2) g <;> cases hB : BeqB (opB h1 h2) h <;> simp; ring

/-- Currying as mathlib's bundled linear equivalence. -/
abbrev curryEquiv (A B : Type*) : (A × B → ℤ) ≃ₗ[ℤ] (A → B → ℤ) := LinearEquiv.curry ℤ ℤ A B

/-- `gconv_prod_tensor` as an intertwining property of `LinearEquiv.curry`. -/
theorem gconv_prod_tensor_curry (f f' : A × B → ℤ) :
    curryEquiv A B (gconvGH AeqA BeqB eltsA eltsB opA opB f f')
      = tconv AeqA BeqB eltsA eltsB opA opB (curryEquiv A B f) (curryEquiv A B f') := by
  funext g h
  exact gconv_prod_tensor AeqA BeqB eltsA eltsB opA opB f f' g h

end Tensor

/-! ## Identification with mathlib's group algebra -/

section MonoidAlgebra

open Finset

/-- Summing over a complete duplicate-free list is the `Fintype` sum. -/
theorem sumf_complete {T : Type*} [Fintype T] [DecidableEq T] (l : List T) (hnd : l.Nodup)
    (hall : ∀ x, x ∈ l) (f : T → ℤ) : sumf l f = ∑ x, f x := by
  rw [sumf_eq, ← List.sum_toFinset f hnd]
  congr 1; ext x; simp [hall x]

/-- The group-algebra product as a double list sum, for any complete duplicate-free list. -/
theorem sumf_conv_eq_mul {G : Type*} [Fintype G] [DecidableEq G] [Mul G] (l : List G)
    (hnd : l.Nodup) (hall : ∀ x, x ∈ l) (x y : MonoidAlgebra ℤ G) (g : G) :
    (sumf l fun a => sumf l fun b => if decide (a * b = g) then x a * y b else 0)
      = (x * y) g := by
  rw [MonoidAlgebra.mul_apply_antidiagonal x y g (univ.filter fun p : G × G => p.1 * p.2 = g)
    (by simp), sum_filter, ← univ_product_univ, sum_product, sumf_complete l hnd hall]
  refine sum_congr rfl fun a _ => ?_
  rw [sumf_complete l hnd hall]
  refine sum_congr rfl fun b _ => ?_
  simp

/-- For a finite monoid, `convA` with genuine equality, all elements and the monoid law is
multiplication in mathlib's `MonoidAlgebra ℤ G`. -/
theorem convA_eq_monoidAlgebra_mul {G : Type*} [Fintype G] [DecidableEq G] [Mul G]
    (x y : MonoidAlgebra ℤ G) (g : G) :
    convA (fun a b => decide (a = b)) (Finset.univ : Finset G).toList (· * ·) x y g
      = (x * y) g :=
  sumf_conv_eq_mul _ (Finset.nodup_toList _) (fun a => by simp) x y g

/-- The product in `ℤ[G × H]` at `(g, h)` is `tconv` of the curried factors. -/
theorem monoidAlgebra_prod_mul_eq_tconv {G H : Type*} [Fintype G] [DecidableEq G] [Mul G]
    [Fintype H] [DecidableEq H] [Mul H] (x y : MonoidAlgebra ℤ (G × H)) (g : G) (h : H) :
    (x * y) (g, h)
      = tconv (fun a b => decide (a = b)) (fun a b => decide (a = b))
          (Finset.univ : Finset G).toList (Finset.univ : Finset H).toList (· * ·) (· * ·)
          (fun a b => x (a, b)) (fun a b => y (a, b)) g h := by
  rw [← gconv_prod_tensor]
  have hnd : (eltsAB (Finset.univ : Finset G).toList (Finset.univ : Finset H).toList).Nodup :=
    List.Nodup.product (Finset.nodup_toList _) (Finset.nodup_toList _)
  have hall : ∀ p, p ∈ eltsAB (Finset.univ : Finset G).toList (Finset.univ : Finset H).toList :=
    fun ⟨a, b⟩ => by simp [eltsAB]
  rw [← sumf_conv_eq_mul _ hnd hall]
  unfold gconvGH
  refine sumf_ext _ _ _ fun p _ => sumf_ext _ _ _ fun q _ => ?_
  congr 1
  simp [ABeq, opAB, Prod.ext_iff]

end MonoidAlgebra

end TDLean.Spectral.HopfGroupTensor
