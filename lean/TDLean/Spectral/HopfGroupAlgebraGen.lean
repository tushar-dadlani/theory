/-
  TDLean.Spectral.HopfGroupAlgebraGen

  ORACLE: spectral-theory/HopfGroupAlgebraGen.v

  WHAT IS PROVED. For a finite commutative monoid `M` (Rocq: a carrier with decidable
  equality, a complete duplicate-free enumeration `elts`, and `op`/`e` satisfying
  associativity, commutativity and left identity — exactly `[CommMonoid M] [Fintype M]
  [DecidableEq M]` here), integer-valued functions `M → ℤ` with
  * convolution `gconv a b g = Σ_{x,y} [x y = g] a x b y`, unit `gunit = δ_e`,
  * pairing `dot a φ = Σ_g a g φ g`,
  satisfy the duality identities `⟨a ⋆ b, φ⟩ = Σ a_x b_y φ(xy)`, `⟨a, φψ⟩ = Σ a φ ψ`,
  `⟨δ_e, φ⟩ = φ e`, `⟨a, 1⟩ = Σ a`; convolution is commutative, bilinear, unital and
  associative; `δ_m ⋆ δ_n = δ_{mn}`. For a finite commutative GROUP, `ginv a = a ∘ inv` is
  involutive and the antipode identity `Σ_x [x⁻¹ x = g] a x = [g = e] · Σ a` holds.
  The Rocq `ℤ/2ℤ` instance (`bool`, `xorb`, `false`) is reproduced with `boolXor`.

  IDENTIFICATIONS WITH MATHLIB.
  * `toMA : (M → ℤ) ≃ₗ[ℤ] MonoidAlgebra ℤ M` (`Finsupp.linearEquivFunOnFinite`), with
    `toMA (gconv a b) = toMA a * toMA b` (`toMA_gconv`), `toMA gunit = 1` (`toMA_gunit`),
    `toMA (delta m) = MonoidAlgebra.single m 1`. So the Rocq convolution algebra is
    `MonoidAlgebra ℤ M`, and `gconv_assoc` etc. are images of mathlib's ring axioms.
  * The augmentation `bigsum` is mathlib's coalgebra counit: `Coalgebra.counit (toMA a) =
    bigsum a` (`counit_toMA`), using `MonoidAlgebra.instCoalgebra`.
  * For a group, `ginv` is mathlib's Hopf antipode: `HopfAlgebra.antipode ℤ (toMA a) =
    toMA (ginv a)` (`antipode_toMA`, `MonoidAlgebra.instHopfAlgebra`), and `SidDelta` is the
    map `m ∘ (S ⊗ id) ∘ Δ`: `mul' ((antipode).rTensor (comul (toMA a))) = toMA (SidDelta a)`
    (`mulAntipodeComul_toMA`). Rocq's `antipode_axiom` is then also the image of mathlib's
    `HopfAlgebra.mul_antipode_rTensor_comul_apply` (`antipode_axiom_via_mathlib`).
  * `boolXor : CommGroup Bool` with `xor` is the Rocq `ℤ/2ℤ` witness; it is `Multiplicative
    (ZMod 2)` up to isomorphism (not needed for the statements).

  FINDINGS. All results are true and faithfully stated. The Rocq section hypotheses only
  require a commutative *monoid* for the algebra part and add `inv` with `op (inv x) x = e`
  for the antipode part; the port keeps that split (`CommMonoid` vs `CommGroup`). The file
  name and header speak of a "Hopf algebra", but the coproduct `Δ(e_g) = e_g ⊗ e_g` is never
  defined in Rocq; the duality statements only *describe* it. The honest Hopf structure is
  mathlib's, connected here by `counit_toMA`, `antipode_toMA`, `mulAntipodeComul_toMA`.
  All Rocq statements are unconditional (no representative guard), as claimed.
-/
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Fintype

namespace TDLean.Spectral.HopfGroupAlgebraGen

open Finset

set_option linter.unusedSectionVars false
-- The section carries the Rocq section's standing hypotheses (finite carrier with decidable
-- equality) uniformly, so some lemmas do not use them.
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

section MonoidPart

variable {M : Type*} [CommMonoid M] [Fintype M] [DecidableEq M]

/-! ## The finite-sum toolkit (over the whole group) -/

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : bigsum (sum over the enumeration). -/
def bigsum (f : M → ℤ) : ℤ := ∑ g, f g

/-- Double sum. -/
def dsum (F : M → M → ℤ) : ℤ := bigsum fun i => bigsum fun j => F i j

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : op_id_r. -/
theorem op_id_r (x : M) : x * 1 = x := mul_one x

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : Aeq_refl (decidable equality is
reflexive). -/
theorem Aeq_refl (x : M) : decide (x = x) = true := decide_eq_true rfl

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : Aeq_sym. -/
theorem Aeq_sym (x y : M) : decide (x = y) = decide (y = x) := by
  by_cases h : x = y <;> simp [h, eq_comm]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : sumf_ext (over a finset). -/
theorem sumf_ext (l : Finset M) (f g : M → ℤ) (h : ∀ k ∈ l, f k = g k) :
    ∑ k ∈ l, f k = ∑ k ∈ l, g k := Finset.sum_congr rfl h

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : sumf_zero. -/
theorem sumf_zero (l : Finset M) : ∑ _k ∈ l, (0 : ℤ) = 0 := Finset.sum_const_zero

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : sumf_add. -/
theorem sumf_add (l : Finset M) (f g : M → ℤ) :
    ∑ k ∈ l, (f k + g k) = ∑ k ∈ l, f k + ∑ k ∈ l, g k := Finset.sum_add_distrib

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : sumf_scal. -/
theorem sumf_scal (l : Finset M) (c : ℤ) (f : M → ℤ) :
    ∑ k ∈ l, c * f k = c * ∑ k ∈ l, f k := (Finset.mul_sum ..).symm

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : sumf_swap. -/
theorem sumf_swap (l1 l2 : Finset M) (F : M → M → ℤ) :
    ∑ i ∈ l1, ∑ j ∈ l2, F i j = ∑ j ∈ l2, ∑ i ∈ l1, F i j := Finset.sum_comm

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : sumf_sift. (A `Finset` has no
duplicates, which is Rocq's `NoDup` hypothesis.) -/
theorem sumf_sift (l : Finset M) (m : M) (g : M → ℤ) (hm : m ∈ l) :
    ∑ k ∈ l, (if m = k then g k else 0) = g m := by
  rw [Finset.sum_ite_eq]; simp [hm]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : sumf_single. -/
theorem sumf_single (l : Finset M) (m : M) (h : M → ℤ) (hm : m ∈ l)
    (hz : ∀ j ∈ l, j ≠ m → h j = 0) : ∑ k ∈ l, h k = h m :=
  Finset.sum_eq_single_of_mem m hm hz

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : bigsum_mul_r. -/
theorem bigsum_mul_r (f : M → ℤ) (c : ℤ) : bigsum f * c = bigsum fun k => f k * c :=
  Finset.sum_mul ..

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : bigsum_swap. -/
theorem bigsum_swap (F : M → M → ℤ) :
    (bigsum fun i => bigsum fun j => F i j) = bigsum fun j => bigsum fun i => F i j :=
  Finset.sum_comm

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : dsum_mul_r. -/
theorem dsum_mul_r (F : M → M → ℤ) (c : ℤ) : dsum F * c = dsum fun i j => F i j * c := by
  simp only [dsum, bigsum, Finset.sum_mul]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : bigsum_dsum_swap. -/
theorem bigsum_dsum_swap (F : M → M → M → ℤ) :
    (bigsum fun k => dsum fun i j => F k i j) = dsum fun i j => bigsum fun k => F k i j := by
  simp only [dsum, bigsum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : dsum_swap. -/
theorem dsum_swap (F : M → M → ℤ) : dsum F = dsum fun i j => F j i := Finset.sum_comm

/-! ## The group algebra and the pairing -/

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : gunit. -/
def gunit : M → ℤ := fun g => if 1 = g then 1 else 0

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : gconv. -/
def gconv (a b : M → ℤ) : M → ℤ :=
  fun g => dsum fun x y => if x * y = g then a x * b y else 0

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : dot. -/
def dot (a φ : M → ℤ) : ℤ := bigsum fun g => a g * φ g

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : delta. -/
def delta (m : M) : M → ℤ := fun k => if m = k then 1 else 0

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : dot_delta. -/
theorem dot_delta (x : M → ℤ) (m : M) : dot x (delta m) = x m := by
  simp [dot, bigsum, delta]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : product_coproduct_duality. -/
theorem product_coproduct_duality (a b φ : M → ℤ) :
    dot (gconv a b) φ = dsum fun x y => a x * b y * φ (x * y) := by
  simp only [dot, gconv, dsum, bigsum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [ite_mul]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : coproduct_product_duality. -/
theorem coproduct_product_duality (a φ ψ : M → ℤ) :
    dot a (fun g => φ g * ψ g) = bigsum fun g => a g * φ g * ψ g := by
  simp only [dot, bigsum, mul_assoc]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : counit_unit_pairing. -/
theorem counit_unit_pairing (φ : M → ℤ) : dot gunit φ = φ 1 := by
  simp [dot, bigsum, gunit]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : counit_augmentation. -/
theorem counit_augmentation (a : M → ℤ) : dot a (fun _ => 1) = bigsum a := by
  simp [dot]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : gconv_comm. -/
theorem gconv_comm (a b : M → ℤ) (g : M) : gconv a b g = gconv b a g := by
  simp only [gconv]
  rw [dsum_swap]
  simp only [dsum, bigsum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm y x, mul_comm (a y)]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : gconv_distrib_l. -/
theorem gconv_distrib_l (a b c : M → ℤ) (g : M) :
    gconv a (fun y => b y + c y) g = gconv a b g + gconv a c g := by
  simp only [gconv, dsum, bigsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : gconv_distrib_r. -/
theorem gconv_distrib_r (a b c : M → ℤ) (g : M) :
    gconv (fun x => a x + b x) c g = gconv a c g + gconv b c g := by
  simp only [gconv, dsum, bigsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-! ## Identification with `MonoidAlgebra ℤ M` -/

/-- The Rocq carrier `M → ℤ` is `MonoidAlgebra ℤ M` (= `M →₀ ℤ`, `M` finite). -/
noncomputable def toMA : (M → ℤ) ≃ₗ[ℤ] MonoidAlgebra ℤ M :=
  (Finsupp.linearEquivFunOnFinite ℤ ℤ M).symm

@[simp] theorem toMA_apply (a : M → ℤ) (g : M) : toMA a g = a g := rfl

theorem toMA_eq_sum (a : M → ℤ) : toMA a = ∑ g, MonoidAlgebra.single g (a g) :=
  Finsupp.equivFunOnFinite_symm_eq_sum a

/-- Convolution is the product of `MonoidAlgebra ℤ M`. -/
theorem toMA_gconv (a b : M → ℤ) : toMA (gconv a b) = toMA a * toMA b := by
  ext g
  rw [MonoidAlgebra.mul_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [toMA_apply, gconv, dsum, bigsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rfl

theorem toMA_gunit : toMA (gunit : M → ℤ) = 1 := by
  ext g; simp [gunit, MonoidAlgebra.one_def, Finsupp.single_apply]

theorem toMA_delta (m : M) : toMA (delta m) = MonoidAlgebra.single m 1 := by
  ext g; simp [delta, Finsupp.single_apply]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : gconv_unit_l. -/
theorem gconv_unit_l (a : M → ℤ) (g : M) : gconv gunit a g = a g := by
  have := congrArg (fun z => z g) (toMA_gconv (gunit : M → ℤ) a)
  simpa [toMA_gunit] using this

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : gconv_unit_r. -/
theorem gconv_unit_r (a : M → ℤ) (g : M) : gconv a gunit g = a g := by
  rw [gconv_comm, gconv_unit_l]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : gunit_delta. -/
theorem gunit_delta (g : M) : (gunit : M → ℤ) g = delta 1 g := rfl

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : gconv_delta. -/
theorem gconv_delta (m n g : M) : gconv (delta m) (delta n) g = delta (m * n) g := by
  have := congrArg (fun z => z g) (toMA_gconv (delta m) (delta n))
  simp only [toMA_delta, MonoidAlgebra.single_mul_single, toMA_apply] at this
  rw [this, ← toMA_apply (delta (m * n)), toMA_delta]; simp

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : dot_R. -/
theorem dot_R (a b c φ : M → ℤ) :
    dot (gconv a (gconv b c)) φ =
      bigsum fun x => bigsum fun y => bigsum fun z => a x * b y * c z * φ (x * (y * z)) := by
  rw [product_coproduct_duality]
  simp only [dsum, bigsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := product_coproduct_duality b c (fun q => a x * φ (x * q))
  simp only [dot, dsum, bigsum] at this
  simp only [mul_comm (a x) _, mul_assoc] at this ⊢
  simp only [← Finset.mul_sum] at this ⊢
  simp only [← this]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : dot_L. -/
theorem dot_L (a b c φ : M → ℤ) :
    dot (gconv (gconv a b) c) φ =
      bigsum fun x => bigsum fun y => bigsum fun z => a x * b y * c z * φ (x * (y * z)) := by
  have hR := dot_R c a b φ
  have hc : gconv (gconv a b) c = gconv c (gconv a b) := funext (gconv_comm _ _)
  rw [hc, hR]
  simp only [bigsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [show z * (x * y) = x * (y * z) by rw [mul_comm z, mul_assoc]]; ring

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : gconv_assoc. -/
theorem gconv_assoc (a b c : M → ℤ) (g : M) :
    gconv (gconv a b) c g = gconv a (gconv b c) g := by
  rw [← dot_delta (gconv (gconv a b) c) g, ← dot_delta (gconv a (gconv b c)) g,
    dot_L, dot_R]

/-- `gconv_assoc` is also the image of associativity in `MonoidAlgebra ℤ M`. -/
theorem gconv_assoc_via_mathlib (a b c : M → ℤ) :
    gconv (gconv a b) c = gconv a (gconv b c) :=
  toMA.injective (by simp only [toMA_gconv, mul_assoc])

/-- The augmentation `bigsum` is mathlib's coalgebra counit on `MonoidAlgebra ℤ M`. -/
theorem counit_toMA (a : M → ℤ) :
    Coalgebra.counit (R := ℤ) (toMA a) = bigsum a := by
  rw [toMA_eq_sum, map_sum]
  simp [bigsum, MonoidAlgebra.counit_single]

end MonoidPart

/-! ## Group part: the inversion antipode -/

section GroupPart

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : inv_involutive. -/
theorem inv_involutive (x : G) : (x⁻¹)⁻¹ = x := inv_inv x

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : ginv. -/
def ginv (a : G → ℤ) : G → ℤ := fun g => a g⁻¹

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : SidDelta (`m ∘ (S ⊗ id) ∘ Δ`). -/
def SidDelta (a : G → ℤ) : G → ℤ := fun g => bigsum fun x => if x⁻¹ * x = g then a x else 0

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : antipode_axiom. -/
theorem antipode_axiom (a : G → ℤ) (g : G) :
    SidDelta a g = if 1 = g then bigsum a else 0 := by
  simp only [SidDelta, inv_mul_cancel, bigsum]
  split_ifs <;> simp

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : antipode_is_eps_unit. -/
theorem antipode_is_eps_unit (a : G → ℤ) (g : G) : SidDelta a g = gunit g * bigsum a := by
  rw [antipode_axiom]; simp only [gunit]; split_ifs <;> simp

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : ginv_involutive. -/
theorem ginv_involutive (a : G → ℤ) (g : G) : ginv (ginv a) g = a g := by
  simp [ginv]

/-- `ginv` is mathlib's Hopf antipode on `MonoidAlgebra ℤ G`. -/
theorem antipode_toMA (a : G → ℤ) :
    HopfAlgebra.antipode ℤ (toMA a) = toMA (ginv a) := by
  rw [toMA_eq_sum, toMA_eq_sum, map_sum]
  simp only [MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id, LinearMap.id_apply,
    ginv]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => by simp)

/-- `SidDelta` is the map `m ∘ (S ⊗ id) ∘ Δ` of the Hopf algebra `MonoidAlgebra ℤ G`. -/
theorem mulAntipodeComul_toMA (a : G → ℤ) :
    LinearMap.mul' ℤ (MonoidAlgebra ℤ G)
      ((HopfAlgebra.antipode ℤ).rTensor _ (Coalgebra.comul (toMA a))) =
      toMA (SidDelta a) := by
  refine (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℤ) (toMA a)).trans ?_
  erw [counit_toMA]
  ext g
  rw [toMA_apply, antipode_axiom]
  simp [MonoidAlgebra.intCast_def, Finsupp.single_apply]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : antipode_axiom (mathlib route).
The Rocq antipode identity as the image of `HopfAlgebra.mul_antipode_rTensor_comul_apply`. -/
theorem antipode_axiom_via_mathlib (a : G → ℤ) :
    toMA (SidDelta a) = algebraMap ℤ (MonoidAlgebra ℤ G) (Coalgebra.counit (toMA a)) := by
  rw [← mulAntipodeComul_toMA]
  exact HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℤ) (toMA a)

end GroupPart

/-! ## Non-vacuity: `ℤ/2ℤ` as `(Bool, xor, false)` -/

/-- The Rocq witness: `Bool` under `xor` is a commutative group with identity `false`
and every element its own inverse. -/
@[reducible] def boolXor : CommGroup Bool where
  mul := xor
  one := false
  inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : z2_elts (an enumeration of `Bool`). -/
def z2_elts : List Bool := [false, true]

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : z2_eqb_spec. -/
theorem z2_eqb_spec (x y : Bool) : (x == y) = true ↔ x = y := by simp

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : z2_nodup. -/
theorem z2_nodup : z2_elts.Nodup := by decide

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : z2_all. -/
theorem z2_all (x : Bool) : x ∈ z2_elts := by cases x <;> decide

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : z2_assoc. -/
theorem z2_assoc (x y z : Bool) : xor (xor x y) z = xor x (xor y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : z2_comm. -/
theorem z2_comm (x y : Bool) : xor x y = xor y x := by cases x <;> cases y <;> rfl

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : z2_id_l. -/
theorem z2_id_l (x : Bool) : xor false x = x := by cases x <;> rfl

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : z2_inv_l. -/
theorem z2_inv_l (x : Bool) : xor x x = false := by cases x <;> rfl

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : z2_associative. -/
theorem z2_associative (a b c : Bool → ℤ) (g : Bool) :
    letI := boolXor
    gconv (gconv a b) c g = gconv a (gconv b c) g := by
  letI := boolXor; exact gconv_assoc a b c g

/-- ORACLE: spectral-theory/HopfGroupAlgebraGen.v : z2_unit. -/
theorem z2_unit (a : Bool → ℤ) (g : Bool) :
    letI := boolXor
    gconv gunit a g = a g := by
  letI := boolXor; exact gconv_unit_l a g

/-- The witness group really has `xor` as product and `false` as unit. -/
theorem boolXor_mul (x y : Bool) : (letI := boolXor; x * y) = xor x y := rfl
theorem boolXor_one : (letI := boolXor; (1 : Bool)) = false := rfl

end TDLean.Spectral.HopfGroupAlgebraGen
