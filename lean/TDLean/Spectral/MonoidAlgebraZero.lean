/-
  TDLean.Spectral.MonoidAlgebraZero

  ORACLE: spectral-theory/MonoidAlgebraZero.v

  WHAT IS PROVED. Rocq's zero-adjunction `Adj G = AZero | AElt g` is mathlib's `WithZero G`
  (`AZero = 0`, `AElt g = ↑g`, `aop = *`, `ae = ↑1`). All sixteen Rocq results:
  * Section 1 (`G` a finite commutative monoid): decidable equality (`aAeq_spec`); the
    enumeration `aelts = 0 :: map coe gelts` is duplicate-free and complete, of length
    `|G| + 1` (`aelts_nodup`, `aelts_all`, `adj_card`; `adj_card_fintype` for `Fintype.card`);
    `aop` is associative, commutative, with left identity `ae`; and `adj_no_inverse`: no map
    `inv` has `inv x * x = ae` for all `x` (the zero has no inverse).
  * Section 2 (`G` with an arbitrary binary operation, as in Rocq's second section): with the
    convolution `conv a b g = Σ_{x,y} [x y = g] a x b y` on `WithZero G → ℤ`,
    `δ₀` absorbs (`gconv_zero_absorb : x ⋆ δ₀ = ε(x) δ₀`), the sum over `WithZero G` splits
    (`bigsum_adj_split`), lifts of `G`-functions multiply as in `ℤ[G]` with zero
    `0`-coefficient (`gconv_adj_elt`, `gconv_adj_zero_coeff`), and the full product law
    `(x, s)(y, t) = (x ⋆ y, ε(x) t + ε(y) s + s t)` (`gconv_adj_elt_full`,
    `gconv_adj_zero_full`).

  MATHLIB IDENTIFICATION. `Adj G = WithZero G` with its `CommMonoidWithZero` structure
  (`aop_assoc` … are `mul_assoc`, `mul_comm`, `one_mul`); `adj_no_inverse` is
  `not_isUnit_zero`-style; `conv` is `HopfGroupAlgebraGen.gconv` for a commutative monoid
  (`conv_eq_gconv`), i.e. the product of `MonoidAlgebra ℤ (WithZero G)`. The lift `alift` is
  `MonoidAlgebra.mapDomain` along `WithZero.coeMonoidHom` (`toMA_alift`), so
  `gconv_adj_elt` + `gconv_adj_zero_coeff` together are the multiplicativity of mathlib's
  `MonoidAlgebra.mapDomainRingHom ℤ WithZero.coeMonoidHom` (`alift_conv_via_mathlib`).

  FINDINGS. All sixteen true as stated; none vacuous. The second section uses no monoid
  axioms on `G` at all (the Lean port keeps only `[Mul G]` there). Lean: `[propext,
  Classical.choice, Quot.sound]` (list lemmas may use fewer).
-/
import TDLean.Spectral.HopfGroupAlgebraGen
import TDLean.MonoidAlgebra.ZMod.PrimeIsWithZero
import Mathlib.Algebra.MonoidAlgebra.MapDomain

namespace TDLean.Spectral.MonoidAlgebraZero

open Finset

set_option linter.unusedSectionVars false
-- Section hypotheses mirror the Rocq sections uniformly.
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## Section 1: `Adj G = WithZero G` is a commutative monoid with `|G| + 1` elements -/

section ZeroAdjunction

variable {G : Type*} [CommMonoid G]

/-- Rocq `ae`: the identity `AElt geG`. -/
abbrev ae : WithZero G := ((1 : G) : WithZero G)

/-- Rocq `aelts`: `AZero :: map AElt gelts`. -/
def aelts (gelts : List G) : List (WithZero G) := 0 :: gelts.map (↑)

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : aAeq_spec. Decidable equality on `Adj G`. -/
theorem aAeq_spec [DecidableEq G] (x y : WithZero G) : decide (x = y) = true ↔ x = y :=
  decide_eq_true_iff

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : aelts_nodup. -/
theorem aelts_nodup (gelts : List G) (h : gelts.Nodup) : (aelts gelts).Nodup := by
  refine List.nodup_cons.2 ⟨by simp, ?_⟩
  exact h.map WithZero.coe_injective

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : aelts_all. -/
theorem aelts_all (gelts : List G) (h : ∀ x, x ∈ gelts) (x : WithZero G) : x ∈ aelts gelts := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [aelts]
  | coe g => simp [aelts, h g]

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : aop_assoc. -/
theorem aop_assoc (x y z : WithZero G) : x * y * z = x * (y * z) := mul_assoc x y z

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : aop_comm. -/
theorem aop_comm (x y : WithZero G) : x * y = y * x := mul_comm x y

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : aop_id_l. -/
theorem aop_id_l (x : WithZero G) : ae * x = x := by rw [ae, WithZero.coe_one, one_mul]

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : adj_card. `|Adj G| = |G| + 1`. -/
theorem adj_card (gelts : List G) : (aelts gelts).length = gelts.length + 1 := by
  simp [aelts]

/-- `adj_card` for the `Fintype` cardinality. -/
theorem adj_card_fintype [Fintype G] : Fintype.card (WithZero G) = Fintype.card G + 1 :=
  TDLean.MonoidAlgebra.card_withZero

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : adj_no_inverse. `Adj G` is not a group:
no `inv` satisfies `inv x * x = ae` for every `x` (fails at `x = 0`). -/
theorem adj_no_inverse : ¬ ∃ inv : WithZero G → WithZero G, ∀ x, inv x * x = ae := by
  rintro ⟨inv, h⟩
  have := h 0
  rw [mul_zero] at this
  exact WithZero.coe_ne_zero this.symm

/-- In mathlib's words: the adjoined zero is not a unit. -/
theorem zero_not_isUnit : ¬ IsUnit (0 : WithZero G) := not_isUnit_zero

end ZeroAdjunction

/-! ## Section 2: absorption and the semidirect product law -/

section AdjAbsorption

variable {G : Type*} [Mul G] [Fintype G] [DecidableEq G]

/-- Convolution on `M → ℤ` for any finite magma (Rocq `gconv` with an arbitrary `op`). -/
def conv {M : Type*} [Mul M] [Fintype M] [DecidableEq M] (a b : M → ℤ) (g : M) : ℤ :=
  ∑ x, ∑ y, if x * y = g then a x * b y else 0

/-- For a commutative monoid, `conv` is `HopfGroupAlgebraGen.gconv`. -/
theorem conv_eq_gconv {M : Type*} [CommMonoid M] [Fintype M] [DecidableEq M] (a b : M → ℤ) :
    conv a b = TDLean.Spectral.HopfGroupAlgebraGen.gconv a b := rfl

/-- Rocq `delta AZero`. -/
def delta0 : WithZero G → ℤ := fun k => if 0 = k then 1 else 0

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : aop_zero_r. -/
theorem aop_zero_r (i : WithZero G) : i * 0 = 0 := mul_zero i

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : bigsum_adj_split. -/
theorem bigsum_adj_split (phi : WithZero G → ℤ) :
    ∑ x, phi x = phi 0 + ∑ g : G, phi g :=
  Fintype.sum_option phi

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : gconv_zero_absorb.
`x ⋆ δ₀ = (Σ x) · δ₀`. -/
theorem gconv_zero_absorb (x : WithZero G → ℤ) (g : WithZero G) :
    conv x delta0 g = (∑ i, x i) * delta0 g := by
  simp only [conv, delta0, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bigsum_adj_split]
  simp [mul_zero, WithZero.coe_ne_zero.symm, eq_comm]

/-- Rocq `alift`: extend a `G`-function by `0` at the adjoined zero. -/
def alift (a : G → ℤ) : WithZero G → ℤ := WithZero.recZeroCoe 0 a

@[simp] theorem alift_zero (a : G → ℤ) : alift a 0 = 0 := rfl
@[simp] theorem alift_coe (a : G → ℤ) (g : G) : alift a g = a g := rfl

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : fold_map_AElt. -/
theorem fold_map_AElt (phi : WithZero G → ℤ) (l : List G) :
    (l.map (↑)).foldr (fun k acc => phi k + acc) 0 = l.foldr (fun k acc => phi ↑k + acc) 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : gconv_adj_zero_coeff. -/
theorem gconv_adj_zero_coeff (a b : G → ℤ) : conv (alift a) (alift b) 0 = 0 := by
  simp only [conv]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  induction i using WithZero.recZeroCoe <;> induction j using WithZero.recZeroCoe <;>
    simp [← WithZero.coe_mul]

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : gconv_adj_elt_full. The `AElt`-coefficient
of any product is the `G`-convolution of the `AElt`-parts. -/
theorem gconv_adj_elt_full (f g : WithZero G → ℤ) (h : G) :
    conv f g h = conv (fun k : G => f k) (fun k : G => g k) h := by
  simp only [conv]
  rw [bigsum_adj_split]
  simp only [zero_mul, WithZero.zero_ne_coe, if_false, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bigsum_adj_split]
  simp [← WithZero.coe_mul, WithZero.coe_inj]

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : gconv_adj_elt. On `AElt`, the convolution of
lifts is the `G`-convolution. -/
theorem gconv_adj_elt (a b : G → ℤ) (h : G) : conv (alift a) (alift b) h = conv a b h := by
  rw [gconv_adj_elt_full]; rfl

/-- ORACLE: spectral-theory/MonoidAlgebraZero.v : gconv_adj_zero_full. The `AZero`-coefficient:
`ε(x) t + ε(y) s + s t`. -/
theorem gconv_adj_zero_full (f g : WithZero G → ℤ) :
    conv f g 0 = (∑ k : G, f k) * g 0 + (∑ k : G, g k) * f 0 + f 0 * g 0 := by
  simp only [conv]
  rw [bigsum_adj_split, bigsum_adj_split]
  have hp : ∀ p : G, (∑ y : WithZero G, if (p : WithZero G) * y = 0 then f p * g y else 0)
      = f p * g 0 := fun p => by
    rw [bigsum_adj_split]; simp [← WithZero.coe_mul]
  simp only [hp, zero_mul, if_true, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-! ### The bridge to `MonoidAlgebra` -/

open TDLean.Spectral.HopfGroupAlgebraGen in
/-- `alift` is `MonoidAlgebra.mapDomain` along `G → WithZero G`. -/
theorem toMA_alift {M : Type*} [CommMonoid M] [Fintype M] [DecidableEq M] (a : M → ℤ) :
    toMA (alift a) = MonoidAlgebra.mapDomain ((↑) : M → WithZero M) (toMA a) := by
  ext x
  induction x using WithZero.recZeroCoe with
  | zero =>
    rw [toMA_apply, alift_zero, MonoidAlgebra.mapDomain,
      Finsupp.mapDomain_notin_range]
    simp [WithZero.coe_ne_zero]
  | coe g =>
    rw [toMA_apply, alift_coe, MonoidAlgebra.mapDomain,
      Finsupp.mapDomain_apply WithZero.coe_injective, toMA_apply]

open TDLean.Spectral.HopfGroupAlgebraGen in
/-- `gconv_adj_elt` and `gconv_adj_zero_coeff` together: lifting is multiplicative, i.e. it is
mathlib's ring homomorphism `mapDomainRingHom ℤ WithZero.coeMonoidHom`. -/
theorem alift_conv_via_mathlib {M : Type*} [CommMonoid M] [Fintype M] [DecidableEq M]
    (a b : M → ℤ) :
    toMA (conv (alift a) (alift b)) =
      MonoidAlgebra.mapDomainRingHom ℤ WithZero.coeMonoidHom (toMA a * toMA b) := by
  rw [conv_eq_gconv, toMA_gconv, map_mul, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomainRingHom_apply, toMA_alift, toMA_alift]
  rfl

end AdjAbsorption

end TDLean.Spectral.MonoidAlgebraZero
