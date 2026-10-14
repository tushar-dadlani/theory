/-
  TDLean.Spectral.AdjProduct

  ORACLE: spectral-theory/AdjProduct.v

  WHAT IS PROVED. With `Adj G = WithZero G` (as in `MonoidAlgebraZero`; `aop` is the `WithZero`
  multiplication induced by an arbitrary `Mul G`), the product `Adj G × Adj H` (componentwise
  `pop`, identity `pe = (↑eG, ↑eH)`) is not isomorphic, as a monoid, to `Adj K` for any `K`
  with right inverses (`k * invK k = eK`), provided `H` is nonempty:
  * `aopK_unit`: every `↑k` has a right inverse `↑(invK k)` in `Adj K`;
  * `adjK_nonunit_is_zero`: the only element of `Adj K` without a right inverse is `0`;
  * `prod_zz_nonunit`, `prod_zh_nonunit`: `(0, 0)` and `(0, ↑h)` have no right inverse;
  * `adj_not_closed_under_product`: no `f`, `g` with `g ∘ f = id`, `g` multiplicative and
    `g ↑eK = pe`.

  MATHLIB IDENTIFICATION. For monoids `G`, `H` (with `H` nonempty) and a group `K`:
  `IsEmpty (WithZero G × WithZero H ≃* WithZero K)` (`adj_prod_mulEquiv_isEmpty`), derived from
  `adj_not_closed_under_product` with `f = e`, `g = e.symm`. The non-unit count behind it, in
  mathlib's words: `IsUnit x ↔ x ≠ 0` in `WithZero K` (`isUnit_iff_ne_zero`, `K` a group)
  (`adjK_isUnit_iff`), while `(0, ↑h)` and `(0, 0)` are distinct non-units of the product.

  FINDINGS. True and faithfully stated; the hypotheses on `(f, g)` are weaker than an
  isomorphism (`f` need not be a homomorphism). The variable `h : H` is essential and is the
  only place `H`'s nonemptiness enters: for `H` empty, `Adj H` is the one-point monoid and
  `Adj G × Adj H ≃* Adj G` (`adj_prod_empty`), so the statement fails without it. Nothing
  about the operations `gopG`, `gopH` is used. Lean: `[propext, Classical.choice, Quot.sound]`
  at most.
-/
import TDLean.Spectral.MonoidAlgebraZero
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Group.Prod

namespace TDLean.Spectral.AdjProduct

section AdjProduct

variable {G H K : Type*} [Mul G] [Mul H] [Mul K]
variable (eG : G) (eH : H) (h : H)
variable (eK : K) (invK : K → K) (gopK_inv_r : ∀ k, k * invK k = eK)

/-- Rocq `pop`: the componentwise product on `Adj G × Adj H`. -/
def pop (p q : WithZero G × WithZero H) : WithZero G × WithZero H := (p.1 * q.1, p.2 * q.2)

/-- Rocq `pe`. -/
def pe : WithZero G × WithZero H := ((eG : WithZero G), (eH : WithZero H))

theorem pop_eq_mul (p q : WithZero G × WithZero H) : pop p q = p * q := rfl

include gopK_inv_r in
/-- ORACLE: spectral-theory/AdjProduct.v : aopK_unit. -/
theorem aopK_unit (k : K) : (k : WithZero K) * (invK k : WithZero K) = (eK : WithZero K) := by
  rw [← WithZero.coe_mul, gopK_inv_r]

include gopK_inv_r in
/-- ORACLE: spectral-theory/AdjProduct.v : adjK_nonunit_is_zero. -/
theorem adjK_nonunit_is_zero (z : WithZero K) (hnu : ¬ ∃ w, z * w = (eK : WithZero K)) :
    z = 0 := by
  induction z using WithZero.recZeroCoe with
  | zero => rfl
  | coe k => exact (hnu ⟨_, aopK_unit eK invK gopK_inv_r k⟩).elim

/-- ORACLE: spectral-theory/AdjProduct.v : prod_zz_nonunit. -/
theorem prod_zz_nonunit : ¬ ∃ w, pop ((0 : WithZero G), (0 : WithZero H)) w = pe eG eH := by
  rintro ⟨w, hw⟩
  have := congrArg Prod.fst hw
  simp [pop, pe] at this

/-- ORACLE: spectral-theory/AdjProduct.v : prod_zh_nonunit. -/
theorem prod_zh_nonunit : ¬ ∃ w, pop ((0 : WithZero G), (h : WithZero H)) w = pe eG eH := by
  rintro ⟨w, hw⟩
  have := congrArg Prod.fst hw
  simp [pop, pe] at this

include h gopK_inv_r in
/-- ORACLE: spectral-theory/AdjProduct.v : adj_not_closed_under_product.
No `f : Adj G × Adj H → Adj K`, `g` back with `g ∘ f = id`, `g` multiplicative, `g ↑eK = pe`
(given an element `h : H`). -/
theorem adj_not_closed_under_product
    (f : WithZero G × WithZero H → WithZero K) (g : WithZero K → WithZero G × WithZero H)
    (gf : ∀ x, g (f x) = x) (ghom : ∀ a b, g (a * b) = pop (g a) (g b))
    (g_ae : g (eK : WithZero K) = pe eG eH) : False := by
  have key : ∀ x, (¬ ∃ w, pop x w = pe eG eH) → f x = 0 := fun x hx =>
    adjK_nonunit_is_zero eK invK gopK_inv_r _ fun ⟨u, hu⟩ =>
      hx ⟨g u, by rw [← gf x, ← ghom, hu, g_ae]⟩
  have hzh := key _ (prod_zh_nonunit eG eH h)
  have hzz := key _ (prod_zz_nonunit eG eH)
  have heq := congrArg g (hzh.trans hzz.symm)
  rw [gf, gf] at heq
  simp at heq

end AdjProduct

/-! ## mathlib: `WithZero G × WithZero H` is never `WithZero K` for a group `K` -/

/-- In `WithZero K` (`K` a group) the units are exactly the nonzero elements. -/
theorem adjK_isUnit_iff {K : Type*} [Group K] (z : WithZero K) : IsUnit z ↔ z ≠ 0 :=
  isUnit_iff_ne_zero

/-- `adj_not_closed_under_product` for monoid isomorphisms. -/
theorem adj_prod_mulEquiv_isEmpty {G H K : Type*} [MulOneClass G] [MulOneClass H] [Group K]
    [Nonempty H] : IsEmpty (WithZero G × WithZero H ≃* WithZero K) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨h⟩ := ‹Nonempty H›
  refine adj_not_closed_under_product (1 : G) (1 : H) h (1 : K) (·⁻¹) mul_inv_cancel
    e e.symm e.symm_apply_apply (fun a b => map_mul e.symm a b) ?_
  rw [WithZero.coe_one, map_one]
  rfl

/-- The hypothesis `h : H` is needed: for empty `H`, `Adj G × Adj H ≃* Adj G`. -/
def adj_prod_empty (G H : Type*) [Mul G] [Mul H] [IsEmpty H] :
    WithZero G × WithZero H ≃* WithZero G where
  toFun p := p.1
  invFun x := (x, 0)
  left_inv p := by
    have : p.2 = 0 := by
      induction p.2 using WithZero.recZeroCoe with
      | zero => rfl
      | coe k => exact isEmptyElim k
    ext <;> simp [this]
  right_inv _ := rfl
  map_mul' _ _ := rfl

end TDLean.Spectral.AdjProduct
