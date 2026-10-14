/-
  TDLean.Spectral.HopfGrouplike

  ORACLE: spectral-theory/HopfGrouplike.v

  WHAT IS PROVED. The multiplicative bialgebra on `ℤ[X]` (coefficient lists
  `IntPoly.poly`, tensors `HopfPoly.tensor` read through the bivariate evaluation `beval`):
  the coproduct `Deltam p = p(X·Y)` (`beval_Deltam`), which is multiplicative and unital
  (`Deltam_mult`, `Deltam_unit`), coassociative (`coassocm`), cocommutative
  (`Deltam_cocomm`), with counit `p ↦ p(1)` (`counitm_left`, `counitm_right`); group-like
  elements `grouplike a := (∀ x y, Δ×a (x,y) = a(x)·a(y)) ∧ a(1) = 1`: every monomial `Xᵏ`
  is group-like (`grouplike_monom`, `X_grouplike`), and group-likes contain `1` and are
  closed under products (`grouplike_one`, `grouplike_mul`). All 11 results ported.

  MATHLIB IDENTIFICATIONS.
  * `toPoly2_Deltam : toPoly2 (Deltam p) = DeltamHom (toPoly p)` with
    `DeltamHom = aeval (X · C X) : ℤ[X] →ₐ[ℤ] ℤ[X][X]` (`HopfPoly.toPoly2` conventions); in
    the genuine tensor square (`polyEquivTensor`) `Δ×X = X ⊗ X` (`polyEquivTensor_Deltam_X`).
  * The multiplicative bialgebra is mathlib's coalgebra on the monoid algebra
    `AddMonoidAlgebra ℤ ℕ ≅ ℤ[X]` (`AddMonoidAlgebra.instCoalgebra`, `Δ(single k c) =
    single k c ⊗ single k 1`). `grouplike_iff_isGroupLikeElem : grouplike a ↔
    IsGroupLikeElem ℤ (toPoly a).toFinsupp` — the Rocq predicate (tested only at integer
    points) is exactly mathlib's group-like predicate (through `Bev_comul`, `counit_eq_evL`:
    mathlib's `comul`/`counit` evaluate to `f(x·y)` and `f(1)`).
  * The honest classification, which Rocq does not state: `grouplike_iff_monomial :
    grouplike a ↔ ∃ k, toPoly a = X ^ k` — the monomials are all the group-likes.

  FINDINGS. All statements true and correctly stated; nothing vacuous. Rocq proves only
  that monomials are group-like (and closure); the converse is `grouplike_iff_monomial`
  (from `p(xy) = p(x)p(y)` on ℤ², comparing coefficients). Axioms: L1 (`beval_Deltam`
  uses only `propext`).
-/
import TDLean.Spectral.IntPoly
import TDLean.Spectral.HopfPoly
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace TDLean.Spectral.HopfGrouplike

open TDLean.Spectral.IntPoly TDLean.Spectral.HopfPoly TensorProduct

/-- ORACLE (definition): spectral-theory/HopfGrouplike.v : Deltam.
`Δ×(c :: p) = c ⊗ 1 + (X ⊗ Y) · Δ×(p)`. -/
def Deltam : poly → tensor
  | [] => []
  | c :: p => badd (bconst c) (bshiftX (bshiftY (Deltam p)))

/-- ORACLE: spectral-theory/HopfGrouplike.v : beval_Deltam. `Δ× p` evaluates to `p(x·y)`. -/
theorem beval_Deltam (p : poly) (x y : ℤ) : beval (Deltam p) x y = eval p (x * y) := by
  induction p with
  | nil => simp [beval, Deltam, IntPoly.eval]
  | cons c p ih =>
    rw [Deltam, beval_badd, beval_bconst, beval_bshiftX, beval_bshiftY, ih, IntPoly.eval]
    ring

/-- ORACLE: spectral-theory/HopfGrouplike.v : Deltam_mult. -/
theorem Deltam_mult (p q : poly) (x y : ℤ) :
    beval (Deltam (pmul p q)) x y = beval (Deltam p) x y * beval (Deltam q) x y := by
  rw [beval_Deltam, beval_Deltam, beval_Deltam, eval_mul]

/-- ORACLE: spectral-theory/HopfGrouplike.v : Deltam_unit. -/
theorem Deltam_unit (x y : ℤ) : beval (Deltam (pconst 1)) x y = 1 := by
  rw [beval_Deltam, eval_const]

/-- ORACLE: spectral-theory/HopfGrouplike.v : coassocm. -/
theorem coassocm (p : poly) (x y z : ℤ) :
    beval (Deltam p) (x * y) z = beval (Deltam p) x (y * z) := by
  rw [beval_Deltam, beval_Deltam, mul_assoc]

/-- ORACLE: spectral-theory/HopfGrouplike.v : Deltam_cocomm. -/
theorem Deltam_cocomm (p : poly) (x y : ℤ) : beval (Deltam p) x y = beval (Deltam p) y x := by
  rw [beval_Deltam, beval_Deltam, mul_comm]

/-- ORACLE: spectral-theory/HopfGrouplike.v : counitm_left. -/
theorem counitm_left (p : poly) (y : ℤ) : beval (Deltam p) 1 y = eval p y := by
  rw [beval_Deltam, one_mul]

/-- ORACLE: spectral-theory/HopfGrouplike.v : counitm_right. -/
theorem counitm_right (p : poly) (x : ℤ) : beval (Deltam p) x 1 = eval p x := by
  rw [beval_Deltam, mul_one]

/-! ## Polynomial-level identification -/

open Polynomial

/-- The algebra map `p ↦ p(X ⊗ Y)`, with `HopfPoly.toPoly2`'s conventions. -/
noncomputable def DeltamHom : ℤ[X] →ₐ[ℤ] ℤ[X][X] := aeval (X * C X)

/-- `Deltam` is `DeltamHom` on the nose. -/
theorem toPoly2_Deltam (p : poly) : toPoly2 (Deltam p) = DeltamHom (toPoly p) := by
  induction p with
  | nil => simp [Deltam, toPoly2, toPoly]
  | cons c p ih =>
    rw [Deltam, toPoly2_badd, bshiftX, toPoly2, toPoly2_bshiftY, ih]
    simp [bconst, toPoly2, toPoly, DeltamHom]
    ring

/-- In the tensor square `ℤ[X] ⊗[ℤ] ℤ[X]`, `Δ× X = X ⊗ X`. -/
theorem polyEquivTensor_Deltam_X :
    polyEquivTensor ℤ ℤ[X] (toPoly2 (Deltam (pmonom 1))) = (X : ℤ[X]) ⊗ₜ[ℤ] (X : ℤ[X]) := by
  rw [toPoly2_Deltam, toPoly_pmonom, pow_one, DeltamHom, aeval_X, map_mul,
    polyEquivTensor_apply, polyEquivTensor_apply, eval₂_X, eval₂_C]
  change (1 : ℤ[X]) ⊗ₜ[ℤ] (X : ℤ[X]) * ((X : ℤ[X]) ⊗ₜ[ℤ] (1 : ℤ[X])) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-! ## Group-like elements -/

/-- ORACLE (definition): spectral-theory/HopfGrouplike.v : grouplike. -/
def grouplike (a : poly) : Prop :=
  (∀ x y, beval (Deltam a) x y = eval a x * eval a y) ∧ eval a 1 = 1

/-- ORACLE: spectral-theory/HopfGrouplike.v : grouplike_monom. -/
theorem grouplike_monom (k : ℕ) : grouplike (pmonom k) := by
  refine ⟨fun x y => ?_, ?_⟩
  · rw [beval_Deltam, eval_monom, eval_monom, eval_monom, mul_pow]
  · rw [eval_monom, one_pow]

/-- ORACLE: spectral-theory/HopfGrouplike.v : X_grouplike. -/
theorem X_grouplike : grouplike (pmonom 1) := grouplike_monom 1

/-- ORACLE: spectral-theory/HopfGrouplike.v : grouplike_mul. -/
theorem grouplike_mul (a b : poly) (ha : grouplike a) (hb : grouplike b) :
    grouplike (pmul a b) := by
  refine ⟨fun x y => ?_, ?_⟩
  · rw [Deltam_mult, ha.1, hb.1, eval_mul, eval_mul]; ring
  · rw [eval_mul, ha.2, hb.2, mul_one]

/-- ORACLE: spectral-theory/HopfGrouplike.v : grouplike_one. -/
theorem grouplike_one : grouplike (pconst 1) :=
  ⟨fun x y => by simp [Deltam_unit, eval_const], eval_const 1 1⟩

/-- `grouplike` in terms of `toPoly`. -/
theorem grouplike_iff_eval (a : poly) :
    grouplike a ↔
      (∀ x y : ℤ, (toPoly a).eval (x * y) = (toPoly a).eval x * (toPoly a).eval y) ∧
        (toPoly a).eval 1 = 1 := by
  simp only [grouplike, beval_Deltam, eval_eq_toPoly]

/-- The group-likes are exactly the monomials. -/
theorem grouplike_iff_monomial (a : poly) : grouplike a ↔ ∃ k : ℕ, toPoly a = X ^ k := by
  rw [grouplike_iff_eval]
  constructor
  · rintro ⟨hmul, h1⟩
    set P := toPoly a
    have hcomp : ∀ x : ℤ, P.comp (C x * X) = C (P.eval x) * P := fun x =>
      Polynomial.funext fun y => by simp [eval_comp, hmul]
    have hcoeff : ∀ (x : ℤ) (i : ℕ), x ^ i * P.coeff i = P.eval x * P.coeff i := fun x i => by
      have := congrArg (fun q => q.coeff i) (hcomp x)
      simp only [comp_C_mul_X_coeff, coeff_C_mul] at this
      rw [mul_comm]; exact this
    have hP : P ≠ 0 := fun h => by simp [h] at h1
    obtain ⟨i, hi⟩ : ∃ i, P.coeff i ≠ 0 := by
      by_contra h; push_neg at h; exact hP (Polynomial.ext h)
    refine ⟨i, Polynomial.funext fun x => ?_⟩
    rw [eval_pow, eval_X]
    exact (mul_right_cancel₀ hi (hcoeff x i)).symm
  · rintro ⟨k, hk⟩
    rw [hk]
    exact ⟨fun x y => by simp [mul_pow], by simp⟩

/-! ## mathlib's coalgebra on `AddMonoidAlgebra ℤ ℕ ≅ ℤ[X]` -/

/-- Evaluation at `x` on the monoid algebra `ℤ[ℕ]`. -/
noncomputable def evL (x : ℤ) : AddMonoidAlgebra ℤ ℕ →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun k : ℕ => x ^ k

theorem evL_single (x : ℤ) (k : ℕ) (c : ℤ) :
    evL x (AddMonoidAlgebra.single k c) = c * x ^ k := by
  simp only [evL, AddMonoidAlgebra.single]
  exact Finsupp.linearCombination_single ℤ _ _

theorem evL_toFinsupp (x : ℤ) (P : ℤ[X]) : evL x P.toFinsupp = P.eval x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [toFinsupp_add, map_add, hp, hq, Polynomial.eval_add]
  | monomial k c =>
    rw [toFinsupp_monomial, eval_monomial]
    exact evL_single x k c

/-- Bivariate evaluation on the tensor square. -/
noncomputable def Bev (x y : ℤ) : AddMonoidAlgebra ℤ ℕ ⊗[ℤ] AddMonoidAlgebra ℤ ℕ →ₗ[ℤ] ℤ :=
  TensorProduct.lift ((LinearMap.mul ℤ ℤ).compl₁₂ (evL x) (evL y))

theorem Bev_tmul (x y : ℤ) (f g : AddMonoidAlgebra ℤ ℕ) :
    Bev x y (f ⊗ₜ g) = evL x f * evL y g := by
  simp [Bev]

/-- mathlib's coproduct evaluates to `f(x·y)`: it is Rocq's `Δ×`. -/
theorem Bev_comul (x y : ℤ) (f : AddMonoidAlgebra ℤ ℕ) :
    Bev x y (Coalgebra.comul (R := ℤ) f) = evL (x * y) f := by
  have : (Bev x y) ∘ₗ (Coalgebra.comul (R := ℤ) (A := AddMonoidAlgebra ℤ ℕ)) = evL (x * y) := by
    refine Finsupp.lhom_ext fun k c => ?_
    change Bev x y (Coalgebra.comul (R := ℤ) (AddMonoidAlgebra.single k c)) =
      evL (x * y) (AddMonoidAlgebra.single k c)
    rw [AddMonoidAlgebra.comul_single, evL_single]
    simp [Bev, evL_single]
    ring
  exact LinearMap.congr_fun this f

/-- mathlib's counit is evaluation at `1`: it is Rocq's `ε`. -/
theorem counit_eq_evL (f : AddMonoidAlgebra ℤ ℕ) :
    Coalgebra.counit (R := ℤ) f = evL 1 f := by
  have : (Coalgebra.counit (R := ℤ) (A := AddMonoidAlgebra ℤ ℕ)) = evL 1 := by
    refine Finsupp.lhom_ext fun k c => ?_
    change Coalgebra.counit (R := ℤ) (AddMonoidAlgebra.single k c) =
      evL 1 (AddMonoidAlgebra.single k c)
    rw [AddMonoidAlgebra.counit_single, evL_single]
    simp
  exact LinearMap.congr_fun this f

theorem isGroupLikeElem_single (k : ℕ) :
    IsGroupLikeElem ℤ (AddMonoidAlgebra.single k (1 : ℤ)) := by
  rw [isGroupLikeElem_iff, AddMonoidAlgebra.comul_single, AddMonoidAlgebra.counit_single]
  refine ⟨by simp, ?_⟩
  simp

/-- The Rocq group-like predicate is mathlib's `IsGroupLikeElem` in `ℤ[ℕ] ≅ ℤ[X]`. -/
theorem grouplike_iff_isGroupLikeElem (a : poly) :
    grouplike a ↔ IsGroupLikeElem ℤ (toPoly a).toFinsupp := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (grouplike_iff_monomial a).1 h
    rw [hk, toFinsupp_X_pow]
    exact isGroupLikeElem_single k
  · intro h
    rw [isGroupLikeElem_iff] at h
    rw [grouplike_iff_eval]
    refine ⟨fun x y => ?_, ?_⟩
    · have := congrArg (Bev x y) h.2
      rwa [Bev_comul, Bev_tmul, evL_toFinsupp, evL_toFinsupp, evL_toFinsupp] at this
    · rw [← evL_toFinsupp, ← counit_eq_evL]; exact h.1

end TDLean.Spectral.HopfGrouplike
