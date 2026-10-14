/-
  TDLean.Spectral.SpectralAlgebra

  ORACLE: spectral-theory/SpectralAlgebra.v

  What is transcribed. Rational vectors `RVec` (a dimension and a function `ℕ → ℚ`), dot
  product, a "HomAlgebra" (dimension, rank, basis vectors — with NO orthonormality
  requirement), `explained_fraction A v = |proj v|² / |v|²` (or `1` if `|v|² < 10⁻⁶`),
  `in_span A ε v := explained_fraction A v ≥ 1 − ε`, and an abstract transform layer.

  Results (Coq: `half_pos`, `half_le1`, `ReflexiveSpansAll_false`,
  `algebra_kernel_in_domain_vacuous`, `compose_in_span`):
    * `ReflexiveSpansAll_false`: the former axiom "rank = dim ⇒ every vector is in span" is
      false (zero basis vector). Ported with the Coq counterexample.
    * `algebra_kernel_in_domain_vacuous`: `¬P ∧ P → False`.
    * `compose_in_span`: under the section hypotheses `compose_residual_additive` and
      `span_closed_under_addition : SpanClosedUnderAddition`, composition stays in span.

  NEW FINDING. `SpanClosedUnderAddition` — which the Coq file keeps as an unproved section
  hypothesis of `compose_in_span` — is FALSE: `SpanClosedUnderAddition_false`, even for a
  genuinely orthonormal basis (`e₁` in ℚ², `ε = 1/2`, `v₁ = (1,1)`, `v₂ = (−1,1)`: each has
  explained fraction `1/2`, their sum `(0,2)` has `0`). Consequently `compose_in_span` is
  VACUOUS: its hypothesis can never be supplied (`compose_in_span_vacuous`). The comment in
  Coq already warned the property "is NOT the triviality the comment suggests"; it is in
  fact refutable.

  Honest version. With exact span membership (a `Submodule ℚ`) instead of a ratio
  threshold, closure is `Submodule.add_mem`, and `compose_in_span_exact` holds with only the
  additivity hypothesis.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Module.Pi

namespace TDLean.Spectral.SpectralAlgebra

/-- A rational vector: a dimension and coordinates. -/
structure RVec where
  rv_dim : ℕ
  rv_get : ℕ → ℚ

def rv_zero (d : ℕ) : RVec := ⟨d, fun _ => 0⟩
def rv_add (v1 v2 : RVec) : RVec := ⟨v1.rv_dim, fun i => v1.rv_get i + v2.rv_get i⟩

/-- `Σ_{m<n} f m`, the Coq local `sum_to`. -/
def sumTo (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => f m + sumTo f m

def rv_dot (v1 v2 : RVec) : ℚ := sumTo (fun m => v1.rv_get m * v2.rv_get m) v1.rv_dim
def rv_norm_sq (v : RVec) : ℚ := rv_dot v v
def rv_scale (c : ℚ) (v : RVec) : RVec := ⟨v.rv_dim, fun i => c * v.rv_get i⟩

structure Epsilon where
  eps_val : ℚ
  eps_pos : 0 < eps_val
  eps_le1 : eps_val ≤ 1

structure HomAlgebra where
  ha_dim : ℕ
  ha_rank : ℕ
  ha_basis : ℕ → RVec

def project_coeff (A : HomAlgebra) (v : RVec) (i : ℕ) : ℚ := rv_dot v (A.ha_basis i)

def projection_norm_sq (A : HomAlgebra) (v : RVec) : ℚ :=
  sumTo (fun m => project_coeff A v m * project_coeff A v m) A.ha_rank

def explained_fraction (A : HomAlgebra) (v : RVec) : ℚ :=
  if rv_norm_sq v < 1 / 1000000 then 1 else projection_norm_sq A v / rv_norm_sq v

def in_span (A : HomAlgebra) (eps : Epsilon) (v : RVec) : Prop :=
  1 - eps.eps_val ≤ explained_fraction A v

def algebra_reflexive (A : HomAlgebra) : Prop := A.ha_rank = A.ha_dim

/-- The former axiom (refuted). -/
def ReflexiveSpansAll : Prop :=
  ∀ (A : HomAlgebra) (eps : Epsilon) (v : RVec),
    algebra_reflexive A → v.rv_dim = A.ha_dim → in_span A eps v

/-- ORACLE: spectral-theory/SpectralAlgebra.v : half_pos. -/
theorem half_pos : (0 : ℚ) < 1 / 2 := by norm_num

/-- ORACLE: spectral-theory/SpectralAlgebra.v : half_le1. -/
theorem half_le1 : (1 : ℚ) / 2 ≤ 1 := by norm_num

def epsHalf : Epsilon := ⟨1 / 2, half_pos, half_le1⟩

/-- ORACLE: spectral-theory/SpectralAlgebra.v : ReflexiveSpansAll_false.
  A rank-1, dimension-1 algebra whose basis vector is `0` explains nothing. -/
theorem ReflexiveSpansAll_false : ¬ ReflexiveSpansAll := by
  intro H
  have h := H ⟨1, 1, fun _ => ⟨1, fun _ => 0⟩⟩ epsHalf ⟨1, fun _ => 1⟩ rfl rfl
  norm_num [in_span, explained_fraction, rv_norm_sq, rv_dot, projection_norm_sq,
    project_coeff, sumTo, epsHalf] at h

/-- Unproved Coq section hypothesis of `compose_in_span`. -/
def SpanClosedUnderAddition : Prop :=
  ∀ (A : HomAlgebra) (eps : Epsilon) (v1 v2 : RVec),
    in_span A eps v1 → in_span A eps v2 → in_span A eps (rv_add v1 v2)

/-- The orthonormal basis `{e₁}` of a line in ℚ². -/
def lineAlg : HomAlgebra := ⟨2, 1, fun _ => ⟨2, fun i => if i = 0 then 1 else 0⟩⟩

/-- NEW: `SpanClosedUnderAddition` is FALSE, even for an orthonormal basis:
  `(1,1)` and `(−1,1)` are each explained to `1/2`, their sum `(0,2)` to `0`. -/
theorem SpanClosedUnderAddition_false : ¬ SpanClosedUnderAddition := by
  intro H
  have h := H lineAlg epsHalf ⟨2, fun _ => 1⟩ ⟨2, fun i => if i = 0 then -1 else 1⟩
    (by norm_num [in_span, explained_fraction, rv_norm_sq, rv_dot, projection_norm_sq,
      project_coeff, sumTo, epsHalf, lineAlg])
    (by norm_num [in_span, explained_fraction, rv_norm_sq, rv_dot, projection_norm_sq,
      project_coeff, sumTo, epsHalf, lineAlg])
  norm_num [in_span, explained_fraction, rv_norm_sq, rv_dot, projection_norm_sq,
    project_coeff, sumTo, epsHalf, lineAlg, rv_add] at h

section TransformLayer

variable {Transform : Type*} (residual : Transform → RVec)
  (compose : Transform → Transform → Transform)

def algebra_domain (A : HomAlgebra) (eps : Epsilon) (t : Transform) : Prop :=
  in_span A eps (residual t)

def algebra_kernel (A : HomAlgebra) (eps : Epsilon) (t : Transform) : Prop :=
  ¬ in_span A eps (residual t)

/-- ORACLE: spectral-theory/SpectralAlgebra.v : algebra_kernel_in_domain_vacuous.
  `¬P → P → False`; true by definition. -/
theorem algebra_kernel_in_domain_vacuous (A : HomAlgebra) (eps : Epsilon) (t : Transform)
    (hk : algebra_kernel residual A eps t) (hd : algebra_domain residual A eps t) : False :=
  hk hd

/-- ORACLE: spectral-theory/SpectralAlgebra.v : compose_in_span.
  Faithful transcription, Coq section hypotheses as arguments. VACUOUS: the hypothesis
  `SpanClosedUnderAddition` is false (`SpanClosedUnderAddition_false`). -/
theorem compose_in_span
    (compose_residual_additive :
      ∀ t1 t2, residual (compose t1 t2) = rv_add (residual t1) (residual t2))
    (span_closed_under_addition : SpanClosedUnderAddition)
    (A : HomAlgebra) (eps : Epsilon) (t1 t2 : Transform)
    (h1 : in_span A eps (residual t1)) (h2 : in_span A eps (residual t2)) :
    in_span A eps (residual (compose t1 t2)) := by
  rw [compose_residual_additive]
  exact span_closed_under_addition A eps _ _ h1 h2

/-- `compose_in_span` can never be applied: its hypothesis is refutable. -/
theorem compose_in_span_vacuous : ¬ SpanClosedUnderAddition := SpanClosedUnderAddition_false

/-- Honest version: with exact membership in a subspace `S ≤ (ℕ → ℚ)` (rather than a ratio
  threshold), additivity alone gives closure under composition. -/
theorem compose_in_span_exact (S : Submodule ℚ (ℕ → ℚ))
    (compose_residual_additive :
      ∀ t1 t2, residual (compose t1 t2) = rv_add (residual t1) (residual t2))
    (t1 t2 : Transform) (h1 : (residual t1).rv_get ∈ S) (h2 : (residual t2).rv_get ∈ S) :
    (residual (compose t1 t2)).rv_get ∈ S := by
  rw [compose_residual_additive]
  exact S.add_mem h1 h2

end TransformLayer

end TDLean.Spectral.SpectralAlgebra
