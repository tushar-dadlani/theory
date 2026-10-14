/-
  TDLean.Spectral.FredholmDirac

  ORACLE: spectral-theory/FredholmDirac.v

  DEPENDENCY NOTE. Contrary to "Coq stdlib only", the Coq file `Require`s `IntervalEquiv`,
  `RInterval`, `GeometryInterval`, `CategoryInterval`, `VanishingPoint`. It uses exactly two
  objects from them, both from `number-systems/GeometryInterval.v`:
  `affine_interval x := 0 < x ∧ x ≤ 1` and `vanishing_point := 0`. They have no Lean port, so
  they are transcribed here verbatim.

  WHAT IS PROVED. With `dirac a f = f a` and the *pointwise* operator
  `fredholm λ k g f x = λ * k x * f x + g x` on `ℝ → ℝ`:
  * `dirac a` is additive and homogeneous; `meta_dirac = dirac 0`;
  * `fredholm_solution x = g x / (1 - λ k x)` is a fixed point when `1 - λ k x ≠ 0` for all `x`;
  * its value at `0` is `g 0 / (1 - λ k 0)`, i.e. `g 0` when `k 0 = 0`;
  * if `λ k 0 = 1` and `g 0 ≠ 0` there is no fixed point;
  * `|λ k x| < 1` on `(0,1]` excludes resonance (`λ k x = 1`) there;
  * the iterates `Tⁿ⁺¹ 0` take the value `g 0` at `0` when `k 0 = 0`.

  IDENTIFICATIONS WITH MATHLIB.
  * `dirac a` is the coordinate projection `LinearMap.proj a : (ℝ → ℝ) →ₗ[ℝ] ℝ`
    (`diracₗ`, `diracₗ_apply`), and also the ring hom `Pi.evalRingHom` (`diracRingHom`);
    `dirac_linear_add`/`dirac_linear_scale` are its `map_add`/`map_smul`.
  * `fredholm_iterate T f0 n = T^[n] f0` (`fredholm_iterate_eq_iterate`).
  * The fixed-point property is `Function.IsFixedPt` (`is_fixed_point_iff`).

  FINDINGS.
  * The "Fredholm operator" has no integral: it is pointwise multiplication by `λ k x` plus
    `g`, so the "Fredholm equation" decouples into one scalar linear equation per point and
    the "solution" is division. No Banach fixed-point theorem, compactness or Fredholm
    alternative is involved. Despite its name, `contractive_kernel` only gives
    `1 - λ k x ≠ 0` on `(0,1]`, which is all the Coq file uses it for.
  * Unused hypotheses: `meta_dirac_fredholm` does not need `∀ x, 1 - λ k x ≠ 0` (with
    `k 0 = 0` the denominator at `0` is `1`), `meta_dirac_fredholm_general` is `rfl` and its
    hypothesis is unused, and in `two_vanishing_points` the hypothesis `g x ≠ 0` in part 2 is
    unused (part 2 is `λ k x = 1 → 1 - λ k x = 0`). The Lean statements keep the hypotheses
    for faithfulness; the docstrings say which are unused.
  * `fredholm_recovers_vanishing_point` is `0 / 1 = 0`.
  * Added (honest content): uniqueness of the fixed point when `1 - λ k x ≠ 0` everywhere
    (`fredholm_fixed_point_unique`), and the exact solvability criterion at a resonant point
    (`fixed_point_exists_iff`).
-/
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Pi

namespace TDLean.Spectral.FredholmDirac

/-! ## Imported from `number-systems/GeometryInterval.v` -/

/-- ORACLE: number-systems/GeometryInterval.v : affine_interval (the interval `(0,1]`). -/
def affine_interval (x : ℝ) : Prop := 0 < x ∧ x ≤ 1

/-- ORACLE: number-systems/GeometryInterval.v : vanishing_point. -/
def vanishing_point : ℝ := 0

/-! ## Part 1: the Dirac functional -/

/-- ORACLE: spectral-theory/FredholmDirac.v : dirac. -/
def dirac (a : ℝ) (f : ℝ → ℝ) : ℝ := f a

/-- ORACLE: spectral-theory/FredholmDirac.v : dirac_linear_add. -/
theorem dirac_linear_add : ∀ a (f g : ℝ → ℝ),
    dirac a (fun x => f x + g x) = dirac a f + dirac a g := fun _ _ _ => rfl

/-- ORACLE: spectral-theory/FredholmDirac.v : dirac_linear_scale. -/
theorem dirac_linear_scale : ∀ a c (f : ℝ → ℝ),
    dirac a (fun x => c * f x) = c * dirac a f := fun _ _ _ => rfl

/-- `dirac a` as a bundled linear functional: mathlib's `LinearMap.proj a`. -/
def diracₗ (a : ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj a

theorem diracₗ_apply (a : ℝ) (f : ℝ → ℝ) : diracₗ a f = dirac a f := rfl

/-- `dirac a` is also a ring homomorphism (evaluation), mathlib's `Pi.evalRingHom`. -/
def diracRingHom (a : ℝ) : (ℝ → ℝ) →+* ℝ := Pi.evalRingHom (fun _ : ℝ => ℝ) a

theorem diracRingHom_apply (a : ℝ) (f : ℝ → ℝ) : diracRingHom a f = dirac a f := rfl

/-- ORACLE: spectral-theory/FredholmDirac.v : meta_dirac. -/
def meta_dirac (f : ℝ → ℝ) : ℝ := dirac vanishing_point f

/-- ORACLE: spectral-theory/FredholmDirac.v : meta_dirac_extracts. -/
theorem meta_dirac_extracts : ∀ f, meta_dirac f = f vanishing_point := fun _ => rfl

/-- ORACLE: spectral-theory/FredholmDirac.v : meta_dirac_id. -/
theorem meta_dirac_id : meta_dirac (fun x => x) = vanishing_point := rfl

/-! ## Part 2: the (pointwise) "Fredholm" operator -/

/-- ORACLE: spectral-theory/FredholmDirac.v : operator. -/
abbrev operator := (ℝ → ℝ) → (ℝ → ℝ)

/-- ORACLE: spectral-theory/FredholmDirac.v : fredholm.
Pointwise multiplication by `λ k x` plus `g`; there is no integral. -/
def fredholm (lambda : ℝ) (k g : ℝ → ℝ) : operator :=
  fun f x => lambda * k x * f x + g x

/-- ORACLE: spectral-theory/FredholmDirac.v : is_fixed_point. -/
def is_fixed_point (T : operator) (f : ℝ → ℝ) : Prop := ∀ x, T f x = f x

/-- `is_fixed_point` is mathlib's `Function.IsFixedPt`. -/
theorem is_fixed_point_iff (T : operator) (f : ℝ → ℝ) :
    is_fixed_point T f ↔ Function.IsFixedPt T f := by
  unfold is_fixed_point Function.IsFixedPt; exact funext_iff.symm

/-- ORACLE: spectral-theory/FredholmDirac.v : fredholm_solution. -/
noncomputable def fredholm_solution (lambda : ℝ) (k g : ℝ → ℝ) : ℝ → ℝ :=
  fun x => g x / (1 - lambda * k x)

/-- ORACLE: spectral-theory/FredholmDirac.v : fredholm_fixed_point. -/
theorem fredholm_fixed_point : ∀ lambda k g, (∀ x, 1 - lambda * k x ≠ 0) →
    is_fixed_point (fredholm lambda k g) (fredholm_solution lambda k g) := by
  intro lambda k g h x
  unfold fredholm fredholm_solution
  have := h x
  field_simp
  ring

/-- Uniqueness (not in the Coq file): when `1 - λ k x ≠ 0` everywhere, every fixed point is
`fredholm_solution`. -/
theorem fredholm_fixed_point_unique (lambda : ℝ) (k g : ℝ → ℝ)
    (h : ∀ x, 1 - lambda * k x ≠ 0) (f : ℝ → ℝ)
    (hf : is_fixed_point (fredholm lambda k g) f) :
    f = fredholm_solution lambda k g := by
  funext x
  have hx := hf x
  unfold fredholm at hx
  unfold fredholm_solution
  rw [eq_div_iff (h x)]
  linarith

/-! ## Part 3: evaluation at the vanishing point -/

/-- ORACLE: spectral-theory/FredholmDirac.v : meta_dirac_fredholm.
The first hypothesis is unused (with `k 0 = 0` the denominator at `0` is `1`). -/
theorem meta_dirac_fredholm : ∀ lambda k g, (∀ x, 1 - lambda * k x ≠ 0) →
    k vanishing_point = 0 →
    meta_dirac (fredholm_solution lambda k g) = g vanishing_point := by
  intro lambda k g _ hk
  simp [meta_dirac, dirac, fredholm_solution, hk]

/-- ORACLE: spectral-theory/FredholmDirac.v : meta_dirac_fredholm_general.
Definitional; the hypothesis is unused. -/
theorem meta_dirac_fredholm_general : ∀ lambda k g, (∀ x, 1 - lambda * k x ≠ 0) →
    meta_dirac (fredholm_solution lambda k g) =
      g vanishing_point / (1 - lambda * k vanishing_point) := fun _ _ _ _ => rfl

/-! ## Part 4: resonance -/

/-- ORACLE: spectral-theory/FredholmDirac.v : fredholm_resonance. -/
def fredholm_resonance (lambda : ℝ) (k : ℝ → ℝ) (x : ℝ) : Prop := lambda * k x = 1

/-- ORACLE: spectral-theory/FredholmDirac.v : resonance_at_vanishing. -/
def resonance_at_vanishing (lambda : ℝ) (k : ℝ → ℝ) : Prop :=
  fredholm_resonance lambda k vanishing_point

/-- ORACLE: spectral-theory/FredholmDirac.v : resonance_implies_divergence. -/
theorem resonance_implies_divergence : ∀ lambda k g, resonance_at_vanishing lambda k →
    g vanishing_point ≠ 0 → ¬ ∃ f, is_fixed_point (fredholm lambda k g) f := by
  rintro lambda k g hres hg ⟨f, hf⟩
  have := hf vanishing_point
  unfold fredholm at this
  unfold resonance_at_vanishing fredholm_resonance at hres
  rw [hres] at this
  exact hg (by linarith)

/-- The exact criterion (not in the Coq file): a fixed point exists iff `g` vanishes at every
resonant point. -/
theorem fixed_point_exists_iff (lambda : ℝ) (k g : ℝ → ℝ) :
    (∃ f, is_fixed_point (fredholm lambda k g) f) ↔
      ∀ x, fredholm_resonance lambda k x → g x = 0 := by
  constructor
  · rintro ⟨f, hf⟩ x hx
    have := hf x
    unfold fredholm at this
    unfold fredholm_resonance at hx
    rw [hx] at this
    linarith
  · intro h
    classical
    refine ⟨fun x => if lambda * k x = 1 then 0 else g x / (1 - lambda * k x), fun x => ?_⟩
    unfold fredholm
    by_cases hx : lambda * k x = 1
    · simp [hx, h x hx]
    · have : 1 - lambda * k x ≠ 0 := fun e => hx (by linarith)
      simp only [hx, if_false]
      field_simp
      ring

/-! ## Part 5: "contractive" kernels and iterates -/

/-- ORACLE: spectral-theory/FredholmDirac.v : contractive_kernel. -/
def contractive_kernel (lambda : ℝ) (k : ℝ → ℝ) : Prop :=
  ∀ x, affine_interval x → |lambda * k x| < 1

/-- ORACLE: spectral-theory/FredholmDirac.v : contractive_no_resonance. -/
theorem contractive_no_resonance : ∀ lambda k, contractive_kernel lambda k →
    ∀ x, affine_interval x → ¬ fredholm_resonance lambda k x := by
  intro lambda k hc x hx hres
  have := hc x hx
  unfold fredholm_resonance at hres
  rw [hres, abs_one] at this
  exact lt_irrefl _ this

/-- ORACLE: spectral-theory/FredholmDirac.v : contractive_nonzero. -/
theorem contractive_nonzero : ∀ lambda k, contractive_kernel lambda k →
    ∀ x, affine_interval x → 1 - lambda * k x ≠ 0 := by
  intro lambda k hc x hx he
  exact contractive_no_resonance lambda k hc x hx (by unfold fredholm_resonance; linarith)

/-- ORACLE: spectral-theory/FredholmDirac.v : fredholm_iterate. -/
def fredholm_iterate (T : operator) (f0 : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f0
  | n + 1 => T (fredholm_iterate T f0 n)

/-- `fredholm_iterate` is mathlib's `Nat.iterate`. -/
theorem fredholm_iterate_eq_iterate (T : operator) (f0 : ℝ → ℝ) (n : ℕ) :
    fredholm_iterate T f0 n = T^[n] f0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- ORACLE: spectral-theory/FredholmDirac.v : iterate_at_vanishing. -/
theorem iterate_at_vanishing : ∀ lambda k g (n : ℕ), k vanishing_point = 0 →
    fredholm_iterate (fredholm lambda k g) (fun _ => 0) (n + 1) vanishing_point =
      g vanishing_point := by
  intro lambda k g n hk
  simp [fredholm_iterate, fredholm, hk]

/-- ORACLE: spectral-theory/FredholmDirac.v : meta_dirac_iterate. -/
theorem meta_dirac_iterate : ∀ lambda k g (n : ℕ), k vanishing_point = 0 →
    meta_dirac (fredholm_iterate (fredholm lambda k g) (fun _ => 0) (n + 1)) =
      g vanishing_point := iterate_at_vanishing

/-! ## Part 6 -/

/-- ORACLE: spectral-theory/FredholmDirac.v : two_vanishing_points.
In part 2 the hypothesis `g x ≠ 0` is unused: it is `λ k x = 1 → 1 - λ k x = 0`. -/
theorem two_vanishing_points : ∀ lambda k g, k vanishing_point = 0 →
    meta_dirac (fredholm_solution lambda k g) = g vanishing_point ∧
    (∀ x, fredholm_resonance lambda k x → g x ≠ 0 → 1 - lambda * k x = 0) := by
  intro lambda k g hk
  refine ⟨by simp [meta_dirac, dirac, fredholm_solution, hk], fun x hx _ => ?_⟩
  unfold fredholm_resonance at hx
  linarith

/-- ORACLE: spectral-theory/FredholmDirac.v : fredholm_recovers_vanishing_point.
This is `0 / 1 = 0`. -/
theorem fredholm_recovers_vanishing_point : ∀ lambda k g, k vanishing_point = 0 →
    g vanishing_point = 0 → meta_dirac (fredholm_solution lambda k g) = vanishing_point := by
  intro lambda k g hk hg
  simp only [meta_dirac, dirac, fredholm_solution, hk, hg, zero_div]; rfl

end TDLean.Spectral.FredholmDirac
