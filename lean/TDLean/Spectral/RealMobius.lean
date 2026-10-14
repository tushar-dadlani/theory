/-
  TDLean.Spectral.RealMobius

  ORACLE: spectral-theory/RealMobius.v

  WHAT IS PROVED. A real list sum `Rls l f = Σ_{x ∈ l} f x` with its toolkit (`Rls_cons`,
  `Rls_ext`, `Rls_perm`, `Rls_scal`, `Rls_app`, `Rls_flat_map`), the cast of the integer list
  sum `sumf` (`IZR_sumf`), and the Möbius identity over the reals
  `Σ_{d ∣ m} μ(d) = [m = 1]` for `m ≥ 1` (`mu_real_sum`), on Rocq's `divisors` list and Rocq's
  `μ` (`DirichletConv.mu`). All 8 results are ported.

  MATHLIB IDENTIFICATIONS.
  * `Rls l f = (l.map f).sum` (definition); on a duplicate-free list it is the `Finset` sum
    over `l.toFinset` (`Rls_eq_finset_sum`), and on `divisors m` it is
    `∑ d ∈ Nat.divisors m, f d` (`Rls_divisors`).
  * `mu_real_sum` is the real cast of mathlib's `μ * ζ = 1`
    (`ArithmeticFunction.moebius_mul_coe_zeta`), stated as
    `∑ d ∈ m.divisors, (μ d : ℝ) = if m = 1 then 1 else 0` (`sum_moebius_divisors_real`), with
    `DirichletConv.mu_eq_moebius`.

  FINDINGS. All true as stated; nothing vacuous. The hypothesis `1 ≤ m` of `mu_real_sum` is
  unnecessary: at `m = 0` the divisor list is empty and both sides are `0`
  (`mu_real_sum'`). Rocq's `Nat.eqb m 1` is rendered `m = 1`.
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletConv
import TDLean.Spectral.VonMangoldtGlobal

namespace TDLean.Spectral.RealMobius

open TDLean.Spectral.DirichletConv
open TDLean.Spectral.HopfGroupTensor (sumf sumf_eq)

/-- Rocq `Rls l f = fold_right Rplus 0 (map f l)`. -/
noncomputable def Rls {A : Type*} (l : List A) (f : A → ℝ) : ℝ := (l.map f).sum

/-- ORACLE: spectral-theory/RealMobius.v : Rls_cons. -/
theorem Rls_cons {A : Type*} (f : A → ℝ) (x : A) (l : List A) :
    Rls (x :: l) f = f x + Rls l f := by simp [Rls]

/-- ORACLE: spectral-theory/RealMobius.v : Rls_ext. -/
theorem Rls_ext {A : Type*} (f g : A → ℝ) (l : List A) (h : ∀ x ∈ l, f x = g x) :
    Rls l f = Rls l g := by
  unfold Rls; rw [List.map_congr_left h]

/-- ORACLE: spectral-theory/RealMobius.v : Rls_perm. -/
theorem Rls_perm {A : Type*} (f : A → ℝ) (l l' : List A) (h : l.Perm l') :
    Rls l f = Rls l' f := (h.map f).sum_eq

/-- ORACLE: spectral-theory/RealMobius.v : Rls_scal. -/
theorem Rls_scal {A : Type*} (c : ℝ) (f : A → ℝ) (l : List A) :
    c * Rls l f = Rls l (fun x => c * f x) := by
  unfold Rls; rw [List.sum_map_mul_left]

/-- ORACLE: spectral-theory/RealMobius.v : Rls_app. -/
theorem Rls_app {A : Type*} (f : A → ℝ) (l1 l2 : List A) :
    Rls (l1 ++ l2) f = Rls l1 f + Rls l2 f := by simp [Rls]

/-- ORACLE: spectral-theory/RealMobius.v : Rls_flat_map. -/
theorem Rls_flat_map {A B : Type*} (f : B → ℝ) (h : A → List B) (l : List A) :
    Rls (l.flatMap h) f = Rls l (fun x => Rls (h x) f) := by
  induction l with
  | nil => simp [Rls]
  | cons a l ih => rw [List.flatMap_cons, Rls_app, ih, Rls_cons]

/-- ORACLE: spectral-theory/RealMobius.v : IZR_sumf. -/
theorem IZR_sumf (l : List ℕ) (h : ℕ → ℤ) :
    ((sumf l h : ℤ) : ℝ) = Rls l (fun d => (h d : ℝ)) := by
  induction l with
  | nil => simp [Rls, sumf]
  | cons a l ih =>
    rw [Rls_cons, ← ih]
    change ((h a + sumf l h : ℤ) : ℝ) = _
    push_cast; rfl

/-- ORACLE: spectral-theory/RealMobius.v : mu_real_sum. `Σ_{d ∣ m} μ(d) = [m = 1]`. -/
theorem mu_real_sum (m : ℕ) (hm : 1 ≤ m) :
    Rls (VonMangoldtGlobal.divisors m) (fun d => (mu d : ℝ)) = if m = 1 then 1 else 0 := by
  have H := mu_one m hm
  rw [dconv_as_div] at H
  have H' := congrArg (fun z : ℤ => (z : ℝ)) H
  simp only [IZR_sumf, done, mul_one] at H'
  rw [VonMangoldtGlobal.divisors_eq_totient_divisors, H']
  unfold deps; split_ifs <;> simp

/-- `Rls` over a duplicate-free list is the `Finset` sum over its elements. -/
theorem Rls_eq_finset_sum {A : Type*} [DecidableEq A] (f : A → ℝ) (l : List A)
    (hl : l.Nodup) : Rls l f = ∑ x ∈ l.toFinset, f x := by
  rw [Rls, List.sum_toFinset _ hl]

/-- On Rocq's `divisors m`, `Rls` is the sum over `Nat.divisors m`. -/
theorem Rls_divisors (f : ℕ → ℝ) (m : ℕ) :
    Rls (VonMangoldtGlobal.divisors m) f = ∑ d ∈ Nat.divisors m, f d := by
  rw [Rls_eq_finset_sum _ _ (VonMangoldtGlobal.divisors_nodup m),
    VonMangoldtGlobal.divisors_toFinset]

/-- mathlib form: `∑ d ∈ m.divisors, μ d = [m = 1]` over `ℝ`, from `μ * ζ = 1`. -/
theorem sum_moebius_divisors_real (m : ℕ) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F m)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h' := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [Int.cast_sum] at h'
  rw [h']; split_ifs <;> simp

/-- `mu_real_sum` without `1 ≤ m`, via mathlib's `μ`. -/
theorem mu_real_sum' (m : ℕ) :
    Rls (VonMangoldtGlobal.divisors m) (fun d => (mu d : ℝ)) = if m = 1 then 1 else 0 := by
  rw [Rls_divisors]
  simp only [mu_eq_moebius]
  exact sum_moebius_divisors_real m

end TDLean.Spectral.RealMobius
