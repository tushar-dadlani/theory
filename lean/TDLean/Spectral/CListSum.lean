/-
  TDLean.Spectral.CListSum

  ORACLE: spectral-theory/CListSum.v

  WHAT IS PROVED. All twelve Rocq results on the complex list sum
  `Cls l f = fold_right Cadd C0 (map f l)`: `Cls_nil`, `Cls_cons`, extensionality (`Cls_ext`),
  `Cls_app`, scaling (`Cls_scal`), `Cls_map`, the real/imaginary parts are the real list sums
  `Rls` (`Re_Cls`, `Im_Cls`), the triangle inequality (`Cmod_Cls_le`), the sum over a list
  product (`Cls_list_prod`), the finite Cauchy-product separation
  `∑_{(d,e) ∈ l1 × l2} X d · Y e = (∑ X)(∑ Y)` (`Cls_prodsep`), and
  `Cpsum (g ∘ succ) N = Cls [1, …, N+1] g` (`Cpsum_shift_eq_Cls`).

  MATHLIB IDENTIFICATIONS. `Cls l f = (l.map f).sum` (definitional, `Cls_eq`); on a list
  without duplicates it is the `Finset` sum over `l.toFinset` (`Cls_eq_finset_sum`); Rocq's
  `list_prod` is `List.product` (`l1 ×ˢ l2`), `seq 1 (N+1)` is `List.range' 1 (N+1)`, and
  `Cpsum_shift_eq_Cls` becomes `∑_{i ∈ range (N+1)} g (i+1) = ∑_{i ∈ Icc 1 (N+1)} g i`
  (`Cpsum_shift_eq_Icc`). `Re_Cls`/`Im_Cls` are `map_list_sum` for `Complex.reAddGroupHom`,
  `Complex.imAddGroupHom`.

  FINDINGS. All true as stated. `Cls_prodsep` is stated in Rocq for lists of naturals; the
  Lean statement holds for any element types (`Cls_prodsep` is generic). Axioms: the standard
  three.
-/
import TDLean.Spectral.CSeries
import TDLean.Spectral.RealMobius
import Mathlib.Data.List.ProdSigma

namespace TDLean.Spectral.CListSum

open Finset TDLean.Spectral.CSeries TDLean.Spectral.RealMobius

/-- ORACLE: spectral-theory/CListSum.v : Cls. `fold_right Cadd C0 (map f l)`. -/
def Cls {A : Type*} (l : List A) (f : A → ℂ) : ℂ := List.foldr (· + ·) 0 (l.map f)

/-- Bridge: `Cls l f = (l.map f).sum`. Exact. -/
theorem Cls_eq {A : Type*} (l : List A) (f : A → ℂ) : Cls l f = (l.map f).sum := by
  rw [Cls, List.sum_eq_foldr]

/-- Bridge: on a list without duplicates, `Cls` is the `Finset` sum over its elements. -/
theorem Cls_eq_finset_sum {A : Type*} [DecidableEq A] (l : List A) (hl : l.Nodup)
    (f : A → ℂ) : Cls l f = ∑ x ∈ l.toFinset, f x := by
  rw [Cls_eq, List.sum_toFinset f hl]

/-- ORACLE: spectral-theory/CListSum.v : Cls_nil. -/
theorem Cls_nil {A : Type*} (f : A → ℂ) : Cls ([] : List A) f = 0 := rfl

/-- ORACLE: spectral-theory/CListSum.v : Cls_cons. -/
theorem Cls_cons {A : Type*} (f : A → ℂ) (x : A) (l : List A) :
    Cls (x :: l) f = f x + Cls l f := rfl

/-- ORACLE: spectral-theory/CListSum.v : Cls_ext. -/
theorem Cls_ext {A : Type*} (f g : A → ℂ) (l : List A) (h : ∀ x ∈ l, f x = g x) :
    Cls l f = Cls l g := by
  unfold Cls; rw [List.map_congr_left h]

/-- ORACLE: spectral-theory/CListSum.v : Cls_app. -/
theorem Cls_app {A : Type*} (f : A → ℂ) (l1 l2 : List A) :
    Cls (l1 ++ l2) f = Cls l1 f + Cls l2 f := by
  simp [Cls_eq]

/-- ORACLE: spectral-theory/CListSum.v : Cls_scal. -/
theorem Cls_scal {A : Type*} (c : ℂ) (f : A → ℂ) (l : List A) :
    c * Cls l f = Cls l (fun x => c * f x) := by
  rw [Cls_eq, Cls_eq, List.sum_map_mul_left]

/-- ORACLE: spectral-theory/CListSum.v : Cls_map. -/
theorem Cls_map {A B : Type*} (g : A → B) (f : B → ℂ) (l : List A) :
    Cls (l.map g) f = Cls l (fun x => f (g x)) := by
  simp [Cls_eq, Function.comp_def]

/-- ORACLE: spectral-theory/CListSum.v : Re_Cls. -/
theorem Re_Cls {A : Type*} (f : A → ℂ) (l : List A) :
    (Cls l f).re = Rls l (fun x => (f x).re) := by
  rw [Cls_eq, Rls]
  have := map_list_sum Complex.reAddGroupHom (l.map f)
  simpa [Function.comp_def] using this

/-- ORACLE: spectral-theory/CListSum.v : Im_Cls. -/
theorem Im_Cls {A : Type*} (f : A → ℂ) (l : List A) :
    (Cls l f).im = Rls l (fun x => (f x).im) := by
  rw [Cls_eq, Rls]
  have := map_list_sum Complex.imAddGroupHom (l.map f)
  simpa [Function.comp_def] using this

/-- ORACLE: spectral-theory/CListSum.v : Cmod_Cls_le. -/
theorem Cmod_Cls_le {A : Type*} (f : A → ℂ) (l : List A) :
    ‖Cls l f‖ ≤ Rls l (fun x => ‖f x‖) := by
  induction l with
  | nil => simp [Cls_nil, Rls]
  | cons a l ih =>
    rw [Cls_cons, Rls_cons]
    exact (norm_add_le _ _).trans (by linarith)

/-- ORACLE: spectral-theory/CListSum.v : Cls_list_prod. (Rocq `list_prod` = `l1 ×ˢ l2`.) -/
theorem Cls_list_prod {A B : Type*} (l1 : List A) (l2 : List B) (F : A × B → ℂ) :
    Cls (l1 ×ˢ l2) F = Cls l1 (fun a => Cls l2 (fun b => F (a, b))) := by
  induction l1 with
  | nil => rfl
  | cons a l1 ih => rw [List.product_cons, Cls_app, Cls_map, Cls_cons, ih]

/-- ORACLE: spectral-theory/CListSum.v : Cls_prodsep.
    (Rocq: lists of naturals; here any element types.) -/
theorem Cls_prodsep {A B : Type*} (l1 : List A) (l2 : List B) (X : A → ℂ) (Y : B → ℂ) :
    Cls (l1 ×ˢ l2) (fun de => X de.1 * Y de.2) = Cls l1 X * Cls l2 Y := by
  rw [Cls_list_prod, mul_comm, Cls_scal]
  refine Cls_ext _ _ _ fun a _ => ?_
  rw [mul_comm, Cls_scal]

/-- ORACLE: spectral-theory/CListSum.v : Cpsum_shift_eq_Cls. (Rocq `seq 1 (S N)`.) -/
theorem Cpsum_shift_eq_Cls (g : ℕ → ℂ) (N : ℕ) :
    Cpsum (fun n => g (n + 1)) N = Cls (List.range' 1 (N + 1)) g := by
  induction N with
  | zero => simp [Cpsum, Cls]
  | succ N ih =>
    rw [Cpsum, ih]
    conv_rhs => rw [List.range'_concat]
    rw [Cls_app, Cls_cons, Cls_nil, show 1 + 1 * (N + 1) = N + 1 + 1 by ring, add_zero]

/-- `Cpsum_shift_eq_Cls` in mathlib form. -/
theorem Cpsum_shift_eq_Icc (g : ℕ → ℂ) (N : ℕ) :
    ∑ i ∈ range (N + 1), g (i + 1) = ∑ i ∈ Icc 1 (N + 1), g i := by
  rw [range_eq_Ico, Finset.sum_Ico_add' g 0 (N + 1) 1]
  rfl

end TDLean.Spectral.CListSum
