/-
  TDLean.Spectral.BandlimitedInterp

  ORACLE: spectral-theory/BandlimitedInterp.v

  What the Rocq file proves. Polynomial interpolation over `ℚ`, on the coefficient lists of
  `QPoly` (a "band-limited signal of bandwidth `N`" is a polynomial of degree `< N`):
  * `sampling_unique`: two polynomials of degree `≤ n` that agree at more than `n` distinct
    rationals agree at every rational (from `QPolyPIT.poly_roots_eval`); `sampling_alias` is
    its contrapositive (if they differ somewhere they differ at a node);
  * the node polynomial `pprod pts = ∏_{a ∈ pts} (X − a)` (`pfac`, `qeval_pprod_*`,
    `qdegle_pprod`, `pprod_root`, `pprod_ne`) and Newton's incremental interpolant `newton`,
    of degree `≤ |pts| − 1` (`newton_degle`), hitting every sample (`newton_interpolates`);
  * `sampling_reconstruct` (existence) and `nyquist_sampling` (existence ∧ uniqueness).
  Nothing here is Fourier analysis: "Nyquist–Shannon" in the Rocq header is an analogy for
  Lagrange interpolation (number of samples = number of coefficients).

  mathlib identifications (with `QPoly.toPoly : List ℚ → ℚ[X]`).
  * `toPoly (pprod pts) = (pts.map (X − C ·)).prod` (`toPoly_pprod`); `toPoly (qsub p q)` etc.
    are in `QPoly`.
  * Newton's interpolant is mathlib's Lagrange interpolant: for distinct nodes,
    `toPoly (newton pts f) = Lagrange.interpolate pts.toFinset id f` (`toPoly_newton`), by
    uniqueness (`Lagrange.eq_interpolate_of_eval_eq`).
  * The bundled form of `nyquist_sampling` is mathlib's
    `Lagrange.funEquivDegreeLT : degreeLT ℚ #s ≃ₗ[ℚ] (s → ℚ)` (evaluation at the nodes is a
    linear isomorphism from polynomials of degree `< #s`); `sampling_unique_toPoly` is the
    uniqueness half in `ℚ[X]` (the polynomials are equal, not only their values).

  Findings. All true as stated, none vacuous. `nyquist_sampling`'s hypothesis `0 < N` is
  needed only for the uniqueness half (for `N = 0`, `qdegle p 0` allows constants and there
  are no nodes). Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.QPolyMul
import TDLean.Spectral.QPolyPIT
import Mathlib.LinearAlgebra.Lagrange

namespace TDLean.Spectral.BandlimitedInterp

open Polynomial TDLean.Spectral.QPoly
open TDLean.Spectral.QPolyDiv (qdegle_add qdegle_scale qdegle_mono qdegle_nil)
open TDLean.Spectral.QPolyMul (qdegle_qmul)
open TDLean.Spectral.QPolyPIT (poly_roots_eval poly_roots_toPoly_eq_zero)

/-- ORACLE: spectral-theory/BandlimitedInterp.v : qdegle_qsub. -/
theorem qdegle_qsub (p q : qpoly) (n : ℕ) (hp : qdegle p n) (hq : qdegle q n) :
    qdegle (qsub p q) n := fun i hi => by rw [qcoeff_sub, hp i hi, hq i hi, sub_zero]

/-! ## Uniqueness -/

/-- ORACLE: spectral-theory/BandlimitedInterp.v : sampling_unique.
Degree `≤ n`, agreement at more than `n` distinct nodes ⟹ agreement at every rational. -/
theorem sampling_unique (n : ℕ) (p q : qpoly) (pts : List ℚ) (Hp : qdegle p n)
    (Hq : qdegle q n) (Hnd : pts.Nodup) (Hlen : n < pts.length)
    (Hsamp : ∀ a ∈ pts, qeval p a = qeval q a) (x : ℚ) : qeval p x = qeval q x := by
  have h := poly_roots_eval n (qsub p q) (qdegle_qsub p q n Hp Hq) pts Hnd Hlen
    (fun a ha => by rw [qeval_sub, Hsamp a ha, sub_self]) x
  rw [qeval_sub] at h; linarith

/-- Uniqueness in `ℚ[X]`: the two polynomials are equal. -/
theorem sampling_unique_toPoly (n : ℕ) (p q : qpoly) (pts : List ℚ) (Hp : qdegle p n)
    (Hq : qdegle q n) (Hnd : pts.Nodup) (Hlen : n < pts.length)
    (Hsamp : ∀ a ∈ pts, qeval p a = qeval q a) : toPoly p = toPoly q := by
  have h := poly_roots_toPoly_eq_zero n (qsub p q) (qdegle_qsub p q n Hp Hq) pts Hnd Hlen
    (fun a ha => by rw [qeval_sub, Hsamp a ha, sub_self])
  rw [toPoly_qsub] at h; exact sub_eq_zero.1 h

/-- ORACLE: spectral-theory/BandlimitedInterp.v : sampling_alias.
If two such polynomials differ somewhere, they differ at some node. -/
theorem sampling_alias (n : ℕ) (p q : qpoly) (pts : List ℚ) (Hp : qdegle p n)
    (Hq : qdegle q n) (Hnd : pts.Nodup) (Hlen : n < pts.length)
    (Hx : ∃ x, qeval p x ≠ qeval q x) : ∃ a ∈ pts, qeval p a ≠ qeval q a := by
  by_contra h
  push_neg at h
  obtain ⟨x, hx⟩ := Hx
  exact hx (sampling_unique n p q pts Hp Hq Hnd Hlen h x)

/-! ## The node polynomial and Newton's interpolant -/

/-- ORACLE: spectral-theory/BandlimitedInterp.v : pfac. The factor `X − a`. -/
def pfac (a : ℚ) : qpoly := [-a, 1]

/-- ORACLE: spectral-theory/BandlimitedInterp.v : qeval_pfac. -/
theorem qeval_pfac (a x : ℚ) : qeval (pfac a) x = x - a := by
  simp [pfac, qeval]; ring

/-- ORACLE: spectral-theory/BandlimitedInterp.v : qdegle_pfac. -/
theorem qdegle_pfac (a : ℚ) : qdegle (pfac a) 1 := fun i hi => by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  simp [pfac, qcoeff]

/-- ORACLE: spectral-theory/BandlimitedInterp.v : pprod. `∏_{a ∈ pts} (X − a)`. -/
def pprod : List ℚ → qpoly
  | [] => [1]
  | a :: rest => qmul (pfac a) (pprod rest)

/-- ORACLE: spectral-theory/BandlimitedInterp.v : qeval_pprod_nil. -/
theorem qeval_pprod_nil (x : ℚ) : qeval (pprod []) x = 1 := by simp [pprod, qeval]

/-- ORACLE: spectral-theory/BandlimitedInterp.v : qeval_pprod_cons. -/
theorem qeval_pprod_cons (a : ℚ) (rest : List ℚ) (x : ℚ) :
    qeval (pprod (a :: rest)) x = (x - a) * qeval (pprod rest) x := by
  rw [pprod, qeval_mul, qeval_pfac]

/-- `pprod` is mathlib's `∏ (X − C a)`. -/
theorem toPoly_pprod (pts : List ℚ) : toPoly (pprod pts) = (pts.map fun a => X - C a).prod := by
  induction pts with
  | nil => simp [pprod, toPoly]
  | cons a rest ih =>
    rw [pprod, toPoly_qmul, ih, List.map_cons, List.prod_cons]
    congr 1
    simp [pfac, toPoly]; ring

/-- ORACLE: spectral-theory/BandlimitedInterp.v : qdegle_pprod. -/
theorem qdegle_pprod (pts : List ℚ) : qdegle (pprod pts) pts.length := by
  induction pts with
  | nil => intro i hi; obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩; simp [pprod, qcoeff]
  | cons a rest ih =>
    rw [pprod, List.length_cons, add_comm]
    exact qdegle_qmul _ _ 1 _ (qdegle_pfac a) ih

/-- ORACLE: spectral-theory/BandlimitedInterp.v : pprod_root. -/
theorem pprod_root (pts : List ℚ) (a : ℚ) (h : a ∈ pts) : qeval (pprod pts) a = 0 := by
  induction pts with
  | nil => simp at h
  | cons b rest ih =>
    rw [qeval_pprod_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [ih h, mul_zero]

/-- ORACLE: spectral-theory/BandlimitedInterp.v : pprod_ne. -/
theorem pprod_ne (pts : List ℚ) (a : ℚ) (h : a ∉ pts) : qeval (pprod pts) a ≠ 0 := by
  induction pts with
  | nil => rw [qeval_pprod_nil]; exact one_ne_zero
  | cons b rest ih =>
    rw [qeval_pprod_cons]
    simp only [List.mem_cons, not_or] at h
    exact mul_ne_zero (sub_ne_zero.2 h.1) (ih h.2)

/-- ORACLE: spectral-theory/BandlimitedInterp.v : newton. Newton's incremental interpolant. -/
def newton : List ℚ → (ℚ → ℚ) → qpoly
  | [], _ => []
  | a :: rest, f =>
      qadd (newton rest f)
        (qscale ((f a - qeval (newton rest f) a) * (qeval (pprod rest) a)⁻¹) (pprod rest))

/-- ORACLE: spectral-theory/BandlimitedInterp.v : newton_degle. -/
theorem newton_degle (pts : List ℚ) (f : ℚ → ℚ) :
    qdegle (newton pts f) (Nat.pred pts.length) := by
  induction pts with
  | nil => exact qdegle_nil _
  | cons a rest ih =>
    rw [newton, List.length_cons, Nat.pred_succ]
    exact qdegle_add _ _ _ (qdegle_mono _ _ _ ih (Nat.pred_le _))
      (qdegle_scale _ _ _ (qdegle_pprod rest))

/-- ORACLE: spectral-theory/BandlimitedInterp.v : newton_interpolates. -/
theorem newton_interpolates (pts : List ℚ) (f : ℚ → ℚ) (Hnd : pts.Nodup) (a : ℚ)
    (Hin : a ∈ pts) : qeval (newton pts f) a = f a := by
  induction pts with
  | nil => simp at Hin
  | cons b rest ih =>
    rw [List.nodup_cons] at Hnd
    rw [newton, qeval_add, qeval_scale]
    rcases List.mem_cons.1 Hin with rfl | hin
    · have hD := pprod_ne rest a Hnd.1
      field_simp; ring
    · rw [pprod_root rest a hin, mul_zero, add_zero, ih Hnd.2 hin]

/-- ORACLE: spectral-theory/BandlimitedInterp.v : sampling_reconstruct. -/
theorem sampling_reconstruct (pts : List ℚ) (f : ℚ → ℚ) (Hnd : pts.Nodup) :
    ∃ p, qdegle p (Nat.pred pts.length) ∧ ∀ a ∈ pts, qeval p a = f a :=
  ⟨newton pts f, newton_degle pts f, newton_interpolates pts f Hnd⟩

/-- ORACLE: spectral-theory/BandlimitedInterp.v : nyquist_sampling.
Existence and uniqueness of the interpolant of degree `< N` through `N` distinct nodes. -/
theorem nyquist_sampling (N : ℕ) (pts : List ℚ) (Hnd : pts.Nodup) (Hlen : pts.length = N)
    (HN : 0 < N) :
    (∀ f : ℚ → ℚ, ∃ p, qdegle p (Nat.pred N) ∧ ∀ a ∈ pts, qeval p a = f a) ∧
    (∀ p q, qdegle p (Nat.pred N) → qdegle q (Nat.pred N) →
      (∀ a ∈ pts, qeval p a = qeval q a) → ∀ x, qeval p x = qeval q x) := by
  refine ⟨fun f => Hlen ▸ sampling_reconstruct pts f Hnd, fun p q Hp Hq Hs x => ?_⟩
  exact sampling_unique (Nat.pred N) p q pts Hp Hq Hnd (by rw [Nat.pred_eq_sub_one]; omega) Hs x

/-! ## Newton = Lagrange (mathlib) -/

/-- The degree bound in mathlib's form: `degree (toPoly (newton pts f)) < |pts|`. -/
theorem degree_toPoly_newton_lt (pts : List ℚ) (f : ℚ → ℚ) :
    (toPoly (newton pts f)).degree < pts.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [← qcoeff_eq_coeff]
  rcases pts with _ | ⟨a, rest⟩
  · simp [newton, qcoeff]
  · exact newton_degle _ f m (by simp at hm ⊢; omega)

/-- Newton's interpolant is mathlib's Lagrange interpolant (distinct nodes). -/
theorem toPoly_newton (pts : List ℚ) (f : ℚ → ℚ) (Hnd : pts.Nodup) :
    toPoly (newton pts f) = Lagrange.interpolate pts.toFinset id f := by
  refine Lagrange.eq_interpolate_of_eval_eq (r := f) (Set.injOn_id _) ?_ fun a ha => ?_
  · rw [List.toFinset_card_of_nodup Hnd]; exact degree_toPoly_newton_lt pts f
  · rw [← qeval_eq_eval]; exact newton_interpolates pts f Hnd a (List.mem_toFinset.1 ha)

end TDLean.Spectral.BandlimitedInterp
