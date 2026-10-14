/-
  TDLean.Spectral.RecipSquareBound

  ORACLE: spectral-theory/RecipSquareBound.v

  WHAT IS PROVED. For a duplicate-free list `L` of naturals, `∑_{m ∈ L} 1/m² ≤ ζ(2)`, where
  `ζ(2)` is the limit of `ZetaConverge.zpart` (`recip_sq_nodup_bound`, stated for every limit
  `l` of `zpart`, and `recip_sq_nodup_bound_tsum` for `∑' k, 1/(k+1)²`). Supporting list
  facts: `Rlsum` (right fold of `+`), removal of an element from a duplicate-free list drops
  its weight, and a duplicate-free list contained in `Rs` sums (of a nonnegative weight) to at
  most the sum over `Rs`.

  TRANSCRIPTION. Coq's `remove Nat.eq_dec x l` (delete every occurrence) ↦ `remove x l :=
  l.filter (· != x)`; on a duplicate-free list it is `List.erase` (`remove_eq_erase`). Coq's
  `list_max` ↦ `list_max l := l.foldr max 0`. `INR` ↦ the cast `ℕ → ℝ`; `/ 0 = 0` in both.
  Coq's `proj1_sig zeta2_converges` ↦ any `l` with `Tendsto zpart atTop (𝓝 l)` (the Lean
  `zeta2_converges` is an `∃`); limits are unique, so this is the same number.

  MATHLIB IDENTIFICATIONS. `Rlsum l = l.sum` (`Rlsum_eq_sum`); `incl_sum_le` is
  `List.Sublist.sum_le_sum` after `List.subperm_of_subset`; the Finset form of the main
  bound is `Summable.sum_le_tsum` (`finset_recip_sq_le_tsum`), and the bound is
  `≤ Re (TDLean.Zeta.zetaSeries 2)` (`recip_sq_nodup_bound_zetaSeries`).

  FINDINGS. All statements are true. The hypothesis `∀ m ∈ L, 1 ≤ m` of
  `recip_sq_nodup_bound` is unnecessary: `rr 0 = 1/0² = 0` (Coq `Rinv_0`, Lean
  `inv_zero`), so a `0` in the list contributes nothing (`recip_sq_nodup_bound_any`).
  ζ(2) = π²/6 is not used or proved (mathlib's value is in the banned `ZetaValues`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaConverge
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace TDLean.Spectral.RecipSquareBound

open Filter Topology Finset TDLean.Spectral.ZetaConverge

/-- ORACLE: spectral-theory/RecipSquareBound.v : Rlsum. -/
def Rlsum (l : List ℝ) : ℝ := l.foldr (· + ·) 0

theorem Rlsum_eq_sum (l : List ℝ) : Rlsum l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Rlsum, List.foldr_cons, List.sum_cons] at ih ⊢; rw [ih]

/-- ORACLE: spectral-theory/RecipSquareBound.v : Rlsum_app. -/
theorem Rlsum_app (l1 l2 : List ℝ) : Rlsum (l1 ++ l2) = Rlsum l1 + Rlsum l2 := by
  simp [Rlsum_eq_sum]

/-- ORACLE: spectral-theory/RecipSquareBound.v : Rlsum_cons. -/
theorem Rlsum_cons (x : ℝ) (l : List ℝ) : Rlsum (x :: l) = x + Rlsum l := rfl

/-- Coq's `remove Nat.eq_dec x l`: delete every occurrence of `x`. -/
def remove (x : ℕ) (l : List ℕ) : List ℕ := l.filter (fun y => y != x)

theorem remove_eq_erase (x : ℕ) {l : List ℕ} (h : l.Nodup) : remove x l = l.erase x := by
  rw [h.erase_eq_filter]; rfl

/-- ORACLE: spectral-theory/RecipSquareBound.v : remove_nodup. -/
theorem remove_nodup (x : ℕ) (l : List ℕ) (h : l.Nodup) : (remove x l).Nodup :=
  h.filter _

section GenSum

variable (g : ℕ → ℝ)

/-- ORACLE: spectral-theory/RecipSquareBound.v : sum_remove. -/
theorem sum_remove (r : ℕ) (l : List ℕ) (hin : r ∈ l) (hnd : l.Nodup) :
    Rlsum (l.map g) = g r + Rlsum ((remove r l).map g) := by
  rw [Rlsum_eq_sum, Rlsum_eq_sum, remove_eq_erase r hnd, List.sum_map_erase g hin]

/-- ORACLE: spectral-theory/RecipSquareBound.v : incl_sum_le. -/
theorem incl_sum_le (hg : ∀ x, 0 ≤ g x) (Rs L : List ℕ) (hnd : L.Nodup) (hincl : L ⊆ Rs) :
    Rlsum (L.map g) ≤ Rlsum (Rs.map g) := by
  rw [Rlsum_eq_sum, Rlsum_eq_sum]
  obtain ⟨L', hp, hsub⟩ := List.subperm_of_subset hnd hincl
  rw [← (hp.map g).sum_eq]
  exact (hsub.map g).sum_le_sum (by simp [hg])

end GenSum

/-- ORACLE: spectral-theory/RecipSquareBound.v : rr. `1/m²` (with `rr 0 = 0`). -/
noncomputable def rr (m : ℕ) : ℝ := ((m : ℝ) ^ 2)⁻¹

/-- ORACLE: spectral-theory/RecipSquareBound.v : rr_nonneg. -/
theorem rr_nonneg (m : ℕ) : 0 ≤ rr m := by unfold rr; positivity

theorem rr_zero : rr 0 = 0 := by simp [rr]

/-- ORACLE: spectral-theory/RecipSquareBound.v : seqsum_zpart. -/
theorem seqsum_zpart (M : ℕ) : Rlsum ((List.range' 1 (M + 1)).map rr) = zpart M := by
  induction M with
  | zero => simp [Rlsum, rr, zpart, zterm]
  | succ M ih =>
    have hz : zpart (M + 1) = zpart M + zterm (M + 1) := by simp [zpart, sum_range_succ]
    rw [List.range'_1_concat, List.map_append, Rlsum_app, ih, hz]
    simp [Rlsum, rr, zterm]; ring

/-- ORACLE: spectral-theory/RecipSquareBound.v : Lz_nonneg. -/
theorem Lz_nonneg {l : ℝ} (hl : Tendsto zpart atTop (𝓝 l)) : 0 ≤ l :=
  le_trans (by simp [zpart, (zterm_pos 0).le]) (zpart_growing.ge_of_tendsto hl 0)

/-- Coq's `list_max` on `nat` (`0` for the empty list). -/
def list_max (l : List ℕ) : ℕ := l.foldr max 0

/-- ORACLE: spectral-theory/RecipSquareBound.v : in_le_list_max. -/
theorem in_le_list_max (x : ℕ) (l : List ℕ) (h : x ∈ l) : x ≤ list_max l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    simp only [list_max, List.foldr_cons] at ih ⊢
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- Without the positivity hypothesis (a `0` contributes `rr 0 = 0`). -/
theorem recip_sq_nodup_bound_any {l : ℝ} (hl : Tendsto zpart atTop (𝓝 l)) (L : List ℕ)
    (hnd : L.Nodup) : Rlsum (L.map rr) ≤ l := by
  have hincl : L ⊆ List.range' 0 (list_max L + 1) := fun x hx => by
    have := in_le_list_max x L hx
    simp only [List.mem_range'_1]; omega
  refine (incl_sum_le rr rr_nonneg _ L hnd hincl).trans ?_
  rw [List.range'_succ, List.map_cons, Rlsum_cons, rr_zero, zero_add]
  · rcases Nat.eq_zero_or_pos (list_max L) with h0 | hpos
    · rw [h0]; simpa [Rlsum] using Lz_nonneg hl
    · obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_lt hpos
      rw [hM, zero_add, seqsum_zpart]
      rw [zero_add]
      exact zpart_growing.ge_of_tendsto hl M

/-- ORACLE: spectral-theory/RecipSquareBound.v : recip_sq_nodup_bound. Every limit `l` of
  the partial sums `zpart` of `∑ 1/(k+1)²` bounds `∑_{m ∈ L} 1/m²`. -/
theorem recip_sq_nodup_bound {l : ℝ} (hl : Tendsto zpart atTop (𝓝 l)) (L : List ℕ)
    (hnd : L.Nodup) (_hpos : ∀ m ∈ L, 1 ≤ m) : Rlsum (L.map rr) ≤ l :=
  recip_sq_nodup_bound_any hl L hnd

/-- The bound against the tsum `∑' k, 1/(k+1)²`. -/
theorem recip_sq_nodup_bound_tsum (L : List ℕ) (hnd : L.Nodup) :
    Rlsum (L.map rr) ≤ ∑' k, zterm k :=
  recip_sq_nodup_bound_any
    ((summable_zterm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)) L hnd

/-- The bound against the repo's from-scratch `ζ(2) = Re (zetaSeries 2)`. -/
theorem recip_sq_nodup_bound_zetaSeries (L : List ℕ) (hnd : L.Nodup) :
    Rlsum (L.map rr) ≤ (TDLean.Zeta.zetaSeries 2).re :=
  recip_sq_nodup_bound_any zpart_tendsto_zetaSeries_two L hnd

/-- Finset form: any finite set of naturals has `∑ 1/m² ≤ ∑' k, 1/(k+1)²`. -/
theorem finset_recip_sq_le_tsum (s : Finset ℕ) : ∑ m ∈ s, rr m ≤ ∑' k, zterm k := by
  have h := recip_sq_nodup_bound_tsum s.toList s.nodup_toList
  rwa [Rlsum_eq_sum, ← List.sum_toFinset _ s.nodup_toList, Finset.toList_toFinset] at h

end TDLean.Spectral.RecipSquareBound
