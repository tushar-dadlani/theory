/-
  TDLean.Spectral.WalshUncertainty

  ORACLE: spectral-theory/WalshUncertainty.v

  WHAT IS PROVED. For the Walsh–Hadamard transform `WH` on `P3 = 𝔽₂³` (`WalshHadamard`) and
  `f : P3 → ℤ` not identically zero: `8 ≤ |supp f| · |supp (WH f)|` (`discrete_uncertainty`,
  the Donoho–Stark bound for this group), via `‖WH f‖_∞ ≤ ‖f‖₁`, `‖f‖₁ ≤ |supp f| · ‖f‖_∞`
  and `‖WH (WH f)‖_∞ = 8 ‖f‖_∞`. The generic `fold_right` lemmas (max/sum over `ℤ`-lists)
  are transcribed as stated.

  MATHLIB IDENTIFICATIONS. `ssize f = #{x | f x ≠ 0}` (`ssize_eq_card`), i.e. the
  cardinality of `Function.support f` (`ssize_eq_ncard_support`); `n1 f = ∑ₓ |f x|`
  (`n1_eq_sum`); `ninf f = max_x |f x|` as `Finset.univ.sup'` (`ninf_eq_sup'`);
  `WH f = hadamard *ᵥ f` (`WalshHadamard.WH_eq_mulVec`). Headline restated over these:
  `discrete_uncertainty_card`.

  FINDINGS. All statements true as stated. The bound is sharp: the subgroup indicator
  `WalshSampling.indH` has `|supp| = 4` and `|supp WH| = 2` (`discrete_uncertainty_sharp`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]` or fewer.
-/
import TDLean.Spectral.WalshSampling
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

namespace TDLean.Spectral.WalshUncertainty

open TDLean.Spectral.WalshHadamard

/-- ORACLE: spectral-theory/WalshUncertainty.v : all_in. -/
theorem all_in (x : P3) : x ∈ allP := mem_allP x

/-! ## Generic lemmas about `foldr` over `ℤ` -/

/-- ORACLE: spectral-theory/WalshUncertainty.v : fold_max_nonneg. -/
theorem fold_max_nonneg (l : List ℤ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih => exact le_trans ih (le_max_right _ _)

/-- ORACLE: spectral-theory/WalshUncertainty.v : le_fold_max. -/
theorem le_fold_max (l : List ℤ) (v : ℤ) (h : v ∈ l) : v ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- ORACLE: spectral-theory/WalshUncertainty.v : fold_max_le. -/
theorem fold_max_le (l : List ℤ) (b : ℤ) (hb : 0 ≤ b) (h : ∀ v ∈ l, v ≤ b) :
    l.foldr max 0 ≤ b := by
  induction l with
  | nil => simpa
  | cons a l ih =>
    exact max_le (h a (by simp)) (ih fun v hv => h v (by simp [hv]))

/-- ORACLE: spectral-theory/WalshUncertainty.v : fold_add_nonneg. -/
theorem fold_add_nonneg (l : List ℤ) (h : ∀ v ∈ l, 0 ≤ v) : 0 ≤ l.foldr (· + ·) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact add_nonneg (h a (by simp)) (ih fun v hv => h v (by simp [hv]))

/-- ORACLE: spectral-theory/WalshUncertainty.v : abs_fold_add. -/
theorem abs_fold_add (l : List ℤ) : |l.foldr (· + ·) 0| ≤ (l.map abs).foldr (· + ·) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.map_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

/-- ORACLE: spectral-theory/WalshUncertainty.v : sum_le. -/
theorem sum_le (g h : P3 → ℤ) (l : List P3) (hle : ∀ x ∈ l, g x ≤ h x) :
    (l.map g).foldr (· + ·) 0 ≤ (l.map h).foldr (· + ·) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact add_le_add (hle a (by simp)) (ih fun x hx => hle x (by simp [hx]))

/-- ORACLE: spectral-theory/WalshUncertainty.v : sum_mul_r. -/
theorem sum_mul_r (g : P3 → ℤ) (c : ℤ) (l : List P3) :
    (l.map g).foldr (· + ·) 0 * c = (l.map fun x => g x * c).foldr (· + ·) 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, add_mul, ih]

/-- ORACLE: spectral-theory/WalshUncertainty.v : zmax_scale. -/
theorem zmax_scale (c a b : ℤ) (hc : 0 ≤ c) : max (c * a) (c * b) = c * max a b :=
  (mul_max_of_nonneg a b hc).symm

/-- ORACLE: spectral-theory/WalshUncertainty.v : fold_max_scale. -/
theorem fold_max_scale (c : ℤ) (l : List ℤ) (hc : 0 ≤ c) :
    (l.map fun v => c * v).foldr max 0 = c * l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, ih, zmax_scale c _ _ hc]

/-! ## The three norms -/

/-- ORACLE: spectral-theory/WalshUncertainty.v : ninf. -/
def ninf (f : Signal) : ℤ := (allP.map fun x => |f x|).foldr max 0

/-- ORACLE: spectral-theory/WalshUncertainty.v : n1. -/
def n1 (f : Signal) : ℤ := (allP.map fun x => |f x|).foldr (· + ·) 0

/-- ORACLE: spectral-theory/WalshUncertainty.v : ssize. -/
def ssize (f : Signal) : ℤ := (allP.map fun x => if f x = 0 then 0 else 1).foldr (· + ·) 0

/-- ORACLE: spectral-theory/WalshUncertainty.v : ninf_nonneg. -/
theorem ninf_nonneg (f : Signal) : 0 ≤ ninf f := fold_max_nonneg _

/-- ORACLE: spectral-theory/WalshUncertainty.v : n1_nonneg. -/
theorem n1_nonneg (f : Signal) : 0 ≤ n1 f :=
  fold_add_nonneg _ fun v hv => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv; exact abs_nonneg _

/-- ORACLE: spectral-theory/WalshUncertainty.v : ssize_nonneg. -/
theorem ssize_nonneg (f : Signal) : 0 ≤ ssize f :=
  fold_add_nonneg _ fun v hv => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv; split <;> norm_num

/-- ORACLE: spectral-theory/WalshUncertainty.v : le_ninf. -/
theorem le_ninf (f : Signal) (x : P3) : |f x| ≤ ninf f :=
  le_fold_max _ _ (List.mem_map.mpr ⟨x, all_in x, rfl⟩)

/-- ORACLE: spectral-theory/WalshUncertainty.v : ninf_pos. -/
theorem ninf_pos (f : Signal) (x : P3) (hx : f x ≠ 0) : 0 < ninf f :=
  lt_of_lt_of_le (abs_pos.mpr hx) (le_ninf f x)

/-- ORACLE: spectral-theory/WalshUncertainty.v : ninf_WH_le_n1. -/
theorem ninf_WH_le_n1 (f : Signal) : ninf (WH f) ≤ n1 f := by
  refine fold_max_le _ _ (n1_nonneg f) fun v hv => ?_
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
  have hWH : WH f y = (allP.map fun x => chi x y * f x).foldr (· + ·) 0 := by
    rw [WH, List.sum_eq_foldr]
  rw [hWH]
  refine (abs_fold_add _).trans ?_
  rw [List.map_map, n1]
  refine sum_le _ _ _ fun x _ => ?_
  have : |chi x y| = 1 := by unfold chi signb; split <;> simp
  simp [abs_mul, this]

/-- ORACLE: spectral-theory/WalshUncertainty.v : n1_le. -/
theorem n1_le (f : Signal) : n1 f ≤ ssize f * ninf f := by
  rw [n1, ssize, sum_mul_r]
  refine sum_le _ _ _ fun x _ => ?_
  by_cases h : f x = 0
  · simp [h]
  · simp [h, le_ninf]

/-- ORACLE: spectral-theory/WalshUncertainty.v : ninf_ext. -/
theorem ninf_ext (f g : Signal) (h : ∀ x, f x = g x) : ninf f = ninf g := by
  simp only [ninf, h]

/-- ORACLE: spectral-theory/WalshUncertainty.v : ninf_WHWH. -/
theorem ninf_WHWH (f : Signal) : ninf (WH (WH f)) = 8 * ninf f := by
  rw [ninf_ext _ (fun x => 8 * f x) (WH_involution f), ninf, ninf, ← fold_max_scale 8 _
    (by norm_num), List.map_map]
  congr 2
  funext x
  simp [abs_mul]

/-- ORACLE: spectral-theory/WalshUncertainty.v : discrete_uncertainty.
  A nonzero `f : 𝔽₂³ → ℤ` has `|supp f| · |supp WH f| ≥ 8`. -/
theorem discrete_uncertainty (f : Signal) (hf : ∃ x, f x ≠ 0) :
    8 ≤ ssize f * ssize (WH f) := by
  obtain ⟨x0, hx0⟩ := hf
  have hpos := ninf_pos f x0 hx0
  have hchain : 8 * ninf f ≤ ssize (WH f) * ssize f * ninf f := by
    rw [← ninf_WHWH]
    refine (ninf_WH_le_n1 _).trans ((n1_le _).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ninf_WH_le_n1 f).trans (n1_le f)) (ssize_nonneg _)
  rw [mul_comm]
  exact le_of_mul_le_mul_right hchain hpos

/-! ## Identification with Finset cardinalities and sums -/

theorem foldr_add_eq_sum (F : P3 → ℤ) : (allP.map F).foldr (· + ·) 0 = ∑ x, F x := by
  rw [sum_univ_eq, List.sum_eq_foldr]

theorem n1_eq_sum (f : Signal) : n1 f = ∑ x, |f x| := foldr_add_eq_sum _

theorem ssize_eq_card (f : Signal) :
    ssize f = ((Finset.univ.filter fun x => f x ≠ 0).card : ℤ) := by
  rw [ssize, foldr_add_eq_sum, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  split <;> simp_all

theorem ssize_eq_ncard_support (f : Signal) :
    ssize f = ((Function.support f).ncard : ℤ) := by
  rw [ssize_eq_card, show Function.support f = ↑(Finset.univ.filter fun x => f x ≠ 0) by
    ext x; simp, Set.ncard_coe_finset]

theorem ninf_eq_sup' (f : Signal) :
    ninf f = Finset.univ.sup' ⟨⟨false, false, false⟩, Finset.mem_univ _⟩ fun x => |f x| := by
  apply le_antisymm
  · refine fold_max_le _ _ ?_ fun v hv => ?_
    · exact (abs_nonneg _).trans
        (Finset.le_sup' (fun x => |f x|) (Finset.mem_univ ⟨false, false, false⟩))
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
      exact Finset.le_sup' (fun x => |f x|) (Finset.mem_univ x)
  · exact Finset.sup'_le _ _ fun x _ => le_ninf f x

/-- `discrete_uncertainty` over `Function.support`. -/
theorem discrete_uncertainty_card (f : P3 → ℤ) (hf : f ≠ 0) :
    8 ≤ (Function.support f).ncard * (Function.support (WH f)).ncard := by
  have hx : ∃ x, f x ≠ 0 := by
    by_contra h; push_neg at h; exact hf (funext h)
  have := discrete_uncertainty f hx
  rw [ssize_eq_ncard_support, ssize_eq_ncard_support] at this
  exact_mod_cast this

/-- The bound is attained: `indH` (support 4) has transform support 2. -/
theorem discrete_uncertainty_sharp :
    ssize WalshSampling.indH = 4 ∧ ssize (WH WalshSampling.indH) = 2 ∧
      ssize WalshSampling.indH * ssize (WH WalshSampling.indH) = 8 := by
  decide

end TDLean.Spectral.WalshUncertainty
