/-
  TDLean.IO.LoomisWhitney -- the discrete Loomis–Whitney inequality in three dimensions.

  NOT a cross-verification file and NOT imported by TDLean.lean.

  For a finite set V of triples (i, j, l), with its three coordinate-plane projections

      π_A V = {(i, j)},   π_B V = {(j, l)},   π_C V = {(i, l)},

      |V|² ≤ |π_A V| · |π_B V| · |π_C V|.

  In matrix-multiplication terms: a set of products A i j · B j l (contributing to C i l)
  that only touches a entries of A, b of B and c of C has at most √(abc) elements. This
  is the engine of every communication lower bound for classical matrix multiplication
  (Irony–Toledo–Tiskin 2004).

  Proof: sort V by its C-projection (i, l). The fiber over (i, l) has f(i,l) elements;
  f(i,l) ≤ aᵢ = #{j | (i,j) ∈ π_A V} and f(i,l) ≤ b_l = #{j | (j,l) ∈ π_B V}, so
  f² ≤ aᵢ·b_l. By Cauchy–Schwarz, |V|² = (Σ f)² ≤ |π_C V| · Σ f² ≤ |π_C V| · Σᵢ aᵢ · Σ_l b_l
  = |π_C V| · |π_A V| · |π_B V|.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

namespace TDLean.IO

open Finset

variable {I J L : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq L]

/-- The three coordinate-plane projections of a triple (i, j, l). -/
def projA (x : I × J × L) : I × J := (x.1, x.2.1)
def projB (x : I × J × L) : J × L := (x.2.1, x.2.2)
def projC (x : I × J × L) : I × L := (x.1, x.2.2)

/-- **Discrete Loomis–Whitney (3D).** `|V|² ≤ |π_A V| · |π_B V| · |π_C V|`. -/
theorem loomis_whitney (V : Finset (I × J × L)) :
    V.card ^ 2 ≤ (V.image projA).card * (V.image projB).card * (V.image projC).card := by
  set A := V.image projA
  set B := V.image projB
  set C := V.image projC
  -- fiber sizes over the C-projection
  set f : I × L → ℕ := fun c => (V.filter fun x => projC x = c).card
  -- aᵢ and b_l
  set a : I → ℕ := fun i => (A.filter fun y => y.1 = i).card
  set b : L → ℕ := fun l => (B.filter fun y => y.2 = l).card
  have hV : V.card = ∑ c ∈ C, f c := card_eq_sum_card_image projC V
  -- f(i,l) ≤ aᵢ and f(i,l) ≤ b_l: the fiber injects into both, via j.
  have hfa : ∀ c : I × L, f c ≤ a c.1 := by
    intro c
    refine Finset.card_le_card_of_injOn (fun x => projA x) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, A]
      refine ⟨Finset.mem_image_of_mem _ hx.1, ?_⟩
      rw [← hx.2]; rfl
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
      have hc : projC x = projC y := hx.2.trans hy.2.symm
      have ha : projA x = projA y := hxy
      simp only [projA, projC, Prod.mk.injEq] at ha hc
      exact Prod.ext ha.1 (Prod.ext ha.2 hc.2)
  have hfb : ∀ c : I × L, f c ≤ b c.2 := by
    intro c
    refine Finset.card_le_card_of_injOn (fun x => projB x) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, B]
      refine ⟨Finset.mem_image_of_mem _ hx.1, ?_⟩
      rw [← hx.2]; rfl
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
      have hc : projC x = projC y := hx.2.trans hy.2.symm
      have hb : projB x = projB y := hxy
      simp only [projB, projC, Prod.mk.injEq] at hb hc
      exact Prod.ext hc.1 (Prod.ext hb.1 hb.2)
  -- Σᵢ aᵢ = |A| and Σ_l b_l = |B|, summing over the occurring i's and l's.
  have hA : ∑ i ∈ A.image Prod.fst, a i = A.card := (card_eq_sum_card_image _ _).symm
  have hB : ∑ l ∈ B.image Prod.snd, b l = B.card := (card_eq_sum_card_image _ _).symm
  -- every (i, l) ∈ π_C V has its i in π_A V and its l in π_B V
  have hCsub : C ⊆ A.image Prod.fst ×ˢ B.image Prod.snd := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨projA x, Finset.mem_image_of_mem _ hx, rfl⟩,
      Finset.mem_image.mpr ⟨projB x, Finset.mem_image_of_mem _ hx, rfl⟩⟩
  calc V.card ^ 2 = (∑ c ∈ C, f c) ^ 2 := by rw [hV]
    _ ≤ C.card * ∑ c ∈ C, f c ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ C.card * ∑ c ∈ C, a c.1 * b c.2 := by
        gcongr with c
        rw [sq]
        exact Nat.mul_le_mul (hfa c) (hfb c)
    _ ≤ C.card * ∑ c ∈ A.image Prod.fst ×ˢ B.image Prod.snd, a c.1 * b c.2 := by
        gcongr
    _ = C.card * ((∑ i ∈ A.image Prod.fst, a i) * ∑ l ∈ B.image Prod.snd, b l) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ = A.card * B.card * C.card := by rw [hA, hB]; ring

end TDLean.IO
