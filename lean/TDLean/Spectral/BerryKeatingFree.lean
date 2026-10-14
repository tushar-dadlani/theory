/-
  TDLean.Spectral.BerryKeatingFree

  ORACLE: spectral-theory/BerryKeatingFree.v

  What is proved. Let `word = List gen` with two letters `gq, gp`, and `Elt = word → ℂ`
  (ALL coefficient functions, not only finitely supported ones). With pointwise sum `Fadd`,
  the Cauchy product over the `|w| + 1` splittings `w = u ++ v` (`Fmul`) and
  `Fdag a w = conj (a (reverse w))`, `Elt` is a `BerryKeating.DagAlg` (`Free_DagAlg`); the key
  step is `Fdag_comp`, `(a b)† = b† a†`, via `splits_rev`. The indicator functions `q = δ_[gq]`,
  `p = δ_[gp]` are self-adjoint and `q p ≠ p q` (they differ at the word `[gq, gp]`), so by
  `BerryKeating.xp_selfadj_iff_commute` the product `q p` is not self-adjoint
  (`qp_not_selfadj`) while `q p + p q` is (`symmetrised_selfadj_free`).

  mathlib identification. `Elt` with `Fmul` is the algebra of noncommutative formal power
  series in `q, p`: the free algebra embeds in it. `ofMA : ℂ[FreeMonoid gen] → Elt`
  (evaluation of a finitely supported function) is injective, additive and multiplicative
  (`ofMA_add`, `ofMA_mul` — `Fmul` is mathlib's convolution `MonoidAlgebra.mul_apply`
  restricted to the splittings), sends `single [g] 1` to `q`, `p` (`ofMA_q`, `ofMA_p`), and
  composed with `FreeAlgebra.equivMonoidAlgebraFreeMonoid` gives an injective map
  `FreeAlgebra ℂ gen → Elt` sending `ι gq ↦ q`, `ι gp ↦ p` (`ofFree_ι`, `ofFree_injective`,
  `ofFree_mul`). It is not surjective: the constant function `1` is not in the image
  (`ofMA_not_surjective`).

  Findings. All statements are true as stated. The Rocq header calls `Elt` "the free
  *-algebra" and an "infinite-dimensional" algebra of "operators"; what is constructed is the
  formal-power-series completion of the free algebra (the free algebra is the finitely
  supported part), with no Hilbert space, no operator `x p` on functions and no
  representation; "any ℓ² shift/multiplication representation is a quotient" is a comment,
  not a theorem of the file. Nothing here concerns ζ, its zeros or a spectrum: the content is
  that a noncommuting pair of self-adjoint elements exists in this algebra, so
  `xp_selfadj_iff_commute` has a case where `x p` fails to be self-adjoint.
  No `Admitted` in the Rocq file; Rocq uses `functional_extensionality` (Lean: `funext`).
-/
import TDLean.Spectral.BerryKeating
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Star.BigOperators

namespace TDLean.Spectral.BerryKeatingFree

open BerryKeating ComplexConjugate Finset

/-- The two letters. -/
inductive gen
  | gq
  | gp
  deriving DecidableEq

open gen

/-- Words in `gq, gp`. -/
abbrev word := List gen

/-- Coefficient functions. -/
abbrev Elt := word → ℂ

/-- Transcription of `Csum` (right fold of `+`). -/
def Csum (l : List ℂ) : ℂ := l.foldr (· + ·) 0

theorem Csum_eq_sum (l : List ℂ) : Csum l = l.sum := rfl

/-- Transcription of `splits` (`seq 0 (S n)` is `List.range (n + 1)`). -/
def splits (w : word) : List (word × word) :=
  (List.range (w.length + 1)).map fun k => (w.take k, w.drop k)

/-- Transcription of `Fadd`. -/
def Fadd (a b : Elt) : Elt := fun w => a w + b w

/-- Transcription of `Fdag`. -/
def Fdag (a : Elt) : Elt := fun w => conj (a w.reverse)

/-- Transcription of `Fmul`. -/
def Fmul (a b : Elt) : Elt := fun w => Csum ((splits w).map fun pr => a pr.1 * b pr.2)

/-- ORACLE: spectral-theory/BerryKeatingFree.v : Csum_conj. -/
theorem Csum_conj (l : List ℂ) : conj (Csum l) = Csum (l.map conj) := by
  simp only [Csum_eq_sum]; exact map_list_sum _ l

/-- ORACLE: spectral-theory/BerryKeatingFree.v : Csum_app. -/
theorem Csum_app (l1 l2 : List ℂ) : Csum (l1 ++ l2) = Csum l1 + Csum l2 := by
  simp [Csum_eq_sum]

/-- ORACLE: spectral-theory/BerryKeatingFree.v : Csum_rev. -/
theorem Csum_rev (l : List ℂ) : Csum l.reverse = Csum l := by
  simp [Csum_eq_sum]

/-- ORACLE: spectral-theory/BerryKeatingFree.v : rev_seq_0Sn. -/
theorem rev_seq_0Sn (n : ℕ) :
    (List.range (n + 1)).reverse = (List.range (n + 1)).map fun k => n - k := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_reverse, List.length_range] at h1
  simp [List.getElem_reverse]

/-- ORACLE: spectral-theory/BerryKeatingFree.v : splits_rev. -/
theorem splits_rev (w : word) :
    splits w.reverse = (splits w).reverse.map fun pr => (pr.2.reverse, pr.1.reverse) := by
  unfold splits
  rw [List.length_reverse, ← List.map_reverse, rev_seq_0Sn, List.map_map, List.map_map]
  apply List.map_congr_left
  intro k hk
  have hk' : k ≤ w.length := Nat.lt_succ_iff.1 (List.mem_range.1 hk)
  simp only [Function.comp, List.take_reverse, List.drop_reverse]

/-- ORACLE: spectral-theory/BerryKeatingFree.v : Fadd_comm. -/
theorem Fadd_comm (a b : Elt) : Fadd a b = Fadd b a := funext fun _ => add_comm _ _

/-- ORACLE: spectral-theory/BerryKeatingFree.v : Fdag_add. -/
theorem Fdag_add (a b : Elt) : Fdag (Fadd a b) = Fadd (Fdag a) (Fdag b) :=
  funext fun _ => map_add _ _ _

/-- ORACLE: spectral-theory/BerryKeatingFree.v : Fdag_invol. -/
theorem Fdag_invol (a : Elt) : Fdag (Fdag a) = a := funext fun w => by simp [Fdag]

/-- ORACLE: spectral-theory/BerryKeatingFree.v : Fdag_comp. -/
theorem Fdag_comp (a b : Elt) : Fdag (Fmul a b) = Fmul (Fdag b) (Fdag a) := by
  funext w
  simp only [Fdag, Fmul]
  rw [Csum_conj, List.map_map, splits_rev, List.map_map, List.map_reverse, Csum_rev]
  congr 1
  apply List.map_congr_left
  intro pr _
  simp [mul_comm]

/-- Transcription of `Free_DagAlg`. -/
def Free_DagAlg : DagAlg where
  Op := Elt
  Oadd := Fadd
  Ocomp := Fmul
  Odag := Fdag
  Oadd_comm := Fadd_comm
  Odag_add := Fdag_add
  Odag_comp := Fdag_comp
  Odag_invol := Fdag_invol

/-- The generator `q` (indicator of the word `[gq]`). -/
def q : Elt := fun w => if w = [gq] then 1 else 0

/-- The generator `p` (indicator of the word `[gp]`). -/
def p : Elt := fun w => if w = [gp] then 1 else 0

private theorem rev_eq_single {g : gen} {w : word} : w.reverse = [g] ↔ w = [g] := by
  constructor
  · intro h; simpa using congrArg List.reverse h
  · rintro rfl; rfl

/-- ORACLE: spectral-theory/BerryKeatingFree.v : q_selfadj. -/
theorem q_selfadj : SelfAdj Free_DagAlg q := by
  change Fdag q = q
  funext w; simp only [Fdag, q, rev_eq_single]; split_ifs <;> simp

/-- ORACLE: spectral-theory/BerryKeatingFree.v : p_selfadj. -/
theorem p_selfadj : SelfAdj Free_DagAlg p := by
  change Fdag p = p
  funext w; simp only [Fdag, p, rev_eq_single]; split_ifs <;> simp

/-- ORACLE: spectral-theory/BerryKeatingFree.v : qp_ne_pq.
The coefficients at `[gq, gp]` are `1` and `0`. -/
theorem qp_ne_pq : Fmul q p ≠ Fmul p q := by
  intro h
  have := congrFun h [gq, gp]
  simp [Fmul, splits, Csum, q, p, List.range_succ] at this

/-- ORACLE: spectral-theory/BerryKeatingFree.v : qp_not_selfadj. -/
theorem qp_not_selfadj : ¬ SelfAdj Free_DagAlg (Free_DagAlg.Ocomp q p) := fun h =>
  qp_ne_pq ((xp_selfadj_iff_commute Free_DagAlg q p q_selfadj p_selfadj).1 h)

/-- ORACLE: spectral-theory/BerryKeatingFree.v : symmetrised_selfadj_free. -/
theorem symmetrised_selfadj_free :
    SelfAdj Free_DagAlg (Free_DagAlg.Oadd (Free_DagAlg.Ocomp q p) (Free_DagAlg.Ocomp p q)) :=
  anticomm_selfadj Free_DagAlg q p q_selfadj p_selfadj

/-! ## mathlib: the free algebra embeds in `Elt` -/

/-- `Fmul` as a `Finset.range` sum. -/
theorem Fmul_eq_sum (a b : Elt) (w : word) :
    Fmul a b w = ∑ k ∈ range (w.length + 1), a (w.take k) * b (w.drop k) := by
  simp only [Fmul, Csum_eq_sum, splits, List.map_map]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

/-- Evaluation of a finitely supported coefficient function. -/
def ofMA (x : MonoidAlgebra ℂ (FreeMonoid gen)) : Elt := fun w => x (FreeMonoid.ofList w)

theorem ofMA_injective : Function.Injective ofMA := by
  intro x y h
  ext m
  exact congrFun h (FreeMonoid.toList m)

theorem ofMA_add (x y : MonoidAlgebra ℂ (FreeMonoid gen)) :
    ofMA (x + y) = Fadd (ofMA x) (ofMA y) := rfl

theorem ofMA_mul (x y : MonoidAlgebra ℂ (FreeMonoid gen)) :
    ofMA (x * y) = Fmul (ofMA x) (ofMA y) := by
  classical
  funext w
  rw [Fmul_eq_sum, ofMA]
  let f : ℕ → FreeMonoid gen × FreeMonoid gen :=
    fun k => (FreeMonoid.ofList (w.take k), FreeMonoid.ofList (w.drop k))
  have hinj : Set.InjOn f (range (w.length + 1)) := by
    intro i hi j hj hij
    have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have := congrArg (fun pr => (FreeMonoid.toList pr.1).length) hij
    simp only [f, FreeMonoid.toList_ofList, List.length_take] at this
    omega
  rw [MonoidAlgebra.mul_apply_antidiagonal x y _ ((range (w.length + 1)).image f),
    sum_image hinj]
  · rfl
  · rintro ⟨u, v⟩
    simp only [mem_image, mem_range, f]
    constructor
    · rintro ⟨k, -, hk⟩
      rw [Prod.mk.injEq] at hk
      rw [← hk.1, ← hk.2]
      change FreeMonoid.ofList (w.take k ++ w.drop k) = _
      rw [List.take_append_drop]
    · intro h
      have h' : u.toList ++ v.toList = w := by
        rw [← FreeMonoid.toList_mul, h]; rfl
      refine ⟨u.toList.length, ?_, ?_⟩
      · rw [← h', List.length_append]; omega
      · rw [← h']; simp

theorem ofMA_single (g : gen) :
    ofMA (MonoidAlgebra.single (FreeMonoid.of g) 1) = fun w => if w = [g] then 1 else 0 := by
  classical
  funext w
  change (Finsupp.single _ _ : FreeMonoid gen →₀ ℂ) _ = _
  rw [Finsupp.single_apply]
  congr 1
  apply propext
  constructor
  · intro h; simpa using (congrArg FreeMonoid.toList h).symm
  · intro h; subst h; rfl

theorem ofMA_q : ofMA (MonoidAlgebra.single (FreeMonoid.of gq) 1) = q := ofMA_single gq

theorem ofMA_p : ofMA (MonoidAlgebra.single (FreeMonoid.of gp) 1) = p := ofMA_single gp

/-- `Elt` is strictly larger than the free algebra: the constant `1` has infinite
support. -/
theorem ofMA_not_surjective : (fun _ => 1 : Elt) ∉ Set.range ofMA := by
  rintro ⟨x, hx⟩
  have hsub : (Set.univ : Set (FreeMonoid gen)) ⊆ x.support := by
    intro m _
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    have := congrFun hx (FreeMonoid.toList m)
    simp only [ofMA] at this
    rw [show FreeMonoid.ofList (FreeMonoid.toList m) = m from rfl] at this
    rw [this]; exact one_ne_zero
  have hfin : (Set.univ : Set (FreeMonoid gen)).Finite := x.support.finite_toSet.subset hsub
  have : Infinite (FreeMonoid gen) := by
    refine Infinite.of_injective (fun n : ℕ => FreeMonoid.ofList (List.replicate n gq)) ?_
    intro i j h
    simpa using congrArg (fun m => (FreeMonoid.toList m).length) h
  exact Set.infinite_univ hfin

/-- The free algebra `ℂ⟨q, p⟩` mapped into `Elt`. -/
noncomputable def ofFree (x : FreeAlgebra ℂ gen) : Elt :=
  ofMA (FreeAlgebra.equivMonoidAlgebraFreeMonoid x)

theorem ofFree_injective : Function.Injective ofFree :=
  ofMA_injective.comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective

theorem ofFree_mul (x y : FreeAlgebra ℂ gen) : ofFree (x * y) = Fmul (ofFree x) (ofFree y) := by
  simp [ofFree, map_mul, ofMA_mul]

theorem ofFree_ι (g : gen) :
    ofFree (FreeAlgebra.ι ℂ g) = ofMA (MonoidAlgebra.single (FreeMonoid.of g) 1) := by
  simp [ofFree, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

theorem ofFree_ι_gq : ofFree (FreeAlgebra.ι ℂ gq) = q := by rw [ofFree_ι, ofMA_q]

theorem ofFree_ι_gp : ofFree (FreeAlgebra.ι ℂ gp) = p := by rw [ofFree_ι, ofMA_p]

end TDLean.Spectral.BerryKeatingFree
