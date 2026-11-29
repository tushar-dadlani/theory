import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# The Hodge conjecture: the part that can be stated today

The Clay statement (P. Deligne, *The Hodge conjecture*): on a non-singular complex projective
variety `X`, every Hodge class is a rational linear combination of classes of algebraic cycles.
In symbols: for every `k`, the ℚ-span of the cycle classes `cl(Z) ∈ H^{2k}(X, ℚ)` of the
codimension-`k` subvarieties `Z ⊆ X` equals `Hdg^k(X) = H^{2k}(X, ℚ) ∩ H^{k,k}(X)`, where
`H^{2k}(X, ℂ) = ⊕_{p+q=2k} H^{p,q}(X)` is the Hodge decomposition.

**It cannot be stated faithfully against the pinned mathlib.** Missing, in order of need:

1. complex projective varieties as compact complex manifolds (mathlib has schemes, `Proj`, and
   complex manifolds, but no analytification functor or GAGA);
2. `H^{2k}(X, ℚ)`: mathlib has singular *homology* (`AlgebraicTopology/SingularHomology`), not
   singular cohomology with coefficients, nor the comparison with de Rham cohomology;
3. the Hodge decomposition (harmonic forms, Kähler identities): absent;
4. algebraic cycles, and the cycle class map to `H^{2k}(X, ℚ)`: absent.

What *is* stated here is the linear-algebra core, which is exact:

* `HodgeStructure V n`: a rational Hodge structure of weight `n` on a ℚ-vector space `V`, given
  by ℂ-subspaces `H p q` of `V_ℂ = ℂ ⊗[ℚ] V`, which are the whole of `V_ℂ` as an internal direct
  sum over `p + q = n`, with complex conjugation swapping `H p q` and `H q p`.
* `hodgeClasses H k`: the ℚ-subspace `{v ∈ V | 1 ⊗ v ∈ H k k}` (for weight `2k`).
* `HodgeFor H Alg`: the classes in `Alg` span exactly the Hodge classes.

The Hodge conjecture is `∀ X k, HodgeFor (Hodge structure on H^{2k}(X, ℚ)) (cycle classes)`;
items 1–4 are what is needed to plug `X` in. The inclusion "span ≤ Hodge classes" is a theorem
(cycle classes are Hodge classes); the conjecture is the reverse inclusion. Known cases:
`k = 1` (Lefschetz (1,1)), hence `k = dim X − 1` (hard Lefschetz). Mathlib has none of them.
-/

namespace TDLean.Millennium.Hodge

open TensorProduct

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

/-- Complex conjugation on `ℂ ⊗[ℚ] V`, as a ℚ-linear map. -/
noncomputable def conjV : (ℂ ⊗[ℚ] V) →ₗ[ℚ] (ℂ ⊗[ℚ] V) :=
  TensorProduct.map ((starRingEnd ℂ : ℂ →+* ℂ).toAddMonoidHom.toRatLinearMap) LinearMap.id

/-- A rational Hodge structure of weight `n`. -/
structure HodgeStructure (n : ℤ) where
  /-- the `(p, q)` piece of `V_ℂ` -/
  H : ℤ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)
  /-- `V_ℂ = ⊕_{p+q=n} H^{p,q}` -/
  decomp : DirectSum.IsInternal (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} => H pq.1.1 pq.1.2)
  /-- `conj H^{p,q} = H^{q,p}` -/
  conj : ∀ p q, conjV V '' (H p q : Set (ℂ ⊗[ℚ] V)) = H q p

variable {V}

/-- The Hodge classes of a Hodge structure of weight `2k`: rational vectors of type `(k, k)`. -/
noncomputable def hodgeClasses {k : ℤ} (Hs : HodgeStructure V (2 * k)) : Submodule ℚ V :=
  ((Hs.H k k).restrictScalars ℚ).comap (TensorProduct.mk ℚ ℂ V 1)

/-- The Hodge statement for one Hodge structure and one set of "algebraic" classes. -/
def HodgeFor {k : ℤ} (Hs : HodgeStructure V (2 * k)) (Alg : Set V) : Prop :=
  Submodule.span ℚ Alg = hodgeClasses Hs

theorem mem_hodgeClasses {k : ℤ} (Hs : HodgeStructure V (2 * k)) (v : V) :
    v ∈ hodgeClasses Hs ↔ (1 : ℂ) ⊗ₜ[ℚ] v ∈ Hs.H k k := Iff.rfl

/-! ## Sanity: the weight-0 Hodge structure `ℚ(0)` -/

theorem conjV_conjV (x : ℂ ⊗[ℚ] V) : conjV V (conjV V x) = x := by
  have h : (conjV V).comp (conjV V) = LinearMap.id := by
    apply TensorProduct.ext'
    intro a v
    simp [conjV]
  exact congrArg (fun f => f x) h

theorem conjV_surjective : Function.Surjective (conjV V) :=
  fun x => ⟨conjV V x, conjV_conjV x⟩

/-- `H^{0,0} = V_ℂ`, all other pieces `0`. -/
noncomputable def pieces0 (p q : ℤ) : Submodule ℂ (ℂ ⊗[ℚ] V) :=
  if p = 0 ∧ q = 0 then ⊤ else ⊥

/-- **Hodge structures exist**: every ℚ-vector space carries the weight-0 structure
`V_ℂ = H^{0,0}`. -/
noncomputable def weight0 : HodgeStructure V 0 where
  H := pieces0
  decomp := by
    set i0 : {pq : ℤ × ℤ // pq.1 + pq.2 = 0} := ⟨(0, 0), rfl⟩
    have hf : ∀ i : {pq : ℤ × ℤ // pq.1 + pq.2 = 0},
        pieces0 (V := V) i.1.1 i.1.2 = if i = i0 then ⊤ else ⊥ := by
      rintro ⟨⟨p, q⟩, hpq⟩
      simp only [pieces0, i0, Subtype.mk.injEq, Prod.mk.injEq]
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    simp only [hf]
    refine ⟨?_, ?_⟩
    · rw [iSupIndep_def]
      intro i
      by_cases hi : i = i0
      · have : (⨆ (j) (_ : j ≠ i), (if j = i0 then ⊤ else ⊥ : Submodule ℂ (ℂ ⊗[ℚ] V))) = ⊥ := by
          refine le_bot_iff.mp (iSup₂_le fun j hj => ?_)
          rw [if_neg (hi ▸ hj)]
        rw [this]; exact disjoint_bot_right
      · rw [if_neg hi]; exact disjoint_bot_left
    · exact eq_top_iff.mpr (le_iSup_of_le i0 (by simp))
  conj p q := by
    unfold pieces0
    by_cases h : p = 0 ∧ q = 0
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
      simp only [Submodule.top_coe, Set.image_univ]
      exact Set.range_eq_univ.mpr conjV_surjective
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
      simp

/-- In weight 0 every rational vector is a Hodge class. -/
theorem hodgeClasses_weight0 : hodgeClasses (k := 0) (weight0 (V := V)) = ⊤ := by
  ext v
  simp [mem_hodgeClasses, weight0, pieces0]

end TDLean.Millennium.Hodge
