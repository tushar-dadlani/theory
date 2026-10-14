/-
  TDLean.Spectral.GroupLike

  ORACLE: spectral-theory/GroupLike.v

  What the Rocq file proves. For a finite carrier `A` (decidable equality, duplicate-free
  complete enumeration `elts`) and a distinguished `e : A`, on `x : A → Z`:
  `grouplike x := Σ x = 1 ∧ ∀ m n, [m = n] x m = x m · x n` and
  `primitive x := Σ x = 0 ∧ ∀ m n, [m = n] x m = x m [e = n] + [e = m] x n`
  (the conditions `ε x = 1, Δ x = x ⊗ x` and `ε x = 0, Δ x = x ⊗ 1 + 1 ⊗ x` for the
  diagonal coproduct `Δ δ_m = δ_m ⊗ δ_m`, written in coordinates). Results: the `Aeq`
  lemmas (`Aeq_refl`, `Aeq_sym`, `Aeq_true`, `Aeq_false`), `sumf_cons`, `bigsum_delta`,
  `delta_expansion`, `sumf_nonzero_witness`, `delta_grouplike`, `grouplike_is_delta`,
  `grouplike_iff_delta` (group-likes are exactly the `δ_m`), `primitive_is_zero`,
  `delta_distinct`, `group_algebra_ratio_one`; and, for a binary operation `op` (no laws
  assumed), `grouplike_gconv_closed` and `grouplike_monoid_iso`. All 16 results are ported.

  Port. `elts` is `Finset.univ` of a `Fintype` (Rocq's `NoDup`/`elts_all`), `Aeq` is
  `decide (· = ·)`; the hypotheses `In m elts` are then always true and are dropped.
  `delta`, `bigsum`, `gconv`, `gunit`, `toMA` are reused from
  `TDLean.Spectral.HopfGroupAlgebraGen`. There `gconv` needs a `CommMonoid`, while the Rocq
  section `GroupLikeMonoid` assumes no law at all for `op`; the faithful lawless versions use
  `gconvOp op` (`gconvOp_mul : gconvOp (· * ·) = gconv`): `grouplike_gconv_closed_op`,
  `grouplike_monoid_iso_op`; `grouplike_gconv_closed`, `grouplike_monoid_iso` are their
  `CommMonoid` specialisations (the Rocq names).

  mathlib identifications (via `toMA : (A → ℤ) ≃ₗ[ℤ] MonoidAlgebra ℤ A` and
  `MonoidAlgebra.instCoalgebra`, the coalgebra with `Δ (single a 1) = single a 1 ⊗ single a 1`):
  * `grouplike_iff_isGroupLikeElem : grouplike x ↔ IsGroupLikeElem ℤ (toMA x)` — the Rocq
    coordinate condition is exactly mathlib's group-like predicate.
  * `primitive_iff : primitive e x ↔ (counit (toMA x) = 0 ∧
    comul (toMA x) = toMA x ⊗ₜ single e 1 + single e 1 ⊗ₜ toMA x)` (mathlib has no
    primitive-element predicate).
  * The tensor identification used is `finsuppTensorFinsupp'`
    (`(A →₀ ℤ) ⊗ (A →₀ ℤ) ≃ (A × A →₀ ℤ)`).

  Findings. All statements are true and correctly stated. `primitive_is_zero` uses only the
  diagonal condition at `(k, k)` (the augmentation hypothesis is not needed); it holds for
  every choice of `e`, which need not be a unit of any monoid. The "ratio 1" claim
  (`#group-likes = dim = |M|`) is proved by Rocq only as: deltas are group-like, every
  group-like is a delta, deltas span, distinct `m` give distinct deltas; the honest count
  is `grouplike_card : {x | grouplike x} ≃ A`. Axioms: the Rocq file is closed; Lean results
  report at most `[propext, Classical.choice, Quot.sound]` (LEDGER §2).
-/
import TDLean.Spectral.HopfGroupAlgebraGen
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.LinearAlgebra.DirectSum.Finsupp

namespace TDLean.Spectral.GroupLike

open Finset TDLean.Spectral.HopfGroupAlgebraGen TensorProduct

set_option linter.unusedSectionVars false
-- The section carries the Rocq section's standing hypotheses uniformly.
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

section GroupLike

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## `Aeq` basics (`Aeq = decide (· = ·)`) -/

/-- ORACLE: spectral-theory/GroupLike.v : Aeq_refl. -/
theorem Aeq_refl (m : A) : decide (m = m) = true := decide_eq_true rfl

/-- ORACLE: spectral-theory/GroupLike.v : Aeq_sym. -/
theorem Aeq_sym (m k : A) : decide (m = k) = decide (k = m) := by
  by_cases h : m = k <;> simp [h, eq_comm]

/-- ORACLE: spectral-theory/GroupLike.v : Aeq_true. -/
theorem Aeq_true (x y : A) (h : decide (x = y) = true) : x = y := of_decide_eq_true h

/-- ORACLE: spectral-theory/GroupLike.v : Aeq_false. -/
theorem Aeq_false (x y : A) (h : decide (x = y) = false) : x ≠ y := of_decide_eq_false h

/-- ORACLE: spectral-theory/GroupLike.v : sumf_cons (list sums). -/
theorem sumf_cons (a : A) (l : List A) (f : A → ℤ) :
    ((a :: l).map f).sum = f a + (l.map f).sum := by simp

/-! ## The bialgebra conditions -/

/-- ORACLE: spectral-theory/GroupLike.v : grouplike. `ε x = 1`, `Δ x = x ⊗ x` in
coordinates. -/
def grouplike (x : A → ℤ) : Prop :=
  bigsum x = 1 ∧ ∀ m n, (if m = n then x m else 0) = x m * x n

/-- ORACLE: spectral-theory/GroupLike.v : primitive. `ε x = 0`, `Δ x = x ⊗ 1 + 1 ⊗ x`
in coordinates, with `1 = δ_e`. -/
def primitive (e : A) (x : A → ℤ) : Prop :=
  bigsum x = 0 ∧ ∀ m n, (if m = n then x m else 0)
    = x m * (if e = n then 1 else 0) + (if e = m then 1 else 0) * x n

/-- ORACLE: spectral-theory/GroupLike.v : bigsum_delta. -/
theorem bigsum_delta (m : A) : bigsum (delta m) = 1 := by simp [bigsum, delta]

/-- ORACLE: spectral-theory/GroupLike.v : delta_expansion. The deltas span. -/
theorem delta_expansion (a : A → ℤ) (k : A) : a k = bigsum fun m => a m * delta m k := by
  simp [bigsum, delta]

/-- ORACLE: spectral-theory/GroupLike.v : sumf_nonzero_witness. -/
theorem sumf_nonzero_witness (l : List A) (x : A → ℤ) (h : (l.map x).sum ≠ 0) :
    ∃ m ∈ l, x m ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : x a = 0
    · rw [sumf_cons, ha, zero_add] at h
      obtain ⟨m, hm, hx⟩ := ih h
      exact ⟨m, List.mem_cons_of_mem _ hm, hx⟩
    · exact ⟨a, List.mem_cons_self .., ha⟩

/-! ## Group-likes are exactly the deltas -/

/-- ORACLE: spectral-theory/GroupLike.v : delta_grouplike. -/
theorem delta_grouplike (m : A) : grouplike (delta m) := by
  refine ⟨bigsum_delta m, fun p q => ?_⟩
  simp only [delta]
  by_cases hpq : p = q <;> by_cases hmp : m = p <;> simp_all

/-- ORACLE: spectral-theory/GroupLike.v : grouplike_is_delta. -/
theorem grouplike_is_delta (x : A → ℤ) (hx : grouplike x) : ∃ m, ∀ k, x k = delta m k := by
  obtain ⟨hsum, hdiag⟩ := hx
  obtain ⟨m0, -, hx0⟩ : ∃ m ∈ (univ : Finset A), x m ≠ 0 := by
    by_contra H; push_neg at H
    simp [bigsum, Finset.sum_eq_zero H] at hsum
  have h0 := hdiag m0 m0
  simp only [if_true] at h0
  have hx1 : x m0 = 1 := by
    have : x m0 * (x m0 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx0
    · linarith
  refine ⟨m0, fun k => ?_⟩
  simp only [delta]
  by_cases hk : m0 = k
  · subst hk; simpa using hx1
  · have := hdiag m0 k
    rw [if_neg hk, hx1, one_mul] at this
    rw [if_neg hk, this]

/-- ORACLE: spectral-theory/GroupLike.v : grouplike_iff_delta. -/
theorem grouplike_iff_delta (x : A → ℤ) : grouplike x ↔ ∃ m, ∀ k, x k = delta m k := by
  refine ⟨grouplike_is_delta x, fun ⟨m, hm⟩ => ?_⟩
  have : x = delta m := funext hm
  subst this; exact delta_grouplike m

/-! ## No nontrivial primitives -/

/-- ORACLE: spectral-theory/GroupLike.v : primitive_is_zero. -/
theorem primitive_is_zero (e : A) (x : A → ℤ) (hx : primitive e x) (k : A) : x k = 0 := by
  have h := hx.2 k k
  simp only [if_true] at h
  by_cases hek : e = k <;> simp only [hek, if_true, if_false] at h <;> linarith

/-! ## Ratio 1 -/

/-- ORACLE: spectral-theory/GroupLike.v : delta_distinct. -/
theorem delta_distinct (m m' : A) (hne : m ≠ m') : delta m m ≠ delta m' m := by
  simp [delta, Ne.symm hne]

/-- ORACLE: spectral-theory/GroupLike.v : group_algebra_ratio_one. -/
theorem group_algebra_ratio_one (e : A) :
    (∀ m : A, grouplike (delta m))
    ∧ (∀ x : A → ℤ, grouplike x → ∃ m, ∀ k, x k = delta m k)
    ∧ (∀ x : A → ℤ, primitive e x → ∀ k, x k = 0)
    ∧ (∀ (a : A → ℤ) k, a k = bigsum fun m => a m * delta m k)
    ∧ (∀ m m' : A, m ≠ m' → delta m m ≠ delta m' m) :=
  ⟨delta_grouplike, grouplike_is_delta, primitive_is_zero e, delta_expansion, delta_distinct⟩

/-- The honest count behind "ratio 1": the group-like elements are in bijection with `A`. -/
noncomputable def grouplike_card : {x : A → ℤ // grouplike x} ≃ A where
  toFun x := (grouplike_is_delta x.1 x.2).choose
  invFun m := ⟨delta m, delta_grouplike m⟩
  left_inv x := Subtype.ext (funext fun k => ((grouplike_is_delta x.1 x.2).choose_spec k).symm)
  right_inv m := by
    have h := (grouplike_is_delta (delta m) (delta_grouplike m)).choose_spec m
    set m' := (grouplike_is_delta (delta m) (delta_grouplike m)).choose
    by_contra hne
    simp only [delta, if_true] at h
    rw [if_neg hne] at h; exact one_ne_zero h

/-! ## mathlib: `grouplike` is `IsGroupLikeElem` in `MonoidAlgebra ℤ A` -/

theorem toMA_sum (x : A → ℤ) : toMA x = ∑ g, MonoidAlgebra.single g (x g) :=
  Finsupp.equivFunOnFinite_symm_eq_sum x

theorem counit_toMA' (x : A → ℤ) : Coalgebra.counit (R := ℤ) (toMA x) = bigsum x := by
  rw [toMA_sum, map_sum]
  simp [bigsum, MonoidAlgebra.counit_single]

/-- The tensor identification `(A →₀ ℤ) ⊗ (A →₀ ℤ) ≃ (A × A →₀ ℤ)`. -/
noncomputable abbrev E :
    MonoidAlgebra ℤ A ⊗[ℤ] MonoidAlgebra ℤ A ≃ₗ[ℤ] (A × A →₀ ℤ) :=
  finsuppTensorFinsupp' ℤ A A

theorem E_tmul (f g : MonoidAlgebra ℤ A) (m n : A) : E (f ⊗ₜ g) (m, n) = f m * g n :=
  finsuppTensorFinsupp'_apply_apply ℤ A A f g m n

theorem E_comul (x : A → ℤ) (m n : A) :
    E (Coalgebra.comul (R := ℤ) (toMA x)) (m, n) = if m = n then x m else 0 := by
  rw [toMA_sum, map_sum, map_sum, Finsupp.finset_sum_apply]
  have hc : ∀ g, Coalgebra.comul (R := ℤ) (MonoidAlgebra.single g (x g)) =
      MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single g (x g) := fun g => by
    rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]; rfl
  have hs : ∀ g, E (MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single g (x g)) (m, n) =
      if (g, g) = (m, n) then x g else 0 := fun g => by
    rw [E_tmul]; simp only [MonoidAlgebra.single_apply, Prod.mk.injEq]
    split_ifs <;> grind
  simp only [hc, hs, Prod.mk.injEq]
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [if_neg hmn]
    exact Finset.sum_eq_zero fun g _ => by
      rw [if_neg]; rintro ⟨h1, h2⟩; exact hmn (h1.symm.trans h2)

theorem toMA_comul_iff (x : A → ℤ) (T : MonoidAlgebra ℤ A ⊗[ℤ] MonoidAlgebra ℤ A) :
    Coalgebra.comul (R := ℤ) (toMA x) = T ↔
      ∀ m n, (if m = n then x m else 0) = E T (m, n) := by
  rw [← E.injective.eq_iff, Finsupp.ext_iff]
  simp only [Prod.forall, E_comul]

/-- `grouplike` is mathlib's `IsGroupLikeElem` for the coalgebra `MonoidAlgebra ℤ A`. -/
theorem grouplike_iff_isGroupLikeElem (x : A → ℤ) :
    grouplike x ↔ IsGroupLikeElem ℤ (toMA x) := by
  rw [isGroupLikeElem_iff, counit_toMA', toMA_comul_iff]
  simp only [grouplike, E_tmul, toMA_apply]

/-- `primitive e x` is `ε x = 0 ∧ Δ x = x ⊗ 1 + 1 ⊗ x` with `1 = single e 1`. -/
theorem primitive_iff (e : A) (x : A → ℤ) :
    primitive e x ↔ (Coalgebra.counit (R := ℤ) (toMA x) = 0 ∧
      Coalgebra.comul (R := ℤ) (toMA x) =
        toMA x ⊗ₜ MonoidAlgebra.single e 1 + MonoidAlgebra.single e 1 ⊗ₜ toMA x) := by
  rw [counit_toMA', toMA_comul_iff]
  simp only [primitive, map_add, Finsupp.add_apply, E_tmul, toMA_apply,
    Finsupp.single_apply]

end GroupLike

/-! ## Group-likes form a monoid isomorphic to `(A, op)` -/

section GroupLikeMonoid

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Convolution for an arbitrary binary operation (the Rocq `gconv` with section variable
`op`, no laws assumed). -/
def gconvOp (op : A → A → A) (a b : A → ℤ) : A → ℤ :=
  fun g => dsum fun x y => if op x y = g then a x * b y else 0

theorem gconvOp_mul {M : Type*} [CommMonoid M] [Fintype M] [DecidableEq M] :
    gconvOp (A := M) (· * ·) = gconv := rfl

theorem gconvOp_delta (op : A → A → A) (m n k : A) :
    gconvOp op (delta m) (delta n) k = delta (op m n) k := by
  simp only [gconvOp, dsum, bigsum, delta]
  rw [Finset.sum_eq_single m (fun x _ hx => Finset.sum_eq_zero fun y _ => by
      simp only [ite_eq_right_iff]; intro _; simp [Ne.symm hx])
    (by simp), Finset.sum_eq_single n (fun y _ hy => by simp [Ne.symm hy])
    (by simp)]
  simp

/-- `grouplike_gconv_closed` for a lawless `op`, as in the Rocq section. -/
theorem grouplike_gconv_closed_op (op : A → A → A) (a b : A → ℤ) (ha : grouplike a)
    (hb : grouplike b) : grouplike (gconvOp op a b) := by
  obtain ⟨m, hm⟩ := grouplike_is_delta a ha
  obtain ⟨n, hn⟩ := grouplike_is_delta b hb
  rw [funext hm, funext hn, funext (gconvOp_delta op m n)]
  exact delta_grouplike _

/-- `grouplike_monoid_iso` for a lawless `op` and arbitrary `e`. -/
theorem grouplike_monoid_iso_op (op : A → A → A) (e : A) :
    (∀ m n k, gconvOp op (delta m) (delta n) k = delta (op m n) k)
    ∧ (∀ k, delta e k = delta e k)
    ∧ (∀ m : A, grouplike (delta m))
    ∧ (∀ a b, grouplike a → grouplike b → grouplike (gconvOp op a b)) :=
  ⟨gconvOp_delta op, fun _ => rfl, delta_grouplike, grouplike_gconv_closed_op op⟩

variable {M : Type*} [CommMonoid M] [Fintype M] [DecidableEq M]

/-- ORACLE: spectral-theory/GroupLike.v : grouplike_gconv_closed. (Stated for the
`CommMonoid` convolution of `HopfGroupAlgebraGen`; the lawless version is
`grouplike_gconv_closed_op`. mathlib: `IsGroupLikeElem.mul` in the bialgebra
`MonoidAlgebra ℤ M`.) -/
theorem grouplike_gconv_closed (a b : M → ℤ) (ha : grouplike a) (hb : grouplike b) :
    grouplike (gconv a b) :=
  grouplike_gconv_closed_op (· * ·) a b ha hb

/-- ORACLE: spectral-theory/GroupLike.v : grouplike_monoid_iso. -/
theorem grouplike_monoid_iso :
    (∀ m n k : M, gconv (delta m) (delta n) k = delta (m * n) k)
    ∧ (∀ k : M, gunit k = delta 1 k)
    ∧ (∀ m : M, grouplike (delta m))
    ∧ (∀ a b : M → ℤ, grouplike a → grouplike b → grouplike (gconv a b)) :=
  ⟨gconv_delta, gunit_delta, delta_grouplike, grouplike_gconv_closed⟩

end GroupLikeMonoid

end TDLean.Spectral.GroupLike
