/-
  TDLean.Spectral.AdjRatioBreak

  ORACLE: spectral-theory/AdjRatioBreak.v

  WHAT IS PROVED. In the convolution ring `ℤ[Adj G]` (`Adj G = WithZero G`, functions
  `WithZero G → ℤ`, convolution `MonoidAlgebraZero.conv`, group-likes as in `GroupLike`):
  * for any finite `G` with an arbitrary `Mul` (Rocq section `AdjRatioBreak`): `δ₀` is
    group-like (`azero_grouplike`) but `b ⋆ δ₀ ≠ δ_{↑e}` for every `b` and every `e : G`
    (`azero_no_inverse`); together with `|Adj G| = |G| + 1` this is `adj_ratio_break`;
  * for a finite commutative group `G` (Rocq section `AdjInvertibleGrouplikes`: associativity,
    commutativity, left identity, left inverses): `δ_g ⋆ δ_{g⁻¹} = δ_e`
    (`aelt_grouplike_invertible`), `δ_g ⋆ δ_h = δ_{gh}` (`delta_aelt_hom`), `g ↦ δ_g` is
    injective (`delta_aelt_inj`), and `δ_m` has a convolution inverse iff `m ∈ G`
    (`invertible_grouplike_iff`), all four collected in `invertible_grouplikes_iso_G`.

  MATHLIB IDENTIFICATIONS (via `HopfGroupAlgebraGen.toMA :
  (M → ℤ) ≃ₗ[ℤ] MonoidAlgebra ℤ M`,
  `G` a finite commutative monoid where needed).
  * `single 0 1 ∈ MonoidAlgebra ℤ (WithZero G)` is `IsGroupLikeElem` for mathlib's bialgebra
    (`isGroupLikeElem_single_zero`) and not a unit (`not_isUnit_single_zero`).
  * Hence no Hopf algebra structure on `MonoidAlgebra ℤ (WithZero G)` makes `single 0 1`
    group-like (`no_hopf_structure`, via mathlib's `IsGroupLikeElem.isUnit`); in particular
    none extends mathlib's bialgebra. This is the precise form of "bialgebra, never Hopf".
  * For `G` a commutative group: `IsUnit (single m 1) ↔ IsUnit m ↔ m ≠ 0`
    (`isUnit_single_iff`, `invertible_grouplike_iff_isUnit`), and the invertible group-likes
    are indexed by `(WithZero G)ˣ ≃* G` (mathlib `WithZero.unitsWithZeroEquiv`,
    `invertibleIndex_equiv`).

  FINDINGS. All results true and faithfully stated. `azero_no_inverse` uses neither the
  group laws nor commutativity, and holds for every candidate identity `e` (the Rocq `geG` is
  arbitrary there). Rocq's "ratio pinned at `(|G|+1) : |G|`" is proved only as the four
  conjuncts above; the honest count of invertible group-likes is `(WithZero G)ˣ ≃* G`. The
  list-length statement `length (aelts gelts) = S (length gelts)` is kept for the Rocq
  enumeration (`aelts_length`) and also given as `Fintype.card`. Lean: `[propext,
  Classical.choice, Quot.sound]` at most.
-/
import TDLean.Spectral.MonoidAlgebraZero
import TDLean.Spectral.GroupLike
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.Algebra.GroupWithZero.WithZero

namespace TDLean.Spectral.AdjRatioBreak

open Finset TDLean.Spectral.HopfGroupAlgebraGen TDLean.Spectral.MonoidAlgebraZero
open TDLean.Spectral.GroupLike

set_option linter.unusedSectionVars false
-- Section hypotheses mirror the Rocq sections (finite carrier, decidable equality) uniformly.
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## Section `AdjRatioBreak`: `G` with an arbitrary product -/

section AdjRatioBreak

variable {G : Type*} [Mul G] [Fintype G] [DecidableEq G]

/-- The Rocq enumeration has length `|G| + 1` (`adj_card`, for any carrier). -/
theorem aelts_length (gelts : List G) : (aelts gelts).length = gelts.length + 1 := by
  simp [aelts]

/-- ORACLE: spectral-theory/AdjRatioBreak.v : azero_grouplike. -/
theorem azero_grouplike : grouplike (delta (0 : WithZero G)) := delta_grouplike _

/-- ORACLE: spectral-theory/AdjRatioBreak.v : azero_no_inverse.
`b ⋆ δ₀ = δ_{↑geG}` is impossible (for any `geG`). -/
theorem azero_no_inverse (geG : G) (b : WithZero G → ℤ) :
    ¬ ∀ g, conv b (delta (0 : WithZero G)) g = delta (geG : WithZero G) g := by
  intro hinv
  have h1 := hinv geG
  have h2 := gconv_zero_absorb b (geG : WithZero G)
  simp only [delta0] at h2
  rw [show delta (0 : WithZero G) = delta0 from rfl, h2] at h1
  simp [delta] at h1

/-- ORACLE: spectral-theory/AdjRatioBreak.v : adj_ratio_break.
The cardinality conjunct is stated for `Fintype.card` (see `aelts_length` for the list). -/
theorem adj_ratio_break (geG : G) :
    Fintype.card (WithZero G) = Fintype.card G + 1
    ∧ grouplike (delta (0 : WithZero G))
    ∧ ∀ b : WithZero G → ℤ,
        ¬ ∀ g, conv b (delta (0 : WithZero G)) g = delta (geG : WithZero G) g :=
  ⟨Fintype.card_option, azero_grouplike, azero_no_inverse geG⟩

end AdjRatioBreak

/-! ## mathlib: `ℤ[WithZero G]` is a bialgebra with a non-invertible group-like -/

section Mathlib

variable {G : Type*} [CommMonoid G] [Fintype G] [DecidableEq G]

theorem toMA_delta_zero :
    toMA (delta (0 : WithZero G)) = MonoidAlgebra.single (0 : WithZero G) (1 : ℤ) :=
  toMA_delta _

/-- `single 0 1` is group-like for mathlib's bialgebra on `MonoidAlgebra ℤ (WithZero G)`. -/
theorem isGroupLikeElem_single_zero :
    IsGroupLikeElem ℤ (MonoidAlgebra.single (0 : WithZero G) (1 : ℤ)) := by
  rw [← toMA_delta_zero, ← grouplike_iff_isGroupLikeElem]
  exact azero_grouplike

/-- `single 0 1` is not a unit of `MonoidAlgebra ℤ (WithZero G)`. -/
theorem not_isUnit_single_zero :
    ¬ IsUnit (MonoidAlgebra.single (0 : WithZero G) (1 : ℤ)) := by
  intro hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  apply azero_no_inverse (1 : G) (toMA.symm y)
  intro g
  have h : toMA (gconv (delta (0 : WithZero G)) (toMA.symm y)) = toMA gunit := by
    rw [toMA_gconv, toMA_delta_zero, LinearEquiv.apply_symm_apply, hy, toMA_gunit]
  rw [conv_eq_gconv, gconv_comm, toMA.injective h]
  rfl

/-- No Hopf algebra structure on `MonoidAlgebra ℤ (WithZero G)` has `single 0 1` group-like;
in particular none extends mathlib's bialgebra (where it is group-like,
`isGroupLikeElem_single_zero`). -/
theorem no_hopf_structure (S : HopfAlgebra ℤ (MonoidAlgebra ℤ (WithZero G)))
    (hS : @IsGroupLikeElem ℤ _ _ _ S.toModule S.toCoalgebra
      (MonoidAlgebra.single (0 : WithZero G) (1 : ℤ))) :
    False :=
  not_isUnit_single_zero (@IsGroupLikeElem.isUnit ℤ _ _ _ S _ hS)

end Mathlib

/-! ## Section `AdjInvertibleGrouplikes`: `G` a finite commutative group -/

section AdjInvertibleGrouplikes

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- ORACLE: spectral-theory/AdjRatioBreak.v : aelt_grouplike_invertible.
`δ_g ⋆ δ_{g⁻¹} = δ_e` (`gunit`). -/
theorem aelt_grouplike_invertible (g : G) (k : WithZero G) :
    conv (delta (g : WithZero G)) (delta ((g⁻¹ : G) : WithZero G)) k
      = gunit k := by
  rw [conv_eq_gconv, gconv_delta, ← WithZero.coe_mul, mul_inv_cancel, WithZero.coe_one]
  rfl

/-- ORACLE: spectral-theory/AdjRatioBreak.v : delta_aelt_hom. -/
theorem delta_aelt_hom (g h : G) (k : WithZero G) :
    conv (delta (g : WithZero G)) (delta (h : WithZero G)) k
      = delta ((g * h : G) : WithZero G) k := by
  rw [conv_eq_gconv, gconv_delta, WithZero.coe_mul]

/-- ORACLE: spectral-theory/AdjRatioBreak.v : delta_aelt_inj. -/
theorem delta_aelt_inj (g h : G)
    (H : ∀ k, delta (g : WithZero G) k = delta (h : WithZero G) k) : g = h := by
  have := H g
  by_contra hne
  simp [delta, Ne.symm hne] at this

/-- ORACLE: spectral-theory/AdjRatioBreak.v : invertible_grouplike_iff. -/
theorem invertible_grouplike_iff (m : WithZero G) :
    (∃ y : WithZero G → ℤ, ∀ k, conv (delta m) y k = gunit k) ↔ ∃ g : G, m = g := by
  constructor
  · rintro ⟨y, hy⟩
    induction m using WithZero.recZeroCoe with
    | zero =>
      exact (azero_no_inverse (1 : G) y fun g => by
        rw [conv_eq_gconv, gconv_comm, ← conv_eq_gconv, hy]; rfl).elim
    | coe g => exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, aelt_grouplike_invertible g⟩

/-- ORACLE: spectral-theory/AdjRatioBreak.v : invertible_grouplikes_iso_G.
The cardinality conjunct is stated for `Fintype.card`. -/
theorem invertible_grouplikes_iso_G :
    (∀ (g h : G) k, conv (delta (g : WithZero G)) (delta (h : WithZero G)) k
        = delta ((g * h : G) : WithZero G) k)
    ∧ (∀ g h : G, (∀ k, delta (g : WithZero G) k = delta (h : WithZero G) k) → g = h)
    ∧ (∀ m : WithZero G,
        (∃ y : WithZero G → ℤ, ∀ k, conv (delta m) y k = gunit k) ↔ ∃ g : G, m = g)
    ∧ Fintype.card (WithZero G) = Fintype.card G + 1 :=
  ⟨delta_aelt_hom, delta_aelt_inj, invertible_grouplike_iff, Fintype.card_option⟩

/-- `invertible_grouplike_iff` in mathlib's words: `δ_m` is invertible iff `m` is a unit. -/
theorem invertible_grouplike_iff_isUnit (m : WithZero G) :
    (∃ y : WithZero G → ℤ, ∀ k, conv (delta m) y k = gunit k) ↔ IsUnit m := by
  rw [invertible_grouplike_iff, isUnit_iff_ne_zero]
  induction m using WithZero.recZeroCoe with
  | zero => simp
  | coe g => simp

/-- In `MonoidAlgebra ℤ (WithZero G)`: `single m 1` is a unit iff `m` is. -/
theorem isUnit_single_iff (m : WithZero G) :
    IsUnit (MonoidAlgebra.single m (1 : ℤ)) ↔ IsUnit m := by
  rw [← invertible_grouplike_iff_isUnit]
  constructor
  · intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    refine ⟨toMA.symm y, fun k => ?_⟩
    have h : toMA (gconv (delta m) (toMA.symm y)) = toMA gunit := by
      rw [toMA_gconv, toMA_delta, LinearEquiv.apply_symm_apply, hy, toMA_gunit]
    rw [conv_eq_gconv, toMA.injective h]
  · rintro ⟨y, hy⟩
    refine IsUnit.of_mul_eq_one (b := toMA y) ?_
    rw [← toMA_delta, ← toMA_gconv, ← toMA_gunit, ← conv_eq_gconv, funext hy]

/-- The invertible group-likes `δ_m` are indexed by `(WithZero G)ˣ ≃* G`. -/
def invertibleIndex_equiv : (WithZero G)ˣ ≃* G := WithZero.unitsWithZeroEquiv

end AdjInvertibleGrouplikes

end TDLean.Spectral.AdjRatioBreak
