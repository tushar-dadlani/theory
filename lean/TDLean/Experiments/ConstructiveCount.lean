import TDLean.Experiments.CoqCover1
import TDLean.Experiments.PLDDT
import TDLean.Core.FiniteBridge

/-!
# Experiments: constructive counterparts of the `Finset.range` sums (step 4)

`CoqCover1.gsum` and `PLDDT.radius` are sums over `Finset.range n` (choice in the definition,
through `List.nodup_range`), and `PLDDT.radius` also uses the lattice `|·|` on `ℤ`. The
counterparts use the core range sum `TDLean.Core.FiniteRange.sumRange` and `Int.natAbs`:

* `gsum_*_constructive` (6): the `gsum` lemmas for `sumRange`;
* `radiusC`, `stabilityC`, `IsOrderedC`, `specC`, `PredictsOrderC`: the `Spectral.v`
  definitions over `sumRange`, and the 9 `PLDDT` results for them.

All counterparts are within `[propext, Quot.sound]`. The bridges `gsum_eq_sumRange`,
`radius_eq_radiusC`, `stability_eq_stabilityC`, `isOrdered_iff_isOrderedC`, `spec_eq_specC`
and the `…_of_constructive` lemmas recover the originals (they use choice, as the originals do).
-/

namespace TDLean.Experiments.ConstructiveCount

open TDLean.Core.Finite

/-! ## `CoqCover1.gsum` -/

section Gsum

theorem gsum_ext_constructive (n : ℕ) (f g : ℕ → ℤ) (h : ∀ j, j < n → f j = g j) :
    sumRange n f = sumRange n g := sumRange_congr h

theorem gsum_zero_constructive (n : ℕ) (g : ℕ → ℤ) (h : ∀ j, j < n → g j = 0) :
    sumRange n g = 0 := sumRange_eq_zero h

theorem gsum_le_constructive (n : ℕ) (f g : ℕ → ℤ) (h : ∀ j, j < n → f j ≤ g j) :
    sumRange n f ≤ sumRange n g := sumRange_le h

theorem gsum_nonneg_constructive (n : ℕ) (g : ℕ → ℤ) (h : ∀ j, j < n → 0 ≤ g j) :
    0 ≤ sumRange n g := sumRange_nonneg h

theorem gsum_split_constructive {n i : ℕ} (g : ℕ → ℤ) (hi : i < n) :
    sumRange n g = g i + sumRange n (fun j => if i = j then 0 else g j) := sumRange_split g hi

theorem gsum_two_points_constructive {n p q : ℕ} (g : ℕ → ℤ) (hp : p < n) (hq : q < n)
    (hpq : p ≠ q) (hz : ∀ j, j < n → j ≠ p → j ≠ q → g j = 0) : sumRange n g = g p + g q :=
  sumRange_eq_add_of_two hp hq hpq hz

open TDLean.Experiments.CoqCover1

/-- Bridge: `gsum` is the core range sum. -/
theorem gsum_eq_sumRange (n : ℕ) (g : ℕ → ℤ) : gsum n g = sumRange n g :=
  (sumRange_eq_sum_range n g).symm

theorem gsum_ext_of_constructive (n : ℕ) (f g : ℕ → ℤ) (h : ∀ j, j < n → f j = g j) :
    gsum n f = gsum n g := by
  rw [gsum_eq_sumRange, gsum_eq_sumRange]; exact gsum_ext_constructive n f g h

theorem gsum_zero_of_constructive (n : ℕ) (g : ℕ → ℤ) (h : ∀ j, j < n → g j = 0) :
    gsum n g = 0 := by
  rw [gsum_eq_sumRange]; exact gsum_zero_constructive n g h

theorem gsum_le_of_constructive (n : ℕ) (f g : ℕ → ℤ) (h : ∀ j, j < n → f j ≤ g j) :
    gsum n f ≤ gsum n g := by
  rw [gsum_eq_sumRange, gsum_eq_sumRange]; exact gsum_le_constructive n f g h

theorem gsum_nonneg_of_constructive (n : ℕ) (g : ℕ → ℤ) (h : ∀ j, j < n → 0 ≤ g j) :
    0 ≤ gsum n g := by
  rw [gsum_eq_sumRange]; exact gsum_nonneg_constructive n g h

theorem gsum_split_of_constructive {n i : ℕ} (g : ℕ → ℤ) (hi : i < n) :
    gsum n g = g i + gsum n (fun j => if i = j then 0 else g j) := by
  rw [gsum_eq_sumRange, gsum_eq_sumRange]; exact gsum_split_constructive g hi

theorem gsum_two_points_of_constructive {n p q : ℕ} (g : ℕ → ℤ) (hp : p < n) (hq : q < n)
    (hpq : p ≠ q) (hz : ∀ j, j < n → j ≠ p → j ≠ q → g j = 0) : gsum n g = g p + g q := by
  rw [gsum_eq_sumRange]; exact gsum_two_points_constructive g hp hq hpq hz

end Gsum

/-! ## `PLDDT` (`Spectral.v`) over `sumRange` -/

section PLDDT

open TDLean.Experiments.PLDDT

/-- `Spectral.v:108 gersh_radius`, over `sumRange`, with `Int.natAbs` for `|·|`. -/
def radiusC (D : Mat) (n i : ℕ) : ℤ :=
  sumRange n fun j => if i = j then 0 else ((D i j).natAbs : ℤ)

/-- `Spectral.v:112 stability`. -/
def stabilityC (D : Mat) (n i : ℕ) : ℤ := D i i - radiusC D n i

/-- `Spectral.v:115 is_ordered`. -/
def IsOrderedC (D : Mat) (n i : ℕ) : Prop := stabilityC D n i > 0

/-- `Spectral.v:129 Spec`. -/
def specC (D : Mat) (n : ℕ) : List SignClass :=
  (List.range n).map fun i => if stabilityC D n i > 0 then .Ordered else .Transition

/-- `Spectral.v:353 PredictsOrder`. -/
def PredictsOrderC (D : Mat) (n : ℕ) (plddt : ℕ → ℤ) (τ : ℤ) : Prop :=
  ∀ i < n, IsOrderedC D n i → plddt i ≥ τ

theorem spec_length_radius_nonneg_constructive (D : Mat) (n i : ℕ) :
    (specC D n).length = n ∧ 0 ≤ radiusC D n i := by
  refine ⟨by rw [specC, List.length_map, List.length_range], sumRange_nonneg fun j _ => ?_⟩
  cases Nat.decEq i j with
  | isTrue e => exact Int.le_of_eq (if_pos e).symm
  | isFalse e => rw [if_neg e]; exact Int.natCast_nonneg _

theorem tridiag_radius_interior_constructive (h : ℕ → ℤ) (c : ℤ) {n i : ℕ}
    (hi : Interior n i) : radiusC (tridiag h c) n i = 2 * (c.natAbs : ℤ) := by
  obtain ⟨hlo, hhi⟩ := hi
  unfold radiusC
  rw [sumRange_eq_add_of_two (p := i - 1) (q := i + 1) (by omega) hhi (by omega)]
  · have e1 : tridiag h c i (i - 1) = c := by
      unfold tridiag
      rw [if_neg (show i ≠ i - 1 by omega), if_pos (Or.inr (show i = i - 1 + 1 by omega))]
    have e2 : tridiag h c i (i + 1) = c := by
      unfold tridiag
      rw [if_neg (show i ≠ i + 1 by omega), if_pos (Or.inl rfl)]
    rw [if_neg (show i ≠ i - 1 by omega), if_neg (show i ≠ i + 1 by omega), e1, e2, Int.two_mul]
  · intro j _ h1 h2
    cases Nat.decEq i j with
    | isTrue e => rw [if_pos e]
    | isFalse e =>
      rw [if_neg e]
      have : tridiag h c i j = 0 := by
        unfold tridiag
        rw [if_neg e, if_neg (fun hor => hor.elim (fun h' => h2 (by omega))
          (fun h' => h1 (by omega)))]
      rw [this]; rfl

theorem tridiag_stability_interior_constructive (h : ℕ → ℤ) (c : ℤ) {n i : ℕ}
    (hi : Interior n i) : stabilityC (tridiag h c) n i = h i - 2 * (c.natAbs : ℤ) := by
  rw [stabilityC, tridiag_radius_interior_constructive h c hi]
  unfold tridiag; rw [if_pos rfl]

theorem rank_invariance_constructive (h : ℕ → ℤ) (c : ℤ) {n i j : ℕ} (hi : Interior n i)
    (hj : Interior n j) :
    (stabilityC (tridiag h c) n i ≤ stabilityC (tridiag h c) n j ↔ h i ≤ h j) ∧
    (stabilityC (tridiag h c) n i < stabilityC (tridiag h c) n j ↔ h i < h j) ∧
    (IsOrderedC (tridiag h c) n i ↔ h i > 2 * (c.natAbs : ℤ)) := by
  unfold IsOrderedC
  rw [tridiag_stability_interior_constructive h c hi,
    tridiag_stability_interior_constructive h c hj]
  generalize ((c.natAbs : ℤ)) = C
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩⟩
    <;> omega

theorem threshold_shift_constructive (h : ℕ → ℤ) (c : ℤ) {n i j : ℕ} (hi : Interior n i)
    (hj : Interior n j) (hoi : IsOrderedC (tridiag h c) n i)
    (hoj : ¬ IsOrderedC (tridiag h c) n j) : h i - h j > 0 := by
  have h1 := (rank_invariance_constructive h c hi hj).2.2.1 hoi
  have h2 : ¬ h j > 2 * (c.natAbs : ℤ) := fun e =>
    hoj ((rank_invariance_constructive h c hj hi).2.2.2 e)
  generalize ((c.natAbs : ℤ)) = C at h1 h2
  omega

theorem stability_antitone_constructive (D D' : Mat) (n i : ℕ) (hd : D' i i = D i i)
    (hoff : ∀ j < n, j ≠ i → (D i j).natAbs ≤ (D' i j).natAbs) :
    stabilityC D' n i ≤ stabilityC D n i := by
  have : radiusC D n i ≤ radiusC D' n i := sumRange_le fun j hj => by
    cases Nat.decEq i j with
    | isTrue e => exact Int.le_of_eq ((if_pos e).trans (if_pos e).symm)
    | isFalse e =>
      rw [if_neg e, if_neg e]; exact Int.ofNat_le.2 (hoff j hj (Ne.symm e))
  unfold stabilityC
  rw [hd]
  omega

theorem more_contacts_lowers_stability_constructive (h : ℕ → ℤ) (c : ℤ)
    (adj adj' : ℕ → ℕ → Bool) (n i : ℕ)
    (hmono : ∀ j < n, j ≠ i → adj i j = true → adj' i j = true) :
    stabilityC (contactOp h c adj') n i ≤ stabilityC (contactOp h c adj) n i := by
  apply stability_antitone_constructive
  · unfold contactOp; rw [if_pos rfl, if_pos rfl]
  · intro j hj hne
    unfold contactOp
    rw [if_neg (Ne.symm hne), if_neg (Ne.symm hne)]
    cases ha : adj i j with
    | true => exact Nat.le_of_eq (by rw [hmono j hj hne ha])
    | false =>
      rw [if_neg (by decide)]
      exact Nat.zero_le _

theorem predictsOrder_not_vacuous_constructive :
    ∃ D n plddt τ, ¬ PredictsOrderC D n plddt τ := by
  refine ⟨tridiag (fun _ => 1000) 0, 3, fun _ => 0, 1, fun hp => ?_⟩
  have hi : Interior 3 1 := ⟨by decide, by decide⟩
  have hord : IsOrderedC (tridiag (fun _ => 1000) 0) 3 1 :=
    (rank_invariance_constructive _ _ hi hi).2.2.2 (by decide)
  exact absurd (hp 1 (by decide) hord) (by decide)

theorem demo_constructive :
    radiusC (tridiag demoH 100) 3 1 = 200 ∧ stabilityC (tridiag demoH 100) 3 1 = -4700 ∧
    specC (tridiag demoH 100) 3 = [.Ordered, .Transition, .Ordered] :=
  ⟨by decide, by decide, by decide⟩

/-! ### Bridges -/

theorem radius_eq_radiusC (D : Mat) (n i : ℕ) : radius D n i = radiusC D n i := by
  rw [radius, radiusC, sumRange_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · exact Int.abs_eq_natAbs _

theorem stability_eq_stabilityC (D : Mat) (n i : ℕ) : stability D n i = stabilityC D n i := by
  rw [stability, stabilityC, radius_eq_radiusC]

theorem isOrdered_iff_isOrderedC (D : Mat) (n i : ℕ) : IsOrdered D n i ↔ IsOrderedC D n i := by
  rw [IsOrdered, IsOrderedC, stability_eq_stabilityC]

theorem spec_eq_specC (D : Mat) (n : ℕ) : spec D n = specC D n := by
  unfold spec specC
  simp only [stability_eq_stabilityC]

theorem predictsOrder_iff_predictsOrderC (D : Mat) (n : ℕ) (plddt : ℕ → ℤ) (τ : ℤ) :
    PredictsOrder D n plddt τ ↔ PredictsOrderC D n plddt τ := by
  unfold PredictsOrder PredictsOrderC
  simp only [isOrdered_iff_isOrderedC]

theorem spec_length_radius_nonneg_of_constructive (D : Mat) (n i : ℕ) :
    (spec D n).length = n ∧ 0 ≤ radius D n i := by
  rw [spec_eq_specC, radius_eq_radiusC]; exact spec_length_radius_nonneg_constructive D n i

theorem tridiag_radius_interior_of_constructive (h : ℕ → ℤ) (c : ℤ) {n i : ℕ}
    (hi : Interior n i) : radius (tridiag h c) n i = 2 * |c| := by
  rw [radius_eq_radiusC, tridiag_radius_interior_constructive h c hi, Int.abs_eq_natAbs]

theorem tridiag_stability_interior_of_constructive (h : ℕ → ℤ) (c : ℤ) {n i : ℕ}
    (hi : Interior n i) : stability (tridiag h c) n i = h i - 2 * |c| := by
  rw [stability_eq_stabilityC, tridiag_stability_interior_constructive h c hi,
    Int.abs_eq_natAbs]

theorem rank_invariance_of_constructive (h : ℕ → ℤ) (c : ℤ) {n i j : ℕ} (hi : Interior n i)
    (hj : Interior n j) :
    (stability (tridiag h c) n i ≤ stability (tridiag h c) n j ↔ h i ≤ h j) ∧
    (stability (tridiag h c) n i < stability (tridiag h c) n j ↔ h i < h j) ∧
    (IsOrdered (tridiag h c) n i ↔ h i > 2 * |c|) := by
  rw [stability_eq_stabilityC, stability_eq_stabilityC, isOrdered_iff_isOrderedC,
    Int.abs_eq_natAbs]
  exact rank_invariance_constructive h c hi hj

theorem threshold_shift_of_constructive (h : ℕ → ℤ) (c : ℤ) {n i j : ℕ} (hi : Interior n i)
    (hj : Interior n j) (hoi : IsOrdered (tridiag h c) n i)
    (hoj : ¬ IsOrdered (tridiag h c) n j) : h i - h j > 0 := by
  rw [isOrdered_iff_isOrderedC] at hoi hoj
  exact threshold_shift_constructive h c hi hj hoi hoj

theorem stability_antitone_of_constructive (D D' : Mat) (n i : ℕ) (hd : D' i i = D i i)
    (hoff : ∀ j < n, j ≠ i → |D i j| ≤ |D' i j|) : stability D' n i ≤ stability D n i := by
  rw [stability_eq_stabilityC, stability_eq_stabilityC]
  refine stability_antitone_constructive D D' n i hd fun j hj hne => ?_
  have := hoff j hj hne
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
  exact Int.ofNat_le.1 this

theorem more_contacts_lowers_stability_of_constructive (h : ℕ → ℤ) (c : ℤ)
    (adj adj' : ℕ → ℕ → Bool) (n i : ℕ)
    (hmono : ∀ j < n, j ≠ i → adj i j = true → adj' i j = true) :
    stability (contactOp h c adj') n i ≤ stability (contactOp h c adj) n i := by
  rw [stability_eq_stabilityC, stability_eq_stabilityC]
  exact more_contacts_lowers_stability_constructive h c adj adj' n i hmono

theorem predictsOrder_not_vacuous_of_constructive :
    ∃ D n plddt τ, ¬ PredictsOrder D n plddt τ := by
  obtain ⟨D, n, plddt, τ, h⟩ := predictsOrder_not_vacuous_constructive
  exact ⟨D, n, plddt, τ, by rwa [predictsOrder_iff_predictsOrderC]⟩

theorem demo_of_constructive :
    radius (tridiag demoH 100) 3 1 = 200 ∧ stability (tridiag demoH 100) 3 1 = -4700 ∧
    spec (tridiag demoH 100) 3 = [.Ordered, .Transition, .Ordered] := by
  rw [radius_eq_radiusC, stability_eq_stabilityC, spec_eq_specC]
  exact demo_constructive

end PLDDT

end TDLean.Experiments.ConstructiveCount
