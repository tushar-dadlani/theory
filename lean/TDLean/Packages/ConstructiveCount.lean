import TDLean.Packages.DIM
import TDLean.Core.FiniteBridge

/-!
# Packages: constructive counterpart of `DIM.quorum_honest_overlap` (step 4)

`quorum_honest_overlap` is stated with `Finset` set difference (`Finset.instSDiff`, choice). The
counterpart takes the validator sets as duplicate-free lists and concludes with an explicit
honest validator in both quorums; it is proved by counting filters of `V`
(inclusion–exclusion, `TDLean.Core.FiniteList`). The `Finset` statement follows through
`Finset.toList` (choice).
-/

namespace TDLean.Packages.ConstructiveCount

open TDLean.Core.Finite

/-- **Two quorums share an honest validator**, for duplicate-free lists: if `s, t ⊆ V` each
  hold more than two thirds of `V` and the faulty set `F` at most a third, some `x ∈ s ∩ t` is
  not in `F`. -/
theorem quorum_honest_overlap_constructive {K : Type} [DecidableEq K] {V s t F : List K}
    (hV : V.Nodup) (hsN : s.Nodup) (htN : t.Nodup) (hs : ∀ x, x ∈ s → x ∈ V)
    (ht : ∀ x, x ∈ t → x ∈ V) (hs3 : 2 * V.length < 3 * s.length)
    (ht3 : 2 * V.length < 3 * t.length) (hF : 3 * F.length ≤ V.length) :
    ∃ x, x ∈ s ∧ x ∈ t ∧ x ∉ F := by
  let ps : K → Bool := fun x => decide (x ∈ s)
  let pt : K → Bool := fun x => decide (x ∈ t)
  let pF : K → Bool := fun x => decide (x ∈ F)
  have hA : (V.filter ps).length = s.length :=
    length_filter_eq_of_mem_iff hV hsN fun x =>
      ⟨fun h => ⟨hs x h, decide_eq_true h⟩, fun ⟨_, h⟩ => of_decide_eq_true h⟩
  have hB : (V.filter pt).length = t.length :=
    length_filter_eq_of_mem_iff hV htN fun x =>
      ⟨fun h => ⟨ht x h, decide_eq_true h⟩, fun ⟨_, h⟩ => of_decide_eq_true h⟩
  have hIE := length_filter_or_add_length_filter_and ps pt V
  have hor : (V.filter fun a => ps a || pt a).length ≤ V.length := List.length_filter_le _ _
  obtain ⟨W, hWdef⟩ : ∃ W, W = V.filter (fun a => ps a && pt a) := ⟨_, rfl⟩
  rw [← hWdef] at hIE
  have hW := length_filter_add_length_filter_not pF W
  have hWF : (W.filter pF).length ≤ F.length :=
    length_le_length_of_injOn id (nodup_filter _ (hWdef ▸ nodup_filter _ hV)) (fun _ _ _ _ e => e)
      (fun x hx => of_decide_eq_true (mem_filter_iff'.1 hx).2)
  have hpos : 0 < (W.filter fun a => !pF a).length := by
    omega
  obtain ⟨x, hx, hnF⟩ := length_filter_pos_iff.1 hpos
  rw [hWdef] at hx
  have hx' := (mem_filter_iff'.1 hx).2
  refine ⟨x, ?_, ?_, ?_⟩
  · cases h : ps x with
    | true => exact of_decide_eq_true h
    | false => rw [h, Bool.false_and] at hx'; exact absurd hx' (by decide)
  · cases h : pt x with
    | true => exact of_decide_eq_true h
    | false => rw [h, Bool.and_false] at hx'; exact absurd hx' (by decide)
  · intro hm
    have : pF x = true := decide_eq_true hm
    rw [this] at hnF
    exact absurd hnF (by decide)

theorem quorum_honest_overlap_of_constructive {K : Type} [DecidableEq K] {V s t F : Finset K}
    (hs : s ⊆ V) (ht : t ⊆ V) (hs3 : 2 * V.card < 3 * s.card) (ht3 : 2 * V.card < 3 * t.card)
    (hF : 3 * F.card ≤ V.card) : ((s ∩ t) \ F).Nonempty := by
  obtain ⟨x, hxs, hxt, hxF⟩ := quorum_honest_overlap_constructive (V := V.toList)
    (s := s.toList) (t := t.toList) (F := F.toList) (Finset.nodup_toList V)
    (Finset.nodup_toList s) (Finset.nodup_toList t)
    (fun x h => Finset.mem_toList.2 (hs (Finset.mem_toList.1 h)))
    (fun x h => Finset.mem_toList.2 (ht (Finset.mem_toList.1 h)))
    (by rwa [Finset.length_toList, Finset.length_toList])
    (by rwa [Finset.length_toList, Finset.length_toList])
    (by rwa [Finset.length_toList, Finset.length_toList])
  exact ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨Finset.mem_toList.1 hxs,
    Finset.mem_toList.1 hxt⟩, fun h => hxF (Finset.mem_toList.2 h)⟩⟩

end TDLean.Packages.ConstructiveCount
