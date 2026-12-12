/-
  TDLean.Category.FormalTower -- the axioms of `category-topos/` checked one by one:
  two inconsistent axiom sets, one degenerate one, false Admitted lemmas, and the
  provable ones proved.

  ORACLE: category-topos/FormalCategory.v, category-topos/Limit.v, category-topos/Limit2.v,
          category-topos/DiffFunctor.v, category-topos/SOL.v,
          category-topos/CapsuleCorrespondence.v

  FINDINGS.
  * `FormalCategory.v:239 Axiom godel_sentence` is **inconsistent**: take `S' := S`
    (`godel_sentence_inconsistent`); `GodelianOne` is self-referential, so the axiom alone
    proves `False`. Its other two axioms are theorems: `coq_is_self_referential`
    (`GodelianOne`) and `finite_kernel_halts` (the tower step empties the kernel, so every
    tower reaches its fixed point at step 1; `finite_kernel_halts`). The file calls
    `godel_sentence` "the only axiom". Its "category of formal systems" is the monoid of
    functions under composition; `godel_incompleteness` and `coq_is_incomplete` rest on the
    inconsistent axiom.
  * `Limit.v:306–315`: `G_const` with `0 < G < 1`, `G` a limit point of `F_level n =
    1 − 1/(n+1)`, and `G ≠ F_level n` for all `n`, is **inconsistent**: the only cluster
    value of an increasing sequence tending to 1 that is not a term is `1`
    (`limit_axioms_inconsistent`). `Limit2.v` is the same file without these axioms; its
    content is `F_level n ↑ 1` with gap `1/(n+1) → 0` (`F_level_facts`).
  * `DiffFunctor.v`: the three monoid-law axioms `diff_compose_assoc`,
    `diff_compose_id_left/right` follow from `diff_identity` and `diff_compose`
    (`diff_laws_derivable`); `tower_monotone` is `And.left`; and
    `sound_diff_preserves_layer` forces every in-span diff to act as the identity
    (`sound_diffs_trivial`), so `DIFF_FUNCTOR_MAIN`'s "regression-free" content is vacuous.
  * `SOL.v:101 confirmed_iff_explains` (Admitted) is **false**: `test_hypothesis` is the
    constant `Confirmed`, so it claims every predicate explains every observation set
    (`confirmed_iff_explains_false`); the file's context is inconsistent.
  * `CapsuleCorrespondence.v:149 unanimous_agreement` (Admitted) is **true**
    (`unanimous_agreement`): the modal vote's count dominates every candidate's.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.Filter.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import TDLean.Spectral.TowerConstruction

namespace TDLean.Category.FormalTower

open TDLean.Spectral.EigenSystem (FormalSystem tower_step tower)

/-! ## `FormalCategory.v` -/

/-- ORACLE: category-topos/FormalCategory.v : self_referential -/
def SelfReferential (S : FormalSystem) : Prop := ∀ p, S.domain p ∨ S.kernel p

/-- **`Axiom godel_sentence` is inconsistent**: for any self-referential `S` it gives `g` in
  the kernel, hence in the domain, and then `S' := S` violates "`S'.domain g → ¬ (S.domain ⊆
  S'.domain)`". `GodelianOne` is self-referential, so the axiom proves `False`.
  ORACLE: category-topos/FormalCategory.v : godel_sentence, godel_incompleteness,
  coq_is_incomplete -/
theorem godel_sentence_inconsistent :
    ¬ ∀ S : FormalSystem, SelfReferential S → ∃ g : ℕ, S.kernel g ∧
      ∀ S' : FormalSystem, S'.domain g → ¬ (∀ p, S.domain p → S'.domain p) := by
  intro h
  obtain ⟨g, hk, hS⟩ := h TDLean.Spectral.TowerConstruction.GodelianOne (fun _ => Or.inl trivial)
  exact hS _ (by trivial) (fun _ hp => hp)

/-- ORACLE: category-topos/FormalCategory.v : coq_is_self_referential -/
theorem coq_is_self_referential : ∃ S : FormalSystem, SelfReferential S :=
  ⟨TDLean.Spectral.TowerConstruction.GodelianOne, fun _ => Or.inl trivial⟩

/-- ORACLE: category-topos/FormalCategory.v : meta_domain, reaches_fixed_point -/
def ReachesFixedPoint (F : FormalSystem) (n : ℕ) : Prop := ∀ p, ¬ (tower F n).kernel p

/-- The tower step empties the kernel, since `kernel ⊆ domain`. -/
theorem tower_step_kernel_empty (F : FormalSystem) (p : ℕ) : ¬ (tower_step F).kernel p :=
  fun ⟨hk, hd⟩ => hd (F.kernel_in_domain p hk)

/-- **`Axiom finite_kernel_halts` is a theorem** (its own comment says it is "provable
  WITHOUT the Gödel axiom"): with bound `0` the kernel is already empty; otherwise one step
  suffices, for every `F`.
  ORACLE: category-topos/FormalCategory.v : finite_kernel_halts, finite_kernel -/
theorem finite_kernel_halts (F : FormalSystem) (bound : ℕ) (hb : ∀ p, F.kernel p → p < bound) :
    ∃ n ≤ bound, ReachesFixedPoint F n := by
  rcases Nat.eq_zero_or_pos bound with rfl | hpos
  · exact ⟨0, le_rfl, fun p hp => absurd (hb p hp) (Nat.not_lt_zero _)⟩
  · exact ⟨1, hpos, fun p => tower_step_kernel_empty F p⟩

/-! ## `Limit.v` -/

/-- ORACLE: category-topos/Limit.v : F_level (= Limit2.v : F_level) -/
noncomputable def Flevel (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)

theorem Flevel_strictMono : StrictMono Flevel := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold Flevel
  have : (1 : ℝ) / ((n + 1 : ℕ) + 1) < 1 / ((n : ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity); push_cast; linarith
  push_cast at this ⊢; linarith

/-- `F_level n ↑ 1`, gap `1/(n+1) > 0`, and the gap falls below any `ε > 0`.
  ORACLE: category-topos/Limit2.v : layers_to_infinity, F_level_increasing,
  F_level_lt_1, gap_vanishes -/
theorem F_level_facts :
    StrictMono Flevel ∧ (∀ n, Flevel n < 1) ∧ ∀ ε > (0 : ℝ), ∃ N, ∀ n ≥ N, 1 - Flevel n < ε := by
  refine ⟨Flevel_strictMono, fun n => ?_, fun ε hε => ?_⟩
  · unfold Flevel
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  unfold Flevel
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [sub_sub_cancel, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

/-- **The `G` axioms of `Limit.v` are inconsistent**: no `G < 1` that differs from every
  `F_level n` is approximated by them. (`G_unreachable` is not even needed.)
  ORACLE: category-topos/Limit.v : G_const, G_in_01, G_is_limit, G_not_formal,
  G_unreachable -/
theorem limit_axioms_inconsistent (G : ℝ) (hG : G < 1)
    (hlim : ∀ ε > 0, ∃ N, |Flevel N - G| < ε) (hnot : ∀ n, Flevel n ≠ G) : False := by
  set ε₀ := (1 - G) / 2 with hε₀
  have hε₀pos : 0 < ε₀ := by rw [hε₀]; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε₀)
  -- beyond `M`, `F_level` is above `G + ε₀`
  have hfar : ∀ n ≥ M, G + ε₀ < Flevel n := by
    intro n hn
    unfold Flevel
    have hn' : (M : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 1 / ((n : ℝ) + 1) < ε₀ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε₀pos] at hM; nlinarith
    linarith
  -- below `M`, the distance is bounded below by a positive minimum
  have hne : (Finset.range (M + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨n₀, -, hmin⟩ := Finset.exists_min_image (Finset.range (M + 1))
    (fun n => |Flevel n - G|) hne
  have hpos : 0 < |Flevel n₀ - G| := abs_pos.2 (sub_ne_zero.2 (hnot n₀))
  obtain ⟨N, hN⟩ := hlim (min ε₀ |Flevel n₀ - G|) (lt_min hε₀pos hpos)
  rcases le_or_gt M N with hMN | hMN
  · have := hfar N hMN
    have : ε₀ ≤ |Flevel N - G| := by rw [abs_of_pos (by linarith)]; linarith
    linarith [min_le_left ε₀ |Flevel n₀ - G|]
  · have := hmin N (Finset.mem_range.2 (by omega))
    linarith [min_le_right ε₀ |Flevel n₀ - G|]

/-! ## `DiffFunctor.v` -/

section Diff

variable {State Diff : Type*} (apply : State → Diff → State) (empty : Diff)
  (compose : Diff → Diff → Diff)

/-- **The monoid-action laws are derivable** from `diff_identity` and `diff_compose`, which
  Rocq states alongside them as independent axioms.
  ORACLE: category-topos/DiffFunctor.v : diff_compose_assoc, diff_compose_id_left,
  diff_compose_id_right, diff_identity, diff_compose -/
theorem diff_laws_derivable (hid : ∀ s, apply s empty = s)
    (hcomp : ∀ s d₁ d₂, apply (apply s d₁) d₂ = apply s (compose d₁ d₂)) (s : State)
    (d₁ d₂ d₃ : Diff) :
    apply s (compose (compose d₁ d₂) d₃) = apply s (compose d₁ (compose d₂ d₃)) ∧
    apply s (compose empty d₁) = apply s d₁ ∧ apply s (compose d₁ empty) = apply s d₁ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hcomp, ← hcomp, ← hcomp, ← hcomp]
  · rw [← hcomp, hid]
  · rw [← hcomp, hid]

/-- **`sound_diff_preserves_layer` makes every sound diff trivial**: apply it to the layer
  "is equal to `s`".
  ORACLE: category-topos/DiffFunctor.v : sound_diff_preserves_layer,
  sound_diff_preserves_tower, sound_diff_regression_free, DIFF_FUNCTOR_MAIN -/
theorem sound_diffs_trivial (inSpan : Diff → Prop)
    (h : ∀ (T : ℕ → State → Prop) n s d, inSpan d → T n s → T n (apply s d))
    (s : State) (d : Diff) (hd : inSpan d) : apply s d = s :=
  (h (fun _ x => x = s) 0 s d hd rfl)

/-- ORACLE: category-topos/DiffFunctor.v : passes_tower -/
def passesTower (T : ℕ → State → Prop) (s : State) : ℕ → Prop
  | 0 => T 0 s
  | n + 1 => passesTower T s n ∧ T (n + 1) s

/-- `Axiom tower_monotone` is `And.left`.
  ORACLE: category-topos/DiffFunctor.v : tower_monotone -/
theorem tower_monotone (T : ℕ → State → Prop) (s : State) (n : ℕ)
    (h : passesTower T s (n + 1)) : passesTower T s n := h.1

end Diff

/-! ## `SOL.v` -/

/-- ORACLE: category-topos/SOL.v : explains -/
def Explains (h : ℕ → Bool) (size : ℕ) : Prop := ∀ i < size, h i = true

/-- **`confirmed_iff_explains` (Admitted) is false**: Rocq's `test_hypothesis` is the constant
  `Confirmed`, so the lemma says every predicate explains every observation set; it fails
  for `h := fun _ => false` and one observation.
  ORACLE: category-topos/SOL.v : confirmed_iff_explains, test_hypothesis -/
theorem confirmed_iff_explains_false : ¬ ∀ (h : ℕ → Bool) (size : ℕ), 0 < size → Explains h size :=
  fun hall => absurd (hall (fun _ => false) 1 one_pos 0 one_pos) (by decide)

/-! ## `CapsuleCorrespondence.v` -/

/-- ORACLE: category-topos/CapsuleCorrespondence.v : vote_count -/
def voteCount (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: rest => (if v = t then 1 else 0) + voteCount t rest

/-- ORACLE: category-topos/CapsuleCorrespondence.v : find_modal -/
def findModal (votes : List ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: rest =>
    if voteCount (findModal votes rest) votes < voteCount c votes then c else findModal votes rest

theorem voteCount_le (t : ℕ) (votes : List ℕ) : voteCount t votes ≤ votes.length := by
  induction votes with
  | nil => simp [voteCount]
  | cons v rest ih => simp only [voteCount, List.length_cons]; split_ifs <;> omega

theorem findModal_max (votes : List ℕ) :
    ∀ cands, ∀ c ∈ cands, voteCount c votes ≤ voteCount (findModal votes cands) votes
  | [], _, h => absurd h List.not_mem_nil
  | c :: rest, c', hc' => by
    simp only [findModal]
    have ih := findModal_max votes rest
    split_ifs with hlt
    · rcases List.mem_cons.1 hc' with rfl | h
      · exact le_rfl
      · exact (ih c' h).trans hlt.le
    · rcases List.mem_cons.1 hc' with rfl | h
      · exact Nat.le_of_not_lt hlt
      · exact ih c' h

/-- **`unanimous_agreement` (Admitted in Rocq) holds**: if every vote is `n` and `n` is a
  candidate, the modal answer's count is the number of votes. (The modal answer itself can
  be `0 ∉ candidates` when there are no votes; only the count is claimed.)
  ORACLE: category-topos/CapsuleCorrespondence.v : unanimous_agreement, agreement,
  find_modal -/
theorem unanimous_agreement (n : ℕ) (votes cands : List ℕ) (hn : n ∈ cands)
    (hall : ∀ v ∈ votes, v = n) : voteCount (findModal votes cands) votes = votes.length := by
  have hcount : voteCount n votes = votes.length := by
    induction votes with
    | nil => rfl
    | cons v rest ih =>
      rw [voteCount, if_pos (hall v (by simp)), ih (fun v hv => hall v (by simp [hv])),
        List.length_cons]; omega
  exact le_antisymm (voteCount_le _ _) (hcount ▸ findModal_max votes cands n hn)

end TDLean.Category.FormalTower
