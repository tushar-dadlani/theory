/-
  TDLean.Category.CoqCover23 -- the unnamed results of `category-topos/SecondOrderExtension.v`
  and `CategoryExtension.v` (phase 2 of the Coq migration).

  * `SecondOrderExtension.v`: "second-order logic" over `PredSort := Pred`. `App P r c := P r c`
    and `Comprehension φ := φ` are identities, so `App_eval`, `App_congr`,
    `Comprehension_axiom`, `Comprehension_id` and the existence statements
    `∃ Q, Q ≡ X` (`comprehension_exists`, `fol_in_sol`, `sol_closed_under_c*`,
    `sol_quantifies_over_fol`) are recorded NOT-PORTED (restated definitions). The IfElse
    chain lemmas are ported over `Cylindric.choiceFunction`.
  * `CategoryExtension.v`: pullback along a grid map is precomposition, so it preserves
    every Boolean operation for every map (not only D₄); the three bounded involutions of
    `d4_map` hold. `pullback_nat_iso` (Admitted) is true but empty: its `NatTransform`
    record is inhabited for EVERY `f` by a constant component (`natTransform_inhabited`), so
    it says nothing about an isomorphism. The "adjunction" lemmas `adj_*` are `rfl` on the
    identities `App`, `Comprehension` (NOT-PORTED).

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `CategoryWave1`.
-/
import TDLean.Category.CoqCover22

namespace TDLean.Category.CoqCover23

open TDLean.Category.Cylindric (choiceFunction bridge_completeness)
open TDLean.Category.CoqCover22 (Pred PredEq pNot pAnd pOr pBot pTop)

/-! ### `SecondOrderExtension.v` -/

/-- `sol_forall2_implies_exists2` (`Pred` is inhabited) and predicate extensionality
  (`pred_extensionality`, `pred_eq_iff_eq`).
  ORACLE: category-topos/SecondOrderExtension.v : sol_forall2_implies_exists2 pred_extensionality pred_eq_iff_eq -/
theorem sol_basics :
    (∀ property : Pred → Prop, (∀ P, property P) → ∃ P, property P) ∧
    (∀ P Q : Pred, (∀ r c, P r c = Q r c) → P = Q) ∧ (∀ P Q : Pred, PredEq P Q ↔ P = Q) :=
  ⟨fun _ h => ⟨pBot, h _⟩, fun _ _ h => funext fun r => funext (h r),
    fun _ _ => ⟨fun h => funext fun r => funext (h r), fun h => h ▸ fun _ _ => rfl⟩⟩

/-- `is_color_comprehension F c P`. -/
def IsColorComprehension (F : ℕ → ℕ → ℕ) (c : ℕ) (P : Pred) : Prop :=
  ∀ r col, P r col = true ↔ F r col = c

/-- The IfElse chain: `choice_function_fires`, `choice_function_skips`,
  `disjoint_comprehensions_no_early_fire`, `two_color_solve`, and `single_color_solve`
  (from `Cylindric.bridge_completeness`).
  ORACLE: category-topos/SecondOrderExtension.v : choice_function_fires choice_function_skips disjoint_comprehensions_no_early_fire single_color_solve two_color_solve -/
theorem choice_chain :
    (∀ (pairs : List (Pred × ℕ)) d (P : Pred) c r col, P r col = true →
      (∀ pc ∈ pairs, pc.1 r col = false) →
      choiceFunction (pairs ++ [(P, c)]) d r col = c) ∧
    (∀ (P : Pred) c rest d r col, P r col = false →
      choiceFunction ((P, c) :: rest) d r col = choiceFunction rest d r col) ∧
    (∀ F ci (Pi : Pred) (earlier : List (Pred × ℕ)) r col, IsColorComprehension F ci Pi →
      (∀ pc ∈ earlier, IsColorComprehension F pc.2 pc.1) → (∀ pc ∈ earlier, pc.2 ≠ ci) →
      Pi r col = true → ∀ pc ∈ earlier, pc.1 r col = false) ∧
    (∀ F c (P : Pred), IsColorComprehension F c P → (∀ r col, F r col = c) →
      ∀ r col, choiceFunction [(P, c)] (fun _ _ => c) r col = F r col) ∧
    (∀ F c1 c2 (P1 : Pred), c1 ≠ c2 → IsColorComprehension F c1 P1 →
      (∀ r col, F r col = c1 ∨ F r col = c2) →
      ∀ r col, choiceFunction [(P1, c1)] (fun _ _ => c2) r col = F r col) := by
  refine ⟨fun pairs d P c r col hP hno => ?_, fun P c rest d r col h => by
    simp [choiceFunction, h], fun F ci Pi earlier r col hi hcomp hdisj hfire pc hpc => ?_,
    fun F c P hc hall r col => bridge_completeness F _ [(P, c)]
      (fun pc hpc => by simp only [List.mem_singleton] at hpc; subst hpc; exact hc) r col
      ⟨(P, c), by simp, hall r col⟩, fun F c1 c2 P1 _ hc hex r col => ?_⟩
  · induction pairs with
    | nil => simp [choiceFunction, hP]
    | cons hd rest ih =>
      obtain ⟨Ph, ch⟩ := hd
      have hPh : Ph r col = false := hno (Ph, ch) (by simp)
      simp only [List.cons_append, choiceFunction, hPh, Bool.false_eq_true, ↓reduceIte]
      exact ih fun pc h => hno pc (by simp [h])
  · cases h : pc.1 r col
    · rfl
    · exact absurd ((((hcomp pc hpc) r col).1 h).symm.trans ((hi r col).1 hfire))
        (hdisj pc hpc)
  · simp only [choiceFunction]
    split_ifs with h
    · exact ((hc r col).1 h).symm
    · rcases hex r col with h1 | h2
      · exact absurd ((hc r col).2 h1) h
      · exact h2.symm

/-! ### `CategoryExtension.v` -/

/-- `CategoryExtension.v : pred_pullback`. -/
def pullback (f : ℕ × ℕ → ℕ × ℕ) (P : Pred) : Pred := fun r c => P (f (r, c)).1 (f (r, c)).2

/-- `CategoryExtension.v : d4_map` at the three involutions used. -/
def rot180 (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (N - 1 - p.1, N - 1 - p.2)
def reflH (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (N - 1 - p.1, p.2)
def reflV (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1, N - 1 - p.2)

/-- Pullback is functorial and preserves `∧, ∨, ¬, ⊥, ⊤` along EVERY grid map (so in
  particular along each `d4_map N g`: `d4_preserves_*`).
  ORACLE: category-topos/CategoryExtension.v : pullback_id pullback_and pullback_or pullback_not pullback_bot pullback_top d4_preserves_and d4_preserves_or d4_preserves_not -/
theorem pullback_boolean (f : ℕ × ℕ → ℕ × ℕ) (P Q : Pred) :
    PredEq (pullback id P) P ∧
    PredEq (pullback f (pAnd P Q)) (pAnd (pullback f P) (pullback f Q)) ∧
    PredEq (pullback f (pOr P Q)) (pOr (pullback f P) (pullback f Q)) ∧
    PredEq (pullback f (pNot P)) (pNot (pullback f P)) ∧
    PredEq (pullback f pBot) pBot ∧ PredEq (pullback f pTop) pTop :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- The bounded involutions of `d4_map`.
  ORACLE: category-topos/CategoryExtension.v : rot180_involution reflH_involution reflV_involution -/
theorem d4_involutions (N : ℕ) (P : Pred) :
    (∀ r c, r < N → c < N → pullback (rot180 N) (pullback (rot180 N) P) r c = P r c) ∧
    (∀ r c, r < N → pullback (reflH N) (pullback (reflH N) P) r c = P r c) ∧
    (∀ r c, c < N → pullback (reflV N) (pullback (reflV N) P) r c = P r c) := by
  refine ⟨fun r c hr hc => ?_, fun r c hr => ?_, fun r c hc => ?_⟩ <;>
    simp only [pullback, rot180, reflH, reflV]
  · rw [show N - 1 - (N - 1 - r) = r by omega, show N - 1 - (N - 1 - c) = c by omega]
  · rw [show N - 1 - (N - 1 - r) = r by omega]
  · rw [show N - 1 - (N - 1 - c) = c by omega]

/-- `CategoryExtension.v : NatTransform F G`. -/
structure NatTransform (F G : Pred → Pred) where
  comp : Pred → Pred
  naturality : ∀ P, PredEq (comp (F P)) (G (comp P))

/-- **`pullback_nat_iso` (Admitted) is true but empty**: `NatTransform (pullback f) id` is
  inhabited for every `f` (constant component `pBot`), with no inverse hypothesis; the record
  does not express an isomorphism.
  ORACLE: category-topos/CategoryExtension.v : pullback_nat_iso -/
theorem natTransform_inhabited (f : ℕ × ℕ → ℕ × ℕ) : Nonempty (NatTransform (pullback f) id) :=
  ⟨⟨fun _ => pBot, fun _ _ _ => rfl⟩⟩

end TDLean.Category.CoqCover23
