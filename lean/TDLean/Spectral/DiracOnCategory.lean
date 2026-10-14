/-
  TDLean.Spectral.DiracOnCategory

  ORACLE: spectral-theory/DiracOnCategory.v
  (which imports `category-topos/{CylindricAlgebra,SecondOrderExtension,CategoryExtension}.v`
  for `Pred = nat → nat → bool`, `pred_and`, `pred_top`, `pred_extensionality`; those three
  definitions are transcribed here, `pred_extensionality` is `funext`.)

  What is proved. An `Algebra` is a pair of lists (predicates `ℕ → ℕ → Bool`, extracts
  `ℕ → ℕ → ℕ`); `A ⊆ B` is list-membership inclusion in both components, a preorder with
  `alg_union` (append) as an upper bound. `tower_step F` iterates `G ↦ G ∪ F G` from the
  empty algebra. Proved: the tower is increasing; if every `F A` has both lists of length
  `≤ bound` then `tower_step F n` is bounded by `n * bound`; for expanding `F` with bounded
  output some tower level is a fixed point up to `⊆`-equivalence (Coq `knaster_tarski`), so
  the iteration stabilises; the unsolved-task count is non-increasing along the tower; an
  imperfect extract has a gap cell or strictly lower correct count; adding the gap predicate
  extends an algebra, strictly if it was new; `GLevel n` (`GLevel 0 = Pred`,
  `GLevel (k+1) = GLevel k → GLevel k`) with `pred_and` / composition is a monoid at
  every level.

  The four `Admitted` of the Rocq file are all TRUE and all proved here:
  * `tower_bounded` — induction, `length (l ++ m) = length l + length m`.
  * `knaster_tarski` — a pigeonhole on the number of DISTINCT predicates + extracts in the
    tower (`meas`): expanding gives `tower k ⊆ F (tower k)`, hence `meas k ≤ 2 * bound`;
    while no fixed point is reached `meas` strictly increases. Proved WITHOUT the
    `monotone F` hypothesis (`knaster_tarski_of_expanding`), which is never needed.
  * `gap_monotone` — `List.monotone_filter_right`; needs neither `monotone` nor
    `expanding`, only the section hypothesis `growth_preserves_solutions_bool`.
  * `ext_gap_implies_gap_cell` — `correct_count ≤ color_count` (filter monotonicity), and a
    classical witness for the failing `∀`.

  mathlib identifications.
  * `instPreorder : Preorder Algebra` with `≤ = alg_sub`; NOT a partial order
    (`alg_sub_not_antisymm`: lists with a duplicate).
  * `GLevel (k+1) = Function.End (GLevel k)` and `glevel_compose (k+1) = (· * ·)`
    (`glevel_compose_succ_eq_mul`); at level 0, `glevel_compose 0 = (· ⊓ ·)` and
    `glevel_id 0 = ⊤` in the Pi-Boolean lattice. `glevelMonoid n : Monoid (GLevel n)` bundles
    `glevel_category`.

  Findings.
  * `knaster_tarski` is misnamed: no complete lattice and no least fixed point (mathlib's
    Knaster–Tarski is `OrderHom.lfp`) are involved; it is ascending-chain stabilisation in a
    finite-height preorder, and `monotone F` is a superfluous hypothesis.
  * `tower_monotone` does not use its `expanding F` hypothesis (`alg_union` is always an
    upper bound); the honest statement is `tower_monotone'`.
  * `gap_monotone`'s hypotheses `monotone F`, `expanding F` are unused.
  * `ext_perfect`'s first conjunct is implied by its second (`ext_perfect_iff`), so the
    first disjunct of `ext_gap_implies_gap_cell` always holds when the hypothesis does.
  * `glevel0/1/2_eq_*` are `rfl` and `ext_gap_extends_algebra` is `alg_sub_union_l`.
  * The header's `G_star` with `Hom(G_star, G_star) = G_star` is never constructed; the
    "Dirac operator" appears only in comments (no operator, matrix or spectrum is defined).
  All 16 Coq results have counterparts below; nothing is pending.
-/
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.End
import Mathlib.Order.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

namespace TDLean.Spectral.DiracOnCategory

/-- Predicates on grid cells (`CylindricAlgebra.Pred`, `SecondOrderExtension.PredSort`). -/
abbrev PredSort : Type := ℕ → ℕ → Bool

/-- `CylindricAlgebra.pred_and`. -/
def pred_and (P Q : PredSort) : PredSort := fun r c => P r c && Q r c

/-- `CylindricAlgebra.pred_top`. -/
def pred_top : PredSort := fun _ _ => true

/-! ## I. Algebra type -/

/-- A finite collection of predicates and extract rules. -/
structure Algebra where
  alg_preds : List PredSort
  alg_exts : List (ℕ → ℕ → ℕ)

/-- The empty algebra. -/
def alg_empty : Algebra := ⟨[], []⟩

/-- Sub-algebra: membership inclusion in both lists. -/
def alg_sub (A B : Algebra) : Prop :=
  (∀ P, P ∈ A.alg_preds → P ∈ B.alg_preds) ∧ (∀ E, E ∈ A.alg_exts → E ∈ B.alg_exts)

/-- ORACLE: spectral-theory/DiracOnCategory.v : alg_sub_refl. -/
theorem alg_sub_refl (A : Algebra) : alg_sub A A := ⟨fun _ h => h, fun _ h => h⟩

/-- ORACLE: spectral-theory/DiracOnCategory.v : alg_sub_trans. -/
theorem alg_sub_trans {A B C : Algebra} (h₁ : alg_sub A B) (h₂ : alg_sub B C) :
    alg_sub A C :=
  ⟨fun P h => h₂.1 P (h₁.1 P h), fun E h => h₂.2 E (h₁.2 E h)⟩

/-- `⊆` as a mathlib `Preorder`. -/
instance instPreorder : Preorder Algebra where
  le := alg_sub
  le_refl := alg_sub_refl
  le_trans _ _ _ := alg_sub_trans

/-- `⊆` is not antisymmetric (so `Algebra` is only a preorder): a duplicated entry. -/
theorem alg_sub_not_antisymm :
    ∃ A B : Algebra, alg_sub A B ∧ alg_sub B A ∧ A ≠ B :=
  ⟨⟨[pred_top, pred_top], []⟩, ⟨[pred_top], []⟩,
    ⟨fun P h => by simp_all, fun E h => by simp_all⟩,
    ⟨fun P h => by simp_all, fun E h => by simp_all⟩, by simp⟩

/-- Union of two algebras (append). -/
def alg_union (A B : Algebra) : Algebra :=
  ⟨A.alg_preds ++ B.alg_preds, A.alg_exts ++ B.alg_exts⟩

/-- ORACLE: spectral-theory/DiracOnCategory.v : alg_sub_union_l. -/
theorem alg_sub_union_l (A B : Algebra) : alg_sub A (alg_union A B) :=
  ⟨fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_left _ h⟩

/-- ORACLE: spectral-theory/DiracOnCategory.v : alg_sub_union_r. -/
theorem alg_sub_union_r (A B : Algebra) : alg_sub B (alg_union A B) :=
  ⟨fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h⟩

/-- `alg_union` is a least upper bound up to `⊆`-equivalence. -/
theorem alg_union_isLUB (A B : Algebra) :
    IsLUB ({A, B} : Set Algebra) (alg_union A B) := by
  refine ⟨?_, fun C hC => ?_⟩
  · rintro X (rfl | rfl)
    exacts [alg_sub_union_l _ _, alg_sub_union_r _ _]
  · have hA : alg_sub A C := hC (by simp)
    have hB : alg_sub B C := hC (by simp)
    refine ⟨fun P h => ?_, fun E h => ?_⟩
    · rcases List.mem_append.1 h with h | h
      exacts [hA.1 P h, hB.1 P h]
    · rcases List.mem_append.1 h with h | h
      exacts [hA.2 E h, hB.2 E h]

/-- Both lists have length `≤ n`. -/
def bounded_by (A : Algebra) (n : ℕ) : Prop :=
  A.alg_preds.length ≤ n ∧ A.alg_exts.length ≤ n

/-! ## II. Growth functor and tower -/

/-- Monotone maps on `Algebra`. -/
def monotone (F : Algebra → Algebra) : Prop := ∀ A B, alg_sub A B → alg_sub (F A) (F B)

/-- Expanding maps: `A ⊆ F A`. -/
def expanding (F : Algebra → Algebra) : Prop := ∀ A, alg_sub A (F A)

/-- The tower `G₀ = ∅`, `G_{k+1} = G_k ∪ F G_k`. -/
def tower_step (F : Algebra → Algebra) : ℕ → Algebra
  | 0 => alg_empty
  | k + 1 => alg_union (tower_step F k) (F (tower_step F k))

/-- ORACLE: spectral-theory/DiracOnCategory.v : tower_monotone. -/
theorem tower_monotone (F : Algebra → Algebra) (n : ℕ) (_hexp : expanding F) :
    alg_sub (tower_step F n) (tower_step F (n + 1)) :=
  alg_sub_union_l _ _

/-- The honest form: no hypothesis on `F` is needed. The tower is a `Monotone` chain. -/
theorem tower_monotone' (F : Algebra → Algebra) : Monotone (tower_step F) :=
  monotone_nat_of_le_succ fun _ => alg_sub_union_l _ _

/-- ORACLE: spectral-theory/DiracOnCategory.v : tower_bounded.
    (`Admitted` in Coq; true, proved here.) -/
theorem tower_bounded (F : Algebra → Algebra) (n bound : ℕ)
    (hb : ∀ A, bounded_by (F A) bound) : bounded_by (tower_step F n) (n * bound) := by
  induction n with
  | zero => simp [bounded_by, tower_step, alg_empty]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := hb (tower_step F k)
    simp only [bounded_by, tower_step, alg_union, List.length_append, Nat.succ_mul]
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-! ## III. Fixed point -/

/-- A fixed point up to `⊆`-equivalence. -/
def is_fixed_point (F : Algebra → Algebra) (G : Algebra) : Prop :=
  alg_sub (F G) G ∧ alg_sub G (F G)

section Pigeonhole

variable {α : Type*} [DecidableEq α]

private lemma card_toFinset_le_of_sub {l m : List α} (h : ∀ x, x ∈ l → x ∈ m) :
    l.toFinset.card ≤ m.toFinset.card :=
  Finset.card_le_card fun x hx => List.mem_toFinset.2 (h x (List.mem_toFinset.1 hx))

private lemma card_toFinset_le_append (l m : List α) :
    l.toFinset.card ≤ (l ++ m).toFinset.card :=
  card_toFinset_le_of_sub fun _ h => List.mem_append_left _ h

private lemma card_toFinset_lt_append {l m : List α} (h : ¬ ∀ x, x ∈ m → x ∈ l) :
    l.toFinset.card < (l ++ m).toFinset.card := by
  push_neg at h
  obtain ⟨x, hxm, hxl⟩ := h
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (fun y hy =>
    List.mem_toFinset.2 (List.mem_append_left _ (List.mem_toFinset.1 hy)))]
  exact ⟨x, List.mem_toFinset.2 (List.mem_append_right _ hxm),
    fun h' => hxl (List.mem_toFinset.1 h')⟩

end Pigeonhole

/-- Stabilisation of the tower, for any expanding `F` with bounded output.
    (The `monotone F` hypothesis of the Coq statement is not needed.) -/
theorem knaster_tarski_of_expanding (F : Algebra → Algebra) (bound : ℕ)
    (hexp : expanding F) (hbnd : ∀ A, bounded_by (F A) bound) :
    ∃ k, is_fixed_point F (tower_step F k) := by
  classical
  by_contra hno
  push_neg at hno
  have hk : ∀ k, ¬ alg_sub (F (tower_step F k)) (tower_step F k) :=
    fun k hf => hno k ⟨hf, hexp _⟩
  let meas : ℕ → ℕ := fun k =>
    (tower_step F k).alg_preds.toFinset.card + (tower_step F k).alg_exts.toFinset.card
  have grow : ∀ k, meas k < meas (k + 1) := by
    intro k
    have h := hk k
    simp only [meas, tower_step, alg_union]
    have a1 := card_toFinset_le_append (tower_step F k).alg_preds (F (tower_step F k)).alg_preds
    have a2 := card_toFinset_le_append (tower_step F k).alg_exts (F (tower_step F k)).alg_exts
    by_cases hp : ∀ P, P ∈ (F (tower_step F k)).alg_preds → P ∈ (tower_step F k).alg_preds
    · have he : ¬ ∀ E, E ∈ (F (tower_step F k)).alg_exts → E ∈ (tower_step F k).alg_exts :=
        fun he => h ⟨hp, he⟩
      have := card_toFinset_lt_append he
      omega
    · have := card_toFinset_lt_append hp
      omega
  have bnd : ∀ k, meas k ≤ 2 * bound := by
    intro k
    obtain ⟨e1, e2⟩ := hexp (tower_step F k)
    obtain ⟨b1, b2⟩ := hbnd (tower_step F k)
    have c1 := card_toFinset_le_of_sub e1
    have c2 := card_toFinset_le_of_sub e2
    have d1 := List.toFinset_card_le (F (tower_step F k)).alg_preds
    have d2 := List.toFinset_card_le (F (tower_step F k)).alg_exts
    simp only [meas]
    omega
  have lower : ∀ k, k ≤ meas k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (grow k))
  have := lower (2 * bound + 1)
  have := bnd (2 * bound + 1)
  omega

/-- ORACLE: spectral-theory/DiracOnCategory.v : knaster_tarski.
    (`Admitted` in Coq; true, proved here. Misnamed: this is ascending-chain stabilisation,
    by a pigeonhole on distinct entries; `monotone F` is unused.) -/
theorem knaster_tarski (F : Algebra → Algebra) (bound : ℕ) (_hmono : monotone F)
    (hexp : expanding F) (hbnd : ∀ A, bounded_by (F A) bound) :
    ∃ k, is_fixed_point F (tower_step F k) :=
  knaster_tarski_of_expanding F bound hexp hbnd

/-- ORACLE: spectral-theory/DiracOnCategory.v : solver_terminates. -/
theorem solver_terminates (F : Algebra → Algebra) (bound : ℕ) (hm : monotone F)
    (he : expanding F) (hb : ∀ A, bounded_by (F A) bound) :
    ∃ k, alg_sub (tower_step F k) (tower_step F (k + 1)) ∧
      alg_sub (tower_step F (k + 1)) (tower_step F k) := by
  obtain ⟨k, hf, -⟩ := knaster_tarski F bound hm he hb
  refine ⟨k, tower_monotone F k he, fun P hP => ?_, fun E hE => ?_⟩
  · rcases List.mem_append.1 hP with h | h
    exacts [h, hf.1 P h]
  · rcases List.mem_append.1 hE with h | h
    exacts [h, hf.2 E h]

/-! ## IV. Gap measure -/

section GapSection

variable {T : Type*} (solved_bool : Algebra → T → Bool)

/-- Number of unsolved tasks in `tasks`. -/
def gap_count (A : Algebra) (tasks : List T) : ℕ :=
  (tasks.filter fun t => !solved_bool A t).length

/-- ORACLE: spectral-theory/DiracOnCategory.v : gap_monotone.
    (`Admitted` in Coq; true, proved here. The section hypothesis is
    `growth_preserves_solutions_bool`; `monotone F`, `expanding F` are unused, as is the
    Prop-valued section hypothesis `growth_preserves_solutions`, omitted.) -/
theorem gap_monotone
    (growth_preserves_solutions_bool :
      ∀ A B t, alg_sub A B → solved_bool A t = true → solved_bool B t = true)
    (F : Algebra → Algebra) (tasks : List T) (_hmono : monotone F) (_hexp : expanding F)
    (n : ℕ) :
    gap_count solved_bool (tower_step F (n + 1)) tasks ≤
      gap_count solved_bool (tower_step F n) tasks := by
  unfold gap_count
  refine (List.monotone_filter_right tasks fun t ht => ?_).length_le
  cases h : solved_bool (tower_step F n) t
  · rfl
  · have := growth_preserves_solutions_bool (tower_step F n) (tower_step F (n + 1)) t
      (alg_sub_union_l _ _) h
    simp [this] at ht

end GapSection

/-! ## V. Extract-level gap -/

/-- An extract `e : Cell → Color`. -/
abbrev ExtractFn : Type := ℕ → ℕ → ℕ

section DiracExtractSection

variable (target : ℕ → ℕ → ℕ) (changed : ℕ → ℕ → Bool)

/-- Changed cells with target colour `c` in the `R × C` grid. -/
def color_count (c R C : ℕ) : ℕ :=
  ((List.range R ×ˢ List.range C).filter fun p : ℕ × ℕ =>
    changed p.1 p.2 && (target p.1 p.2 == c)).length

/-- Those cells where moreover `e` produces `c`. -/
def correct_count (e : ExtractFn) (c R C : ℕ) : ℕ :=
  ((List.range R ×ˢ List.range C).filter fun p : ℕ × ℕ =>
    (changed p.1 p.2 && (target p.1 p.2 == c)) && (e p.1 p.2 == c)).length

/-- Perfect precision-and-recall of `e` for `c`. -/
def ext_perfect (e : ExtractFn) (c R C : ℕ) : Prop :=
  correct_count target changed e c R C = color_count target changed c R C ∧
    ∀ r col, r < R → col < C → changed r col = true → (target r col == c) = true →
      e r col = c

theorem correct_count_le (e : ExtractFn) (c R C : ℕ) :
    correct_count target changed e c R C ≤ color_count target changed c R C :=
  (List.monotone_filter_right _ fun p h => by
    simp only [Bool.and_eq_true] at h ⊢; exact h.1).length_le

/-- The first conjunct of `ext_perfect` is implied by the second. -/
theorem ext_perfect_iff (e : ExtractFn) (c R C : ℕ) :
    ext_perfect target changed e c R C ↔
      ∀ r col, r < R → col < C → changed r col = true → (target r col == c) = true →
        e r col = c := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  unfold correct_count color_count
  congr 1
  refine List.filter_congr fun p hp => ?_
  obtain ⟨hr, hc⟩ := List.mem_product.1 hp
  cases h1 : changed p.1 p.2 <;> cases h2 : (target p.1 p.2 == c) <;> simp only
    [Bool.and_true, Bool.and_false, Bool.false_and]
  simp [h p.1 p.2 (List.mem_range.1 hr) (List.mem_range.1 hc) h1 h2]

/-- ORACLE: spectral-theory/DiracOnCategory.v : ext_gap_implies_gap_cell.
    (`Admitted` in Coq; true, proved here.) -/
theorem ext_gap_implies_gap_cell (e : ExtractFn) (c R C : ℕ)
    (h : ¬ ext_perfect target changed e c R C) :
    (∃ r col, r < R ∧ col < C ∧ changed r col = true ∧ (target r col == c) = true ∧
        e r col ≠ c) ∨
      correct_count target changed e c R C < color_count target changed c R C := by
  left
  rw [ext_perfect_iff] at h
  push_neg at h
  exact h

/-- The gap predicate: `e` fires with colour `c` but the target differs. -/
def ext_gap_pred (e : ExtractFn) (c : ℕ) : PredSort :=
  fun r col => (e r col == c) && !(target r col == c)

/-- ORACLE: spectral-theory/DiracOnCategory.v : ext_gap_extends_algebra. -/
theorem ext_gap_extends_algebra (A : Algebra) (e : ExtractFn) (c : ℕ) :
    alg_sub A (alg_union A ⟨[ext_gap_pred target e c], []⟩) :=
  alg_sub_union_l _ _

/-- ORACLE: spectral-theory/DiracOnCategory.v : ext_gap_add_pred_grows. -/
theorem ext_gap_add_pred_grows (A : Algebra) (e : ExtractFn) (c : ℕ)
    (hnot : ext_gap_pred target e c ∉ A.alg_preds) :
    ¬ alg_sub (alg_union A ⟨[ext_gap_pred target e c], []⟩) A := fun hle =>
  hnot (hle.1 _ (List.mem_append_right _ (List.mem_singleton_self _)))

end DiracExtractSection

/-! ## VII. The level tower `GLevel` -/

/-- `GLevel 0 = Pred`, `GLevel (k+1) = GLevel k → GLevel k`. -/
def GLevel : ℕ → Type
  | 0 => PredSort
  | k + 1 => GLevel k → GLevel k

/-- ORACLE: spectral-theory/DiracOnCategory.v : glevel0_eq_pred. -/
theorem glevel0_eq_pred : GLevel 0 = PredSort := rfl

/-- ORACLE: spectral-theory/DiracOnCategory.v : glevel1_eq_endo. -/
theorem glevel1_eq_endo : GLevel 1 = (PredSort → PredSort) := rfl

/-- ORACLE: spectral-theory/DiracOnCategory.v : glevel2_eq_endo2. -/
theorem glevel2_eq_endo2 : GLevel 2 = ((PredSort → PredSort) → (PredSort → PredSort)) := rfl

/-- Composition at each level. -/
def glevel_compose : (n : ℕ) → GLevel n → GLevel n → GLevel n
  | 0 => fun P Q => pred_and P Q
  | _ + 1 => fun f g x => f (g x)

/-- The identity at each level. -/
def glevel_id : (n : ℕ) → GLevel n
  | 0 => pred_top
  | _ + 1 => fun x => x

/-- ORACLE: spectral-theory/DiracOnCategory.v : glevel_category. -/
theorem glevel_category (n : ℕ) :
    (∀ x : GLevel n, glevel_compose n (glevel_id n) x = x) ∧
      (∀ f g h : GLevel n,
        glevel_compose n f (glevel_compose n g h) =
          glevel_compose n (glevel_compose n f g) h) := by
  cases n with
  | zero =>
    refine ⟨fun P => ?_, fun P Q R => ?_⟩
    · funext r c; simp [glevel_compose, glevel_id, pred_and, pred_top]
    · funext r c; simp [glevel_compose, pred_and, Bool.and_assoc]
  | succ k => exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

theorem glevel_compose_id_right (n : ℕ) (x : GLevel n) :
    glevel_compose n x (glevel_id n) = x := by
  cases n with
  | zero => funext r c; simp [glevel_compose, glevel_id, pred_and, pred_top]
  | succ k => rfl

/-- Level `k+1` *is* mathlib's endomorphism monoid of level `k` (definitionally). -/
def toEnd (k : ℕ) : GLevel (k + 1) ≃ Function.End (GLevel k) := Equiv.refl _

/-- Under `toEnd`, `glevel_compose (k+1)` is the product of `Function.End`. -/
theorem glevel_compose_succ_eq_mul (k : ℕ) (f g : GLevel (k + 1)) :
    toEnd k (glevel_compose (k + 1) f g) = toEnd k f * toEnd k g :=
  rfl

/-- Level `0` *is* `PredSort` (definitionally). -/
def toPred : GLevel 0 ≃ PredSort := Equiv.refl _

/-- Level `0` composition is the meet of the Pi-Boolean lattice. -/
theorem glevel_compose_zero_eq_inf (P Q : GLevel 0) :
    toPred (glevel_compose 0 P Q) = toPred P ⊓ toPred Q := by
  rfl

/-- Level `0` identity is `⊤`. -/
theorem glevel_id_zero_eq_top : toPred (glevel_id 0) = ⊤ := rfl

/-- `glevel_category` bundled: every level is a monoid. -/
@[reducible] def glevelMonoid (n : ℕ) : Monoid (GLevel n) where
  mul := glevel_compose n
  one := glevel_id n
  mul_assoc f g h := ((glevel_category n).2 f g h).symm
  one_mul := (glevel_category n).1
  mul_one := glevel_compose_id_right n

/-! ## VIII. Master record -/

/-- The Coq record `DiracCategoryWitness`. -/
structure DiracCategoryWitness : Prop where
  dc_sub_refl : ∀ A, alg_sub A A
  dc_sub_trans : ∀ A B C, alg_sub A B → alg_sub B C → alg_sub A C
  dc_union_l : ∀ A B, alg_sub A (alg_union A B)
  dc_union_r : ∀ A B, alg_sub B (alg_union A B)
  dc_tower_mono : ∀ F n, expanding F → alg_sub (tower_step F n) (tower_step F (n + 1))
  dc_gap_extends : ∀ tgt A e c, alg_sub A (alg_union A ⟨[ext_gap_pred tgt e c], []⟩)
  dc_glevel_id : ∀ n (x : GLevel n), glevel_compose n (glevel_id n) x = x
  dc_glevel_assoc : ∀ n (f g h : GLevel n),
    glevel_compose n f (glevel_compose n g h) = glevel_compose n (glevel_compose n f g) h

theorem build_dirac_category_witness : DiracCategoryWitness where
  dc_sub_refl := alg_sub_refl
  dc_sub_trans _ _ _ := alg_sub_trans
  dc_union_l := alg_sub_union_l
  dc_union_r := alg_sub_union_r
  dc_tower_mono F n := tower_monotone F n
  dc_gap_extends := ext_gap_extends_algebra
  dc_glevel_id n := (glevel_category n).1
  dc_glevel_assoc n := (glevel_category n).2

end TDLean.Spectral.DiracOnCategory
