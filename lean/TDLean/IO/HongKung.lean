/-
  TDLean.IO.HongKung -- the two-level I/O model, and Hong–Kung for classical matmul.

  NOT a cross-verification file and NOT imported by TDLean.lean.

  ## The model
  A machine has a slow memory (unbounded) and a fast memory holding at most M words.
  Words are matrix entries `A i j`, `B j l` and `C i l` (C entries are accumulators).
  A schedule is a sequence of steps:
    * `load w`  -- bring w into fast memory. Cost 1.
    * `evict w` -- drop w from fast memory. Free.
    * `mul i j l` -- perform C i l += A i j · B j l. Requires all three in fast memory.
  A schedule is VALID for M if fast memory never exceeds M words and every `mul` has its
  operands present; it is CLASSICAL if it performs every product (i, j, l).

  Cost counts loads only, so a lower bound here is a lower bound on loads + stores. In this
  model C entries also enter fast memory by a load; a real algorithm may create them
  (initialised to 0) for free, so its cost is at least this model's cost minus |C| = n·p.
  The class covered is the one Hong–Kung covers: algorithms that perform all n·m·p
  products, each with its C accumulator resident. It says nothing about Strassen-like
  algorithms.

  ## The theorem (`hong_kung`)
      n·m·p ≤ (loads / M + 1) · ⌊√(8 M³)⌋,   i.e. loads ≥ n·m·p / (2√2·√M) − M.
  Proof (Irony–Toledo–Tiskin): cut the schedule into segments in which the running load
  count stays in one interval [kM, (k+1)M). A segment only sees words resident at its
  start (≤ M) or loaded during it (≤ M): at most 2M words. By Loomis–Whitney it performs at
  most √((2M)³) products. There are at most loads/M + 1 segments.
-/
import TDLean.IO.LoomisWhitney
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases

namespace TDLean.IO

open Finset

/-- A word of memory: an entry of A, B or C. -/
inductive Word (I J L : Type*)
  | a (i : I) (j : J)
  | b (j : J) (l : L)
  | c (i : I) (l : L)
  deriving DecidableEq

/-- One step of a schedule. -/
inductive Step (I J L : Type*)
  | load (w : Word I J L)
  | evict (w : Word I J L)
  | mul (i : I) (j : J) (l : L)
  deriving DecidableEq

variable {I J L : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq L]

namespace Step

/-- The fast-memory contents after the step. -/
def next (m : Finset (Word I J L)) : Step I J L → Finset (Word I J L)
  | load w => insert w m
  | evict w => m.erase w
  | mul _ _ _ => m

/-- I/O cost: one per load. -/
def cost : Step I J L → ℕ
  | load _ => 1
  | _ => 0

/-- The word a step loads, if any. -/
def loaded : Step I J L → Finset (Word I J L)
  | load w => {w}
  | _ => ∅

/-- The product a step performs, if any. -/
def product : Step I J L → Finset (I × J × L)
  | mul i j l => {(i, j, l)}
  | _ => ∅

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem cost_le_one (s : Step I J L) : s.cost ≤ 1 := by cases s <;> simp [cost]

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem card_loaded (s : Step I J L) : s.loaded.card = s.cost := by cases s <;> simp [loaded, cost]

theorem next_subset (m : Finset (Word I J L)) (s : Step I J L) : s.next m ⊆ m ∪ s.loaded := by
  cases s with
  | load w => intro x hx; simp [next, loaded] at hx ⊢; tauto
  | evict w => exact (Finset.erase_subset _ _).trans Finset.subset_union_left
  | mul _ _ _ => exact Finset.subset_union_left

end Step

/-- A schedule: steps `step 0, …, step (T-1)`. -/
structure Schedule (I J L : Type*) where
  T : ℕ
  step : ℕ → Step I J L

namespace Schedule

variable (s : Schedule I J L)

/-- Fast memory before step t (it starts empty). -/
def mem : ℕ → Finset (Word I J L)
  | 0 => ∅
  | t + 1 => (s.step t).next (mem t)

/-- Loads performed before step t. -/
def loads (t : ℕ) : ℕ := ∑ u ∈ range t, (s.step u).cost

/-- Words loaded during steps u, …, t-1. -/
def loadedIn (u t : ℕ) : Finset (Word I J L) := (Ico u t).biUnion fun v => (s.step v).loaded

/-- Fast memory never exceeds M words, and every product has its operands present. -/
def Valid (M : ℕ) : Prop :=
  (∀ t ≤ s.T, (s.mem t).card ≤ M) ∧
  ∀ t < s.T, ∀ i j l, s.step t = Step.mul i j l →
    Word.a i j ∈ s.mem t ∧ Word.b j l ∈ s.mem t ∧ Word.c i l ∈ s.mem t

/-- Every product A i j · B j l is performed. -/
def Classical : Prop := ∀ i j l, ∃ t < s.T, s.step t = Step.mul i j l

/-- Words only enter fast memory by being loaded. -/
theorem mem_subset {u t : ℕ} (h : u ≤ t) : s.mem t ⊆ s.mem u ∪ s.loadedIn u t := by
  induction t, h using Nat.le_induction with
  | base => simp [loadedIn]
  | succ t hut ih =>
    refine ((s.step t).next_subset (s.mem t)).trans ?_
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp (ih hx) with h1 | h1
      · exact Finset.mem_union_left _ h1
      · refine Finset.mem_union_right _ ?_
        simp only [loadedIn, Finset.mem_biUnion, Finset.mem_Ico] at h1 ⊢
        obtain ⟨v, ⟨hv1, hv2⟩, hv⟩ := h1
        exact ⟨v, ⟨hv1, by omega⟩, hv⟩
    · refine Finset.mem_union_right _ ?_
      simp only [loadedIn, Finset.mem_biUnion, Finset.mem_Ico]
      exact ⟨t, ⟨hut, by omega⟩, hx⟩

theorem card_loadedIn_le {u t : ℕ} (h : u ≤ t) :
    (s.loadedIn u t).card + s.loads u ≤ s.loads t := by
  have h1 : (s.loadedIn u t).card ≤ ∑ v ∈ Ico u t, (s.step v).cost := by
    refine (Finset.card_biUnion_le).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun v _ => Step.card_loaded _
  have h2 := Finset.sum_range_add_sum_Ico (fun v => (s.step v).cost) h
  simp only [loads] at *
  omega

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem loads_mono {u t : ℕ} (h : u ≤ t) : s.loads u ≤ s.loads t :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem loads_succ_le (t : ℕ) : s.loads (t + 1) ≤ s.loads t + 1 := by
  simp only [loads, Finset.sum_range_succ]
  have := (s.step t).cost_le_one
  omega

/-- The products performed in segment k: steps t < T with ⌊loads t / M⌋ = k. -/
def segProducts (M k : ℕ) : Finset (I × J × L) :=
  ((range s.T).filter fun t => s.loads t / M = k).biUnion fun t => (s.step t).product

/-- **One segment does at most √((2M)³) products.** -/
theorem card_segProducts_le {M : ℕ} (hM : 1 ≤ M) (hv : s.Valid M) (k : ℕ) :
    (s.segProducts M k).card ≤ Nat.sqrt (8 * M ^ 3) := by
  set seg := (range s.T).filter fun t => s.loads t / M = k
  rcases seg.eq_empty_or_nonempty with he | hne
  · simp [segProducts, seg, he]
  set lo := seg.min' hne
  set hi := seg.max' hne
  have hlo : lo ∈ seg := seg.min'_mem hne
  have hhi : hi ∈ seg := seg.max'_mem hne
  simp only [seg, Finset.mem_filter, Finset.mem_range] at hlo hhi
  -- the words this segment can see
  set P := s.mem lo ∪ s.loadedIn lo (hi + 1)
  have hP : P.card ≤ 2 * M := by
    have h1 := hv.1 lo hlo.1.le
    have h2 := s.card_loadedIn_le (show lo ≤ hi + 1 by
      have := seg.min'_le hi (seg.max'_mem hne); omega)
    have h3 := s.loads_succ_le hi
    have h4 : s.loads hi < (k + 1) * M := by
      have := Nat.lt_div_mul_add (a := s.loads hi) (b := M) (by omega)
      rw [hhi.2] at this; nlinarith
    have h5 : k * M ≤ s.loads lo := by
      have := Nat.div_mul_le_self (s.loads lo) M
      rw [hlo.2] at this; exact this
    have h6 := Finset.card_union_le (s.mem lo) (s.loadedIn lo (hi + 1))
    nlinarith
  -- every product of the segment has its three words in P
  have hsee : ∀ x ∈ s.segProducts M k,
      Word.a x.1 x.2.1 ∈ P ∧ Word.b x.2.1 x.2.2 ∈ P ∧ Word.c x.1 x.2.2 ∈ P := by
    intro x hx
    simp only [segProducts, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨t, ⟨htT, htk⟩, hxt⟩ := hx
    have htseg : t ∈ seg := by simp [seg, htT, htk]
    have hlot : lo ≤ t := seg.min'_le t htseg
    have hthi : t ≤ hi := seg.le_max' t htseg
    cases hst : s.step t with
    | load w => simp [hst, Step.product] at hxt
    | evict w => simp [hst, Step.product] at hxt
    | mul i j l =>
      simp only [hst, Step.product, Finset.mem_singleton] at hxt
      subst hxt
      obtain ⟨ha, hb, hc⟩ := hv.2 t htT i j l hst
      have hsub : s.mem t ⊆ P := by
        refine (s.mem_subset hlot).trans (Finset.union_subset_union (Finset.Subset.refl _) ?_)
        intro w hw
        simp only [loadedIn, Finset.mem_biUnion, Finset.mem_Ico] at hw ⊢
        obtain ⟨v, ⟨hv1, hv2⟩, hv⟩ := hw
        exact ⟨v, ⟨hv1, by omega⟩, hv⟩
      exact ⟨hsub ha, hsub hb, hsub hc⟩
  -- each projection injects into P
  have hA : ((s.segProducts M k).image projA).card ≤ P.card := by
    refine Finset.card_le_card_of_injOn (fun y => Word.a y.1 y.2) ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (hsee x hx).1
    · intro y _ z _ h
      simp only [Word.a.injEq] at h
      exact Prod.ext h.1 h.2
  have hB : ((s.segProducts M k).image projB).card ≤ P.card := by
    refine Finset.card_le_card_of_injOn (fun y => Word.b y.1 y.2) ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (hsee x hx).2.1
    · intro y _ z _ h
      simp only [Word.b.injEq] at h
      exact Prod.ext h.1 h.2
  have hC : ((s.segProducts M k).image projC).card ≤ P.card := by
    refine Finset.card_le_card_of_injOn (fun y => Word.c y.1 y.2) ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (hsee x hx).2.2
    · intro y _ z _ h
      simp only [Word.c.injEq] at h
      exact Prod.ext h.1 h.2
  rw [Nat.le_sqrt']
  calc (s.segProducts M k).card ^ 2
      ≤ ((s.segProducts M k).image projA).card * ((s.segProducts M k).image projB).card *
          ((s.segProducts M k).image projC).card := loomis_whitney _
    _ ≤ P.card * P.card * P.card := by gcongr
    _ ≤ (2 * M) * (2 * M) * (2 * M) := by gcongr
    _ = 8 * M ^ 3 := by ring

end Schedule

/-- **Hong–Kung (1981), via Irony–Toledo–Tiskin.** Any valid classical schedule for
    n×m by m×p matrix multiplication with fast memory M satisfies
    `n·m·p ≤ (loads/M + 1) · ⌊√(8M³)⌋`. -/
theorem hong_kung [Fintype I] [Fintype J] [Fintype L] {M : ℕ} (hM : 1 ≤ M)
    {s : Schedule I J L} (hv : s.Valid M) (hc : s.Classical) :
    Fintype.card I * Fintype.card J * Fintype.card L ≤
      (s.loads s.T / M + 1) * Nat.sqrt (8 * M ^ 3) := by
  set K := s.loads s.T / M
  have hcover : (univ : Finset (I × J × L)) ⊆ (range (K + 1)).biUnion (s.segProducts M) := by
    intro x _
    obtain ⟨t, htT, hst⟩ := hc x.1 x.2.1 x.2.2
    simp only [Finset.mem_biUnion, Finset.mem_range]
    refine ⟨s.loads t / M, ?_, ?_⟩
    · have := s.loads_mono htT.le
      exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
    · simp only [Schedule.segProducts, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨t, ⟨htT, rfl⟩, by simp [hst, Step.product]⟩
  calc Fintype.card I * Fintype.card J * Fintype.card L
      = (univ : Finset (I × J × L)).card := by simp [Fintype.card_prod, mul_assoc]
    _ ≤ ((range (K + 1)).biUnion (s.segProducts M)).card := Finset.card_le_card hcover
    _ ≤ ∑ k ∈ range (K + 1), (s.segProducts M k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ range (K + 1), Nat.sqrt (8 * M ^ 3) :=
        Finset.sum_le_sum fun k _ => s.card_segProducts_le hM hv k
    _ = (K + 1) * Nat.sqrt (8 * M ^ 3) := by simp

/-- **Hong–Kung, real form:** `loads ≥ n·m·p / (2√2·√M) − M`. -/
theorem hong_kung_real [Fintype I] [Fintype J] [Fintype L] {M : ℕ} (hM : 1 ≤ M)
    {s : Schedule I J L} (hv : s.Valid M) (hc : s.Classical) :
    ((Fintype.card I * Fintype.card J * Fintype.card L : ℕ) : ℝ) /
        (2 * Real.sqrt 2 * Real.sqrt M) - M ≤ s.loads s.T := by
  have h := hong_kung hM hv hc
  set N : ℝ := ((Fintype.card I * Fintype.card J * Fintype.card L : ℕ) : ℝ) with hNdef
  set Ld : ℝ := ((s.loads s.T : ℕ) : ℝ)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  -- ⌊√(8M³)⌋ ≤ √(8M³) = 2√2·M·√M, and loads/M (ℕ-division) ≤ Ld/M
  have hsq : ((Nat.sqrt (8 * M ^ 3) : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * M * Real.sqrt M := by
    have h1 : ((Nat.sqrt (8 * M ^ 3) : ℕ) : ℝ) ^ 2 ≤ 8 * (M : ℝ) ^ 3 := by
      exact_mod_cast Nat.sqrt_le' (8 * M ^ 3)
    have h2 : (2 * Real.sqrt 2 * M * Real.sqrt M) ^ 2 = 8 * (M : ℝ) ^ 3 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hMr.le]; ring
    rw [← h2] at h1
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).mp h1
  have hdiv : ((s.loads s.T / M : ℕ) : ℝ) ≤ Ld / M := Nat.cast_div_le
  have hN : N ≤ (Ld / M + 1) * (2 * Real.sqrt 2 * M * Real.sqrt M) := by
    have : N ≤ (((s.loads s.T / M : ℕ) : ℝ) + 1) * ((Nat.sqrt (8 * M ^ 3) : ℕ) : ℝ) := by
      rw [hNdef]; exact_mod_cast h
    exact this.trans (mul_le_mul (by linarith) hsq (by positivity) (by positivity))
  have hden : 0 < 2 * Real.sqrt 2 * Real.sqrt M := by positivity
  rw [div_sub' hden.ne', div_le_iff₀ hden]
  have : (Ld / M + 1) * (2 * Real.sqrt 2 * M * Real.sqrt M) =
      (Ld + M) * (2 * Real.sqrt 2 * Real.sqrt M) := by
    field_simp
  nlinarith [this]

/-- The hypotheses are satisfiable: load A₀₀, B₀₀, C₀₀, multiply (1×1×1, M = 3). -/
def tinySchedule : Schedule (Fin 1) (Fin 1) (Fin 1) :=
  ⟨4, fun t => match t with
    | 0 => .load (.a 0 0)
    | 1 => .load (.b 0 0)
    | 2 => .load (.c 0 0)
    | _ => .mul 0 0 0⟩

theorem tinySchedule_valid : tinySchedule.Valid 3 := by
  refine ⟨by decide, fun t ht => ?_⟩
  have ht' : t < 4 := ht
  interval_cases t <;> decide

theorem tinySchedule_classical : tinySchedule.Classical := by
  unfold Schedule.Classical; decide

end TDLean.IO
