/-
  TDLean.Algorithms.Matching.Basic -- two-sided matching markets: preferences, matchings,
  blocking pairs, and a decidable stability checker.

  A market has `n` proposers and `n` receivers, both indexed by `Fin n`. Preferences are strict
  and complete, given as rankings with their inverses (`Prefs`): `pList m k` is proposer `m`'s
  `k`-th choice (`k = 0` is the favourite) and `pRank m w` is the position of `w` in that list;
  `rList`, `rRank` are the same for receivers. Carrying both directions makes every comparison a
  comparison of natural numbers and every "next choice" a lookup.

  A (perfect) matching is a bijection given with its inverse (`Matching`). A pair `(m, w)`
  *blocks* a matching when each prefers the other to their assigned partner; a matching is
  *stable* when no pair blocks it.

  The certificate pattern: `isStable P μ` is a `Bool` computed by finite search, and
  `isStable_iff` proves it is `true` exactly when `μ` is stable. `checkMatching P f` does the
  same for a bare function `f : Fin n → Fin n` produced anywhere (another program, a person):
  `checkMatching_sound` / `checkMatching_complete`.

  Finite search helpers (`findFin`, `allFin`), a constructive pigeonhole principle on `Fin n`
  (`fin_inj_surj`: an injective self-map of `Fin n` is onto, with the preimage found by search),
  and bounded sums (`sumBelow`) are proved here from scratch, so the import closure is Lean core
  only.
-/

namespace TDLean.Algorithms.Matching

/-! ## Finite search on `Fin n` -/

/-- Search `i, i+1, …` (at most `r` steps) for an index satisfying `p`. -/
def findAux {n : Nat} (p : Fin n → Bool) : Nat → Nat → Option (Fin n)
  | 0, _ => none
  | r + 1, i =>
    if h : i < n then
      (if p ⟨i, h⟩ then some ⟨i, h⟩ else findAux p r (i + 1))
    else none

/-- The first `i : Fin n` with `p i = true`, if any. -/
def findFin {n : Nat} (p : Fin n → Bool) : Option (Fin n) := findAux p n 0

theorem findAux_some {n : Nat} (p : Fin n → Bool) :
    ∀ (r i : Nat) (j : Fin n), findAux p r i = some j → p j = true
  | 0, _, _, h => nomatch h
  | r + 1, i, j, h => by
    unfold findAux at h
    by_cases hi : i < n
    · rw [dif_pos hi] at h
      cases hp : p ⟨i, hi⟩
      · rw [hp] at h; exact findAux_some p r (i + 1) j h
      · rw [hp] at h
        cases h
        exact hp
    · rw [dif_neg hi] at h; exact nomatch h

theorem findAux_none {n : Nat} (p : Fin n → Bool) :
    ∀ (r i : Nat), findAux p r i = none → ∀ j : Fin n, i ≤ j.val → j.val < i + r → p j = false
  | 0, i, _, j, h1, h2 => absurd (Nat.lt_of_lt_of_le h2 (Nat.le_of_eq (Nat.add_zero i))) (Nat.not_lt.2 h1)
  | r + 1, i, h, j, h1, h2 => by
    unfold findAux at h
    by_cases hi : i < n
    · rw [dif_pos hi] at h
      cases hp : p ⟨i, hi⟩
      · rw [hp] at h
        by_cases hji : j.val = i
        · have : j = ⟨i, hi⟩ := Fin.ext hji
          rw [this]; exact hp
        · exact findAux_none p r (i + 1) h j (Nat.lt_of_le_of_ne h1 (Ne.symm hji))
            (by rw [Nat.add_assoc, Nat.add_comm 1 r]; exact h2)
      · rw [hp] at h; exact nomatch h
    · exact absurd (Nat.lt_of_le_of_lt h1 j.isLt) hi

theorem findFin_some {n : Nat} {p : Fin n → Bool} {j : Fin n} (h : findFin p = some j) :
    p j = true := findAux_some p n 0 j h

theorem findFin_none {n : Nat} {p : Fin n → Bool} (h : findFin p = none) (j : Fin n) :
    p j = false :=
  findAux_none p n 0 h j (Nat.zero_le _) (by rw [Nat.zero_add]; exact j.isLt)

/-- If some index satisfies `p`, the search finds one. -/
theorem findFin_isSome {n : Nat} {p : Fin n → Bool} {j : Fin n} (hj : p j = true) :
    ∃ i, findFin p = some i := by
  cases h : findFin p with
  | none => rw [findFin_none h j] at hj; exact nomatch hj
  | some i => exact ⟨i, rfl⟩

/-- `allFin p = true` iff `p i = true` for every `i : Fin n`. -/
def allFin {n : Nat} (p : Fin n → Bool) : Bool :=
  match findFin (fun i => !p i) with
  | none => true
  | some _ => false

theorem allFin_iff {n : Nat} (p : Fin n → Bool) : allFin p = true ↔ ∀ i, p i = true := by
  constructor
  · intro h i
    cases hf : findFin (fun i => !p i) with
    | none =>
      have := findFin_none hf i
      cases hp : p i
      · rw [hp] at this; exact nomatch this
      · rfl
    | some j => rw [allFin, hf] at h; exact nomatch h
  · intro h
    cases hf : findFin (fun i => !p i) with
    | none => rw [allFin, hf]
    | some j =>
      have := findFin_some hf
      rw [h j] at this
      exact nomatch this

/-! ## Constructive pigeonhole on `Fin n` -/

/-- `anyLE p k`: some `i ≤ k` has `p i = true`. -/
def anyLE (p : Nat → Bool) : Nat → Bool
  | 0 => p 0
  | k + 1 => anyLE p k || p (k + 1)

theorem anyLE_true (p : Nat → Bool) : ∀ k, anyLE p k = true → ∃ i, i ≤ k ∧ p i = true
  | 0, h => ⟨0, Nat.le_refl 0, h⟩
  | k + 1, h => by
    cases h1 : anyLE p k
    · rw [anyLE, h1, Bool.false_or] at h
      exact ⟨k + 1, Nat.le_refl _, h⟩
    · obtain ⟨i, hi, hp⟩ := anyLE_true p k h1
      exact ⟨i, Nat.le_succ_of_le hi, hp⟩

theorem anyLE_false (p : Nat → Bool) : ∀ k, anyLE p k = false → ∀ i, i ≤ k → p i = false
  | 0, h, i, hi => by rw [Nat.le_zero.1 hi]; exact h
  | k + 1, h, i, hi => by
    cases h1 : anyLE p k
    · rw [anyLE, h1, Bool.false_or] at h
      rcases Nat.lt_or_eq_of_le hi with h2 | h2
      · exact anyLE_false p k h1 i (Nat.le_of_lt_succ h2)
      · rw [h2]; exact h
    · rw [anyLE, h1, Bool.true_or] at h; exact nomatch h

/-- Squeeze out the value `y`: `v ↦ v` below `y`, `v ↦ v - 1` above. -/
def squeeze (y v : Nat) : Nat := if v < y then v else v - 1

private theorem pred_inj {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : a - 1 = b - 1) : a = b := by
  rw [← Nat.succ_pred_eq_of_pos ha, ← Nat.succ_pred_eq_of_pos hb]
  exact congrArg Nat.succ h

private theorem squeeze_mixed {y a b : Nat} (ha : a < y) (hb : ¬ b < y) (hby : b ≠ y)
    (h : a = b - 1) : False := by
  have h1 : y < b := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hb) (Ne.symm hby)
  have h2 : y ≤ b - 1 := Nat.le_sub_one_of_lt h1
  rw [← h] at h2
  exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le ha h2)

theorem squeeze_inj {y a b : Nat} (ha : a ≠ y) (hb : b ≠ y) (h : squeeze y a = squeeze y b) :
    a = b := by
  unfold squeeze at h
  by_cases h1 : a < y
  · by_cases h2 : b < y
    · rw [if_pos h1, if_pos h2] at h; exact h
    · rw [if_pos h1, if_neg h2] at h; exact (squeeze_mixed h1 h2 hb h).elim
  · by_cases h2 : b < y
    · rw [if_neg h1, if_pos h2] at h; exact (squeeze_mixed h2 h1 ha h.symm).elim
    · rw [if_neg h1, if_neg h2] at h
      exact pred_inj (Nat.lt_of_le_of_lt (Nat.zero_le y) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm ha)))
        (Nat.lt_of_le_of_lt (Nat.zero_le y) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (Ne.symm hb))) h

theorem squeeze_lt {y v k : Nat} (hy : y < k + 1) (hv : v < k + 1) (hne : v ≠ y) :
    squeeze y v < k := by
  unfold squeeze
  by_cases h1 : v < y
  · rw [if_pos h1]; exact Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ hy)
  · rw [if_neg h1]
    have hpos : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le y) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm hne))
    exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) (Nat.le_of_lt_succ hv)

/-- Pigeonhole on `ℕ`: among `f 0, …, f n`, all `< n`, two are equal. (Same statement as
`TDLean.Core.PigeonholeChoiceFree.exists_lt_eq_of_lt`, which imports Mathlib's `Finite`; this
version avoids `omega` and decidable-instance search, so it uses no axioms at all.) -/
theorem nat_pigeonhole : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i ≤ n → f i < n) →
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | n + 1, f, hf => by
    cases hany : anyLE (fun i => decide (f i = f (n + 1))) n with
    | true =>
      obtain ⟨i, hi, he⟩ := anyLE_true _ n hany
      exact ⟨i, n + 1, Nat.lt_succ_of_le hi, Nat.le_refl _, of_decide_eq_true he⟩
    | false =>
      have hne : ∀ i, i ≤ n → f i ≠ f (n + 1) := fun i hi e => by
        have := anyLE_false _ n hany i hi
        rw [decide_eq_true e] at this
        exact nomatch this
      have hlast := hf (n + 1) (Nat.le_refl _)
      obtain ⟨i, j, hij, hj, he⟩ := nat_pigeonhole n (fun i => squeeze (f (n + 1)) (f i))
        (fun i hi => squeeze_lt hlast (hf i (Nat.le_succ_of_le hi)) (hne i hi))
      exact ⟨i, j, hij, Nat.le_succ_of_le hj,
        squeeze_inj (hne i (Nat.le_trans (Nat.le_of_lt hij) hj)) (hne j hj) he⟩

/-- An injective map `Fin n → Fin n` is onto; the preimage is found by search. -/
theorem fin_inj_surj {n : Nat} (f : Fin n → Fin n) (hf : ∀ a b, f a = f b → a = b) (y : Fin n) :
    ∃ x, f x = y := by
  cases hs : findFin (fun x => decide (f x = y)) with
  | some x => exact ⟨x, of_decide_eq_true (findFin_some hs)⟩
  | none =>
    exfalso
    have hne : ∀ x, f x ≠ y := fun x e => by
      have := findFin_none hs x
      rw [decide_eq_true e] at this
      exact nomatch this
    cases n with
    | zero => exact y.elim0
    | succ k =>
      let g : Nat → Nat := fun i => if h : i < k + 1 then squeeze y.val (f ⟨i, h⟩).val else 0
      have hvne : ∀ i (h : i < k + 1), (f ⟨i, h⟩).val ≠ y.val := fun i h e => hne ⟨i, h⟩ (Fin.ext e)
      obtain ⟨i, j, hij, hj, he⟩ := nat_pigeonhole k g (fun i hi => by
        have hi' : i < k + 1 := Nat.lt_succ_of_le hi
        simp only [g, dif_pos hi']
        exact squeeze_lt y.isLt (f ⟨i, hi'⟩).isLt (hvne i hi'))
      have hj' : j < k + 1 := Nat.lt_succ_of_le hj
      have hi' : i < k + 1 := Nat.lt_trans hij hj'
      simp only [g, dif_pos hi', dif_pos hj'] at he
      have hval := squeeze_inj (hvne i hi') (hvne j hj') he
      have := hf ⟨i, hi'⟩ ⟨j, hj'⟩ (Fin.ext hval)
      exact Nat.lt_irrefl i (by
        have h2 : i = j := congrArg Fin.val this
        rw [h2] at hij ⊢; exact hij)

/-! ## Bounded sums over `Fin n` -/

/-- `sumBelow f k = f 0 + ⋯ + f (k-1)` (indices `≥ n` contribute `0`). -/
def sumBelow {n : Nat} (f : Fin n → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumBelow f k + (if h : k < n then f ⟨k, h⟩ else 0)

theorem sumBelow_mono {n : Nat} {f g : Fin n → Nat} (hfg : ∀ i, f i ≤ g i) :
    ∀ k, sumBelow f k ≤ sumBelow g k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    simp only [sumBelow]
    by_cases hk : k < n
    · simp only [dif_pos hk]
      exact Nat.add_le_add (sumBelow_mono hfg k) (hfg ⟨k, hk⟩)
    · simp only [dif_neg hk]
      exact Nat.add_le_add (sumBelow_mono hfg k) (Nat.le_refl 0)

theorem sumBelow_lt {n : Nat} {f g : Fin n → Nat} (hfg : ∀ i, f i ≤ g i) (j : Fin n)
    (hj : f j < g j) : ∀ k, j.val < k → sumBelow f k < sumBelow g k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    simp only [sumBelow]
    by_cases hk : k < n
    · simp only [dif_pos hk]
      by_cases hjk : j.val = k
      · have : (⟨k, hk⟩ : Fin n) = j := Fin.ext hjk.symm
        rw [this]
        exact Nat.add_lt_add_of_le_of_lt (sumBelow_mono hfg k) hj
      · exact Nat.add_lt_add_of_lt_of_le
          (sumBelow_lt hfg j hj k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hjk)) (hfg ⟨k, hk⟩)
    · simp only [dif_neg hk]
      exact Nat.add_lt_add_of_lt_of_le
        (sumBelow_lt hfg j hj k (Nat.lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hk))) (Nat.le_refl 0)

theorem sumBelow_const {n : Nat} (c : Nat) : ∀ k, k ≤ n → sumBelow (fun _ : Fin n => c) k = k * c
  | 0, _ => (Nat.zero_mul c).symm
  | k + 1, hk => by
    have hk' : k < n := hk
    simp only [sumBelow, dif_pos hk']
    rw [sumBelow_const c k (Nat.le_of_lt hk'), Nat.succ_mul]

/-! ## Preferences and matchings -/

/-- Strict, complete preferences of `n` proposers and `n` receivers, as rankings with inverses.
`pList m k`: proposer `m`'s `k`-th choice (`0` = favourite); `pRank m w`: where `w` stands in
`m`'s list. Likewise `rList`, `rRank` for receivers. -/
structure Prefs (n : Nat) where
  pList : Fin n → Fin n → Fin n
  pRank : Fin n → Fin n → Fin n
  rList : Fin n → Fin n → Fin n
  rRank : Fin n → Fin n → Fin n
  pRank_pList : ∀ m k, pRank m (pList m k) = k
  pList_pRank : ∀ m w, pList m (pRank m w) = w
  rRank_rList : ∀ w k, rRank w (rList w k) = k
  rList_rRank : ∀ w m, rList w (rRank w m) = m

theorem Prefs.pRank_inj {n : Nat} (P : Prefs n) {m w w' : Fin n} (h : P.pRank m w = P.pRank m w') :
    w = w' := by
  rw [← P.pList_pRank m w, h, P.pList_pRank]

theorem Prefs.rRank_inj {n : Nat} (P : Prefs n) {w m m' : Fin n} (h : P.rRank w m = P.rRank w m') :
    m = m' := by
  rw [← P.rList_rRank w m, h, P.rList_rRank]

theorem Prefs.pRank_val_inj {n : Nat} (P : Prefs n) {m w w' : Fin n}
    (h : (P.pRank m w).val = (P.pRank m w').val) : w = w' := P.pRank_inj (Fin.ext h)

theorem Prefs.rRank_val_inj {n : Nat} (P : Prefs n) {w m m' : Fin n}
    (h : (P.rRank w m).val = (P.rRank w m').val) : m = m' := P.rRank_inj (Fin.ext h)

/-- A perfect matching: proposer `m` is matched to `pr m`, receiver `w` to `rp w`. -/
structure Matching (n : Nat) where
  pr : Fin n → Fin n
  rp : Fin n → Fin n
  rp_pr : ∀ m, rp (pr m) = m
  pr_rp : ∀ w, pr (rp w) = w

theorem Matching.pr_inj {n : Nat} (μ : Matching n) {a b : Fin n} (h : μ.pr a = μ.pr b) : a = b := by
  rw [← μ.rp_pr a, h, μ.rp_pr]

theorem Matching.rp_inj {n : Nat} (μ : Matching n) {a b : Fin n} (h : μ.rp a = μ.rp b) : a = b := by
  rw [← μ.pr_rp a, h, μ.pr_rp]

/-- A matching is a bijection: `pr` is injective and onto. -/
theorem Matching.bijective {n : Nat} (μ : Matching n) :
    (∀ a b, μ.pr a = μ.pr b → a = b) ∧ (∀ w, ∃ m, μ.pr m = w) :=
  ⟨fun _ _ h => μ.pr_inj h, fun w => ⟨μ.rp w, μ.pr_rp w⟩⟩

/-- Two matchings with the same proposer side agree on the receiver side. -/
theorem Matching.rp_eq_of_pr_eq {n : Nat} {μ ν : Matching n} (h : ∀ m, μ.pr m = ν.pr m) (w : Fin n) :
    μ.rp w = ν.rp w := by
  have : μ.pr (ν.rp w) = w := by rw [h, ν.pr_rp]
  have h2 := congrArg μ.rp this
  rw [μ.rp_pr] at h2
  exact h2.symm

/-- `(m, w)` blocks `μ`: `m` prefers `w` to his partner and `w` prefers `m` to hers. -/
def Blocks {n : Nat} (P : Prefs n) (μ : Matching n) (m w : Fin n) : Prop :=
  (P.pRank m w).val < (P.pRank m (μ.pr m)).val ∧ (P.rRank w m).val < (P.rRank w (μ.rp w)).val

/-- A matching is stable when no pair blocks it. -/
def Stable {n : Nat} (P : Prefs n) (μ : Matching n) : Prop := ∀ m w, ¬ Blocks P μ m w

/-- Boolean version of `Blocks`. -/
def blocksB {n : Nat} (P : Prefs n) (μ : Matching n) (m w : Fin n) : Bool :=
  decide ((P.pRank m w).val < (P.pRank m (μ.pr m)).val) &&
    decide ((P.rRank w m).val < (P.rRank w (μ.rp w)).val)

theorem blocksB_iff {n : Nat} (P : Prefs n) (μ : Matching n) (m w : Fin n) :
    blocksB P μ m w = true ↔ Blocks P μ m w := by
  unfold blocksB Blocks
  constructor
  · intro h
    cases h1 : decide ((P.pRank m w).val < (P.pRank m (μ.pr m)).val)
    · rw [h1] at h; exact nomatch h
    · cases h2 : decide ((P.rRank w m).val < (P.rRank w (μ.rp w)).val)
      · rw [h1, h2] at h; exact nomatch h
      · exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  · intro ⟨h1, h2⟩
    rw [decide_eq_true h1, decide_eq_true h2]
    rfl

/-- The stability checker: `true` iff no pair blocks `μ` (`n²` pair checks). -/
def isStable {n : Nat} (P : Prefs n) (μ : Matching n) : Bool :=
  allFin (fun m => allFin (fun w => !blocksB P μ m w))

/-- Soundness and completeness of the checker. -/
theorem isStable_iff {n : Nat} (P : Prefs n) (μ : Matching n) : isStable P μ = true ↔ Stable P μ := by
  unfold isStable Stable
  rw [allFin_iff]
  constructor
  · intro h m w hb
    have := (allFin_iff _).1 (h m) w
    rw [(blocksB_iff P μ m w).2 hb] at this
    exact nomatch this
  · intro h m
    rw [allFin_iff]
    intro w
    cases hb : blocksB P μ m w
    · rfl
    · exact absurd ((blocksB_iff P μ m w).1 hb) (h m w)

/-- Stability depends only on the proposer side of a matching. -/
theorem Stable.of_pr_eq {n : Nat} {P : Prefs n} {μ ν : Matching n} (h : ∀ m, μ.pr m = ν.pr m)
    (hμ : Stable P μ) : Stable P ν := by
  intro m w ⟨h1, h2⟩
  apply hμ m w
  refine ⟨?_, ?_⟩
  · rw [h m]; exact h1
  · rw [Matching.rp_eq_of_pr_eq h w]; exact h2

/-! ## Swapping the two sides -/

/-- The same market with the roles of proposers and receivers exchanged. -/
def Prefs.swap {n : Nat} (P : Prefs n) : Prefs n where
  pList := P.rList
  pRank := P.rRank
  rList := P.pList
  rRank := P.pRank
  pRank_pList := P.rRank_rList
  pList_pRank := P.rList_rRank
  rRank_rList := P.pRank_pList
  rList_rRank := P.pList_pRank

/-- The same matching seen from the other side. -/
def Matching.swap {n : Nat} (μ : Matching n) : Matching n := ⟨μ.rp, μ.pr, μ.pr_rp, μ.rp_pr⟩

theorem blocks_swap {n : Nat} (P : Prefs n) (μ : Matching n) (m w : Fin n) :
    Blocks P.swap μ.swap w m ↔ Blocks P μ m w :=
  ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

/-- Stability does not depend on which side is called the proposers. -/
theorem stable_swap {n : Nat} (P : Prefs n) (μ : Matching n) : Stable P.swap μ.swap ↔ Stable P μ :=
  ⟨fun h m w hb => h w m ((blocks_swap P μ m w).2 hb),
   fun h w m hb => h m w ((blocks_swap P μ m w).1 hb)⟩

/-! ## Checking a matching produced elsewhere -/

/-- The inverse of `f` at `w`, by search (falls back to `w` when `w` has no preimage). -/
def invSearch {n : Nat} (f : Fin n → Fin n) (w : Fin n) : Fin n :=
  match findFin (fun m => decide (f m = w)) with
  | some m => m
  | none => w

theorem invSearch_spec {n : Nat} (f : Fin n → Fin n) (w : Fin n) (m : Fin n) (hm : f m = w) :
    f (invSearch f w) = w := by
  unfold invSearch
  cases hs : findFin (fun m => decide (f m = w)) with
  | some x => exact of_decide_eq_true (findFin_some hs)
  | none =>
    have := findFin_none hs m
    rw [decide_eq_true hm] at this
    exact nomatch this

/-- Turn a bare function into a `Matching`, if it is a bijection (checked by finite search). -/
def Matching.ofFun? {n : Nat} (f : Fin n → Fin n) : Option (Matching n) :=
  if h1 : allFin (fun m => decide (invSearch f (f m) = m)) = true then
    if h2 : allFin (fun w => decide (f (invSearch f w) = w)) = true then
      some { pr := f, rp := invSearch f,
             rp_pr := fun m => of_decide_eq_true ((allFin_iff _).1 h1 m),
             pr_rp := fun w => of_decide_eq_true ((allFin_iff _).1 h2 w) }
    else none
  else none

theorem Matching.ofFun?_pr {n : Nat} {f : Fin n → Fin n} {μ : Matching n}
    (h : Matching.ofFun? f = some μ) (m : Fin n) : μ.pr m = f m := by
  unfold Matching.ofFun? at h
  split at h
  · split at h
    · cases h; rfl
    · exact nomatch h
  · exact nomatch h

/-- Every matching is recognised by `ofFun?`. -/
theorem Matching.ofFun?_isSome {n : Nat} (μ : Matching n) : ∃ ν, Matching.ofFun? μ.pr = some ν := by
  have hinv : ∀ w, μ.pr (invSearch μ.pr w) = w := fun w => invSearch_spec μ.pr w (μ.rp w) (μ.pr_rp w)
  have h1 : allFin (fun m => decide (invSearch μ.pr (μ.pr m) = m)) = true :=
    (allFin_iff _).2 fun m => decide_eq_true (μ.pr_inj (hinv (μ.pr m)))
  have h2 : allFin (fun w => decide (μ.pr (invSearch μ.pr w) = w)) = true :=
    (allFin_iff _).2 fun w => decide_eq_true (hinv w)
  unfold Matching.ofFun?
  rw [dif_pos h1, dif_pos h2]
  exact ⟨_, rfl⟩

/-- Check a proposed assignment `f` (proposer `m` ↦ receiver `f m`): is it a stable perfect
matching? -/
def checkMatching {n : Nat} (P : Prefs n) (f : Fin n → Fin n) : Bool :=
  match Matching.ofFun? f with
  | some μ => isStable P μ
  | none => false

/-- If the checker accepts `f`, then `f` is (the proposer side of) a stable perfect matching. -/
theorem checkMatching_sound {n : Nat} (P : Prefs n) (f : Fin n → Fin n)
    (h : checkMatching P f = true) : ∃ μ : Matching n, (∀ m, μ.pr m = f m) ∧ Stable P μ := by
  unfold checkMatching at h
  cases hf : Matching.ofFun? f with
  | none => rw [hf] at h; exact nomatch h
  | some μ =>
    rw [hf] at h
    exact ⟨μ, Matching.ofFun?_pr hf, (isStable_iff P μ).1 h⟩

/-- The checker accepts every stable matching. -/
theorem checkMatching_complete {n : Nat} (P : Prefs n) (μ : Matching n) (hμ : Stable P μ) :
    checkMatching P μ.pr = true := by
  obtain ⟨ν, hν⟩ := Matching.ofFun?_isSome μ
  unfold checkMatching
  rw [hν]
  exact (isStable_iff P ν).2
    (Stable.of_pr_eq (fun m => (Matching.ofFun?_pr hν m).symm) hμ)

end TDLean.Algorithms.Matching
