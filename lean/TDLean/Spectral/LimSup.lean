/-
  TDLean.Spectral.LimSup

  ORACLE: spectral-theory/LimSup.v

  What the Rocq file proves. The relational limsup
  `is_limsup u L := (∀ ε>0, eventually u n < L + ε) ∧ (∀ ε>0, ∀ N, ∃ k ≥ N, L - ε < u k)`
  for `u : ℕ → R`, with `is_limsup_unique`, `is_limsup_le_ub`, `is_limsup_nonneg` (no
  boundedness needed), `lub_approx` (a lub is approximated from below), and, for `u`
  bounded above and below, the tail suprema `tsup N = sup {u k | k ≥ N}` (`tail_set`,
  `tail_lub_sig`, `tsup_is_lub`, `tsup_ub`, `tsup_decreasing`, `tsup_antitone`,
  `tsup_has_lb`), their limit `Lsup` (`tsup_cv`, `tsup_ge_Lsup`), and
  `Lsup_is_limsup` / `limsup_exists`. All 14 results are ported.

  Port. The section `Existence` (variable `u`, hypotheses `Hlb`, `Hub`) becomes explicit
  arguments, each lemma taking exactly the hypotheses its Rocq proof uses.
  `tsup N := sSup (tail_set u N)` (Rocq: `proj1_sig` of `completeness`) and
  `Lsup := ⨅ N, tsup N` (Rocq: `proj1_sig` of `decreasing_cv`, the limit of the decreasing
  sequence `tsup`; `tsup_cv` shows the two agree). `{ L | is_limsup u L }` becomes `∃`.

  mathlib identifications.
  * `is_limsup_iff_limsup : is_limsup u L ↔ (IsBoundedUnder (≤) atTop u ∧
    IsCoboundedUnder (≤) atTop u ∧ Filter.limsup u atTop = L)`; in particular
    `is_limsup_limsup : is_limsup u L → Filter.limsup u atTop = L` with no boundedness
    hypothesis, and `Lsup_eq_limsup : Lsup u = Filter.limsup u atTop`.
  * `lub_approx` is `IsLUB.exists_between_sub_self`; `tsup_cv` is
    `tendsto_atTop_ciInf` for the antitone, bounded-below `tsup`.

  Findings.
  * `limsup_exists` assumes `u` bounded below, but this is only needed to make the Rocq
    `decreasing_cv` limit exist. A sequence with `is_limsup u L` need only be eventually
    bounded above and frequently bounded below; e.g. `u n = -n` on odd `n`, `0` on even
    `n` has `is_limsup u 0` (`is_limsup_unbounded_below_example`) and is unbounded below.
    The Rocq hypothesis is sufficient, not necessary.
  * The Rocq file uses the classical `Reals` axioms plus `classic` (via `NNPP` in
    `lub_approx`). Lean results report `[propext, Classical.choice, Quot.sound]` (L1).
-/
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Group.Bounds

namespace TDLean.Spectral.LimSup

open Filter Topology Set

/-- ORACLE: spectral-theory/LimSup.v : is_limsup. -/
def is_limsup (u : ℕ → ℝ) (L : ℝ) : Prop :=
  (∀ ε, 0 < ε → ∃ N0, ∀ n, N0 ≤ n → u n < L + ε)
  ∧ (∀ ε, 0 < ε → ∀ N, ∃ k, N ≤ k ∧ L - ε < u k)

/-! ## Uniqueness and comparisons (no boundedness) -/

/-- ORACLE: spectral-theory/LimSup.v : is_limsup_unique. -/
theorem is_limsup_unique (u : ℕ → ℝ) (L1 L2 : ℝ) (h1 : is_limsup u L1)
    (h2 : is_limsup u L2) : L1 = L2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨N0, hN0⟩ := h1.1 ((L2 - L1) / 2) (by linarith)
    obtain ⟨k, hk, hgt⟩ := h2.2 ((L2 - L1) / 2) (by linarith) N0
    have := hN0 k hk; linarith
  · obtain ⟨N0, hN0⟩ := h2.1 ((L1 - L2) / 2) (by linarith)
    obtain ⟨k, hk, hgt⟩ := h1.2 ((L1 - L2) / 2) (by linarith) N0
    have := hN0 k hk; linarith

/-- ORACLE: spectral-theory/LimSup.v : is_limsup_le_ub. -/
theorem is_limsup_le_ub (u : ℕ → ℝ) (L C : ℝ) (h : is_limsup u L) (hub : ∀ n, u n ≤ C) :
    L ≤ C := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨k, -, hgt⟩ := h.2 ((L - C) / 2) (by linarith) 0
  have := hub k; linarith

/-- ORACLE: spectral-theory/LimSup.v : is_limsup_nonneg. -/
theorem is_limsup_nonneg (u : ℕ → ℝ) (L : ℝ) (h : is_limsup u L) (hnn : ∀ n, 0 ≤ u n) :
    0 ≤ L := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨N0, hN0⟩ := h.1 (-L / 2) (by linarith)
  have := hN0 N0 le_rfl; have := hnn N0; linarith

/-- ORACLE: spectral-theory/LimSup.v : lub_approx. (mathlib: `IsLUB.exists_between_sub_self`.)
-/
theorem lub_approx (E : Set ℝ) (s : ℝ) (h : IsLUB E s) (ε : ℝ) (hε : 0 < ε) :
    ∃ x, x ∈ E ∧ s - ε < x := by
  obtain ⟨x, hx, hlt, -⟩ := h.exists_between_sub_self hε
  exact ⟨x, hx, hlt⟩

/-! ## Existence for a bounded sequence -/

/-- ORACLE: spectral-theory/LimSup.v : tail_set. -/
def tail_set (u : ℕ → ℝ) (N : ℕ) : Set ℝ := {x | ∃ k, N ≤ k ∧ x = u k}

theorem tail_set_nonempty (u : ℕ → ℝ) (N : ℕ) : (tail_set u N).Nonempty :=
  ⟨u N, N, le_rfl, rfl⟩

theorem tail_set_bddAbove (u : ℕ → ℝ) (Hub : ∃ M, ∀ n, u n ≤ M) (N : ℕ) :
    BddAbove (tail_set u N) := by
  obtain ⟨M, hM⟩ := Hub
  exact ⟨M, by rintro _ ⟨k, -, rfl⟩; exact hM k⟩

/-- ORACLE: spectral-theory/LimSup.v : tail_lub_sig. (A `sig` in Rocq; existence here.) -/
theorem tail_lub_sig (u : ℕ → ℝ) (Hub : ∃ M, ∀ n, u n ≤ M) (N : ℕ) :
    ∃ s, IsLUB (tail_set u N) s :=
  ⟨_, isLUB_csSup (tail_set_nonempty u N) (tail_set_bddAbove u Hub N)⟩

/-- ORACLE: spectral-theory/LimSup.v : tsup. The tail supremum. -/
noncomputable def tsup (u : ℕ → ℝ) (N : ℕ) : ℝ := sSup (tail_set u N)

/-- ORACLE: spectral-theory/LimSup.v : tsup_is_lub. -/
theorem tsup_is_lub (u : ℕ → ℝ) (Hub : ∃ M, ∀ n, u n ≤ M) (N : ℕ) :
    IsLUB (tail_set u N) (tsup u N) :=
  isLUB_csSup (tail_set_nonempty u N) (tail_set_bddAbove u Hub N)

/-- ORACLE: spectral-theory/LimSup.v : tsup_ub. -/
theorem tsup_ub (u : ℕ → ℝ) (Hub : ∃ M, ∀ n, u n ≤ M) (N k : ℕ) (hk : N ≤ k) :
    u k ≤ tsup u N :=
  (tsup_is_lub u Hub N).1 ⟨k, hk, rfl⟩

/-- ORACLE: spectral-theory/LimSup.v : tsup_decreasing. (`Un_decreasing`: one step.) -/
theorem tsup_decreasing (u : ℕ → ℝ) (Hub : ∃ M, ∀ n, u n ≤ M) (N : ℕ) :
    tsup u (N + 1) ≤ tsup u N :=
  (tsup_is_lub u Hub (N + 1)).2 (by
    rintro _ ⟨k, hk, rfl⟩; exact tsup_ub u Hub N k (by omega))

/-- ORACLE: spectral-theory/LimSup.v : tsup_antitone. -/
theorem tsup_antitone (u : ℕ → ℝ) (Hub : ∃ M, ∀ n, u n ≤ M) : Antitone (tsup u) :=
  antitone_nat_of_succ_le (tsup_decreasing u Hub)

/-- ORACLE: spectral-theory/LimSup.v : tsup_has_lb. (`has_lb`: bounded below.) -/
theorem tsup_has_lb (u : ℕ → ℝ) (Hlb : ∃ m, ∀ n, m ≤ u n) (Hub : ∃ M, ∀ n, u n ≤ M) :
    BddBelow (range (tsup u)) := by
  obtain ⟨m, hm⟩ := Hlb
  exact ⟨m, by rintro _ ⟨i, rfl⟩; exact (hm i).trans (tsup_ub u Hub i i le_rfl)⟩

/-- ORACLE: spectral-theory/LimSup.v : Lsup. The limit of the decreasing `tsup`, i.e. its
  infimum (see `tsup_cv`). -/
noncomputable def Lsup (u : ℕ → ℝ) : ℝ := ⨅ N, tsup u N

/-- ORACLE: spectral-theory/LimSup.v : tsup_cv. -/
theorem tsup_cv (u : ℕ → ℝ) (Hlb : ∃ m, ∀ n, m ≤ u n) (Hub : ∃ M, ∀ n, u n ≤ M) :
    Tendsto (tsup u) atTop (𝓝 (Lsup u)) :=
  tendsto_atTop_ciInf (tsup_antitone u Hub) (tsup_has_lb u Hlb Hub)

/-- ORACLE: spectral-theory/LimSup.v : tsup_ge_Lsup. -/
theorem tsup_ge_Lsup (u : ℕ → ℝ) (Hlb : ∃ m, ∀ n, m ≤ u n) (Hub : ∃ M, ∀ n, u n ≤ M)
    (N : ℕ) : Lsup u ≤ tsup u N :=
  ciInf_le (tsup_has_lb u Hlb Hub) N

/-- ORACLE: spectral-theory/LimSup.v : Lsup_is_limsup. -/
theorem Lsup_is_limsup (u : ℕ → ℝ) (Hlb : ∃ m, ∀ n, m ≤ u n) (Hub : ∃ M, ∀ n, u n ≤ M) :
    is_limsup u (Lsup u) := by
  constructor
  · intro ε hε
    have hev := (tsup_cv u Hlb Hub).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
    exact ⟨N0, fun n hn => (tsup_ub u Hub N0 n hn).trans_lt (hN0 N0 le_rfl)⟩
  · intro ε hε N
    obtain ⟨x, ⟨k, hk, rfl⟩, hgt⟩ := lub_approx _ _ (tsup_is_lub u Hub N) ε hε
    exact ⟨k, hk, by linarith [tsup_ge_Lsup u Hlb Hub N]⟩

/-- ORACLE: spectral-theory/LimSup.v : limsup_exists. -/
theorem limsup_exists (u : ℕ → ℝ) (Hlb : ∃ m, ∀ n, m ≤ u n) (Hub : ∃ M, ∀ n, u n ≤ M) :
    ∃ L, is_limsup u L :=
  ⟨Lsup u, Lsup_is_limsup u Hlb Hub⟩

/-! ## mathlib identification: `is_limsup` is `Filter.limsup` -/

theorem is_limsup_isBoundedUnder (u : ℕ → ℝ) (L : ℝ) (h : is_limsup u L) :
    IsBoundedUnder (· ≤ ·) atTop u := by
  obtain ⟨N0, hN0⟩ := h.1 1 one_pos
  exact ⟨L + 1, eventually_map.2 (eventually_atTop.2 ⟨N0, fun n hn => (hN0 n hn).le⟩)⟩

theorem is_limsup_isCoboundedUnder (u : ℕ → ℝ) (L : ℝ) (h : is_limsup u L) :
    IsCoboundedUnder (· ≤ ·) atTop u := by
  refine ⟨L - 1, fun a ha => ?_⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (eventually_map.1 ha)
  obtain ⟨k, hk, hgt⟩ := h.2 1 one_pos N0
  exact hgt.le.trans (hN0 k hk)

/-- `is_limsup u L` forces `Filter.limsup u atTop = L` (no boundedness hypothesis). -/
theorem is_limsup_limsup (u : ℕ → ℝ) (L : ℝ) (h : is_limsup u L) :
    Filter.limsup u atTop = L := by
  have hb := is_limsup_isBoundedUnder u L h
  have hc := is_limsup_isCoboundedUnder u L h
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    apply limsup_le_of_le hc
    obtain ⟨N0, hN0⟩ := h.1 ε hε
    exact eventually_atTop.2 ⟨N0, fun n hn => (hN0 n hn).le⟩
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    rw [← sub_lt_iff_lt_add]
    by_contra hle
    push_neg at hle
    have hev : ∀ᶠ n in atTop, u n < L - ε / 2 :=
      eventually_lt_of_limsup_lt (by linarith) hb
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
    obtain ⟨k, hk, hgt⟩ := h.2 (ε / 2) (by linarith) N0
    linarith [hN0 k hk]

/-- `is_limsup` is exactly `Filter.limsup` for sequences bounded above and cobounded. -/
theorem is_limsup_iff_limsup (u : ℕ → ℝ) (L : ℝ) :
    is_limsup u L ↔ IsBoundedUnder (· ≤ ·) atTop u ∧ IsCoboundedUnder (· ≤ ·) atTop u
      ∧ Filter.limsup u atTop = L := by
  refine ⟨fun h => ⟨is_limsup_isBoundedUnder u L h, is_limsup_isCoboundedUnder u L h,
    is_limsup_limsup u L h⟩, ?_⟩
  rintro ⟨hb, hc, rfl⟩
  refine ⟨fun ε hε => ?_, fun ε hε N => ?_⟩
  · exact eventually_atTop.1 (eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hb)
  · have hfr := frequently_lt_of_lt_limsup hc (sub_lt_self (Filter.limsup u atTop) hε)
    obtain ⟨k, hk, hgt⟩ := frequently_atTop.1 hfr N
    exact ⟨k, hk, hgt⟩

/-- `Lsup` is mathlib's `Filter.limsup` for bounded sequences. -/
theorem Lsup_eq_limsup (u : ℕ → ℝ) (Hlb : ∃ m, ∀ n, m ≤ u n) (Hub : ∃ M, ∀ n, u n ≤ M) :
    Lsup u = Filter.limsup u atTop :=
  (is_limsup_limsup u _ (Lsup_is_limsup u Hlb Hub)).symm

/-- The lower bound in `limsup_exists` is not necessary: a sequence unbounded below with
  `is_limsup u 0`. -/
theorem is_limsup_unbounded_below_example :
    let u : ℕ → ℝ := fun n => if n % 2 = 0 then 0 else -(n : ℝ)
    is_limsup u 0 ∧ ¬ ∃ m, ∀ n, m ≤ u n := by
  intro u
  refine ⟨⟨fun ε hε => ⟨0, fun n _ => ?_⟩, fun ε hε N => ⟨2 * N, by omega, ?_⟩⟩, ?_⟩
  · simp only [u]
    split_ifs
    · linarith
    · have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
  · simp only [u, if_pos (by omega : 2 * N % 2 = 0)]
    linarith
  · rintro ⟨m, hm⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-m)
    have h := hm (2 * n + 1)
    simp only [u, if_neg (by omega : ¬ (2 * n + 1) % 2 = 0)] at h
    push_cast at h
    linarith

end TDLean.Spectral.LimSup
