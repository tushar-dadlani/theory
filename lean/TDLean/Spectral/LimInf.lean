/-
  TDLean.Spectral.LimInf

  ORACLE: spectral-theory/LimInf.v

  What the Rocq file proves. The relational liminf
  `is_liminf u L := (∀ ε>0, eventually L - ε < u n) ∧ (∀ ε>0, ∀ N, ∃ k ≥ N, u k < L + ε)`
  for `u : ℕ → R`, its duality with `LimSup.is_limsup` (`is_liminf_opp`), uniqueness
  (`is_liminf_unique`), comparison with a lower bound (`is_liminf_ge_lb`) and with an upper
  bound (`is_liminf_le_ub_seq`), and existence for bounded sequences (`liminf_exists`).
  All 5 results are ported.

  mathlib identifications.
  * `is_liminf_iff_liminf : is_liminf u L ↔ (IsBoundedUnder (≥) atTop u ∧
    IsCoboundedUnder (≥) atTop u ∧ Filter.liminf u atTop = L)`; in particular
    `is_liminf_liminf : is_liminf u L → Filter.liminf u atTop = L` with no boundedness
    hypothesis. `liminf_exists` is witnessed by `Filter.liminf u atTop`
    (`liminf_is_liminf`).
  * The duality `is_liminf_opp` matches mathlib's order-dual view of `liminf`/`limsup`.

  Findings.
  * As in `LimSup.limsup_exists`, the two-sided boundedness hypothesis of `liminf_exists`
    is sufficient, not necessary (mirror of `LimSup.is_limsup_unbounded_below_example`).
  * Lean results report `[propext, Classical.choice, Quot.sound]` (L1).
-/
import TDLean.Spectral.LimSup

namespace TDLean.Spectral.LimInf

open Filter Topology Set TDLean.Spectral.LimSup

/-- ORACLE: spectral-theory/LimInf.v : is_liminf. -/
def is_liminf (u : ℕ → ℝ) (L : ℝ) : Prop :=
  (∀ ε, 0 < ε → ∃ N0, ∀ n, N0 ≤ n → L - ε < u n)
  ∧ (∀ ε, 0 < ε → ∀ N, ∃ k, N ≤ k ∧ u k < L + ε)

/-- ORACLE: spectral-theory/LimInf.v : is_liminf_opp.
  `is_liminf u L ↔ is_limsup (-u) (-L)`. -/
theorem is_liminf_opp (u : ℕ → ℝ) (L : ℝ) :
    is_liminf u L ↔ is_limsup (fun n => -u n) (-L) := by
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun ε hε => ?_, fun ε hε N => ?_⟩
    · obtain ⟨N0, h⟩ := ha ε hε
      exact ⟨N0, fun n hn => by linarith [h n hn]⟩
    · obtain ⟨k, hk, h⟩ := hb ε hε N
      exact ⟨k, hk, by linarith⟩
  · rintro ⟨ha, hb⟩
    refine ⟨fun ε hε => ?_, fun ε hε N => ?_⟩
    · obtain ⟨N0, h⟩ := ha ε hε
      exact ⟨N0, fun n hn => by linarith [h n hn]⟩
    · obtain ⟨k, hk, h⟩ := hb ε hε N
      exact ⟨k, hk, by linarith⟩

/-- ORACLE: spectral-theory/LimInf.v : is_liminf_unique. -/
theorem is_liminf_unique (u : ℕ → ℝ) (L1 L2 : ℝ) (h1 : is_liminf u L1)
    (h2 : is_liminf u L2) : L1 = L2 := by
  have := is_limsup_unique _ _ _ ((is_liminf_opp u L1).1 h1) ((is_liminf_opp u L2).1 h2)
  linarith

/-- ORACLE: spectral-theory/LimInf.v : is_liminf_ge_lb. -/
theorem is_liminf_ge_lb (u : ℕ → ℝ) (L C : ℝ) (h : is_liminf u L) (hC : ∀ n, C ≤ u n) :
    C ≤ L := by
  have := is_limsup_le_ub _ _ (-C) ((is_liminf_opp u L).1 h) fun n => neg_le_neg (hC n)
  linarith

/-- ORACLE: spectral-theory/LimInf.v : is_liminf_le_ub_seq. -/
theorem is_liminf_le_ub_seq (u : ℕ → ℝ) (L C : ℝ) (h : is_liminf u L)
    (hub : ∀ n, u n ≤ C) : L ≤ C := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨N0, hN0⟩ := h.1 ((L - C) / 2) (by linarith)
  have := hN0 N0 le_rfl; have := hub N0; linarith

/-! ## mathlib identification: `is_liminf` is `Filter.liminf` -/

theorem is_liminf_isBoundedUnder (u : ℕ → ℝ) (L : ℝ) (h : is_liminf u L) :
    IsBoundedUnder (· ≥ ·) atTop u := by
  obtain ⟨N0, hN0⟩ := h.1 1 one_pos
  exact ⟨L - 1, eventually_map.2 (eventually_atTop.2 ⟨N0, fun n hn => (hN0 n hn).le⟩)⟩

theorem is_liminf_isCoboundedUnder (u : ℕ → ℝ) (L : ℝ) (h : is_liminf u L) :
    IsCoboundedUnder (· ≥ ·) atTop u := by
  refine ⟨L + 1, fun a ha => ?_⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (eventually_map.1 ha)
  obtain ⟨k, hk, hlt⟩ := h.2 1 one_pos N0
  exact (hN0 k hk).trans hlt.le

/-- `is_liminf u L` forces `Filter.liminf u atTop = L` (no boundedness hypothesis). -/
theorem is_liminf_liminf (u : ℕ → ℝ) (L : ℝ) (h : is_liminf u L) :
    Filter.liminf u atTop = L := by
  have hb := is_liminf_isBoundedUnder u L h
  have hc := is_liminf_isCoboundedUnder u L h
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    by_contra hlt
    push_neg at hlt
    have hev : ∀ᶠ n in atTop, L + ε / 2 < u n :=
      eventually_lt_of_lt_liminf (by linarith) hb
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
    obtain ⟨k, hk, hk'⟩ := h.2 (ε / 2) (by linarith) N0
    linarith [hN0 k hk]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [← sub_le_iff_le_add]
    apply le_liminf_of_le hc
    obtain ⟨N0, hN0⟩ := h.1 ε hε
    exact eventually_atTop.2 ⟨N0, fun n hn => (hN0 n hn).le⟩

/-- `is_liminf` is exactly `Filter.liminf` for sequences bounded below and cobounded. -/
theorem is_liminf_iff_liminf (u : ℕ → ℝ) (L : ℝ) :
    is_liminf u L ↔ IsBoundedUnder (· ≥ ·) atTop u ∧ IsCoboundedUnder (· ≥ ·) atTop u
      ∧ Filter.liminf u atTop = L := by
  refine ⟨fun h => ⟨is_liminf_isBoundedUnder u L h, is_liminf_isCoboundedUnder u L h,
    is_liminf_liminf u L h⟩, ?_⟩
  rintro ⟨hb, hc, rfl⟩
  refine ⟨fun ε hε => ?_, fun ε hε N => ?_⟩
  · exact eventually_atTop.1 (eventually_lt_of_lt_liminf (sub_lt_self _ hε) hb)
  · have hfr := frequently_lt_of_liminf_lt hc (lt_add_of_pos_right (Filter.liminf u atTop) hε)
    obtain ⟨k, hk, hlt⟩ := frequently_atTop.1 hfr N
    exact ⟨k, hk, hlt⟩

/-- A bounded sequence has `is_liminf u (Filter.liminf u atTop)`. -/
theorem liminf_is_liminf (u : ℕ → ℝ) (Hlb : ∃ m, ∀ n, m ≤ u n) (Hub : ∃ M, ∀ n, u n ≤ M) :
    is_liminf u (Filter.liminf u atTop) := by
  obtain ⟨m, hm⟩ := Hlb
  obtain ⟨M, hM⟩ := Hub
  refine (is_liminf_iff_liminf u _).2 ⟨⟨m, eventually_map.2 (Eventually.of_forall hm)⟩,
    ⟨M, fun a ha => ?_⟩, rfl⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (eventually_map.1 ha)
  exact (hN0 N0 le_rfl).trans (hM N0)

/-- ORACLE: spectral-theory/LimInf.v : liminf_exists.
  The witness is mathlib's `Filter.liminf u atTop`. -/
theorem liminf_exists (u : ℕ → ℝ) (Hlb : ∃ m, ∀ n, m ≤ u n) (Hub : ∃ M, ∀ n, u n ≤ M) :
    ∃ L, is_liminf u L :=
  ⟨_, liminf_is_liminf u Hlb Hub⟩

/-- The Rocq route: `liminf_exists` from `LimSup.limsup_exists` through `is_liminf_opp`. -/
theorem liminf_exists_via_opp (u : ℕ → ℝ) (Hlb : ∃ m, ∀ n, m ≤ u n)
    (Hub : ∃ M, ∀ n, u n ≤ M) : ∃ L, is_liminf u L := by
  obtain ⟨m, hm⟩ := Hlb
  obtain ⟨M, hM⟩ := Hub
  obtain ⟨L', hL'⟩ := limsup_exists (fun n => -u n) ⟨-M, fun n => neg_le_neg (hM n)⟩
    ⟨-m, fun n => neg_le_neg (hm n)⟩
  exact ⟨-L', (is_liminf_opp u _).2 (by simpa using hL')⟩

end TDLean.Spectral.LimInf
