/-
  TDLean.Audit.BridgeBSDpCheck -- **kernel cross-check: `S_p ≠ 0` for every prime `p ≡ 3 (mod 8)`
  below 1000**, and BSD (rank part) for those `E_p : y² = x³ − p²x` through
  `BridgeBSDpFinal.BSD_Ep_of_S`, independently of the uniform proof `KM8.S_p_ne`.

  * `pB`: trial-division primality (`pB_of_prime`, `prime_of_pB`); `okP p` checks
    `p ≡ 3 (mod 8) ∧ p prime → S_p ≠ 0`; `chkR a n` checks `okP` on `[a, a + n)` (`chkR_sound`).
  * `chk_blk*`: the 20 blocks of width 50 below 1000, each one `decide +kernel` (separate
    declarations, so the kernel frees each block's values).
  * **`S_ne_lt`**: `∀ p < 1000, IsPrime p → p % 8 = 3 → K41.S p ≠ (0, 0)` (choice-free);
  * **`BSD_Ep_lt`**: `∀ p < 1000, IsPrime p → p % 8 = 3 → ∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`.
-/
import TDLean.Audit.BridgeBSDpFinal

namespace TDLean.Audit.BridgeBSDpCheck

open TDLean.Constructive TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank
open TDLean.Audit.BridgeBSDpFinal
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## A kernel checker for `S_p ≠ 0` -/

/-- Trial-division primality. -/
def pB (p : ℕ) : Bool := 2 ≤ p && (List.range p).all fun d => d < 2 || p % d != 0

theorem pB_of_prime {p : ℕ} (hp : IsPrime p) : pB p = true := by
  unfold pB
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  refine ⟨hp.1, fun d hd => ?_⟩
  rw [List.mem_range] at hd
  rw [Bool.or_eq_true, decide_eq_true_iff, bne_iff_ne]
  by_cases h2 : d < 2
  · exact Or.inl h2
  · refine Or.inr fun h0 => ?_
    rcases hp.2 d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

theorem prime_of_pB {p : ℕ} (h : pB p = true) : IsPrime p := by
  unfold pB at h
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  refine ⟨h.1, fun d hd => ?_⟩
  have hdp : d ≤ p := Nat.le_of_dvd (by omega) hd
  rcases Nat.lt_or_ge d 2 with h2 | h2
  · rcases d with _ | _ | d
    · rw [Nat.zero_dvd] at hd; omega
    · exact Or.inl rfl
    · omega
  · rcases Nat.lt_or_ge d p with hlt | hge
    · have := h.2 d (List.mem_range.2 hlt)
      rw [Bool.or_eq_true, decide_eq_true_iff, bne_iff_ne] at this
      rcases this with h' | h'
      · omega
      · exact absurd (Nat.mod_eq_zero_of_dvd hd) h'
    · exact Or.inr (by omega)

/-- `p ≡ 3 (mod 8)` prime `→ S_p ≠ 0`, as a Boolean. -/
def okP (p : ℕ) : Bool := !(p % 8 == 3 && pB p) || K41.S p != (0, 0)

theorem okP_sound {p : ℕ} (h : okP p = true) (hp : IsPrime p) (h8 : p % 8 = 3) :
    K41.S p ≠ (0, 0) := by
  unfold okP at h
  have e : (p % 8 == 3 && pB p) = true := by
    rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨h8, pB_of_prime hp⟩
  rw [e] at h
  exact bne_iff_ne.1 h

/-- `okP` on `[a, a + n)`. -/
def chkR (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chkR a n && okP (a + n)

theorem chkR_sound {a : ℕ} : ∀ {n : ℕ}, chkR a n = true → ∀ p, a ≤ p → p < a + n → okP p = true
  | 0, _, p, h1, h2 => absurd h2 (by omega)
  | n + 1, h, p, h1, h2 => by
    unfold chkR at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_or_ge p (a + n) with hl | hg
    · exact chkR_sound h.1 p h1 hl
    · have : p = a + n := by omega
      rw [this]; exact h.2

/-! ## The blocks below 1000 -/

theorem chk_blk0 : chkR 0 50 = true := by decide +kernel

theorem chk_blk1 : chkR 50 50 = true := by decide +kernel

theorem chk_blk2 : chkR 100 50 = true := by decide +kernel

theorem chk_blk3 : chkR 150 50 = true := by decide +kernel

theorem chk_blk4 : chkR 200 50 = true := by decide +kernel

theorem chk_blk5 : chkR 250 50 = true := by decide +kernel

theorem chk_blk6 : chkR 300 50 = true := by decide +kernel

theorem chk_blk7 : chkR 350 50 = true := by decide +kernel

theorem chk_blk8 : chkR 400 50 = true := by decide +kernel

theorem chk_blk9 : chkR 450 50 = true := by decide +kernel

theorem chk_blk10 : chkR 500 50 = true := by decide +kernel

theorem chk_blk11 : chkR 550 50 = true := by decide +kernel

theorem chk_blk12 : chkR 600 50 = true := by decide +kernel

theorem chk_blk13 : chkR 650 50 = true := by decide +kernel

theorem chk_blk14 : chkR 700 50 = true := by decide +kernel

theorem chk_blk15 : chkR 750 50 = true := by decide +kernel

theorem chk_blk16 : chkR 800 50 = true := by decide +kernel

theorem chk_blk17 : chkR 850 50 = true := by decide +kernel

theorem chk_blk18 : chkR 900 50 = true := by decide +kernel

theorem chk_blk19 : chkR 950 50 = true := by decide +kernel


/-- **`S_p ≠ 0` for every prime `p ≡ 3 (mod 8)` below 1000.** -/
theorem S_ne_lt : ∀ p, p < 1000 → IsPrime p → p % 8 = 3 → K41.S p ≠ (0, 0) := by
  intro p hN hp h8
  refine okP_sound ?_ hp h8
  by_cases h0 : p < 50
  · exact chkR_sound chk_blk0 p (by omega) (by omega)
  by_cases h1 : p < 100
  · exact chkR_sound chk_blk1 p (by omega) (by omega)
  by_cases h2 : p < 150
  · exact chkR_sound chk_blk2 p (by omega) (by omega)
  by_cases h3 : p < 200
  · exact chkR_sound chk_blk3 p (by omega) (by omega)
  by_cases h4 : p < 250
  · exact chkR_sound chk_blk4 p (by omega) (by omega)
  by_cases h5 : p < 300
  · exact chkR_sound chk_blk5 p (by omega) (by omega)
  by_cases h6 : p < 350
  · exact chkR_sound chk_blk6 p (by omega) (by omega)
  by_cases h7 : p < 400
  · exact chkR_sound chk_blk7 p (by omega) (by omega)
  by_cases h8 : p < 450
  · exact chkR_sound chk_blk8 p (by omega) (by omega)
  by_cases h9 : p < 500
  · exact chkR_sound chk_blk9 p (by omega) (by omega)
  by_cases h10 : p < 550
  · exact chkR_sound chk_blk10 p (by omega) (by omega)
  by_cases h11 : p < 600
  · exact chkR_sound chk_blk11 p (by omega) (by omega)
  by_cases h12 : p < 650
  · exact chkR_sound chk_blk12 p (by omega) (by omega)
  by_cases h13 : p < 700
  · exact chkR_sound chk_blk13 p (by omega) (by omega)
  by_cases h14 : p < 750
  · exact chkR_sound chk_blk14 p (by omega) (by omega)
  by_cases h15 : p < 800
  · exact chkR_sound chk_blk15 p (by omega) (by omega)
  by_cases h16 : p < 850
  · exact chkR_sound chk_blk16 p (by omega) (by omega)
  by_cases h17 : p < 900
  · exact chkR_sound chk_blk17 p (by omega) (by omega)
  by_cases h18 : p < 950
  · exact chkR_sound chk_blk18 p (by omega) (by omega)
  exact chkR_sound chk_blk19 p (by omega) (by omega)

/-- **BSD (rank part) for `y² = x³ − p²x` at every prime `p ≡ 3 (mod 8)` below 1000.** -/
theorem BSD_Ep_lt : ∀ p, p < 1000 → IsPrime p → p % 8 = 3 →
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  fun p hN hp h8 => BSD_Ep_of_S p hp h8 (S_ne_lt p hN hp h8)


end TDLean.Audit.BridgeBSDpCheck

/-- info: 'TDLean.Audit.BridgeBSDpCheck.S_ne_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpCheck.S_ne_lt

/-- info: 'TDLean.Audit.BridgeBSDpCheck.BSD_Ep_lt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpCheck.BSD_Ep_lt
