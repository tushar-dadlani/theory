/-
  TDLean.Audit.BridgeBSDpFinal -- **BSD (rank part) for `E_p : y² = x³ − p²x`, uniformly over the primes
  `p ≡ 3 (mod 8)` with Birch's sum `S_p ≠ 0`, and for every such prime below 1000** (classical).

  * **`BSD_Ep_of_S`**: `∀ p, IsPrime p → p % 8 = 3 → K41.S p ≠ (0, 0) →
    ∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`. The inputs: the root number `rootNP p = 1`
    (`MCx.rootNP_mod8`), `Λ_p(1)` apart from `0` from Birch's formula (`MCx.LamP_one_apart`), the
    classical bridge `BridgeBSDpL.BSDAt_Wp_of_apart` (order of vanishing `0`), the minimal model
    `Wp_minimal` and `rank (Ep p)(ℚ) = 0` (`Ep_rank`, Genocchi's descent).
  * `pB`: trial-division primality (`pB_of_prime`, `prime_of_pB`); `okP p` checks
    `p ≡ 3 (mod 8) ∧ p prime → S_p ≠ 0`; `chkR a n` checks `okP` on `[a, a + n)` (`chkR_sound`).
  * `chk_blk*`: the 20 blocks of width 50 below 1000, each one `decide +kernel` (separate
    declarations, so the kernel frees each block's values and the blocks check in parallel).
  * **`S_ne_lt`**: `∀ p < 1000, IsPrime p → p % 8 = 3 → K41.S p ≠ (0, 0)` (choice-free);
  * **`BSD_Ep_lt`**: `∀ p < 1000, IsPrime p → p % 8 = 3 → ∃ W, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)`;
  * `BSD_Ep_3`, `BSD_Ep_11`, …: the 44 instances.
-/
import TDLean.Audit.BridgeBSDpL

namespace TDLean.Audit.BridgeBSDpFinal

open TDLean.Constructive TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank TDLean.Audit.BridgeBSDpL
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## The uniform statement -/

theorem three_le_of_mod8 {p : ℕ} (h8 : p % 8 = 3) : 3 ≤ p := by omega

theorem rootNP_eq_one {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) : MCx.rootNP p = 1 := by
  rw [MCx.rootNP_mod8 hp (three_le_of_mod8 h8), if_pos (Or.inr h8)]

/-- **BSD (rank part) for `y² = x³ − p²x`, uniformly over the primes `p ≡ 3 (mod 8)` with
`S_p ≠ 0`.** -/
theorem BSD_Ep_of_S (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 3) (hS : K41.S p ≠ (0, 0)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p) :=
  ⟨CF.Wp p, Wp_minimal hp (by omega),
    BSDAt_Wp_of_apart hp (three_le_of_mod8 h8) (Ep_rank hp h8)
      (MCx.LamP_one_apart hp (three_le_of_mod8 h8) (rootNP_eq_one hp h8) hS)⟩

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

/-! ## The instances -/

theorem BSD_Ep_3 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 3) ∧ BSDAt W (Ep 3) :=
  BSD_Ep_lt 3 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_11 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 11) ∧ BSDAt W (Ep 11) :=
  BSD_Ep_lt 11 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_19 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 19) ∧ BSDAt W (Ep 19) :=
  BSD_Ep_lt 19 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_43 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 43) ∧ BSDAt W (Ep 43) :=
  BSD_Ep_lt 43 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_59 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 59) ∧ BSDAt W (Ep 59) :=
  BSD_Ep_lt 59 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_67 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 67) ∧ BSDAt W (Ep 67) :=
  BSD_Ep_lt 67 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_83 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 83) ∧ BSDAt W (Ep 83) :=
  BSD_Ep_lt 83 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_107 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 107) ∧ BSDAt W (Ep 107) :=
  BSD_Ep_lt 107 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_131 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 131) ∧ BSDAt W (Ep 131) :=
  BSD_Ep_lt 131 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_139 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 139) ∧ BSDAt W (Ep 139) :=
  BSD_Ep_lt 139 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_163 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 163) ∧ BSDAt W (Ep 163) :=
  BSD_Ep_lt 163 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_179 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 179) ∧ BSDAt W (Ep 179) :=
  BSD_Ep_lt 179 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_211 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 211) ∧ BSDAt W (Ep 211) :=
  BSD_Ep_lt 211 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_227 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 227) ∧ BSDAt W (Ep 227) :=
  BSD_Ep_lt 227 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_251 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 251) ∧ BSDAt W (Ep 251) :=
  BSD_Ep_lt 251 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_283 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 283) ∧ BSDAt W (Ep 283) :=
  BSD_Ep_lt 283 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_307 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 307) ∧ BSDAt W (Ep 307) :=
  BSD_Ep_lt 307 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_331 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 331) ∧ BSDAt W (Ep 331) :=
  BSD_Ep_lt 331 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_347 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 347) ∧ BSDAt W (Ep 347) :=
  BSD_Ep_lt 347 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_379 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 379) ∧ BSDAt W (Ep 379) :=
  BSD_Ep_lt 379 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_419 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 419) ∧ BSDAt W (Ep 419) :=
  BSD_Ep_lt 419 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_443 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 443) ∧ BSDAt W (Ep 443) :=
  BSD_Ep_lt 443 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_467 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 467) ∧ BSDAt W (Ep 467) :=
  BSD_Ep_lt 467 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_491 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 491) ∧ BSDAt W (Ep 491) :=
  BSD_Ep_lt 491 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_499 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 499) ∧ BSDAt W (Ep 499) :=
  BSD_Ep_lt 499 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_523 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 523) ∧ BSDAt W (Ep 523) :=
  BSD_Ep_lt 523 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_547 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 547) ∧ BSDAt W (Ep 547) :=
  BSD_Ep_lt 547 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_563 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 563) ∧ BSDAt W (Ep 563) :=
  BSD_Ep_lt 563 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_571 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 571) ∧ BSDAt W (Ep 571) :=
  BSD_Ep_lt 571 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_587 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 587) ∧ BSDAt W (Ep 587) :=
  BSD_Ep_lt 587 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_619 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 619) ∧ BSDAt W (Ep 619) :=
  BSD_Ep_lt 619 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_643 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 643) ∧ BSDAt W (Ep 643) :=
  BSD_Ep_lt 643 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_659 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 659) ∧ BSDAt W (Ep 659) :=
  BSD_Ep_lt 659 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_683 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 683) ∧ BSDAt W (Ep 683) :=
  BSD_Ep_lt 683 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_691 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 691) ∧ BSDAt W (Ep 691) :=
  BSD_Ep_lt 691 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_739 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 739) ∧ BSDAt W (Ep 739) :=
  BSD_Ep_lt 739 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_787 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 787) ∧ BSDAt W (Ep 787) :=
  BSD_Ep_lt 787 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_811 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 811) ∧ BSDAt W (Ep 811) :=
  BSD_Ep_lt 811 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_827 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 827) ∧ BSDAt W (Ep 827) :=
  BSD_Ep_lt 827 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_859 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 859) ∧ BSDAt W (Ep 859) :=
  BSD_Ep_lt 859 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_883 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 883) ∧ BSDAt W (Ep 883) :=
  BSD_Ep_lt 883 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_907 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 907) ∧ BSDAt W (Ep 907) :=
  BSD_Ep_lt 907 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_947 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 947) ∧ BSDAt W (Ep 947) :=
  BSD_Ep_lt 947 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

theorem BSD_Ep_971 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 971) ∧ BSDAt W (Ep 971) :=
  BSD_Ep_lt 971 (by decide) (prime_of_pB (by decide +kernel)) (by decide)

end TDLean.Audit.BridgeBSDpFinal

/-- info: 'TDLean.Audit.BridgeBSDpFinal.S_ne_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpFinal.S_ne_lt

/-- info: 'TDLean.Audit.BridgeBSDpFinal.BSD_Ep_of_S' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpFinal.BSD_Ep_of_S

/-- info: 'TDLean.Audit.BridgeBSDpFinal.BSD_Ep_lt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpFinal.BSD_Ep_lt

/-- info: 'TDLean.Audit.BridgeBSDpFinal.BSD_Ep_3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpFinal.BSD_Ep_3

/-- info: 'TDLean.Audit.BridgeBSDpFinal.BSD_Ep_971' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpFinal.BSD_Ep_971
