/-
  TDLean.Audit.BridgeBSDeFinal -- **BSD (rank part, the Clay statement) for the even non-congruent families
  `E_{2p} : y² = x³ − (2p)²x`, `p ≡ 5 (mod 8)` prime (Genocchi), and `E_{2pq} : y² = x³ − (2pq)²x`, `p ≠ q`
  primes `≡ 5 (mod 8)` (Bastien)** (classical).

  * **`BSD_E2p_of_S`**: for every prime `p ≡ 5 (mod 8)` with Birch's sum `S2P p ≠ 0`,
    `∃ W, IsMinimalModel W (Ep (2p)) ∧ BSDAt W (Ep (2p))`: Birch's formula `MCx.LamE2P_one_apart`
    (choice-free, unconditional: continuation, theta transformation, twist identity mod `8p`) and
    `BridgeBSDeL.BSD_E2p_of_apart` (descent `BridgeBSDeRank.E2p_rank`, minimal model `W2p_minimal`);
  * **`BSD_E2pq_of_S`**: the same for `2pq` with `S2PQ p q ≠ 0`;
  * **`BSD_E2p_small`**: unconditionally for every prime `p ≡ 5 (mod 8)`, `p < 500` (`mem_primes2P`: the list
    `MCx.primes2P` is complete, kernel-checked; `S2P p ≡ 16 (mod 32)` by `MCx.ok2P_p`);
  * **`BSD_E2pq_small`**: unconditionally for every pair of primes `p < q`, `p ≡ q ≡ 5 (mod 8)`, `pq < 500`
    (`mem_pairs2PQ`, `MCx.ok2PQ_p_q`: `S2PQ p q ≡ 64 (mod 128)`);
  * `BSD_E10` (`n = 10`), `BSD_E130` (`n = 130 = 2·5·13`): sanity instances.

  A uniform `S ≠ 0` is open here: numerically `S2P p = 16k²`, `S2PQ p q = 64k²` (`k` odd), but no termwise
  congruence for `κ` modulo `32` is available (cf. `BSDnBirchSum`).
-/
import TDLean.Audit.BridgeBSDeL
import TDLean.Millennium.BSDeCheck2
import TDLean.Millennium.BSDeCheck3
import Mathlib.Tactic.NormNum.Prime

namespace TDLean.Audit.BridgeBSDeFinal

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Factor.EuclidLoop (IsPrime isPrime_iff)

/-- **BSD (rank part) for `y² = x³ − (2p)²x`, `p ≡ 5 (mod 8)` prime, `S2P p ≠ 0`.** -/
theorem BSD_E2p_of_S (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 5) (hS : MCx.S2P p ≠ (0, 0)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (2 * p)) ∧
      BSDAt W (BridgeBSDpRank.Ep (2 * p)) :=
  BridgeBSDeL.BSD_E2p_of_apart p hp h8 (MCx.LamE2P_one_apart hp (by omega) hS)

/-- **BSD (rank part) for `y² = x³ − (2pq)²x`, `p ≠ q` primes `≡ 5 (mod 8)`, `S2PQ p q ≠ 0`.** -/
theorem BSD_E2pq_of_S (p q : ℕ) (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5)
    (hpq : p ≠ q) (hS : MCx.S2PQ p q ≠ (0, 0)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (2 * (p * q))) ∧
      BSDAt W (BridgeBSDpRank.Ep (2 * (p * q))) :=
  BridgeBSDeL.BSD_E2pq_of_apart p q hp hq hp8 hq8 hpq (MCx.LamE2PQ_one_apart hp hq (by omega) (by omega) hpq hS)

theorem S2P_ne_mem {p : ℕ} (h : p ∈ MCx.primes2P) : MCx.S2P p ≠ (0, 0) := by
  simp only [MCx.primes2P, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [MCx.S2P_ne_of_ok MCx.ok2P_5, MCx.S2P_ne_of_ok MCx.ok2P_13, MCx.S2P_ne_of_ok MCx.ok2P_29, MCx.S2P_ne_of_ok MCx.ok2P_37, MCx.S2P_ne_of_ok MCx.ok2P_53, MCx.S2P_ne_of_ok MCx.ok2P_61, MCx.S2P_ne_of_ok MCx.ok2P_101, MCx.S2P_ne_of_ok MCx.ok2P_109, MCx.S2P_ne_of_ok MCx.ok2P_149, MCx.S2P_ne_of_ok MCx.ok2P_157, MCx.S2P_ne_of_ok MCx.ok2P_173, MCx.S2P_ne_of_ok MCx.ok2P_181, MCx.S2P_ne_of_ok MCx.ok2P_197, MCx.S2P_ne_of_ok MCx.ok2P_229, MCx.S2P_ne_of_ok MCx.ok2P_269, MCx.S2P_ne_of_ok MCx.ok2P_277, MCx.S2P_ne_of_ok MCx.ok2P_293, MCx.S2P_ne_of_ok MCx.ok2P_317, MCx.S2P_ne_of_ok MCx.ok2P_349, MCx.S2P_ne_of_ok MCx.ok2P_373, MCx.S2P_ne_of_ok MCx.ok2P_389, MCx.S2P_ne_of_ok MCx.ok2P_397, MCx.S2P_ne_of_ok MCx.ok2P_421, MCx.S2P_ne_of_ok MCx.ok2P_461]

theorem S2PQ_ne_mem {p q : ℕ} (h : (p, q) ∈ MCx.pairs2PQ) : MCx.S2PQ p q ≠ (0, 0) := by
  simp only [MCx.pairs2PQ, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [MCx.S2PQ_ne_of_ok MCx.ok2PQ_5_13, MCx.S2PQ_ne_of_ok MCx.ok2PQ_5_29, MCx.S2PQ_ne_of_ok MCx.ok2PQ_5_37, MCx.S2PQ_ne_of_ok MCx.ok2PQ_5_53, MCx.S2PQ_ne_of_ok MCx.ok2PQ_5_61, MCx.S2PQ_ne_of_ok MCx.ok2PQ_13_29, MCx.S2PQ_ne_of_ok MCx.ok2PQ_13_37]

/-- `MCx.primes2P` lists every prime `p ≡ 5 (mod 8)` below the bound. -/
theorem boxP : ((List.range 500).all fun p =>
    !(p % 8 == 5 && p.minFac == p && decide (2 ≤ p)) || MCx.primes2P.contains p) = true := by
  decide +kernel

theorem mem_primes2P {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5) (h : p < 500) : p ∈ MCx.primes2P := by
  have hb := boxP
  simp only [List.all_eq_true, List.mem_range] at hb
  have := hb p h
  simp [h8, hp.minFac_eq, hp.two_le] at this
  exact this

/-- `MCx.pairs2PQ` lists every pair of primes `p < q ≡ 5 (mod 8)` with `pq` below the bound. -/
theorem boxPQ : ((List.range 23).all fun p => (List.range 101).all fun q =>
    !(p % 8 == 5 && q % 8 == 5 && decide (p < q) && decide (p * q < 500) && p.minFac == p &&
      q.minFac == q) || MCx.pairs2PQ.contains (p, q)) = true := by
  decide +kernel

theorem mem_pairs2PQ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5)
    (hpq : p < q) (h : p * q < 500) : (p, q) ∈ MCx.pairs2PQ := by
  have h1 : p < 23 := by
    by_contra hc
    have : 23 * 23 ≤ p * q := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h2 : q < 101 := by
    by_contra hc
    have : 5 * 101 ≤ p * q := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hb := boxPQ
  simp only [List.all_eq_true, List.mem_range] at hb
  have := hb p h1 q h2
  simp [hp8, hq8, hpq, h, hp.minFac_eq, hq.minFac_eq] at this
  exact this

/-- **BSD (rank part, the Clay statement) for `y² = x³ − (2p)²x` at every prime `p ≡ 5 (mod 8)`,
`p < 500`.** -/
theorem BSD_E2p_small (p : ℕ) (hp : IsPrime p) (h8 : p % 8 = 5) (h : p < 500) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (2 * p)) ∧
      BSDAt W (BridgeBSDpRank.Ep (2 * p)) :=
  BSD_E2p_of_S p hp h8 (S2P_ne_mem (mem_primes2P ((isPrime_iff _).1 hp) h8 h))

/-- **BSD (rank part, the Clay statement) for `y² = x³ − (2pq)²x` at every pair of primes `p < q`,
`p ≡ q ≡ 5 (mod 8)`, `pq < 500`.** -/
theorem BSD_E2pq_small (p q : ℕ) (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5)
    (hpq : p < q) (h : p * q < 500) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (2 * (p * q))) ∧
      BSDAt W (BridgeBSDpRank.Ep (2 * (p * q))) :=
  BSD_E2pq_of_S p q hp hq hp8 hq8 (Nat.ne_of_lt hpq)
    (S2PQ_ne_mem (mem_pairs2PQ ((isPrime_iff _).1 hp) ((isPrime_iff _).1 hq) hp8 hq8 hpq h))

theorem isPrime_5 : IsPrime 5 := Nat.prime_def.mp (by decide)
theorem isPrime_13 : IsPrime 13 := Nat.prime_def.mp (by decide)

/-- **BSD (rank part) for `y² = x³ − 100x`** (`n = 10` is not a congruent number). -/
theorem BSD_E10 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (2 * 5)) ∧
    BSDAt W (BridgeBSDpRank.Ep (2 * 5)) :=
  BSD_E2p_of_S 5 isPrime_5 rfl (MCx.S2P_ne_of_ok MCx.ok2P_5)

/-- **BSD (rank part) for `y² = x³ − 130²x`** (`n = 130 = 2·5·13`). -/
theorem BSD_E130 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (2 * (5 * 13))) ∧
    BSDAt W (BridgeBSDpRank.Ep (2 * (5 * 13))) :=
  BSD_E2pq_of_S 5 13 isPrime_5 isPrime_13 rfl rfl (by decide) (MCx.S2PQ_ne_of_ok MCx.ok2PQ_5_13)

end TDLean.Audit.BridgeBSDeFinal

/-- info: 'TDLean.Audit.BridgeBSDeFinal.BSD_E2p_of_S' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDeFinal.BSD_E2p_of_S

/-- info: 'TDLean.Audit.BridgeBSDeFinal.BSD_E2pq_of_S' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDeFinal.BSD_E2pq_of_S

/-- info: 'TDLean.Audit.BridgeBSDeFinal.BSD_E2p_small' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDeFinal.BSD_E2p_small

/-- info: 'TDLean.Audit.BridgeBSDeFinal.BSD_E2pq_small' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDeFinal.BSD_E2pq_small

/-- info: 'TDLean.Audit.BridgeBSDeFinal.BSD_E10' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDeFinal.BSD_E10

/-- info: 'TDLean.Audit.BridgeBSDeFinal.BSD_E130' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDeFinal.BSD_E130
