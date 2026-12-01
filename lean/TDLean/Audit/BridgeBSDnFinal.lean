/-
  TDLean.Audit.BridgeBSDnFinal -- **BSD (rank part) for `E_pq : y² = x³ − (pq)²x`** (classical).

  * **`BSD_Epq_of_S`**: for distinct primes `p, q ≡ 3 (mod 8)` with Birch's sum `S_pq ≠ 0`,
    `∃ W, IsMinimalModel W (Ep (pq)) ∧ BSDAt W (Ep (pq))`. The theta transformation mod `4pq`
    (`MCx.ThetaFEPQ_holds`, choice-free) discharges the hypothesis of
    `BridgeBSDnBirch.BSD_Epq_of_theta_SN` (Birch's formula `MCx.LamPQ_one_apart`, Genocchi's descent
    `Epq_rank`, the minimal model `Wpq_minimal`).
  * **`BSD_Epq_lt1000`**: unconditionally for the 23 pairs `p < q`, both `≡ 3 (mod 8)`, `pq < 1000`
    (`KN.pairsLt1000`), with `S_pq ≠ 0` from the kernel check `KN.SN_ne_lt1000`.
  * **`BSD_Epq_small`**: the same, quantified over all primes `p < q ≡ 3 (mod 8)` with `pq < 1000`
    (`mem_pairsLt1000`: the list is complete, kernel-checked).
  * `BSD_E33`: the sanity instance `p = 3, q = 11`.

  A uniform `S_pq ≠ 0` is open here: numerically `S_pq ≡ 16 (mod 64)`, but the mod-4 table of `κ`
  only determines `S_pq` mod 16.
-/
import TDLean.Audit.BridgeBSDnBirch
import TDLean.Millennium.BSDnTheta3

namespace TDLean.Audit.BridgeBSDnFinal

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Factor.EuclidLoop (IsPrime isPrime_iff)

/-- **BSD (rank part) for `y² = x³ − (pq)²x`, distinct primes `p, q ≡ 3 (mod 8)`, `S_pq ≠ 0`.** -/
theorem BSD_Epq_of_S (p q : ℕ) (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3)
    (hq8 : q % 8 = 3) (hpq : p ≠ q) (hS : KN.SN p q ≠ (0, 0)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (p * q)) ∧
      BSDAt W (BridgeBSDpRank.Ep (p * q)) :=
  BridgeBSDnBirch.BSD_Epq_of_theta_SN p q hp hq hp8 hq8 hpq
    (MCx.ThetaFEPQ_holds hp hq hp8 hq8 hpq) hS

/-- **BSD (rank part, the Clay statement) for `y² = x³ − (pq)²x` at the 23 pairs of primes
`p < q ≡ 3 (mod 8)` with `pq < 1000`.** -/
theorem BSD_Epq_lt1000 {p q : ℕ} (h : (p, q) ∈ KN.pairsLt1000) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (p * q)) ∧
      BSDAt W (BridgeBSDpRank.Ep (p * q)) := by
  obtain ⟨hp, hq, hp8, hq8, hpq⟩ := BridgeBSDnBirch.pairsLt1000_facts _ h
  exact BSD_Epq_of_S p q ((isPrime_iff _).2 hp) ((isPrime_iff _).2 hq) hp8 hq8 hpq
    (KN.SN_ne_lt1000 h)

/-- `KN.pairsLt1000` lists every pair: primes `p < q`, both `≡ 3 (mod 8)`, `pq < 1000`. -/
theorem boxB : ((List.range 32).all fun p => (List.range 334).all fun q =>
    !(p % 8 == 3 && q % 8 == 3 && decide (p < q) && decide (p * q < 1000) && p.minFac == p &&
      q.minFac == q) || KN.pairsLt1000.contains (p, q)) = true := by
  decide +kernel
theorem mem_pairsLt1000 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3)
    (hpq : p < q) (h : p * q < 1000) : (p, q) ∈ KN.pairsLt1000 := by
  have h1 : p < 32 := by
    by_contra hc
    have : 32 * 32 ≤ p * q := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h2 : q < 334 := by
    by_contra hc
    have : 3 * 334 ≤ p * q := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hb := boxB
  simp only [List.all_eq_true, List.mem_range] at hb
  have := hb p h1 q h2
  simp [hp8, hq8, hpq, h, hp.minFac_eq, hq.minFac_eq] at this
  exact this

/-- **BSD (rank part) for `y² = x³ − (pq)²x` at every pair of primes `p < q ≡ 3 (mod 8)` with
`pq < 1000`.** -/
theorem BSD_Epq_small (p q : ℕ) (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3)
    (hq8 : q % 8 = 3) (hpq : p < q) (h : p * q < 1000) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (p * q)) ∧
      BSDAt W (BridgeBSDpRank.Ep (p * q)) :=
  BSD_Epq_lt1000 (mem_pairsLt1000 ((isPrime_iff _).1 hp) ((isPrime_iff _).1 hq) hp8 hq8 hpq h)

theorem BSD_E33 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (3 * 11)) ∧
    BSDAt W (BridgeBSDpRank.Ep (3 * 11)) :=
  BSD_Epq_lt1000 (by decide)

end TDLean.Audit.BridgeBSDnFinal

/-- info: 'TDLean.Audit.BridgeBSDnFinal.BSD_Epq_of_S' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnFinal.BSD_Epq_of_S

/-- info: 'TDLean.Audit.BridgeBSDnFinal.BSD_Epq_lt1000' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnFinal.BSD_Epq_lt1000

/-- info: 'TDLean.Audit.BridgeBSDnFinal.BSD_E33' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnFinal.BSD_E33

/-- info: 'TDLean.Audit.BridgeBSDnFinal.BSD_Epq_small' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnFinal.BSD_Epq_small
