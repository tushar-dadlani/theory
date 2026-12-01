/-
  TDLean.Audit.BridgeBSDnBirch -- **BSD (rank part) for `E_{pq} : y² = x³ − (pq)²x` from Birch's formula**,
  conditional on the theta transformation `ThetaFEPQ` only (classical).

  `MCx.LamPQ_one_apart` (`Millennium/BSDnBirch2`, choice-free) turns `S_{pq} ≠ 0` into `Apart0 (Λ_{pq}(1))`
  given `ThetaFEPQ`; combined with `BridgeBSDnL.BSD_Epq_of_theta`:

  * **`BSD_Epq_of_theta_SN`**: for distinct primes `p, q ≡ 3 (mod 8)`,
    `ThetaFEPQ p q → S_{pq} ≠ 0 → ∃ W, IsMinimalModel W (Ep (p*q)) ∧ BSDAt W (Ep (p*q))`;
  * **`BSD_Epq_lt1000_of_theta`**: the same for every pair `p < q`, `p ≡ q ≡ 3 (mod 8)`, `pq < 1000`
    (`KN.pairsLt1000`, 23 pairs), with `S_{pq} ≠ 0` discharged by the kernel check `KN.SN_ne_lt1000`.

  What remains for an unconditional statement: `ThetaFEPQ` (the lattice Poisson identity mod `4pq`).

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDnL
import TDLean.Millennium.BSDnBirch2
import Mathlib.Tactic.NormNum.Prime

namespace TDLean.Audit.BridgeBSDnBirch

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Factor.EuclidLoop (IsPrime isPrime_iff)

/-- **BSD (rank part) for `y² = x³ − (pq)²x`** given the theta transformation and Birch's sum `S_{pq} ≠ 0`. -/
theorem BSD_Epq_of_theta_SN (p q : ℕ) (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3)
    (hq8 : q % 8 = 3) (hpq : p ≠ q) (hΘ : MCx.ThetaFEPQ p q (by omega)) (hS : KN.SN p q ≠ (0, 0)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (p * q)) ∧
      BSDAt W (BridgeBSDpRank.Ep (p * q)) :=
  BridgeBSDnL.BSD_Epq_of_theta p q hp hq hp8 hq8 hpq hΘ
    (MCx.LamPQ_one_apart hp hq (by omega) (by omega) hpq hΘ hS)

/-- The listed pairs are distinct primes `≡ 3 (mod 8)`. -/
theorem pairsLt1000_facts : ∀ x ∈ KN.pairsLt1000,
    Nat.Prime x.1 ∧ Nat.Prime x.2 ∧ x.1 % 8 = 3 ∧ x.2 % 8 = 3 ∧ x.1 ≠ x.2 := by
  simp only [KN.pairsLt1000, List.forall_mem_cons]
  norm_num

/-- **BSD (rank part) for `y² = x³ − (pq)²x` for every pair `p < q`, `p ≡ q ≡ 3 (mod 8)`, `pq < 1000`**,
conditional only on the theta transformation `ThetaFEPQ`. -/
theorem BSD_Epq_lt1000_of_theta {p q : ℕ} (h : (p, q) ∈ KN.pairsLt1000)
    (hΘ : ∀ h3 : 3 ≤ p, MCx.ThetaFEPQ p q h3) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (p * q)) ∧
      BSDAt W (BridgeBSDpRank.Ep (p * q)) := by
  obtain ⟨hp, hq, hp8, hq8, hpq⟩ := pairsLt1000_facts _ h
  exact BSD_Epq_of_theta_SN p q ((isPrime_iff _).2 hp) ((isPrime_iff _).2 hq) hp8 hq8 hpq (hΘ _)
    (KN.SN_ne_lt1000 h)

end TDLean.Audit.BridgeBSDnBirch


/-- info: 'TDLean.Audit.BridgeBSDnBirch.BSD_Epq_of_theta_SN' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnBirch.BSD_Epq_of_theta_SN

/-- info: 'TDLean.Audit.BridgeBSDnBirch.BSD_Epq_lt1000_of_theta' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnBirch.BSD_Epq_lt1000_of_theta
