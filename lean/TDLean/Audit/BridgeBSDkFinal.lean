/-
  TDLean.Audit.BridgeBSDkFinal -- **BSD (rank part) for Iskra's `E_n : y² = x³ − n²x`** (classical).

  `n = p₁⋯p_k`, `pᵢ ≡ 3 (mod 8)` primes with `(p_j/p_i) = −1` for `j < i` (Iskra 1996, `CF.Iskra`).
  * **`BSD_Ek_of_S`**: `Iskra ps`, `ps ≠ []`, Birch's sum `S_n ≠ 0` ⟹
    `∃ W, IsMinimalModel W (Ep n) ∧ BSDAt W (Ep n)`. Rank `0` from the choice-free descent
    (`CF.curve_pointsK`), the `L`-function and Birch's formula unconditionally (`MCx.L_Wk_cf`,
    `MCx.LamK_one_apart`).
  * **`BSD_Ek_triple_lt10000`**: unconditionally for every Iskra triple `[p, q, r]` with `pqr < 10000`
    (completeness of the list `MCx.triplesLt10000` kernel-checked, `mem_triplesLt10000`; `S_n ≠ 0` by the
    kernel evaluation `MCx.SK_ne_lt10000`).

  A uniform `S_n ≠ 0` is open here: numerically `S_n = 2^{2k}·(odd)` (`k = 3`: `64i`, `576i`; `k = 4`:
  `256·{1, 9, 25}`), but no termwise congruence for `κ` reaches that 2-adic depth.
-/
import TDLean.Audit.BridgeBSDkL
import TDLean.Millennium.BSDkBirchSum4
import Mathlib.Tactic.NormNum.Prime

namespace TDLean.Audit.BridgeBSDkFinal

open TDLean.Constructive TDLean.Millennium.BSD
open TDLean.Factor.EuclidLoop (IsPrime isPrime_iff)

/-- **BSD (rank part) for Iskra's `y² = x³ − n²x`, given Birch's sum `S_n ≠ 0`.** -/
theorem BSD_Ek_of_S (ps : List ℕ) (hI : CF.Iskra ps) (hne : ps ≠ []) (hS : MCx.SK ps ≠ (0, 0)) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep ps.prod) ∧
      BSDAt W (BridgeBSDpRank.Ep ps.prod) :=
  BridgeBSDkL.BSD_Ek_of_apart hI hne
    (MCx.LamK_one_apart hI.1 (CF.nodup_of_iskra hI) hne hS)

/-! ## Iskra triples below `10000` -/

theorem boxP3 : ((List.range 1112).all fun x =>
    !(x % 8 == 3 && x.minFac == x) || MCx.P3lt1112.contains x) = true := by
  decide +kernel

theorem mem_P3 {x : ℕ} (hx : x.Prime) (h8 : x % 8 = 3) (h : x < 1112) : x ∈ MCx.P3lt1112 := by
  have hb := boxP3
  simp only [List.all_eq_true, List.mem_range] at hb
  have := hb x h
  simp [h8, hx.minFac_eq] at this
  exact this

theorem boxT : (MCx.P3lt1112.all fun p => MCx.P3lt1112.all fun q => MCx.P3lt1112.all fun r =>
    !(decide (p * q * r < 10000) && K41.leg p q == -1 && K41.leg p r == -1 && K41.leg q r == -1) ||
      MCx.triplesLt10000.contains [p, q, r]) = true := by
  decide +kernel

theorem leg41_eq {a b : ℕ} (hb : IsPrime b) (h3 : 3 ≤ b) : K41.leg a b = CF.leg b (a : ℤ) := by
  rw [MCx.legK_chiN, Cx.chiP_legP hb h3, Cx.natmod_castP, ← CF.leg_periodic]

/-- **`MCx.triplesLt10000` lists every Iskra triple with `pqr < 10000`.** -/
theorem mem_triplesLt10000 {p q r : ℕ} (hI : CF.Iskra [p, q, r]) (h : p * q * r < 10000) :
    [p, q, r] ∈ MCx.triplesLt10000 := by
  have hp := hI.1 p (by simp)
  have hq := hI.1 q (by simp)
  have hr := hI.1 r (by simp)
  have hpw := List.pairwise_cons.mp hI.2
  have hqw := List.pairwise_cons.mp hpw.2
  have lqp : CF.leg q (p : ℤ) = -1 := hpw.1 q (by simp)
  have lrp : CF.leg r (p : ℤ) = -1 := hpw.1 r (by simp)
  have lrq : CF.leg r (q : ℤ) = -1 := hqw.1 r (by simp)
  have p3 : 3 ≤ p := by have := hp.2; omega
  have q3 : 3 ≤ q := by have := hq.2; omega
  have r3 : 3 ≤ r := by have := hr.2; omega
  have hpl : p < 1112 := by
    have : p * 3 * 3 ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) q3) r3
    omega
  have hql : q < 1112 := by
    have : 3 * q * 3 ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul p3 (le_refl _)) r3
    omega
  have hrl : r < 1112 := by
    have : 3 * 3 * r ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul p3 q3) (le_refl _)
    omega
  have mp := mem_P3 ((isPrime_iff _).1 hp.1) hp.2 hpl
  have mq := mem_P3 ((isPrime_iff _).1 hq.1) hq.2 hql
  have mr := mem_P3 ((isPrime_iff _).1 hr.1) hr.2 hrl
  have hb := boxT
  simp only [List.all_eq_true] at hb
  have := hb p mp q mq r mr
  rw [leg41_eq hq.1 q3, leg41_eq hr.1 r3, leg41_eq hr.1 r3, lqp, lrp, lrq] at this
  simp [h] at this
  exact this

/-- **BSD (rank part, the Clay statement) for `y² = x³ − (pqr)²x` at every Iskra triple** — primes
`p, q, r ≡ 3 (mod 8)` with `(p/q) = (p/r) = (q/r) = −1` — **with `pqr < 10000`** (17 triples). -/
theorem BSD_Ek_triple_lt10000 {p q r : ℕ} (hI : CF.Iskra [p, q, r]) (h : p * q * r < 10000) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (p * q * r)) ∧
      BSDAt W (BridgeBSDpRank.Ep (p * q * r)) := by
  have e : ([p, q, r] : List ℕ).prod = p * q * r := by simp [List.prod_cons]; ring
  rw [← e]
  exact BSD_Ek_of_S [p, q, r] hI (by simp) (MCx.SK_ne_lt10000 _ (mem_triplesLt10000 hI h))

/-- Sanity instance: `1947 = 11 · 59 · 3` (`(11/59) = (11/3) = (59/3) = −1`). -/
theorem BSD_E1947 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BridgeBSDpRank.Ep (11 * 59 * 3)) ∧
    BSDAt W (BridgeBSDpRank.Ep (11 * 59 * 3)) := by
  refine BSD_Ek_triple_lt10000 ⟨?_, ?_⟩ (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨(isPrime_iff _).2 (by norm_num), rfl⟩
    · exact ⟨(isPrime_iff _).2 (by norm_num), rfl⟩
    · exact ⟨(isPrime_iff _).2 (by norm_num), rfl⟩
  · have l1 : CF.leg 59 ((11 : ℕ) : ℤ) = -1 := by
      rw [← leg41_eq ((isPrime_iff _).2 (by norm_num)) (by norm_num)]; decide
    have l2 : CF.leg 3 ((11 : ℕ) : ℤ) = -1 := by
      rw [← leg41_eq ((isPrime_iff _).2 (by norm_num)) (by norm_num)]; decide
    have l3 : CF.leg 3 ((59 : ℕ) : ℤ) = -1 := by
      rw [← leg41_eq ((isPrime_iff _).2 (by norm_num)) (by norm_num)]; decide
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨fun b hb => ?_,
      List.pairwise_singleton _ _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact l1
      · exact l2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      exact l3

end TDLean.Audit.BridgeBSDkFinal

/-- info: 'TDLean.Audit.BridgeBSDkFinal.BSD_Ek_of_S' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDkFinal.BSD_Ek_of_S

/-- info: 'TDLean.Audit.BridgeBSDkFinal.BSD_Ek_triple_lt10000' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDkFinal.BSD_Ek_triple_lt10000

/-- info: 'TDLean.Audit.BridgeBSDkFinal.BSD_E1947' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDkFinal.BSD_E1947
