import TDLean.Audit.BSDCM
import TDLean.Millennium.BSD32
import TDLean.Audit.BridgeBSDpFinal
import TDLean.Audit.BridgeBSDp1Family
import TDLean.Audit.BridgeBSD800Final
import TDLean.Audit.BridgeBSD41Final
import TDLean.Audit.BridgeBSDp5E13
import TDLean.Audit.BridgeBSDp5E29
import TDLean.Audit.BridgeBSDp5E37
import TDLean.Audit.BridgeBSDp5E53
import TDLean.Audit.BridgeBSDp5E61
import TDLean.Audit.BridgeBSDp5E101
import TDLean.Audit.BridgeBSDp5E109
import TDLean.Audit.BridgeBSDp5E149
import TDLean.Audit.BridgeBSDp5E157
import TDLean.Audit.BridgeBSDp5E173
import TDLean.Audit.BridgeBSDp5E181
import TDLean.Audit.BridgeBSDp5E197
import TDLean.Audit.BridgeBSDp5E229
import TDLean.Audit.BridgeBSDp5E269
import TDLean.Audit.BridgeBSDp5E277
import TDLean.Audit.BridgeBSDp5E293
import TDLean.Audit.BridgeBSDp5E317
import TDLean.Audit.BridgeBSDp5E349
import TDLean.Audit.BridgeBSDp5E373
import TDLean.Audit.BridgeBSDp5E389
import TDLean.Audit.BridgeBSDp5E397
import TDLean.Audit.BridgeBSDp5E421
import TDLean.Audit.BridgeBSDp5E461
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Ledger: which BSD hypotheses the proved curves discharge (classical)

`BSDHyp` splits the Clay statement exactly: for `E/ℚ` elliptic,
`(∃ W, IsMinimalModel W E ∧ BSDAt W E) ↔ ContinuationHyp E ∧ BSDRankHyp E`. Each entry below turns
an existing BSD theorem into both hypotheses for its curves. All curves here are
`E_n : y² = x³ − n²x` (quadratic twists of `y² = x³ − x` = 32a2), so all have `j = 1728` and are
CM by `ℤ[i]` (`BSDCM`).

| curves `E_p`                    | ledger theorem | source theorem                     | rank |
|---------------------------------|----------------|------------------------------------|------|
| `y² = x³ − x`                   | `ledger_E32`   | `BSD32.BSD_E32`                    | 0    |
| prime `p ≡ 3 (8)`, all          | `ledger_p3`    | `BridgeBSDpFinal.BSD_Ep`           | 0    |
| prime `p ≡ 1 (8)`, `p ≠ x²+32y²` | `ledger_p1`   | `BridgeBSDp1Family.BSD_Ep1_family` | 0    |
| prime `p ≡ 5 (8)`, `p < 500`    | `ledger_p5`    | `BSD_E800`, `BSD_E13` … `BSD_E461` | 1    |
| `p = 41` (`41 = 3² + 32·1²`)    | `ledger_E41`   | `BridgeBSD41.BSD_E41`              | 2    |

`ledger_p5_complete`: the 24-element list `p5Below500` is exactly the primes `p ≡ 5 (mod 8)`
below `500` (`p = 5` is `E800`, `y² = x³ − 25x`). `ledger_nonvacuous`: the two hypotheses hold
simultaneously for infinitely many elliptic curves (the `p ≡ 3 (mod 8)` family, via Dirichlet), so
neither is vacuous.

**Twists of `j = 1728`.** Every curve over `ℚ` with `j = 1728` is `y² = x³ + Dx` (`D` mod 4th
powers). Covered: `D = −p²` for the families above. Not covered: `p ≡ 7 (mod 8)` (root number
`−1`, rank `≥ 1`: needs a rational point and an `L′(1)` certificate, as done for `p ≡ 5` below
500, or a uniform argument); `p ≡ 5 (mod 8)` above 500; `p ≡ 1 (mod 8)` with `p = x² + 32y²` other
than 41; composite `n` (the `pq`, `2p`, `2pq` and Iskra families are proved in `BridgeBSDnBirch`,
`BridgeBSDeFinal`, `BridgeBSDkFinal` but not entered here); quartic twists `D ≠ −n²`.

**What remains.**
* `ContinuationHyp E` for general `E`: modularity (Wiles, Breuil–Conrad–Diamond–Taylor), i.e.
  `L(E,s)` is the Mellin transform of a weight-2 newform. Here it is proved only through the
  theta series / Hecke character of `ℚ(i)` (the twists of 32a2).
* `ContinuationHypCM` for the other 12 CM `j`-invariants: Hecke `L`-functions of Grössencharaktere
  of the other 12 class-number-one orders (`ℚ(√−3)`, `ℚ(√−2)`, `ℚ(√−7)`, …, `ℚ(√−163)`, including
  the non-maximal orders of conductor 2 and 3).
* `BSDRankHyp`: open in general; known for analytic rank `≤ 1` (Gross–Zagier–Kolyvagin), which is
  not formalised here; each entry above proves it directly (descent for the rank, explicit
  `L`-value or `L′`-value certificates for the order).
-/

namespace TDLean.Audit.BSDLedger

open TDLean.Millennium.BSD TDLean.Audit.BSDHyp TDLean.Audit.BSDCM
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

/-- From a BSD theorem at an elliptic curve to both hypotheses. -/
theorem hyps_of_bsd (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W E ∧ BSDAt W E) :
    ContinuationHyp E ∧ BSDRankHyp E :=
  (bsdAt_iff_hyps E).1 h

theorem hyps_of_bsd_Ep {p : ℕ} (hp : p ≠ 0)
    (h : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧ BSDAt W (Ep p)) :
    ContinuationHyp (Ep p) ∧ BSDRankHyp (Ep p) :=
  haveI := Ep_isElliptic hp
  hyps_of_bsd (Ep p) h

/-- **`y² = x³ − x`** discharges both hypotheses. -/
theorem ledger_E32 : ContinuationHyp E32 ∧ BSDRankHyp E32 := hyps_of_bsd E32 BSD_E32

/-- **Every prime `p ≡ 3 (mod 8)`** discharges both hypotheses. -/
theorem ledger_p3 : ∀ p : ℕ, IsPrime p → p % 8 = 3 →
    ContinuationHyp (Ep p) ∧ BSDRankHyp (Ep p) := fun p hp h8 =>
  hyps_of_bsd_Ep (by omega) (TDLean.Audit.BridgeBSDpFinal.BSD_Ep p hp h8)

/-- **Every prime `p ≡ 1 (mod 8)` that is not `x² + 32y²`** discharges both hypotheses. -/
theorem ledger_p1 : ∀ p : ℕ, IsPrime p → p % 8 = 1 → (∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) →
    ContinuationHyp (Ep p) ∧ BSDRankHyp (Ep p) := fun p hp h8 hne =>
  hyps_of_bsd_Ep (by omega) (TDLean.Audit.BridgeBSDp1Family.BSD_Ep1_family p hp h8 hne)

theorem E800_eq : E800 = Ep 5 := by
  simp only [E800, Ep]; norm_num

theorem E41_eq : E41 = Ep 41 := by
  simp only [E41, Ep]; norm_num

/-- **`p = 41`** (rank 2; `41 = 3² + 32`, outside `ledger_p1`) discharges both hypotheses. -/
theorem ledger_E41 : ContinuationHyp (Ep 41) ∧ BSDRankHyp (Ep 41) :=
  hyps_of_bsd_Ep (by norm_num) (E41_eq ▸ TDLean.Audit.BridgeBSD41.BSD_E41)

/-- The 24 primes `p ≡ 5 (mod 8)` below 500. -/
def p5Below500 : List ℕ :=
  [5, 13, 29, 37, 53, 61, 101, 109, 149, 157, 173, 181, 197, 229, 269, 277, 293, 317, 349, 373,
    389, 397, 421, 461]

theorem p5Below500_length : p5Below500.length = 24 := rfl

/-- The list is complete: every prime `p ≡ 5 (mod 8)` below 500 is in it. -/
theorem ledger_p5_complete : ∀ p : ℕ, p < 500 → IsPrime p → p % 8 = 5 → p ∈ p5Below500 := by
  intro p hlt hp h8
  have hP : p.Prime := Nat.prime_def.mpr hp
  interval_cases p <;> first | omega | (simp [p5Below500]; done) | (exfalso; norm_num at hP)

/-- **The 24 primes `p ≡ 5 (mod 8)` below 500** (rank 1) discharge both hypotheses. -/
theorem ledger_p5 : ∀ p ∈ p5Below500, ContinuationHyp (Ep p) ∧ BSDRankHyp (Ep p) := by
  intro p hp
  have h0 : p ≠ 0 := by
    intro h; subst h; simp [p5Below500] at hp
  refine hyps_of_bsd_Ep h0 ?_
  simp only [p5Below500, List.mem_cons, List.not_mem_nil, or_false] at hp
  open TDLean.Audit.BridgeBSDp5 in
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E800_eq ▸ TDLean.Audit.BridgeBSD800.BSD_E800
  · exact BSD_E13
  · exact BSD_E29
  · exact BSD_E37
  · exact BSD_E53
  · exact BSD_E61
  · exact BSD_E101
  · exact BSD_E109
  · exact BSD_E149
  · exact BSD_E157
  · exact BSD_E173
  · exact BSD_E181
  · exact BSD_E197
  · exact BSD_E229
  · exact BSD_E269
  · exact BSD_E277
  · exact BSD_E293
  · exact BSD_E317
  · exact BSD_E349
  · exact BSD_E373
  · exact BSD_E389
  · exact BSD_E397
  · exact BSD_E421
  · exact BSD_E461

/-- **Every prime `p ≡ 5 (mod 8)` below 500** discharges both hypotheses. -/
theorem ledger_p5_lt500 : ∀ p : ℕ, IsPrime p → p % 8 = 5 → p < 500 →
    ContinuationHyp (Ep p) ∧ BSDRankHyp (Ep p) := fun p hp h8 hlt =>
  ledger_p5 p (ledger_p5_complete p hlt hp h8)

/-- All ledger curves are CM (`j = 1728`). -/
theorem ledger_CM {p : ℕ} (hp : p ≠ 0) : haveI := Ep_isElliptic hp; IsCMoverQ (Ep p) := Ep_CM hp

/-- **Non-vacuity**: for every `N` there is a prime `p ≥ N` with `E_p` elliptic, CM, and satisfying
both hypotheses. -/
theorem ledger_nonvacuous (N : ℕ) : ∃ p : ℕ, N ≤ p ∧ ∃ _ : (Ep p).IsElliptic,
    IsCMoverQ (Ep p) ∧ ContinuationHyp (Ep p) ∧ BSDRankHyp (Ep p) := by
  obtain ⟨p, hNp, hp, h8⟩ := Nat.forall_exists_prime_gt_and_modEq N (q := 8) (a := 3)
    (by norm_num) (by norm_num)
  have hp' : IsPrime p := Nat.prime_def.mp hp
  have h0 : p ≠ 0 := hp.ne_zero
  have h83 : p % 8 = 3 := h8
  exact ⟨p, le_of_lt hNp, Ep_isElliptic h0, Ep_CM h0, ledger_p3 p hp' h83⟩

end TDLean.Audit.BSDLedger

/-- info: 'TDLean.Audit.BSDLedger.ledger_E32' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDLedger.ledger_E32

/-- info: 'TDLean.Audit.BSDLedger.ledger_p3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDLedger.ledger_p3

/-- info: 'TDLean.Audit.BSDLedger.ledger_p1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDLedger.ledger_p1

/-- info: 'TDLean.Audit.BSDLedger.ledger_E41' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDLedger.ledger_E41

/-- info: 'TDLean.Audit.BSDLedger.ledger_p5' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDLedger.ledger_p5

/-- info: 'TDLean.Audit.BSDLedger.ledger_p5_lt500' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDLedger.ledger_p5_lt500

/-- info: 'TDLean.Audit.BSDLedger.ledger_nonvacuous' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDLedger.ledger_nonvacuous
