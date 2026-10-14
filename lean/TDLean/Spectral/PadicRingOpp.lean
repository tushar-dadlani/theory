/-
  TDLean.Spectral.PadicRingOpp

  ORACLE: spectral-theory/PadicRingOpp.v

  WHAT IS PROVED. On `PadicIntegers.Zp p` (coherent residue sequences, `a n = a (n+1) % p^n`),
  the levelwise negation `ropp a n = (p^n - a n) % p^n` (truncated `ℕ` subtraction) is
  coherent (`neg_coh`, `redcoh_opp`), giving `Zopp : Zp p → Zp p`, and `Zopp X + X = 0`
  (`Zadd_opp_l`). All 3 Rocq results are ported, for `2 ≤ p` as in Rocq.

  MATHLIB IDENTIFICATIONS.
  * `Zopp X = -X` in the `CommRing` that `PadicIntegers` transports onto `Zp p`
    (`Zopp_eq_neg`), so Rocq's negation is the ring negation.
  * For `p` prime, `zpEquivPadicInt (Zopp X) = -zpEquivPadicInt X` in `ℤ_[p]`
    (`zpEquivPadicInt_Zopp`).

  FINDINGS. All true as stated. The ring structure claimed in the trailer (semiring laws +
  `Zadd_opp_l`) was already established in Lean by `PadicIntegers.instCommRing`;
  `PadicRing.Zp_neg_exists` gave existence of negatives, and this file gives Rocq's explicit
  formula for them. `neg_coh` needs only `0 < p` (coherence gives `a n < p^n`); `2 ≤ p` is
  kept to match Rocq. Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`
  or fewer.
-/
import TDLean.Spectral.PadicRing

namespace TDLean.Spectral.PadicRingOpp

open TDLean.Spectral.PadicIntegers TDLean.Spectral.PadicRing

variable (p : ℕ)

/-- ORACLE: spectral-theory/PadicRingOpp.v : neg_coh.
    The negation is coherent across levels despite truncated subtraction. -/
theorem neg_coh (Hp : 2 ≤ p) (a : ℕ → ℕ) (Ha : redcoh p a) (n : ℕ) :
    (p ^ n - a n) % p ^ n = (p ^ (n + 1) - a (n + 1)) % p ^ n := by
  have hP : 0 < p ^ n := pow_pos (by omega) n
  have hlt : a n < p ^ n := PadicRing.redcoh_lt Hp Ha n
  have hltS : a (n + 1) < p ^ (n + 1) := PadicRing.redcoh_lt Hp Ha (n + 1)
  have hdm : p ^ n * (a (n + 1) / p ^ n) + a n = a (n + 1) := by
    rw [Ha n]; exact Nat.div_add_mod _ _
  rw [pow_succ] at hltS ⊢
  generalize p ^ n = P at *
  generalize a (n + 1) / P = k at *
  generalize a (n + 1) = b at *
  generalize a n = c at *
  have hk : k < p := Nat.lt_of_mul_lt_mul_left (a := P) (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, p = k + 1 + j := ⟨p - k - 1, by omega⟩
  have e1 : P * (k + 1 + j) = P * k + P + j * P := by ring
  rw [e1] at hltS ⊢
  have e2 : P * k + P + j * P - b = (P - c) + j * P := by
    generalize P * k = A at *
    generalize j * P = B at *
    omega
  rw [e2, Nat.add_mul_mod_self_right]

/-- Rocq `ropp`: levelwise negation `(p^n - a n) mod p^n`. -/
def ropp (a : ℕ → ℕ) : ℕ → ℕ := fun n => (p ^ n - a n) % p ^ n

/-- ORACLE: spectral-theory/PadicRingOpp.v : redcoh_opp. -/
theorem redcoh_opp (Hp : 2 ≤ p) (a : ℕ → ℕ) (Ha : redcoh p a) : redcoh p (ropp p a) := by
  intro n
  simp only [ropp]
  rw [nested_mod]
  exact neg_coh p Hp a Ha n

/-- Rocq `Zopp`. -/
def Zopp (Hp : 2 ≤ p) (X : Zp p) : Zp p := ⟨ropp p (digits X), redcoh_opp p Hp _ X.2⟩

/-- ORACLE: spectral-theory/PadicRingOpp.v : Zadd_opp_l. `(-X) + X = 0`. -/
theorem Zadd_opp_l (Hp : 2 ≤ p) (X : Zp p) : Zeq (Zadd (Zopp p Hp X) X) (Zzero p) := by
  intro n
  rw [digits_add, digits_zero]
  change ((p ^ n - digits X n) % p ^ n + digits X n) % p ^ n = 0
  have hlt : digits X n < p ^ n := PadicRing.redcoh_lt Hp X.2 n
  rw [Nat.mod_add_mod, Nat.sub_add_cancel hlt.le, Nat.mod_self]

/-- `Zopp` is the negation of the `CommRing` transported onto `Zp p`. -/
theorem Zopp_eq_neg (Hp : 2 ≤ p) (X : Zp p) :
    haveI : NeZero p := ⟨by omega⟩
    Zopp p Hp X = -X := by
  haveI : NeZero p := ⟨by omega⟩
  have h : Zadd (Zopp p Hp X) X = Zzero p := Zeq_iff_eq.mp (Zadd_opp_l p Hp X)
  rw [← add_eq_Zadd, ← zero_eq_Zzero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Under `Zp p ≃+* ℤ_[p]` (`p` prime), Rocq's `Zopp` is negation in `ℤ_[p]`. -/
theorem zpEquivPadicInt_Zopp [Fact p.Prime] (Hp : 2 ≤ p) (X : Zp p) :
    zpEquivPadicInt p (Zopp p Hp X) = -zpEquivPadicInt p X := by
  rw [Zopp_eq_neg, map_neg]

end TDLean.Spectral.PadicRingOpp
