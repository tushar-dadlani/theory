/-
  TDLean.Symbols.CoqCover41 -- unnamed results of `03-symbol-triangle/triadic_natural_numbers.v`
  and `triadic_rational_numbers.v`, definitions transcribed verbatim.

  `TNum = phase × ℕ` with phases `I, N, F` ("triadic naturals"); `TRat` pairs two of them.
  The results are evaluations of the definitions: PORTED (each is a one-line computation).
  Honest notes:
  * `successor_not_injective_globally` only says `tSucc` has a fixed point (`tOmega`); `tSucc`
    IS injective (`tSucc_injective`). The name overclaims.
  * `addition_not_cancellative` only exhibits `a + b = Ω` with `a, b ≠ Ω`; addition is indeed
    not cancellative (`tAdd_not_cancellative`: `(I,1) + (N,0) = (I,2) + (N,0)`).
  * `triadic_rational_numbers.v:329 triadic_has_omega_divisors` (Admitted) is FALSE: a product
    of two non-`F` numbers never has phase `F` (`triadic_has_omega_divisors_false`).
  * `classical_species_mul_closed` concludes its own hypothesis ("closure by assumption");
    `mirror_times_mirror_is_classical` only says both factors are mirrors. The true content
    (`rat_mul_phase` of two mirrors is `I`) is `mirror_mul_phase`.
  * `i_phase_has_inverse` is commutativity of `tMul` on `I`-phase numbers; `i_phase_dense`
    asserts phases of literals. Their names overclaim.
  * `rat_equiv` is not transitive (wave_synthesis_ladder.md), so it is no equivalence:
    `rat_equiv_not_trans`.

  Tier: L1.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace TDLean.Symbols.CoqCover41

/-! ## `triadic_natural_numbers.v` -/

namespace Nat3

/-- ORACLE: 03-symbol-triangle/triadic_natural_numbers.v : TVal, verbatim. -/
inductive TVal | I | N | F
  deriving DecidableEq, Repr

/-- ORACLE: triadic_natural_numbers.v : TNum, verbatim. -/
structure TNum where
  phase : TVal
  mag : ℕ
  deriving DecidableEq, Repr

open TVal

def tZero : TNum := ⟨I, 0⟩
def tOne : TNum := ⟨I, 1⟩
def tOmega : TNum := ⟨F, 0⟩
def tNeg : TNum := ⟨N, 0⟩

/-- ORACLE: triadic_natural_numbers.v : tSucc, verbatim. -/
def tSucc (n : TNum) : TNum :=
  match n.phase with
  | I => ⟨I, n.mag + 1⟩
  | N => ⟨N, n.mag + 1⟩
  | F => n

/-- ORACLE: triadic_natural_numbers.v : tAdd, verbatim. -/
def tAdd (a b : TNum) : TNum :=
  match a.phase, b.phase with
  | F, _ => tOmega
  | _, F => tOmega
  | I, N => tOmega
  | N, I => tOmega
  | I, I => ⟨I, a.mag + b.mag⟩
  | N, N => ⟨N, a.mag + b.mag⟩

/-- ORACLE: triadic_natural_numbers.v : phase_mul, verbatim. -/
def phaseMul : TVal → TVal → TVal
  | F, _ => F
  | _, F => F
  | I, I => I
  | N, N => I
  | I, N => N
  | N, I => N

/-- ORACLE: triadic_natural_numbers.v : tMul, verbatim. -/
def tMul (a b : TNum) : TNum :=
  match a.phase, b.phase with
  | F, _ => tOmega
  | _, F => tOmega
  | _, _ => ⟨phaseMul a.phase b.phase, a.mag * b.mag⟩

/-- ORACLE: triadic_natural_numbers.v : tLe, verbatim. -/
def tLe (a b : TNum) : Prop :=
  match a.phase, b.phase with
  | F, F => a.mag ≤ b.mag
  | _, F => True
  | F, _ => False
  | I, I => a.mag ≤ b.mag
  | N, N => a.mag ≤ b.mag
  | N, I => True
  | I, N => False

/-- ORACLE: 03-symbol-triangle/triadic_natural_numbers.v : omega_succ_fixed identity_succ_increases succ_not_always_distinct omega_add_absorb_l omega_add_absorb_r identity_plus_inverse identity_add_classical tzero_add_unit double_inverse_is_identity omega_mul_absorb tone_mul_unit tLe_refl rays_annihilate rays_meet_at_omega successor_not_injective_globally addition_not_cancellative
  Same statements, by evaluation. -/
theorem triadic_nat_facts :
    tSucc tOmega = tOmega ∧ (∀ n, (tSucc ⟨I, n⟩).mag = n + 1) ∧ (∃ n, tSucc n = n) ∧
    (∀ b, tAdd tOmega b = tOmega) ∧ (∀ a, tAdd a tOmega = tOmega) ∧
    (∀ m n, tAdd ⟨I, m⟩ ⟨N, n⟩ = tOmega) ∧ (∀ m n, tAdd ⟨I, m⟩ ⟨I, n⟩ = ⟨I, m + n⟩) ∧
    (∀ n, tAdd tZero ⟨I, n⟩ = ⟨I, n⟩) ∧ (∀ m n, (tMul ⟨N, m⟩ ⟨N, n⟩).phase = I) ∧
    (∀ b, tMul tOmega b = tOmega) ∧ (∀ n, tMul tOne ⟨I, n⟩ = ⟨I, n⟩) ∧ (∀ a, tLe a a) ∧
    tAdd tOne tNeg = tOmega ∧ (∃ a b, tAdd a b = tOmega ∧ a ≠ tOmega ∧ b ≠ tOmega) := by
  refine ⟨rfl, fun _ => rfl, ⟨tOmega, rfl⟩, fun _ => rfl, fun ⟨p, _⟩ => by cases p <;> rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun n => by simp [tAdd, tZero], fun _ _ => rfl, fun _ => rfl,
    fun n => by simp [tMul, tOne, phaseMul], fun ⟨p, _⟩ => by cases p <;> simp [tLe], rfl,
    ⟨tOne, tNeg, rfl, by decide, by decide⟩⟩

/-- ORACLE: 03-symbol-triangle/triadic_natural_numbers.v : triadic_phase_induction
  Case analysis on three constructors. -/
theorem triadic_phase_induction (P : TVal → Prop) (hI : P I) (hN : P N) (hF : P F) (v : TVal) :
    P v := by cases v <;> assumption

/-- ORACLE: 03-symbol-triangle/triadic_natural_numbers.v : triadic_num_induction
  Same statement: ordinary induction on each of the two rays. -/
theorem triadic_num_induction (P : TNum → Prop) (hZ : P tZero) (hNeg : P tNeg) (_ : P tOmega)
    (hI : ∀ n, P ⟨I, n⟩ → P ⟨I, n + 1⟩) (hN : ∀ n, P ⟨N, n⟩ → P ⟨N, n + 1⟩) :
    ∀ (n : ℕ) (v : TVal), v ≠ F → P ⟨v, n⟩ := by
  intro n v hv
  cases v with
  | I => induction n with
    | zero => exact hZ
    | succ n ih => exact hI n ih
  | N => induction n with
    | zero => exact hNeg
    | succ n ih => exact hN n ih
  | F => exact absurd rfl hv

/-- `successor_not_injective_globally` overclaims: `tSucc` is injective. -/
theorem tSucc_injective : Function.Injective tSucc := by
  rintro ⟨p, m⟩ ⟨q, n⟩ h
  cases p <;> cases q <;> simp_all [tSucc]

/-- Addition really is not cancellative: `(I,1) + (N,0) = (I,2) + (N,0)`. -/
theorem tAdd_not_cancellative : ∃ a a' b : TNum, tAdd a b = tAdd a' b ∧ a ≠ a' :=
  ⟨⟨I, 1⟩, ⟨I, 2⟩, tNeg, rfl, by decide⟩

end Nat3

/-! ## `triadic_rational_numbers.v` -/

namespace Rat3

open Nat3 (TVal TNum tZero tOne tOmega tNeg phaseMul tMul)
open Nat3.TVal

/-- ORACLE: 03-symbol-triangle/triadic_rational_numbers.v : tval_eq_dec
  Decidable equality of `TVal` (derived). -/
def tval_eq_dec : DecidableEq TVal := inferInstance

/-- ORACLE: triadic_rational_numbers.v : TRat, verbatim. -/
structure TRat where
  numer : TNum
  denom : TNum
  denom_nonzero : denom ≠ tZero

/-- ORACLE: triadic_rational_numbers.v : phase_inv (the identity), verbatim. -/
def phaseInv (p : TVal) : TVal := p

/-- ORACLE: triadic_rational_numbers.v : rat_phase, verbatim. -/
def ratPhase (r : TRat) : TVal := phaseMul r.numer.phase (phaseInv r.denom.phase)

/-- ORACLE: triadic_rational_numbers.v : rat_equiv, verbatim. -/
def RatEquiv (r s : TRat) : Prop :=
  (r.numer.phase = F ∧ s.numer.phase = F) ∨ (r.denom.phase = F ∧ s.denom.phase = F) ∨
    tMul r.numer s.denom = tMul s.numer r.denom

/-- ORACLE: triadic_rational_numbers.v : tAdd_num, verbatim (= `tAdd`). -/
def tAddNum : TNum → TNum → TNum := Nat3.tAdd

/-- ORACLE: triadic_rational_numbers.v : rat_mul_phase, verbatim. -/
def ratMulPhase (r s : TRat) : TVal :=
  phaseMul (phaseMul r.numer.phase s.numer.phase) (phaseInv (phaseMul r.denom.phase s.denom.phase))

/-- ORACLE: triadic_rational_numbers.v : RatSpecies, verbatim. -/
inductive RatSpecies | Classical | Mirror | Collapsed
  deriving DecidableEq

/-- ORACLE: triadic_rational_numbers.v : rat_species, verbatim. -/
def ratSpecies (r : TRat) : RatSpecies :=
  match r.numer.phase, r.denom.phase with
  | F, _ => .Collapsed
  | _, F => .Collapsed
  | I, I => .Classical
  | N, N => .Classical
  | I, N => .Mirror
  | N, I => .Mirror

/-- ORACLE: 03-symbol-triangle/triadic_rational_numbers.v : ii_phase nn_phase_is_I in_phase_is_N rat_equiv_refl rat_equiv_sym rat_add_denom_I_nonzero ni_times_ni_is_I omega_has_no_inverse i_phase_has_inverse i_phase_dense additive_annihilation classical_species_mul_closed mirror_times_mirror_is_classical
  Same statements (each a one-line evaluation; several names overclaim, see the header). -/
theorem triadic_rat_facts :
    (∀ m n (h : (⟨I, n⟩ : TNum) ≠ tZero), ratPhase ⟨⟨I, m⟩, ⟨I, n⟩, h⟩ = I) ∧
    (∀ m n (h : (⟨N, n⟩ : TNum) ≠ tZero), ratPhase ⟨⟨N, m⟩, ⟨N, n⟩, h⟩ = I) ∧
    (∀ m n (h : (⟨N, n⟩ : TNum) ≠ tZero), ratPhase ⟨⟨I, m⟩, ⟨N, n⟩, h⟩ = N) ∧
    (∀ r, RatEquiv r r) ∧ (∀ r s, RatEquiv r s → RatEquiv s r) ∧
    (∀ m n, m ≠ 0 → n ≠ 0 → tMul ⟨I, m⟩ ⟨I, n⟩ ≠ tZero) ∧
    (∀ m1 n1 m2 n2 (h1 : (⟨I, n1⟩ : TNum) ≠ tZero) (h2 : (⟨I, n2⟩ : TNum) ≠ tZero),
      ratMulPhase ⟨⟨N, m1⟩, ⟨I, n1⟩, h1⟩ ⟨⟨N, m2⟩, ⟨I, n2⟩, h2⟩ = I) ∧
    (∀ r : TRat, r.numer.phase = F → ∀ s : TRat, (tMul r.numer s.numer).phase = F) ∧
    (∀ m n, m ≠ 0 → n ≠ 0 → tMul ⟨I, m⟩ ⟨I, n⟩ = tMul ⟨I, n⟩ ⟨I, m⟩) ∧
    (∀ m1 n1 m2 n2 : ℕ, n1 ≠ 0 → n2 ≠ 0 → ∃ mid_m mid_n : ℕ, mid_n ≠ 0 ∧
      (⟨I, mid_m⟩ : TNum).phase = I ∧ (⟨I, mid_n⟩ : TNum).phase = I) ∧
    (∀ m n, tAddNum ⟨I, m⟩ ⟨N, n⟩ = tOmega) ∧
    (∀ r s : TRat, ratSpecies r = .Classical → ratSpecies s = .Classical →
      ratSpecies r = .Classical) ∧
    (∀ m1 n1 m2 n2 (h1 : (⟨N, n1⟩ : TNum) ≠ tZero) (h2 : (⟨N, n2⟩ : TNum) ≠ tZero),
      ratSpecies ⟨⟨I, m1⟩, ⟨N, n1⟩, h1⟩ = .Mirror ∧ ratSpecies ⟨⟨I, m2⟩, ⟨N, n2⟩, h2⟩ = .Mirror) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => Or.inr (Or.inr rfl),
    fun r s h => ?_, fun m n hm hn h => ?_, fun _ _ _ _ _ _ => rfl,
    fun r hr s => ?_, fun m n _ _ => by simp [tMul, Nat.mul_comm],
    fun m1 n1 m2 n2 h1 h2 => ⟨m1 * n2 + m2 * n1, 2 * n1 * n2,
      Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) h1) h2, rfl, rfl⟩,
    fun _ _ => rfl, fun _ _ h _ => h, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  · rcases h with h | h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inr h.symm)
  · simp only [tMul, phaseMul, tZero, TNum.mk.injEq, true_and] at h
    exact (Nat.mul_eq_zero.1 h).elim hm hn
  · obtain ⟨⟨p, m⟩, d, hd⟩ := r
    simp only at hr
    subst hr
    rfl

/-- ORACLE: 03-symbol-triangle/triadic_rational_numbers.v : triadic_has_omega_divisors
  (Admitted) is FALSE: if neither factor has phase `F`, neither does the product. -/
theorem triadic_has_omega_divisors_false :
    ¬ ∃ a b : TNum, a.phase ≠ F ∧ b.phase ≠ F ∧ (tMul a b).phase = F := by
  rintro ⟨⟨p, m⟩, ⟨q, n⟩, hp, hq, h⟩
  cases p <;> cases q <;> simp_all [tMul, phaseMul]

/-- What `mirror_times_mirror_is_classical` names: the product of two mirrors has phase `I`. -/
theorem mirror_mul_phase (m1 n1 m2 n2 : ℕ) (h1 : (⟨N, n1⟩ : TNum) ≠ tZero)
    (h2 : (⟨N, n2⟩ : TNum) ≠ tZero) :
    ratMulPhase ⟨⟨I, m1⟩, ⟨N, n1⟩, h1⟩ ⟨⟨I, m2⟩, ⟨N, n2⟩, h2⟩ = I := rfl

/-- `rat_equiv` is not transitive: `(I,1)/(I,1) ~ (N,0)/(N,0) ~ (I,2)/(I,1)` but
  `(I,1)/(I,1) ≁ (I,2)/(I,1)`. -/
theorem rat_equiv_not_trans :
    ∃ r s t : TRat, RatEquiv r s ∧ RatEquiv s t ∧ ¬ RatEquiv r t := by
  refine ⟨⟨⟨I, 1⟩, ⟨I, 1⟩, by decide⟩, ⟨⟨N, 0⟩, ⟨N, 0⟩, by decide⟩, ⟨⟨I, 2⟩, ⟨I, 1⟩, by decide⟩,
    ?_, ?_, ?_⟩ <;> simp [RatEquiv, tMul, phaseMul]

end Rat3

end TDLean.Symbols.CoqCover41
