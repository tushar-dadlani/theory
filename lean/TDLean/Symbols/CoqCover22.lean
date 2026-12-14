/-
  TDLean.Symbols.CoqCover22 -- the unnamed results of `03-symbol-triangle/TriadicInteraction.v`.

  The file's `phase_mul` is a commutative table on three phases `{I, N, F}` with identity
  `I`, `N·N = F`, `F·F = I`, `N·F = F`. It is **not associative**
  (`Refutations.phase_mul_not_assoc`), so the file's talk of "order four" and a "rotation
  group" has no group behind it: `phn_order_four` is the table value
  `((N·N)·(N·N))·I = I`, nothing more. All finite facts are re-checked by `decide` on a
  verbatim copy of the table (verdict TABLE). The facts about `TNum = phase × ℕ` and the
  three `ℤ` lemmas (`2ab` is even, `2ab ≠ 1`) are ported (verdict PORTED; each is a
  one-line consequence of the table or of parity).

  `quadrant_is_closed_under_mul` (`∃ r, phase_mul p q = r`) is the totality of a function:
  vacuous, but true, so it sits in the table batch.

  Tier: L1 or fewer (guards in `TDLean/Audit/SymbolsCover22.lean`).
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Symbols.CoqCover22

/-- ORACLE (definition): 03-symbol-triangle/TriadicInteraction.v : TPhase -/
inductive TPhase | PhI | PhN | PhF
  deriving DecidableEq, Fintype, Repr
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum TPhase :=
  ⟨TPhase.enumList, fun x => List.mem_of_getElem? (TPhase.enumList_getElem?_ctorIdx_eq x)⟩

open TPhase

/-- ORACLE (definition): 03-symbol-triangle/TriadicInteraction.v : phase_mul, verbatim. -/
def phaseMul : TPhase → TPhase → TPhase
  | PhI, PhI => PhI | PhI, PhN => PhN | PhN, PhI => PhN
  | PhI, PhF => PhF | PhF, PhI => PhF | PhN, PhN => PhF
  | PhF, PhF => PhI | PhN, PhF => PhF | PhF, PhN => PhF

/-- ORACLE (definition): 03-symbol-triangle/TriadicInteraction.v : phase_or, verbatim. -/
def phaseOr : TPhase → TPhase → TPhase
  | PhF, _ => PhF | _, PhF => PhF | PhI, x => x | x, PhI => x | PhN, PhN => PhN

/-- ORACLE (definition): 03-symbol-triangle/TriadicInteraction.v : phase_and -/
def phaseAnd (p q : TPhase) : TPhase := phaseMul p q

def minAxis2Step : ℤ := 1

/-- The multiplication, `or` and `and` tables.
  ORACLE: 03-symbol-triangle/TriadicInteraction.v : phi_is_multiplicative_identity gaussian_rotation double_rotation_returns phase_mul_comm phn_phf_absorbs phase_angle_addition_complete rotation_chain phn_generates_phf phn_order_four phn_squared_squared phase_or_phi_identity phase_and_phi_identity axis1_and_is_hard axis2_and_grounds axis1_or_is_safe min_step_is_half omega_absorbs_mul omega_absorbs_non_omega omega_self_product_resurrects axis0_mul_stays axis1_mul_exits axis0_axis1_different_mul_behavior axis1_cannot_halfstep axis0_axis2_different_phases euclidean_angle_addition_complete quadrant_is_closed_under_mul master_three_line_interaction -/
theorem phase_table :
    (∀ p, phaseMul PhI p = p ∧ phaseMul p PhI = p) ∧
    phaseMul PhN PhN = PhF ∧ phaseMul PhF PhF = PhI ∧
    (∀ p q, phaseMul p q = phaseMul q p) ∧
    (phaseMul PhN PhF = PhF ∧ phaseMul PhF PhN = PhF) ∧
    (phaseMul PhI PhI = PhI ∧ phaseMul PhI PhN = PhN ∧ phaseMul PhI PhF = PhF ∧
      phaseMul PhN PhN = PhF ∧ phaseMul PhN PhF = PhF ∧ phaseMul PhF PhF = PhI) ∧
    phaseMul (phaseMul (phaseMul PhN PhN) (phaseMul PhN PhN)) PhI = PhI ∧
    phaseMul (phaseMul PhN PhN) (phaseMul PhN PhN) = PhI ∧
    (∀ p, phaseOr PhI p = p ∧ phaseOr p PhI = p) ∧
    (∀ p, phaseAnd PhI p = p ∧ phaseAnd p PhI = p) ∧
    phaseAnd PhN PhN = PhF ∧ phaseAnd PhF PhF = PhI ∧ phaseOr PhN PhN = PhN ∧
    minAxis2Step = 1 ∧
    (∀ p, phaseMul PhF p = PhF ∨ phaseMul PhF p = PhI) ∧
    (∀ p, p ≠ PhF → phaseMul PhF p = PhF) ∧
    (∀ p q, p = PhI → q = PhI → phaseMul p q = PhI) ∧
    phaseMul PhN PhN ≠ PhN ∧ PhF ≠ PhN ∧ PhI ≠ PhF ∧
    (∀ p q, ∃ r, phaseMul p q = r) ∧
    (phaseMul PhN PhN ≠ PhI ∧ PhI ≠ PhN ∧ PhN ≠ PhF) := by
  decide

/-- ORACLE (definition): 03-symbol-triangle/TriadicInteraction.v : TNum -/
structure TNum where
  tphase : TPhase
  tmag : ℕ

def tOmega : TNum := ⟨PhF, 0⟩

def tmul (a b : TNum) : TNum := ⟨phaseMul a.tphase b.tphase, a.tmag * b.tmag⟩

/-- ORACLE (definition): 03-symbol-triangle/TriadicInteraction.v : tadd, verbatim. -/
def tadd (a b : TNum) : TNum :=
  match a.tphase, b.tphase with
  | PhI, PhI => ⟨PhI, a.tmag + b.tmag⟩
  | PhN, PhN => ⟨PhN, a.tmag + b.tmag⟩
  | PhF, _ => tOmega
  | _, PhF => tOmega
  | PhI, PhN => tOmega
  | PhN, PhI => tOmega

def IsFactorization (a b c : TNum) : Prop := tmul b c = a

theorem tphase_tmul (a b : TNum) : (tmul a b).tphase = phaseMul a.tphase b.tphase := rfl

/-- The phase of a product or sum of `TNum`s is read off the table.
  ORACLE: 03-symbol-triangle/TriadicInteraction.v : axis0_closed_under_mul axis1_mul_lands_on_axis2 axis2_mul_returns_to_axis0 axis0_times_axis1_stays_axis1 axis1_times_axis2_omega cross_phase_add_omega gaussian_factors_cross_axis no_axis1_factorization_of_axis0 -/
theorem tnum_phases :
    (∀ a b : TNum, a.tphase = PhI → b.tphase = PhI → (tmul a b).tphase = PhI) ∧
    (∀ a b : TNum, a.tphase = PhN → b.tphase = PhN → (tmul a b).tphase = PhF) ∧
    (∀ a b : TNum, a.tphase = PhF → b.tphase = PhF → (tmul a b).tphase = PhI) ∧
    (∀ a b : TNum, a.tphase = PhI → b.tphase = PhN → (tmul a b).tphase = PhN) ∧
    (∀ a b : TNum, a.tphase = PhN → b.tphase = PhF → (tmul a b).tphase = PhF) ∧
    (∀ a b : TNum, a.tphase = PhI → b.tphase = PhN → (tadd a b).tphase = PhF) ∧
    (∀ b c (_result : TNum), b.tphase = PhN → c.tphase = PhN → (tmul b c).tphase = PhF) ∧
    (∀ a b c : TNum, a.tphase = PhI → b.tphase = PhN → c.tphase = PhN →
      ¬ IsFactorization a b c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; rw [tphase_tmul, ha, hb]; rfl
  · intro a b ha hb; rw [tphase_tmul, ha, hb]; rfl
  · intro a b ha hb; rw [tphase_tmul, ha, hb]; rfl
  · intro a b ha hb; rw [tphase_tmul, ha, hb]; rfl
  · intro a b ha hb; rw [tphase_tmul, ha, hb]; rfl
  · rintro ⟨p, m⟩ ⟨q, n⟩ ha hb; dsimp only at ha hb; subst ha; subst hb; rfl
  · intro b c _ hb hc; rw [tphase_tmul, hb, hc]; rfl
  · intro a b c ha hb hc h
    have h2 : (tmul b c).tphase = a.tphase := congrArg TNum.tphase h
    rw [tphase_tmul, hb, hc, ha] at h2
    exact absurd h2 (by decide)

/-- `2ab` is even and never `1`.
  ORACLE: 03-symbol-triangle/TriadicInteraction.v : axis1_product_imaginary_is_even axis1_products_are_even_steps half_step_not_axis1_product -/
theorem two_ab_facts :
    (∀ a b : ℤ, ∃ k : ℤ, 2 * a * b = 2 * k) ∧ (∀ a b : ℤ, ∃ k : ℤ, 2 * a * b = 2 * k) ∧
    (∀ a b : ℤ, 2 * a * b = 1 → False) := by
  refine ⟨fun a b => ⟨a * b, Int.mul_assoc 2 a b⟩, fun a b => ⟨a * b, Int.mul_assoc 2 a b⟩,
    fun a b h => ?_⟩
  rw [Int.mul_assoc] at h
  omega

end TDLean.Symbols.CoqCover22
