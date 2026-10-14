/-
  TDLean.Spectral.TriadicSpectral

  ORACLE: spectral-theory/TriadicSpectral.v

  WHAT IS ACTUALLY PROVED. The file introduces a three-element type `TPhase = {PhI, PhN, PhF}`,
  a labelling `critical_position : TPhase → ℝ` with values `0, 1/2, 1`, a commutative
  multiplication table `phase_mul`, an operator `op_hardness`, a record `TPred` of a phase and
  a `ℕ → Bool`, and a "sieve" that overwrites the phase with `PhI`. Every one of the 32 closed
  results is one of: evaluation of `critical_position` at a constructor (`norm_num`), a lookup
  in `phase_mul`/`op_hardness` (`rfl`), constructor distinctness, or field projection of a
  record. Nothing here mentions ζ, a zero of ζ, a complexity class, or a reduction: the names
  `p_neq_np_positions`, `np_times_np_is_sharpp`, `sat_conjunction_hardness`, ... label table
  entries, they do not formalise the named statements.

  IDENTIFICATIONS.
  * `critical_position` is injective, so `TPhase ≃ {0, 1/2, 1} ⊆ ℝ`; `TPhase.equivFin3` is the
    bundled `TPhase ≃ Fin 3` with `critical_position p = (equivFin3 p : ℝ) / 2`.
  * `op_hardness SAnd p = phase_mul p p` (`op_hardness_and_eq_sq`): "applying AND" is
    squaring in the table; `op_hardness SOr = id`.

  FINDINGS.
  * `phase_mul` is NOT associative (`phase_mul_not_assoc`: `(N·N)·F = I` but `N·(N·F) = F`), so
    it is not a monoid and not "angle addition" (angle addition is associative). It is
    commutative with identity `PhI`.
  * The `TriadicZetaZero` record's field `tzz_strip : 0 < pos ∧ pos ≤ 1` makes phase `PhI`
    uninhabitable (`no_zero_on_axis0`). Hence `triadic_RH zeros` is equivalent to "no zero has
    phase `PhF`" (`triadic_RH_iff_no_PhF`). The record carries no ζ and no zero condition; any
    function `ℕ → TriadicZetaZero` is admissible, e.g. the constant `PhN` one satisfies
    `triadic_RH` (`triadic_RH_inhabited`) and the constant `PhF` one does not.
  * The header's "AND orbit `PhI → PhN → PhF → PhI`" is false for `apply_and_n`:
    `PhI` is a fixed point (`apply_and_n_PhI : apply_and_n n PhI = PhI`). The orbit of `PhN`
    is `PhN, PhF, PhI, PhI, ...` -- eventually constant, not a cycle
    (`apply_and_n_PhN_eventually`). `and_orbit_length_three` checks five entries.
  * `sieve_extracts_p_from_np`: the hypothesis `tp_phase P = PhN` is unused.
  * `phi_ne_phn` etc. ("P ≠ NP in triadic form") are constructor distinctness.

  AXIOMS: the `ℝ`-valued results report `[propext, Classical.choice, Quot.sound]`; the pure
  table lookups report none or `propext`.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Logic.Equiv.Fin.Basic

namespace TDLean.Spectral.TriadicSpectral

/-! ## Section 1: the three axes as strip positions -/

/-- ORACLE: spectral-theory/TriadicSpectral.v : TPhase. -/
inductive TPhase | PhI | PhN | PhF
  deriving DecidableEq, Repr

open TPhase

/-- ORACLE: spectral-theory/TriadicSpectral.v : critical_position. -/
noncomputable def critical_position : TPhase → ℝ
  | PhI => 0
  | PhN => 1 / 2
  | PhF => 1

/-- ORACLE: spectral-theory/TriadicSpectral.v : axis1_is_critical_line. A value lookup. -/
theorem axis1_is_critical_line : critical_position PhN = 1 / 2 := rfl

/-- ORACLE: spectral-theory/TriadicSpectral.v : axes_span_critical_strip. Value lookups. -/
theorem axes_span_critical_strip : critical_position PhI = 0 ∧ critical_position PhF = 1 :=
  ⟨rfl, rfl⟩

/-- ORACLE: spectral-theory/TriadicSpectral.v : critical_positions_ordered. `0 < 1/2 < 1`. -/
theorem critical_positions_ordered :
    critical_position PhI < critical_position PhN ∧
      critical_position PhN < critical_position PhF := by
  simp only [critical_position]; norm_num

/-- ORACLE: spectral-theory/TriadicSpectral.v : axis1_is_midpoint. `1/2 = (0 + 1)/2`. -/
theorem axis1_is_midpoint :
    critical_position PhN = (critical_position PhI + critical_position PhF) / 2 := by
  simp only [critical_position]; norm_num

/-- `critical_position` is injective. -/
theorem critical_position_injective : Function.Injective critical_position := by
  intro a b h; cases a <;> cases b <;> simp_all [critical_position]

/-- The bundled identification `TPhase ≃ Fin 3` (`PhI ↦ 0, PhN ↦ 1, PhF ↦ 2`). -/
def TPhase.equivFin3 : TPhase ≃ Fin 3 where
  toFun | PhI => 0 | PhN => 1 | PhF => 2
  invFun i := if i = 0 then PhI else if i = 1 then PhN else PhF
  left_inv p := by cases p <;> rfl
  right_inv i := by revert i; decide

/-- Under `TPhase ≃ Fin 3`, `critical_position p = i / 2`. -/
theorem critical_position_eq_equivFin3 (p : TPhase) :
    critical_position p = ((TPhase.equivFin3 p : ℕ) : ℝ) / 2 := by
  cases p <;> simp [critical_position, TPhase.equivFin3]

/-! ## Section 2: "zeta zeros" as phased records -/

/-- ORACLE: spectral-theory/TriadicSpectral.v : TriadicZetaZero. No ζ appears in it. -/
structure TriadicZetaZero where
  tzz_phase : TPhase
  tzz_t : ℝ
  tzz_strip : 0 < critical_position tzz_phase ∧ critical_position tzz_phase ≤ 1

/-- ORACLE: spectral-theory/TriadicSpectral.v : triadic_RH. -/
def triadic_RH (zeros : ℕ → TriadicZetaZero) : Prop := ∀ n, (zeros n).tzz_phase = PhN

/-- ORACLE: spectral-theory/TriadicSpectral.v : triadic_RH_equiv_critical_line.
  An equivalence of two restatements of the same table entry (`critical_position` is
  injective). -/
theorem triadic_RH_equiv_critical_line (zeros : ℕ → TriadicZetaZero) :
    triadic_RH zeros ↔ ∀ n, critical_position (zeros n).tzz_phase = 1 / 2 := by
  refine ⟨fun h n => by rw [h n]; rfl, fun h n => ?_⟩
  exact critical_position_injective ((h n).trans axis1_is_critical_line.symm)

/-- FINDING: the strip condition `0 < critical_position` rules out phase `PhI` entirely. -/
theorem no_zero_on_axis0 (z : TriadicZetaZero) : z.tzz_phase ≠ PhI := by
  intro h; have := z.tzz_strip.1; rw [h] at this; simp [critical_position] at this

/-- FINDING: hence `triadic_RH` just says no record has phase `PhF`. -/
theorem triadic_RH_iff_no_PhF (zeros : ℕ → TriadicZetaZero) :
    triadic_RH zeros ↔ ∀ n, (zeros n).tzz_phase ≠ PhF := by
  refine ⟨fun h n => by rw [h n]; decide, fun h n => ?_⟩
  have h0 := no_zero_on_axis0 (zeros n)
  cases hz : (zeros n).tzz_phase <;> simp_all

/-- FINDING: `triadic_RH` is satisfiable by a constant record, with no reference to ζ. -/
theorem triadic_RH_inhabited :
    triadic_RH (fun _ => ⟨PhN, 0, by simp [critical_position]; norm_num⟩) := fun _ => rfl

/-! ## Section 3: the phase table -/

/-- ORACLE: spectral-theory/TriadicSpectral.v : phase_mul, verbatim. -/
def phase_mul : TPhase → TPhase → TPhase
  | PhI, PhI => PhI
  | PhI, PhN => PhN
  | PhN, PhI => PhN
  | PhI, PhF => PhF
  | PhF, PhI => PhF
  | PhN, PhN => PhF
  | PhF, PhF => PhI
  | PhN, PhF => PhF
  | PhF, PhN => PhF

/-- ORACLE: spectral-theory/TriadicSpectral.v : p_class_closed. A table lookup. -/
theorem p_class_closed : phase_mul PhI PhI = PhI := rfl
/-- ORACLE: spectral-theory/TriadicSpectral.v : np_times_np_is_sharpp. A table lookup. -/
theorem np_times_np_is_sharpp : phase_mul PhN PhN = PhF := rfl
/-- ORACLE: spectral-theory/TriadicSpectral.v : sharpp_times_sharpp_is_p. A table lookup. -/
theorem sharpp_times_sharpp_is_p : phase_mul PhF PhF = PhI := rfl
/-- ORACLE: spectral-theory/TriadicSpectral.v : p_reduces_np. A table lookup. -/
theorem p_reduces_np : phase_mul PhI PhN = PhN := rfl

/-- ORACLE: spectral-theory/TriadicSpectral.v : complexity_orbit. Five table lookups. -/
theorem complexity_orbit :
    phase_mul PhI PhI = PhI ∧ phase_mul PhN PhN = PhF ∧ phase_mul PhF PhF = PhI ∧
      phase_mul PhI PhN = PhN ∧ phase_mul PhN PhF = PhF :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `phase_mul` is commutative with identity `PhI`. -/
theorem phase_mul_comm (p q : TPhase) : phase_mul p q = phase_mul q p := by
  cases p <;> cases q <;> rfl

theorem phase_mul_PhI_left (p : TPhase) : phase_mul PhI p = p := by cases p <;> rfl

/-- FINDING: `phase_mul` is not associative, so it is not a monoid ("angle addition"). -/
theorem phase_mul_not_assoc :
    phase_mul (phase_mul PhN PhN) PhF ≠ phase_mul PhN (phase_mul PhN PhF) := by decide

/-! ## Section 4: distinctness -/

/-- ORACLE: spectral-theory/TriadicSpectral.v : phi_ne_phn. Constructor distinctness. -/
theorem phi_ne_phn : PhI ≠ PhN := by decide
/-- ORACLE: spectral-theory/TriadicSpectral.v : phn_ne_phf. Constructor distinctness. -/
theorem phn_ne_phf : PhN ≠ PhF := by decide
/-- ORACLE: spectral-theory/TriadicSpectral.v : phi_ne_phf. Constructor distinctness. -/
theorem phi_ne_phf : PhI ≠ PhF := by decide

/-- ORACLE: spectral-theory/TriadicSpectral.v : phn_not_phi_by_algebra. `PhF ≠ PhI`. -/
theorem phn_not_phi_by_algebra : phase_mul PhN PhN ≠ phase_mul PhI PhI := by decide

/-- ORACLE: spectral-theory/TriadicSpectral.v : p_neq_np_positions. `0 ≠ 1/2`. -/
theorem p_neq_np_positions : critical_position PhI ≠ critical_position PhN := by
  simp [critical_position]

/-- ORACLE: spectral-theory/TriadicSpectral.v : pnp_boundary_width. `1/2 - 0 = 1/2`. -/
theorem pnp_boundary_width : critical_position PhN - critical_position PhI = 1 / 2 := by
  simp [critical_position]

/-! ## Section 5: the two operators -/

/-- ORACLE: spectral-theory/TriadicSpectral.v : SymOp. -/
inductive SymOp | SOr | SAnd
  deriving DecidableEq, Repr

open SymOp

/-- ORACLE: spectral-theory/TriadicSpectral.v : op_hardness. -/
def op_hardness : SymOp → TPhase → TPhase
  | SOr, p => p
  | SAnd, PhI => PhI
  | SAnd, PhN => PhF
  | SAnd, PhF => PhI

/-- IDENTIFICATION: `SAnd` acts as squaring in `phase_mul`. -/
theorem op_hardness_and_eq_sq (p : TPhase) : op_hardness SAnd p = phase_mul p p := by
  cases p <;> rfl

/-- ORACLE: spectral-theory/TriadicSpectral.v : or_is_safe. `op_hardness SOr = id` by
  definition. -/
theorem or_is_safe (p : TPhase) : op_hardness SOr p = p := rfl
/-- ORACLE: spectral-theory/TriadicSpectral.v : and_on_np_is_hard. A table lookup. -/
theorem and_on_np_is_hard : op_hardness SAnd PhN = PhF := rfl
/-- ORACLE: spectral-theory/TriadicSpectral.v : and_on_p_stays. A table lookup. -/
theorem and_on_p_stays : op_hardness SAnd PhI = PhI := rfl
/-- ORACLE: spectral-theory/TriadicSpectral.v : and_on_sharpp_returns. A table lookup. -/
theorem and_on_sharpp_returns : op_hardness SAnd PhF = PhI := rfl

/-- ORACLE: spectral-theory/TriadicSpectral.v : sat_conjunction_hardness. A lookup and a
  constructor distinctness; no SAT instance is involved. -/
theorem sat_conjunction_hardness : op_hardness SAnd PhN = PhF ∧ PhF ≠ PhN :=
  ⟨rfl, by decide⟩

/-! ## Section 6: certificate labels -/

/-- ORACLE: spectral-theory/TriadicSpectral.v : CertType. -/
inductive CertType | CT_NP | CT_SharpP | CT_None
  deriving DecidableEq, Repr

open CertType

/-- ORACLE: spectral-theory/TriadicSpectral.v : cert_phase. -/
def cert_phase : CertType → TPhase
  | CT_None => PhI
  | CT_NP => PhN
  | CT_SharpP => PhF

/-- ORACLE: spectral-theory/TriadicSpectral.v : np_np_requires_counting. A lookup. -/
theorem np_np_requires_counting :
    phase_mul (cert_phase CT_NP) (cert_phase CT_NP) = cert_phase CT_SharpP := rfl

/-- ORACLE: spectral-theory/TriadicSpectral.v : p_np_preserves_np. A lookup. -/
theorem p_np_preserves_np :
    phase_mul (cert_phase CT_None) (cert_phase CT_NP) = cert_phase CT_NP := rfl

/-! ## Section 7: phased predicates and the sieve -/

/-- ORACLE: spectral-theory/TriadicSpectral.v : TPred. -/
structure TPred where
  tp_phase : TPhase
  tp_decide : ℕ → Bool

/-- ORACLE: spectral-theory/TriadicSpectral.v : tpred_and. -/
def tpred_and (P Q : TPred) : TPred :=
  ⟨phase_mul P.tp_phase Q.tp_phase, fun n => P.tp_decide n && Q.tp_decide n⟩

/-- ORACLE: spectral-theory/TriadicSpectral.v : tpred_or. -/
def tpred_or (P Q : TPred) : TPred :=
  ⟨P.tp_phase, fun n => P.tp_decide n || Q.tp_decide n⟩

/-- ORACLE: spectral-theory/TriadicSpectral.v : tpred_or_phase. True by definition. -/
theorem tpred_or_phase (P Q : TPred) : (tpred_or P Q).tp_phase = P.tp_phase := rfl

/-- ORACLE: spectral-theory/TriadicSpectral.v : tpred_and_np_np. The lookup `N·N = F`. -/
theorem tpred_and_np_np (P Q : TPred) (hP : P.tp_phase = PhN) (hQ : Q.tp_phase = PhN) :
    (tpred_and P Q).tp_phase = PhF := by
  simp [tpred_and, hP, hQ, phase_mul]

/-- ORACLE: spectral-theory/TriadicSpectral.v : sieve. Overwrites the phase with `PhI`. -/
def sieve (P : TPred) : TPred := ⟨PhI, P.tp_decide⟩

/-- ORACLE: spectral-theory/TriadicSpectral.v : sieve_is_p_class. True by definition. -/
theorem sieve_is_p_class (P : TPred) : (sieve P).tp_phase = PhI := rfl

/-- ORACLE: spectral-theory/TriadicSpectral.v : sieve_preserves_decide. True by
  definition. -/
theorem sieve_preserves_decide (P : TPred) : (sieve P).tp_decide = P.tp_decide := rfl

/-- ORACLE: spectral-theory/TriadicSpectral.v : sieve_extracts_p_from_np. FINDING: the
  hypothesis is unused; this is the conjunction of the two definitional facts above. -/
theorem sieve_extracts_p_from_np (P : TPred) (_h : P.tp_phase = PhN) :
    (sieve P).tp_phase = PhI ∧ (sieve P).tp_decide = P.tp_decide := ⟨rfl, rfl⟩

/-! ## Section 8: the summary conjunction -/

/-- ORACLE: spectral-theory/TriadicSpectral.v : three_axes_full_interpretation. A
  conjunction of constructor distinctness, numeric evaluations and table lookups. -/
theorem three_axes_full_interpretation :
    PhI ≠ PhN ∧ PhN ≠ PhF ∧ PhI ≠ PhF ∧
    critical_position PhI < critical_position PhN ∧
    critical_position PhN < critical_position PhF ∧
    critical_position PhN = 1 / 2 ∧
    phase_mul PhN PhN = PhF ∧ phase_mul PhF PhF = PhI ∧ phase_mul PhI PhI = PhI ∧
    op_hardness SOr PhN = PhN ∧ op_hardness SAnd PhN = PhF ∧
    (∀ P : TPred, (sieve P).tp_phase = PhI) :=
  ⟨phi_ne_phn, phn_ne_phf, phi_ne_phf, critical_positions_ordered.1,
    critical_positions_ordered.2, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-! ## Section 9: iterating `SAnd` -/

/-- ORACLE: spectral-theory/TriadicSpectral.v : apply_and_n. -/
def apply_and_n : ℕ → TPhase → TPhase
  | 0, p => p
  | n + 1, p => op_hardness SAnd (apply_and_n n p)

/-- ORACLE: spectral-theory/TriadicSpectral.v : and_orbit_length_three. Five evaluations.
  FINDING: no orbit of length three exists; see `apply_and_n_PhI`, `apply_and_n_PhN_eventually`.
-/
theorem and_orbit_length_three :
    apply_and_n 0 PhI = PhI ∧ apply_and_n 1 PhI = PhI ∧ apply_and_n 0 PhN = PhN ∧
      apply_and_n 1 PhN = PhF ∧ apply_and_n 2 PhN = PhI :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- FINDING: `PhI` is a fixed point of `SAnd`; the claimed orbit `PhI → PhN → …` never
  leaves `PhI`. -/
theorem apply_and_n_PhI (n : ℕ) : apply_and_n n PhI = PhI := by
  induction n with
  | zero => rfl
  | succ n ih => simp [apply_and_n, ih, op_hardness]

/-- FINDING: the orbit of `PhN` is `PhN, PhF, PhI, PhI, …` (eventually constant). -/
theorem apply_and_n_PhN_eventually (n : ℕ) (hn : 2 ≤ n) : apply_and_n n PhN = PhI := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, apply_and_n, ih (by omega)]; rfl

/-- FINDING: no phase returns to itself after exactly three steps except the fixed point. -/
theorem apply_and_n_three (p : TPhase) : apply_and_n 3 p = p ↔ p = PhI := by
  cases p <;> decide

/-- ORACLE: spectral-theory/TriadicSpectral.v : np_orbit_returns. A lookup. -/
theorem np_orbit_returns : op_hardness SAnd (op_hardness SAnd PhN) = PhI := rfl

/-! ## Section 10: the capstone conjunction -/

/-- ORACLE: spectral-theory/TriadicSpectral.v : triadic_spectral_grand_unified. A
  conjunction of the lookups, evaluations and definitional facts above. -/
theorem triadic_spectral_grand_unified :
    critical_position PhI = 0 ∧ critical_position PhN = 1 / 2 ∧ critical_position PhF = 1 ∧
    critical_position PhN = (critical_position PhI + critical_position PhF) / 2 ∧
    op_hardness SAnd (op_hardness SAnd PhN) = PhI ∧
    phase_mul PhN PhN = PhF ∧ phase_mul PhF PhF = PhI ∧
    op_hardness SOr PhN = PhN ∧ op_hardness SAnd PhN = PhF ∧
    PhI ≠ PhN ∧ PhN ≠ PhF ∧ PhI ≠ PhF ∧
    (∀ P : TPred, (sieve P).tp_phase = PhI) ∧
    (∀ P Q : TPred, P.tp_phase = PhN → Q.tp_phase = PhN → (tpred_and P Q).tp_phase = PhF) :=
  ⟨rfl, rfl, rfl, axis1_is_midpoint, rfl, rfl, rfl, rfl, rfl, phi_ne_phn, phn_ne_phf,
    phi_ne_phf, fun _ => rfl, tpred_and_np_np⟩

end TDLean.Spectral.TriadicSpectral
