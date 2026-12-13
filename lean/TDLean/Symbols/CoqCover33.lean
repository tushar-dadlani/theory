/-
  TDLean.Symbols.CoqCover33 -- the unnamed results of `03-symbol-triangle/triadic_type_theory.v`.

  The file's objects, transcribed: `TPhase`, `TUniverse` with `univ_le`, `TType = (carrier,
  phase)`, the identity family `TId` with three reflexivity constructors, `fun_phase`,
  `TDualPair`, `TId_elim`, `id_proof_phase`, `TEquiv`, `phi_equiv`. 26 of the 27 results are
  PORTED here; they are true and short.

  **Inconsistent axiom.** `Axiom triadic_univalence : ∀ A, TEquiv (A, I) (A, N) →
  TId TType (A, I) (A, N)`. Every `TId x y` forces `x = y` (all constructors are
  reflexivities), and `phi_equiv A` inhabits the hypothesis for every `A`, so the axiom
  gives `PhI = PhN`: it is refuted (`triadic_univalence_false`). The one result resting on it,
  `cross_phase_identity_omega_phase`, is NOT-PORTED (its Rocq proof is `dependent destruction`
  on an impossible identity, i.e. ex falso from the axiom).

  Honest reading of the names. `false_is_provable` proves `carrier T_False`, where
  `T_False := T_Omega := (unit, PhF)`: it is `Unit` being inhabited, not `False`.
  `no_void_type` is `T_Omega = T_Omega` by unfolding a definition. "Three J-rules, all
  independent" are three case analyses on a constructor tag. The identity type is "non
  trivial" only because the three constructors are distinct by fiat; no path algebra or
  higher structure is defined.

  Tier: L1.
-/
import Mathlib.Logic.Basic

namespace TDLean.Symbols.CoqCover33

universe u v

inductive TPhase | PhI | PhN | PhF
  deriving DecidableEq, Repr

open TPhase

inductive TUniverse | U_I (n : Nat) | U_N (n : Nat) | U_F

open TUniverse

inductive univ_le : TUniverse → TUniverse → Prop
  | UI_cumul (n m : Nat) : n ≤ m → univ_le (U_I n) (U_I m)
  | UN_cumul (n m : Nat) : n ≤ m → univ_le (U_N n) (U_N m)
  | UI_to_UF (n : Nat) : univ_le (U_I n) U_F
  | UN_to_UF (n : Nat) : univ_le (U_N n) U_F
  | UF_refl : univ_le U_F U_F

structure TType where
  carrier : Type
  tphase : TPhase

def T_Omega : TType := ⟨Unit, PhF⟩
def T_Void_attempt : TType := T_Omega
def T_False : TType := T_Omega

inductive TId {A : Type u} : A → A → Type u
  | refl_I (a : A) : TId a a
  | refl_N (a : A) : TId a a
  | refl_F (a : A) : TId a a

open TId

def fun_phase : TPhase → TPhase → TPhase
  | PhF, _ => PhF
  | _, PhF => PhF
  | PhI, PhI => PhI
  | PhN, PhN => PhN
  | PhI, PhN => PhF
  | PhN, PhI => PhF

structure TDualPair (A : Type u) where
  i_witness : A
  n_witness : A

/-- Rocq's `dual_phase : TPhase := PhF` is a let-field: constant `PhF`. -/
def TDualPair.dual_phase {A : Type u} (_ : TDualPair A) : TPhase := PhF

def TId_elim {A : Type u} (P : ∀ a b : A, TId a b → Sort v)
    (case_I : ∀ a, P a a (refl_I a)) (case_N : ∀ a, P a a (refl_N a))
    (case_F : ∀ a, P a a (refl_F a)) : ∀ (a b : A) (p : TId a b), P a b p
  | a, _, refl_I _ => case_I a
  | a, _, refl_N _ => case_N a
  | a, _, refl_F _ => case_F a

def id_proof_phase {A : Type u} {a b : A} : TId a b → TPhase
  | refl_I _ => PhI
  | refl_N _ => PhN
  | refl_F _ => PhF

structure TEquiv (A B : TType) where
  to_fun : A.carrier → B.carrier
  from_fun : B.carrier → A.carrier
  equiv_phase : TPhase
  to_from : ∀ b, to_fun (from_fun b) = b
  from_to : ∀ a, from_fun (to_fun a) = a

def equiv_type_phase (A B : TType) (_ : TEquiv A B) : TPhase := fun_phase A.tphase B.tphase

def phi_equiv (A : Type) : TEquiv ⟨A, PhI⟩ ⟨A, PhN⟩ :=
  ⟨id, id, PhF, fun _ => rfl, fun _ => rfl⟩

def omega_normal_form (p : TPhase) : Prop := p = PhF

def triadic_ex_falso (_ : TType) (_ : T_False.carrier) : TType := T_Omega

/-- Universes, phases and the type-level tables.
  ORACLE: 03-symbol-triangle/triadic_type_theory.v : uf_is_max ui_un_incomparable no_void_type omega_type_phase cross_phase_fun_omega cross_phase_factors_omega dual_pair_phase dual_pair_both_witnesses phase_ind ttype_ind phi_equiv_phase f_phase_reduces_to_omega cross_phase_app_omega false_is_provable false_proof_phase cross_phase_impl_omega triadic_ex_falso_omega -/
theorem type_theory_tables :
    (∀ u, univ_le u U_F) ∧
    (∀ n m, ¬ univ_le (U_I n) (U_N m) ∧ ¬ univ_le (U_N m) (U_I n)) ∧
    T_Void_attempt = T_Omega ∧ T_Omega.tphase = PhF ∧
    (∀ A B : TType, A.tphase = PhI → B.tphase = PhN → fun_phase A.tphase B.tphase = PhF) ∧
    (∀ (A : Type) (d : TDualPair A), d.dual_phase = PhF) ∧
    (∀ (A : Type) (d : TDualPair A), ∃ a b : A, a = d.i_witness ∧ b = d.n_witness) ∧
    (∀ P : TPhase → Prop, P PhI → P PhN → P PhF → ∀ p, P p) ∧
    (∀ P : TType → Prop, (∀ A, P ⟨A, PhI⟩) → (∀ A, P ⟨A, PhN⟩) → (∀ A, P ⟨A, PhF⟩) →
      ∀ T, P T) ∧
    (∀ A : Type, equiv_type_phase ⟨A, PhI⟩ ⟨A, PhN⟩ (phi_equiv A) = PhF) ∧
    (∀ p, p = PhF → omega_normal_form p) ∧
    (∀ p q, p = PhI → q = PhN → fun_phase p q = PhF) ∧
    Nonempty T_False.carrier ∧ T_False.tphase = PhF ∧
    (∀ (A : TType) (x : T_False.carrier), (triadic_ex_falso A x).tphase = PhF) := by
  refine ⟨?_, ?_, rfl, rfl, ?_, fun _ _ => rfl, fun _ d => ⟨d.i_witness, d.n_witness, rfl, rfl⟩, ?_, ?_,
    fun _ => rfl, fun _ h => h, ?_, ⟨()⟩, rfl, fun _ _ => rfl⟩
  · intro u; cases u
    · exact .UI_to_UF _
    · exact .UN_to_UF _
    · exact .UF_refl
  · intro n m; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · intro A B ha hb; rw [ha, hb]; rfl
  · intro P hI hN hF p; cases p <;> assumption
  · intro P hI hN hF T; rcases T with ⟨A, p⟩; cases p
    · exact hI A
    · exact hN A
    · exact hF A
  · intro p q hp hq; rw [hp, hq]; rfl

/-- The identity family and its three eliminators.
  ORACLE: 03-symbol-triangle/triadic_type_theory.v : three_canonical_ids refl_i_ne_refl_n identity_type_non_trivial every_point_has_loop tid_elim_complete J_I J_N J_F J_I_not_derivable_from_J_N -/
theorem tid_facts :
    (∀ (A : Type) (a : A), Nonempty (TId a a × TId a a × TId a a)) ∧
    (∀ (A : Type) (a : A), refl_I a ≠ refl_N a) ∧
    (∀ (A : Type) (a : A), ∃ p q : TId a a, p ≠ q) ∧
    (∀ (A : Type) (a : A),
      TId_elim (fun x y _ => x = y) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) a a
        (refl_I a) = rfl) ∧
    (∀ (A : Type) (a : A) (P : TId a a → Prop), P (refl_I a) →
      ∀ p : TId a a, id_proof_phase p = PhI → P p) ∧
    (∀ (A : Type) (a : A) (P : TId a a → Prop), P (refl_N a) →
      ∀ p : TId a a, id_proof_phase p = PhN → P p) ∧
    (∀ (A : Type) (a : A) (P : TId a a → Prop), P (refl_F a) →
      ∀ p : TId a a, id_proof_phase p = PhF → P p) ∧
    ¬ (∀ (A : Type) (a : A) (P : TId a a → Prop), P (refl_I a) →
      ∀ p : TId a a, id_proof_phase p = PhN → P p) := by
  refine ⟨fun _ a => ⟨(refl_I a, refl_N a, refl_F a)⟩, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro A a h; cases h
  · intro A a; exact ⟨refl_I a, refl_N a, fun h => by cases h⟩
  · intro A a P h p hp; cases p <;> first | exact h | cases hp
  · intro A a P h p hp; cases p <;> first | exact h | cases hp
  · intro A a P h p hp; cases p <;> first | exact h | cases hp
  · intro H
    have := H Unit () (fun p => id_proof_phase p = PhI) rfl (refl_N ()) rfl
    exact absurd this (by decide)

/-- `TId x y` forces `x = y`. -/
theorem TId.eq {A : Type u} {x y : A} (p : TId x y) : x = y := by cases p <;> rfl

/-- Rocq's `Axiom triadic_univalence` is inconsistent: with `phi_equiv` it yields
  `(A, PhI) = (A, PhN)`, so `PhI = PhN`. Rocq's `cross_phase_identity_omega_phase`, the only
  result using it, is ex falso.
  ORACLE: 03-symbol-triangle/triadic_type_theory.v : triadic_univalence -/
theorem triadic_univalence_false
    (h : ∀ A : Type, TEquiv ⟨A, PhI⟩ ⟨A, PhN⟩ → TId (⟨A, PhI⟩ : TType) ⟨A, PhN⟩) : False := by
  have := congrArg TType.tphase (h Unit (phi_equiv Unit)).eq
  exact absurd this (by decide)

end TDLean.Symbols.CoqCover33
