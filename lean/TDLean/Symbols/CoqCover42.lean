/-
  TDLean.Symbols.CoqCover42 -- unnamed results of `03-symbol-triangle/triadic_predicate_logic.v`
  and `triadic_third_certificate.v`. The tables `t_and`, `t_impl`, `Certificate`,
  `cert_compose` are those of `Symbols.Refutations` (verbatim there); the rest is transcribed here.

  All results are finite-table facts: TABLE (one `decide`/`rfl` batch per file). Honest notes:
  * `t_not` is the identity function, so `t_not_involutive`, `triadic_middle`
    (`v ∨ ¬v = v`) and `triadic_non_contradiction` (`v ∧ ¬v = v`) are idempotence of `t_or`,
    `t_and` restated; "negation" overclaims.
  * `omega_cert_uniquely_determined` does not state uniqueness, and uniqueness is false: every
    `I`-certificate also satisfies A1, A2 and A3 with itself (`omega_cert_not_unique`).
  * `angle_between` returns literal pairs `(0, 90)`; the "dual angle" results are table lookups.

  Tier: L1.
-/
import TDLean.Symbols.Refutations

namespace TDLean.Symbols.CoqCover42

open TDLean.Symbols.Refutations

/-! ## `triadic_predicate_logic.v` -/

/-- ORACLE: triadic_predicate_logic.v : t_not, verbatim (the identity). -/
def tNot (v : TVal) : TVal := v

/-- ORACLE: triadic_predicate_logic.v : t_or, verbatim. -/
def tOr : TVal → TVal → TVal
  | .Infinity, _ => .Infinity
  | _, .Infinity => .Infinity
  | .Identity, _ => .Identity
  | _, .Identity => .Identity
  | .Inverse, .Inverse => .Inverse

/-- ORACLE: 03-symbol-triangle/triadic_predicate_logic.v : tval_eq_dec
  Decidable equality (derived). -/
def tval_eq_dec : DecidableEq TVal := inferInstance

/-- ORACLE: 03-symbol-triangle/triadic_predicate_logic.v : t_not_involutive t_not_is_identity all_preds_satisfy_axioms inverse_pred_is_self_coincident inverse_pred_is_self_orthogonal inverse_pred_dual_angle t_and_idempotent t_or_idempotent t_and_comm t_or_comm t_and_infinity_dom t_or_infinity_dom triadic_middle triadic_non_contradiction no_classical_lem
  The predicate statements (`∀ P : Domain → TVal, ∀ x`) are the pointwise table facts at
  `v = P x`; `const_inverse` is `fun _ => Inverse`. One `decide`. -/
theorem predicate_logic_table :
    (∀ v, tNot (tNot v) = v) ∧ (∀ v, tNot v = v) ∧
    (∀ v, tAnd v v = v ∧ tNot v = v ∧ tOr v v = v) ∧
    (TVal.Inverse = TVal.Inverse) ∧ (tAnd .Inverse .Inverse = .Inverse) ∧
    (∀ v, tAnd v v = v) ∧ (∀ v, tOr v v = v) ∧ (∀ a b, tAnd a b = tAnd b a) ∧
    (∀ a b, tOr a b = tOr b a) ∧ (∀ v, tAnd .Infinity v = .Infinity) ∧
    (∀ v, tOr .Infinity v = .Infinity) ∧ (∀ v, tOr v (tNot v) = v) ∧
    (∀ v, tAnd v (tNot v) = v) ∧ ¬ (∀ v, tOr v (tNot v) = .Identity) := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, rfl, rfl, fun v => ?_, fun v => ?_,
    fun a b => ?_, fun a b => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_,
    fun h => absurd (h .Inverse) (by decide)⟩ <;>
    (try cases a) <;> (try cases b) <;> (try cases v) <;> decide

/-- The predicate-level forms, for any domain, from the table. -/
theorem predicate_logic_pointwise {D : Type} (P : D → TVal) (x : D) :
    tAnd (P x) (P x) = P x ∧ tNot (P x) = P x ∧ tOr (P x) (P x) = P x :=
  predicate_logic_table.2.2.1 (P x)

/-! ## `triadic_third_certificate.v` -/

/-- ORACLE: triadic_third_certificate.v : cert_limit, verbatim. -/
def certLimit (a b : Cert) : Cert :=
  match a.phase, b.phase with
  | .I, .N => ⟨a.val, .F⟩
  | .N, .I => ⟨a.val, .F⟩
  | _, _ => ⟨a.val, a.phase⟩

/-- ORACLE: triadic_third_certificate.v : cert_inv (the identity), verbatim. -/
def certInv (c : Cert) : Cert := c

/-- ORACLE: triadic_third_certificate.v : satisfies_A1, verbatim. -/
def A1 (c : Cert) : Prop := (certCompose c c).phase = c.phase
/-- ORACLE: triadic_third_certificate.v : satisfies_A2, verbatim. -/
def A2 (c : Cert) : Prop := certInv c = c
/-- ORACLE: triadic_third_certificate.v : satisfies_A3, verbatim. -/
def A3 (c other : Cert) : Prop := (certLimit c other).phase = c.phase

/-- ORACLE: triadic_third_certificate.v : recover_omega, verbatim. -/
def recoverOmega (ci _cn : Cert) : Cert := ⟨ci.val, .F⟩

/-- ORACLE: triadic_third_certificate.v : angle_between, verbatim. -/
def angleBetween : TPhase → TPhase → ℕ × ℕ
  | .I, .I => (0, 0) | .N, .N => (0, 0) | .F, .F => (0, 0)
  | _, _ => (0, 90)

/-- ORACLE: 03-symbol-triangle/triadic_third_certificate.v : i_n_compose_gives_omega i_n_limit_is_omega omega_cert_satisfies_A1 omega_cert_satisfies_A2 omega_cert_satisfies_A3 i_cert_fails_A3_with_N n_cert_fails_A3_with_I omega_cert_uniquely_determined recovery_is_limit recovered_omega_satisfies_axioms system_is_complete omega_is_universal_witness
  Same statements for every hash `h` (`cert_I h = ⟨h, I⟩` etc.), by evaluation. -/
theorem certificate_table (h : ℕ) :
    (certCompose ⟨h, .I⟩ ⟨h, .N⟩).phase = .F ∧ (certLimit ⟨h, .I⟩ ⟨h, .N⟩).phase = .F ∧
    A1 ⟨h, .F⟩ ∧ A2 ⟨h, .F⟩ ∧ A3 ⟨h, .F⟩ ⟨h, .F⟩ ∧ ¬ A3 ⟨h, .I⟩ ⟨h, .N⟩ ∧
    ¬ A3 ⟨h, .N⟩ ⟨h, .I⟩ ∧
    recoverOmega ⟨h, .I⟩ ⟨h, .N⟩ = certLimit ⟨h, .I⟩ ⟨h, .N⟩ ∧
    (A1 (recoverOmega ⟨h, .I⟩ ⟨h, .N⟩) ∧ A2 (recoverOmega ⟨h, .I⟩ ⟨h, .N⟩) ∧
      A3 (recoverOmega ⟨h, .I⟩ ⟨h, .N⟩) (recoverOmega ⟨h, .I⟩ ⟨h, .N⟩)) ∧
    ((certCompose ⟨h, .I⟩ ⟨h, .N⟩).phase = .F ∧ (certCompose ⟨h, .I⟩ ⟨h, .I⟩).phase = .I ∧
      (certCompose ⟨h, .N⟩ ⟨h, .N⟩).phase = .I ∧ (certCompose ⟨h, .F⟩ ⟨h, .F⟩).phase = .F ∧
      (certLimit ⟨h, .I⟩ ⟨h, .N⟩).phase = .F) ∧
    (∀ c : Cert, c.val = h → (certCompose ⟨h, .F⟩ c).phase = .F) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [A3, certLimit], by simp [A3, certLimit], rfl,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- ORACLE: 03-symbol-triangle/triadic_third_certificate.v : i_n_dual_angle omega_dual_to_both dual_angle_forces_third
  Table lookups of `angle_between`. -/
theorem dual_angle_table :
    angleBetween .I .N = (0, 90) ∧ (angleBetween .I .F = (0, 90) ∧ angleBetween .N .F = (0, 90)) ∧
    ∃ ω : TPhase, ω ≠ .I ∧ ω ≠ .N ∧ angleBetween .I ω = (0, 90) ∧ angleBetween .N ω = (0, 90) :=
  ⟨rfl, ⟨rfl, rfl⟩, .F, by decide, by decide, rfl, rfl⟩

/-- `omega_cert_uniquely_determined` overclaims: the `I`-certificate satisfies all three
  axioms as well, so `Ω` is not the unique such certificate. -/
theorem omega_cert_not_unique (h : ℕ) :
    A1 ⟨h, .I⟩ ∧ A2 ⟨h, .I⟩ ∧ A3 ⟨h, .I⟩ ⟨h, .I⟩ ∧ (⟨h, .I⟩ : Cert).phase ≠ .F :=
  ⟨rfl, rfl, rfl, by simp⟩

end TDLean.Symbols.CoqCover42
