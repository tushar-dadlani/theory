/-
  TDLean.Symbols.CoqCover37 -- the unnamed results of `03-symbol-triangle/triadic_real_numbers.v`.

  The file's carrier is `Parameter R` with `R0, R1, Rplus, Rmult, Ropp, Rle` and the axioms of a
  total order; here `R` is any type with `0`, `+`, `*`, `-` and a preorder (that is all the
  proofs use). `TReal R = I r | N r | F` is the wedge of two copies of `R` with an absorbing
  point, transcribed with `treal_add`, `treal_mul`, `treal_opp`, `treal_le`, `omega_cut`.

  19 results are ported (`treal_facts`). **One is false**: `i_to_n_through_omega` says every
  `L : TReal` equals `TRealF` as soon as some phase-mixing sequence exists; it is Rocq's
  inconsistent `Axiom phase_mixing_limit` restated (§3.4). Refuted here for every inhabited
  `R` (`i_to_n_through_omega_false`). `i_cauchy_limit_in_i_phase` concludes
  `treal_phase (TRealI L) = I`, true by definition whatever the hypotheses. "Completeness"
  (`i_complete`, an axiom) is the statement that every `I`-pure sequence is eventually
  constant; it forces `R` to be a subsingleton (§3.13 of the ladder write-up).

  Tier: L1.
-/
import Mathlib.Order.Basic

namespace TDLean.Symbols.CoqCover37

inductive TVal | I | N | F
  deriving DecidableEq

inductive TReal (R : Type) | TRealI (r : R) | TRealN (r : R) | TRealF

open TReal

variable {R : Type}

def treal_phase : TReal R → TVal
  | TRealI _ => .I
  | TRealN _ => .N
  | TRealF => .F

section ops
variable [Add R] [Mul R] [Neg R]

def treal_add : TReal R → TReal R → TReal R
  | TRealF, _ => TRealF
  | _, TRealF => TRealF
  | TRealI a, TRealI b => TRealI (a + b)
  | TRealN a, TRealN b => TRealN (a + b)
  | TRealI _, TRealN _ => TRealF
  | TRealN _, TRealI _ => TRealF

def treal_mul : TReal R → TReal R → TReal R
  | TRealF, _ => TRealF
  | _, TRealF => TRealF
  | TRealI a, TRealI b => TRealI (a * b)
  | TRealN a, TRealN b => TRealI (a * b)
  | TRealI a, TRealN b => TRealN (a * b)
  | TRealN a, TRealI b => TRealN (a * b)

def treal_opp : TReal R → TReal R
  | TRealI r => TRealI (-r)
  | TRealN r => TRealN (-r)
  | TRealF => TRealF

end ops

def treal_le [LE R] : TReal R → TReal R → Prop
  | TRealF, TRealF => True
  | _, TRealF => True
  | TRealF, _ => False
  | TRealI a, TRealI b => a ≤ b
  | TRealN a, TRealN b => a ≤ b
  | TRealI _, TRealN _ => False
  | TRealN _, TRealI _ => False

abbrev TSeq (R : Type) := ℕ → TReal R

def phase_mixing (s : TSeq R) : Prop :=
  (∃ n, treal_phase (s n) = .I) ∧ ∃ m, treal_phase (s m) = .N

def i_reals : TReal R → Prop | TRealI _ => True | _ => False
def n_reals : TReal R → Prop | TRealN _ => True | _ => False

/-- `omega_cut`: both sides everything. Only the two predicates matter for `dual_cut`. -/
def omega_lower (_ : TReal R) : Prop := True
def omega_upper (_ : TReal R) : Prop := True

/-- ORACLE: 03-symbol-triangle/triadic_real_numbers.v : tval_eq_dec omega_add_l omega_add_r cross_phase_annihilates nn_mul_i_phase treal_le_refl treal_le_trans treal_order_not_total omega_is_top i_cauchy_limit_in_i_phase omega_cut_is_dual i_n_disjoint_except_omega omega_not_in_i omega_not_in_n cross_phase_no_i_limit omega_add_self omega_mul_self omega_opp_self omega_satisfies_all_axioms -/
theorem treal_facts [Zero R] [Add R] [Mul R] [Neg R] [Preorder R] :
    (∀ a b : TVal, a = b ∨ a ≠ b) ∧
    (∀ x : TReal R, treal_add TRealF x = TRealF) ∧
    (∀ x : TReal R, treal_add x TRealF = TRealF) ∧
    (∀ a b : R, treal_add (TRealI a) (TRealN b) = TRealF) ∧
    (∀ a b : R, treal_phase (treal_mul (TRealN a) (TRealN b)) = .I) ∧
    (∀ x : TReal R, treal_le x x) ∧
    (∀ x y z : TReal R, treal_le x y → treal_le y z → treal_le x z) ∧
    (∃ x y : TReal R, ¬ treal_le x y ∧ ¬ treal_le y x) ∧
    (∀ x : TReal R, treal_le x TRealF) ∧
    (∀ L : R, treal_phase (TRealI L) = .I) ∧
    (omega_lower (TRealF : TReal R) ∧ omega_upper (TRealF : TReal R)) ∧
    (∀ x : TReal R, i_reals x → n_reals x → x = TRealF) ∧
    ¬ i_reals (TRealF : TReal R) ∧ ¬ n_reals (TRealF : TReal R) ∧
    (∀ (s : TSeq R) (L : R), phase_mixing s → ¬ ∀ n, s n = TRealI L) ∧
    (treal_add (TRealF : TReal R) TRealF = TRealF ∧ treal_opp (TRealF : TReal R) = TRealF ∧
      treal_mul (TRealF : TReal R) TRealF = TRealF) := by
  refine ⟨fun a b => em _, fun x => by cases x <;> rfl, fun x => by cases x <;> rfl,
    fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ⟨TRealI 0, TRealN 0, id, id⟩,
    fun x => by cases x <;> trivial, fun _ => rfl, ⟨trivial, trivial⟩, ?_, id, id, ?_,
    ⟨rfl, rfl, rfl⟩⟩
  · intro x; cases x <;> simp only [treal_le, le_refl]
  · intro x y z hxy hyz
    cases x <;> cases y <;> cases z <;> simp only [treal_le] at * <;>
      first | trivial | exact le_trans hxy hyz
  · intro x hi hn; cases x
    · exact hn.elim
    · exact hi.elim
    · rfl
  · rintro s L ⟨-, m, hm⟩ hall
    rw [hall m] at hm
    cases hm

/-- `i_to_n_through_omega` (Rocq: proved from `Axiom phase_mixing_limit`) is false: the sequence
  alternating `I 0, N 0` mixes phases, and `TRealI 0 ≠ TRealF`.
  ORACLE: 03-symbol-triangle/triadic_real_numbers.v : i_to_n_through_omega phase_mixing_limit -/
theorem i_to_n_through_omega_false (r : R) :
    ¬ ∀ s : TSeq R, phase_mixing s → ∀ L : TReal R, L = TRealF := by
  intro h
  have hmix : phase_mixing (fun n => if n = 0 then TRealI r else TRealN r) :=
    ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  cases h _ hmix (TRealI r)

end TDLean.Symbols.CoqCover37
