/-
  TDLean.AIML.LearningDiamond -- the three-symbol "field" `{I, N, F}` of
  `ai-ml/DiamondLearning.v` and `ai-ml/FieldDerivedClassifier.v`, identified with the
  multiplicative monoid `{1, -1, 0} ⊂ ℤ`, and what that says about "training".

  ORACLE: ai-ml/DiamondLearning.v, ai-ml/FieldDerivedClassifier.v

  WHAT THE ROCQ FILES DO. Both define the same operation on `Sym3 = {I, N, F}`
  (`field3`, `triadic_op`): `I` neutral, `N·N = I`, `F` absorbing. `DiamondLearning.v` takes
  "tensors" `Axis × Op × Inv → Sym3` (3·4·7 = 84 cells), a fixed "diamond" tensor `D`, and
  "training" `learn_iter M n` = `n` cellwise products with `D`; it proves table facts and
  says "TRAINING = iterating the composition until M_out is a fixed point".
  `FieldDerivedClassifier.v` classifies a token by its length `n`
  (`n % 3 = 0 → F`, else even → `I`, odd → `N`), folds a sentence with `triadic_op`, and
  proves period 6 and table facts. No axioms, no Admitted, in either file.

  FINDINGS.
  * `Sym3` is the monoid `({1,-1,0}, ×)`: `I ↦ 1`, `N ↦ -1`, `F ↦ 0` is an injective
    multiplicative map (`toInt_field3`, `toInt_injective`); so `field3` is commutative and
    associative (`field3_comm`, `field3_assoc`), which neither file states.
  * **Training never reaches a fixed point** from the identity prior: `learn_iter T_id n`
    is `D^n`, and the cell `(I, Pos, In_N)` alternates `N, I, N, ...`
    (`training_never_converges`). The fixed points of `learn_step` are exactly the tensors
    that are `F` wherever `D ≠ I` (`isFixedPoint_iff`); iteration is 2-periodic after
    the first step (`learnIter_periodic`).
  * The sentence fold is `F` **iff** some token length is a multiple of `3`
    (`fieldFold_eq_F_iff`, strengthening `any_F_absorbs` with its converse); otherwise it is
    the parity of the number of odd lengths.
  * `FieldDerivedClassifier.v:157 double_odd_is_I` proves `True`; its name is false: odd
    vowel count always gives `N` when `3 ∤ n` (`double_odd_is_N`). The "balanced 1/3 : 1/3 :
    1/3" comment (`:473`) is true over a period (`field_balanced`); the CRT bijection
    `n ↦ (n mod 3, n mod 2)` on `[0,6)` is checked (`crt_six`).
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TDLean.AIML.LearningDiamond

/-! ## The three-symbol monoid -/

/-- `Sym3` (`S_I`, `S_N`, `S_F`; `I_s`, `N_s`, `F_s`). -/
inductive Sym3
  | I | N | F
  deriving DecidableEq

open Sym3

/-- `field3` = `triadic_op`. -/
def field3 : Sym3 → Sym3 → Sym3
  | I, x => x
  | x, I => x
  | N, N => I
  | F, _ => F
  | _, F => F

/-- `I ↦ 1`, `N ↦ -1`, `F ↦ 0`. -/
def toInt : Sym3 → ℤ
  | I => 1
  | N => -1
  | F => 0

/-- **`field3` is multiplication in `{1,-1,0}`.**
  ORACLE: ai-ml/DiamondLearning.v : field3_I_left, field3_I_right, field3_NN, field3_F_left,
  field3_F_right -/
theorem toInt_field3 (a b : Sym3) : toInt (field3 a b) = toInt a * toInt b := by
  cases a <;> cases b <;> rfl

theorem toInt_injective : Function.Injective toInt := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- `field3` is commutative (absent in both files).
  ORACLE: ai-ml/DiamondLearning.v : field3, ai-ml/FieldDerivedClassifier.v : triadic_op -/
theorem field3_comm (a b : Sym3) : field3 a b = field3 b a := by
  cases a <;> cases b <;> rfl

/-- `field3` is associative (absent in both files).
  ORACLE: ai-ml/DiamondLearning.v : field3, T_compose -/
theorem field3_assoc (a b c : Sym3) : field3 (field3 a b) c = field3 a (field3 b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## Tensors and training -/

inductive Axis
  | I | N | F
  deriving DecidableEq

inductive Op
  | pos | dir | mag | phase
  deriving DecidableEq

inductive Inv
  | inI | inN | inF | mp | otI | otN | otF
  deriving DecidableEq

/-- A `3 × 4 × 7` tensor of symbols. -/
abbrev Tensor := Axis → Op → Inv → Sym3

def invAxis : Inv → Axis
  | .inI | .otI | .mp => .I
  | .inN | .otN => .N
  | .inF | .otF => .F

/-- `tensor_from_diamond`. -/
def diamond : Tensor := fun a o i =>
  match o with
  | .phase => F
  | _ =>
    match a, invAxis i with
    | .F, _ => F
    | _, .F => F
    | .I, .I => I
    | .N, .N => I
    | .I, .N => N
    | .N, .I => N

/-- `T_id`. -/
def tId : Tensor := fun _ _ _ => I

/-- `learn_step`: cellwise product with the diamond. -/
def learnStep (M : Tensor) : Tensor := fun a o i => field3 (M a o i) (diamond a o i)

/-- `learn_iter`. -/
def learnIter (M : Tensor) (n : ℕ) : Tensor := learnStep^[n] M

theorem toInt_learnIter (M : Tensor) (n : ℕ) (a : Axis) (o : Op) (i : Inv) :
    toInt (learnIter M n a o i) = toInt (M a o i) * toInt (diamond a o i) ^ n := by
  induction n with
  | zero => simp [learnIter]
  | succ n ih =>
    have : learnIter M (n + 1) = learnStep (learnIter M n) :=
      Function.iterate_succ_apply' _ _ _
    rw [this, learnStep, toInt_field3, ih, pow_succ, mul_assoc]

/-- **The fixed points of `learn_step`** are the tensors equal to `F` wherever the diamond
  is not `I`.
  ORACLE: ai-ml/DiamondLearning.v : is_fixed_point, tensor_eq -/
theorem isFixedPoint_iff (M : Tensor) :
    learnStep M = M ↔ ∀ a o i, diamond a o i = I ∨ M a o i = F := by
  constructor
  · intro h a o i
    have := congrFun (congrFun (congrFun h a) o) i
    revert this; simp only [learnStep]
    cases M a o i <;> cases diamond a o i <;> simp [field3]
  · intro h; funext a o i
    rcases h a o i with h | h
    · simp only [learnStep, h]; cases M a o i <;> rfl
    · simp only [learnStep, h]; cases diamond a o i <;> rfl

/-- **Training is 2-periodic after one step** (`D³ = D` cellwise).
  ORACLE: ai-ml/DiamondLearning.v : learn_iter, learn_step_endo -/
theorem learnIter_periodic (M : Tensor) (n : ℕ) : learnIter M (n + 3) = learnIter M (n + 1) := by
  funext a o i
  apply toInt_injective
  rw [toInt_learnIter, toInt_learnIter]
  rcases diamond a o i <;> simp only [toInt] <;> ring

/-- **Training from the identity prior never reaches a fixed point** (the file's
  "TRAINING = iterating until M_out is a fixed point"): the cell `(I, Pos, In_N)` of
  `learn_iter T_id n` is `N^n`, which a further step flips.
  ORACLE: ai-ml/DiamondLearning.v : learn_iter, is_fixed_point, diamond_self_compose_cross_NN,
  diamond_self_compose_on_axis_I, DIAMOND_LEARNING -/
theorem training_never_converges (n : ℕ) : learnStep (learnIter tId n) ≠ learnIter tId n := by
  intro h
  have h1 := congrArg toInt (congrFun (congrFun (congrFun h .I) .pos) .inN)
  have h2 : learnStep (learnIter tId n) = learnIter tId (n + 1) :=
    (Function.iterate_succ_apply' _ _ _).symm
  rw [h2, toInt_learnIter, toInt_learnIter] at h1
  have hd : diamond .I .pos .inN = N := rfl
  simp only [hd, tId, toInt, one_mul, pow_succ] at h1
  have hsq : (-1 : ℤ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow, show (-1 : ℤ) * -1 = 1 from rfl, one_pow]
  have h0 : (-1 : ℤ) ^ n = 0 := by omega
  rw [h0] at hsq; exact absurd hsq (by decide)

/-- The table facts of `DIAMOND_LEARNING` (confirmed, trivial): `T_id` is neutral, the
  `F` tensor absorbs, the vertex reflection is a fixed-point-free involution, the Phase slot
  of the diamond is `F`.
  ORACLE: ai-ml/DiamondLearning.v : T_compose_id_left, T_compose_id_right,
  T_compose_null_left, reflect_involutive, reflect_no_fixed_vertex,
  diamond_phase_slot_is_F, phase_slot_absorbs, DIAMOND_LEARNING -/
theorem diamond_table (x : Sym3) (a : Axis) (i : Inv) :
    field3 I x = x ∧ field3 x I = x ∧ field3 F x = F ∧ diamond a .phase i = F := by
  cases x <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The length classifier -/

/-- `field_full`. -/
def fieldFull (n : ℕ) : Sym3 := if n % 3 = 0 then F else if n % 2 = 0 then I else N

/-- `field_fold`. -/
def fieldFold (l : List ℕ) : Sym3 := (l.map fieldFull).foldl field3 I

/-- `field_full` depends on `n mod 6` and takes each value on two residues (confirmed;
  the "balanced" claim is the second part).
  ORACLE: ai-ml/FieldDerivedClassifier.v : field_period_6, field_eq_F, field_eq_I, field_eq_N,
  field_total, field_partition, cycle_0, cycle_1, cycle_2, cycle_3, cycle_4, cycle_5,
  FIELD_DERIVED_CLASSIFIER -/
theorem field_period_6 (n : ℕ) : fieldFull (n + 6) = fieldFull n := by
  simp only [fieldFull]
  have h3 : (n + 6) % 3 = n % 3 := by omega
  have h2 : (n + 6) % 2 = n % 2 := by omega
  rw [h3, h2]

/-- The comment's "EQUAL DISTRIBUTION" over a period.
  ORACLE: ai-ml/FieldDerivedClassifier.v : field_period_6 -/
theorem field_balanced (s : Sym3) :
    ((Finset.range 6).filter fun n => fieldFull n = s).card = 2 := by
  cases s <;> decide

/-- CRT on `[0,6)`: every pair of residues mod 3 and mod 2 is hit by exactly one `n < 6`.
  ORACLE: ai-ml/FieldDerivedClassifier.v : crt_reconstruction, residue_bounded -/
theorem crt_six : ∀ a < 3, ∀ b < 2,
    ((Finset.range 6).filter fun n => n % 3 = a ∧ n % 2 = b).card = 1 := by
  decide

theorem toInt_foldl (l : List Sym3) (x : Sym3) :
    toInt (l.foldl field3 x) = toInt x * (l.map toInt).prod := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih => simp [List.foldl, ih, toInt_field3, mul_assoc]

/-- The product of the token values vanishes iff some token length is divisible by `3`
  (by induction, avoiding `List.prod_eq_zero_iff`, whose `ℤ` instance uses `Classical.choice`). -/
private theorem prod_toInt_fieldFull_eq_zero_iff :
    ∀ l : List ℕ, (l.map (toInt ∘ fieldFull)).prod = 0 ↔ ∃ n ∈ l, n % 3 = 0
  | [] => ⟨fun h => absurd h (by decide), fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | m :: t => by
      rw [List.map_cons, List.prod_cons]
      by_cases hm : m % 3 = 0
      · have hF : (toInt ∘ fieldFull) m = 0 := by
          show toInt (fieldFull m) = 0; unfold fieldFull; rw [if_pos hm]; rfl
        rw [hF, Int.zero_mul]
        exact iff_of_true rfl ⟨m, List.mem_cons_self .., hm⟩
      · have hu : (toInt ∘ fieldFull) m = 1 ∨ (toInt ∘ fieldFull) m = -1 := by
          show toInt (fieldFull m) = 1 ∨ toInt (fieldFull m) = -1
          unfold fieldFull; rw [if_neg hm]; split
          · exact Or.inl rfl
          · exact Or.inr rfl
        have ht : (∃ n ∈ t, n % 3 = 0) ↔ ∃ n ∈ m :: t, n % 3 = 0 :=
          ⟨fun ⟨n, hn, h⟩ => ⟨n, List.mem_cons_of_mem _ hn, h⟩, fun ⟨n, hn, h⟩ =>
            (List.mem_cons.1 hn).elim (fun e => absurd (e ▸ h) hm) (fun hn => ⟨n, hn, h⟩)⟩
        rw [← ht, ← prod_toInt_fieldFull_eq_zero_iff t]
        rcases hu with hu | hu <;> rw [hu] <;> constructor <;> intro h <;> omega

/-- **The sentence fold is `F` iff some token length is divisible by `3`**
  (`any_F_absorbs` and its converse).
  ORACLE: ai-ml/FieldDerivedClassifier.v : any_F_absorbs, fold_from_F, fold_field_tokens,
  field_fold -/
theorem fieldFold_eq_F_iff (l : List ℕ) : fieldFold l = F ↔ ∃ n ∈ l, n % 3 = 0 := by
  have key : fieldFold l = F ↔ toInt (fieldFold l) = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => toInt_injective (by rw [h]; rfl)⟩
  rw [key, fieldFold, toInt_foldl, List.map_map, show toInt I = 1 from rfl, one_mul,
    prod_toInt_fieldFull_eq_zero_iff]

/-- `field_classify` (two-coordinate version). -/
def fieldClassify (n v : ℕ) : Sym3 :=
  let r := (n % 3) * 2 + v % 2
  if r = 0 then F else if r % 2 = 1 then N else I

/-- **`double_odd_is_I` is misnamed** (its Rocq statement is `True`): an odd vowel count
  gives `N` whenever `3 ∤ n`.
  ORACLE: ai-ml/FieldDerivedClassifier.v : double_odd_is_I, F_detection,
  multiples_of_6_are_F, classify_valid -/
theorem double_odd_is_N (n v : ℕ) (hv : v % 2 = 1) : fieldClassify n v = N := by
  simp only [fieldClassify]
  rw [if_neg (by omega), if_pos (by omega)]

end TDLean.AIML.LearningDiamond
