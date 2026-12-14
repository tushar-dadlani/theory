/-
  TDLean.AIML.Codec -- the encode/decode and symbol-learning files of `ai-ml/`.

  ORACLE: ai-ml/encoder.v, ai-ml/decoder.v, ai-ml/encoding_decoding_learning.v,
          ai-ml/learning_symbol_mapping.v

  WHAT THE ROCQ FILES DO. `encoder.v`/`decoder.v` encode a semiprime `n = p·q` by its sum
  `s = p+q` on a "half-step line" and recover `(p,q)` via the discriminant
  `s² − 4n = (q−p)²`. `encoding_decoding_learning.v` builds a 7-point Fano involution `T`
  (a fixed-point + a 3↔3 swap) and an exact encode/decode pipeline. `learning_symbol_mapping.v`
  learns a relational "same/different" bit over an arbitrary alphabet.

  FINDINGS.
  * The decoder identities are genuine: `(p+q)² − 4pq = (q−p)²`, `(s − (q−p))/2 = p`,
    `n/p = q`. Coq states round-trip only on five numeric examples; here it is a **general
    theorem** `decode_roundtrip` for every `0 < p ≤ q` (strengthened).
  * `encoder.v : h_encodes_sum` is **false** (and `Admitted`): it applies `from_halfstep`
    (a `/2`) to `s = p+q`, claiming `(p+q)/2 = p+q`. Refuted (`coq_h_encodes_sum_false`);
    the true fact is that the stored `h` already equals the sum.
  * The Fano operator `T` is a genuine involution with a unique fixed point and is a
    bijection; the pipeline round-trips both ways. Ported by `decide`.
  * `learning_symbol_mapping.v : learned_consistent_with_sym2` is **false** (and `Admitted`):
    `relational_info_bit` is `1` only at `(Zero,Zero)`, not at `(One,One)`, so it is not the
    sameness bit. Refuted (`coq_learned_consistent_false`); the correct learned-bit facts
    (`learned_same_is_halfstep`, `learned_diff_is_integer`, …) are ported.
-/
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring
import TDLean.Core.ListDecide
import TDLean.Core.NatLogSqrt

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.AIML.Codec

set_option linter.unusedVariables false

/-! ## I. Half-step encode / decode (encoder.v, decoder.v) -/

/-- Embed an integer into the half-step line (`×2`). Coq `to_halfstep`. -/
def toHalfstep (n : ℕ) : ℕ := n * 2
/-- Project back (`/2`). Coq `from_halfstep`. -/
def fromHalfstep (h : ℕ) : ℕ := h / 2

/-- **Round trip is lossless on whole numbers.**
  ORACLE: ai-ml/encoder.v : halfstep_lossless -/
theorem halfstep_lossless (n : ℕ) : fromHalfstep (toHalfstep n) = n := by
  unfold fromHalfstep toHalfstep; omega

/-- Discriminant `s² − 4n` (guarded), Coq `disc_at`. -/
def disc (s n : ℕ) : ℕ := if 4 * n ≤ s * s then s * s - 4 * n else 0

/-- **The discriminant of a valid semiprime is the squared factor gap `(q−p)²`.**
  ORACLE: ai-ml/decoder.v : traversal1_x_is_gap -/
theorem disc_is_gap_sq {p q : ℕ} (hlt : p < q) :
    (p + q) * (p + q) - 4 * (p * q) = (q - p) * (q - p) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hlt)
  have h1 : (p + (p + d)) * (p + (p + d)) = 4 * (p * (p + d)) + d * d := by ring
  have h2 : p + d - p = d := by omega
  rw [h1, h2]; omega

/-- **The `(s − x)/2 = p` recovery is exact** (`x = q − p`).
  ORACLE: ai-ml/decoder.v : traversal2_p_exact -/
theorem traversal_p_exact {p q : ℕ} (hle : p ≤ q) :
    ((p + q) - (q - p)) / 2 = p := by omega

/-- **The `h_encodes_sum` lemma is false.** Applying `fromHalfstep` (a `/2`) to the stored
  sum `s = p+q` cannot return `p+q` when `p+q > 0`.
  ORACLE: ai-ml/encoder.v : h_encodes_sum -/
theorem coq_h_encodes_sum_false :
    ¬ ∀ s : ℕ, 0 < s → fromHalfstep s = s := by
  intro h
  have := h 2 (by decide)
  unfold fromHalfstep at this
  omega

/-! ### The decoder pipeline (decoder.v) and a general round-trip -/

/-- Stored half-step encoding. Coq `HalfStepEncoding`. -/
structure HSE where
  n : ℕ
  h : ℕ

/-- Factor gap `x = √disc`. Coq `gaussian_to` via `gt_x`. -/
def gaussX (e : HSE) : ℕ := Nat.sqrt (disc e.h e.n)
/-- Recover `p = (s − x)/2`. Coq `gaussian_to_p`. -/
def decodeP (e : HSE) : ℕ := (e.h - gaussX e) / 2
/-- Recover `q = n/p`. Coq `gaussian_to_q`. -/
def decodeQ (e : HSE) (p : ℕ) : ℕ := if p = 0 then e.n else e.n / p
/-- Full decode. Coq `decode`. -/
def decode (e : HSE) : ℕ × ℕ := (decodeP e, decodeQ e (decodeP e))

/-- **General decoder correctness** — the exact factors are recovered for every semiprime
  with `0 < p ≤ q`. Coq proves this only for five numeric `Example`s (15, 21, 35, 77, 143);
  this is the universal theorem (strengthened).
  ORACLE: ai-ml/decoder.v : traversal1_x_is_gap, traversal2_p_exact, traversal2_q_exact,
  roundtrip_15, roundtrip_21, roundtrip_35, roundtrip_77, roundtrip_143 -/
theorem decode_roundtrip {p q : ℕ} (hp : 0 < p) (hle : p ≤ q) :
    decode ⟨p * q, p + q⟩ = (p, q) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have key : (p + (p + d)) * (p + (p + d)) = 4 * (p * (p + d)) + d * d := by ring
  have hdisc : disc (p + (p + d)) (p * (p + d)) = d * d := by
    unfold disc; rw [if_pos (by omega)]; omega
  have hx : gaussX ⟨p * (p + d), p + (p + d)⟩ = d := by
    unfold gaussX; simp only [hdisc]; exact TDLean.Core.NatLogSqrt.sqrt_eq d
  have hpp : decodeP ⟨p * (p + d), p + (p + d)⟩ = p := by
    dsimp [decodeP]; rw [hx]; omega
  have hqq : decodeQ ⟨p * (p + d), p + (p + d)⟩ p = p + d := by
    dsimp [decodeQ]; rw [if_neg (by omega)]; exact Nat.mul_div_cancel_left (p + d) hp
  unfold decode; rw [hpp, hqq]

/-! ## II. The 7-point Fano involution (encoding_decoding_learning.v) -/

/-- `(2·rank + bit) mod 2 = bit` for a one-bit payload. Coq `encode_mod2`. -/
theorem encode_mod2 (rank ib : ℕ) (h : ib ≤ 1) : (2 * rank + ib) % 2 = ib := by omega
/-- `(2·rank + bit) / 2 = rank`. Coq `encode_div2`. -/
theorem encode_div2 (rank ib : ℕ) (h : ib ≤ 1) : (2 * rank + ib) / 2 = rank := by omega

/-- The 7 Fano points: 3 inputs, the diagonal, 3 outputs. Coq `FanoPoint`. -/
inductive FanoPoint where
  | I_in | N_in | F_in | Map | I_out | N_out | F_out
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum FanoPoint :=
  ⟨FanoPoint.enumList, fun x => List.mem_of_getElem? (FanoPoint.enumList_getElem?_ctorIdx_eq x)⟩

open FanoPoint

/-- The diagonal operator `T` (encode ↔ decode, `Map` fixed). Coq `T`. -/
def T : FanoPoint → FanoPoint
  | I_in => I_out | N_in => N_out | F_in => F_out | Map => Map
  | I_out => I_in | N_out => N_in | F_out => F_in

/-- **`T` is an involution, has `Map` as its unique fixed point, and is a bijection.**
  ORACLE: ai-ml/encoding_decoding_learning.v : T_involution, T_fixed_point,
  T_no_other_fixed_points, T_bijective, T_surjective -/
theorem T_involution_and_fixed :
    (∀ p, T (T p) = p) ∧ (∀ p, T p = p → p = Map) ∧
    (∀ p q, T p = T q → p = q) := by decide

theorem T_surjective (q : FanoPoint) : ∃ p, T p = q :=
  ⟨T q, by cases q <;> rfl⟩

/-! ### The encode/decode pipeline over 3-symbol sets -/

inductive InSym where | I_in | N_in | F_in deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum InSym :=
  ⟨InSym.enumList, fun x => List.mem_of_getElem? (InSym.enumList_getElem?_ctorIdx_eq x)⟩
inductive OutSym where | I_out | N_out | F_out deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum OutSym :=
  ⟨OutSym.enumList, fun x => List.mem_of_getElem? (OutSym.enumList_getElem?_ctorIdx_eq x)⟩

/-- Coq `encode_input`: positions 0,1,2. -/
def encodeInput : InSym → ℕ
  | .I_in => 0 | .N_in => 1 | .F_in => 2
/-- Coq `encode_output`: positions 4,5,6. -/
def encodeOutput : OutSym → ℕ
  | .I_out => 4 | .N_out => 5 | .F_out => 6

/-- Coq `pipeline_encode`. -/
def pipelineEncode : InSym → OutSym
  | .I_in => .I_out | .N_in => .N_out | .F_in => .F_out
/-- Coq `pipeline_decode`. -/
def pipelineDecode : OutSym → InSym
  | .I_out => .I_in | .N_out => .N_in | .F_out => .F_in

/-- **Input/output encodings are injective and disjoint, and the pipeline round-trips both
  ways.** The full `MASTER_ENCODING_PIPELINE`, by decision over the finite symbol sets.
  ORACLE: ai-ml/encoding_decoding_learning.v : input_encoding_injective,
  output_encoding_injective, input_output_disjoint, pipeline_roundtrip,
  pipeline_roundtrip_rev, MASTER_ENCODING_PIPELINE -/
theorem master_encoding_pipeline :
    (∀ a b : InSym, encodeInput a = encodeInput b → a = b) ∧
    (∀ a b : OutSym, encodeOutput a = encodeOutput b → a = b) ∧
    (∀ (s : InSym) (t : OutSym), encodeInput s ≠ encodeOutput t) ∧
    (∀ s : InSym, pipelineDecode (pipelineEncode s) = s) ∧
    (∀ s : OutSym, pipelineEncode (pipelineDecode s) = s) := by decide

/-! ## III. Relational symbol learning (learning_symbol_mapping.v) -/

/-- Learned relational bit over an arbitrary alphabet: `1` iff same as context. Coq
  `learned_bit`. -/
def learnedBit {U : Type} [DecidableEq U] (ctx sym : U) : ℕ :=
  if ctx = sym then 1 else 0

/-- Coq `encode_learned`. -/
def encodeLearned {U : Type} [DecidableEq U] (rank : ℕ) (ctx sym : U) : ℕ :=
  2 * rank + learnedBit ctx sym

/-- **Repeated symbol ⇒ odd (half-step) position.**
  ORACLE: ai-ml/learning_symbol_mapping.v : learned_same_is_halfstep,
  master_learning_theorem -/
theorem learned_same_is_halfstep {U : Type} [DecidableEq U] (rank : ℕ) (u : U) :
    encodeLearned rank u u = 2 * rank + 1 := by
  unfold encodeLearned learnedBit; rw [if_pos rfl]

/-- **Different symbol ⇒ even (integer) position.**
  ORACLE: ai-ml/learning_symbol_mapping.v : learned_diff_is_integer -/
theorem learned_diff_is_integer {U : Type} [DecidableEq U] (rank : ℕ) {u v : U}
    (h : u ≠ v) : encodeLearned rank u v = 2 * rank := by
  unfold encodeLearned learnedBit; rw [if_neg h]; omega

/-- **Positional relativity: the same symbol lands differently after different contexts.**
  ORACLE: ai-ml/learning_symbol_mapping.v : same_symbol_context_determines_position -/
theorem context_determines_position {U : Type} [DecidableEq U] (rank : ℕ) {u v : U}
    (h : u ≠ v) : encodeLearned rank u u ≠ encodeLearned rank v u := by
  rw [learned_same_is_halfstep, learned_diff_is_integer rank (Ne.symm h)]
  omega

/-- **Relabelling by a sameness-preserving map leaves the encoding invariant.**
  ORACLE: ai-ml/learning_symbol_mapping.v : learned_encoding_relabel_invariant -/
theorem relabel_invariant {U : Type} [DecidableEq U] (rank : ℕ) (u v : U) (f : U → U)
    (hf : ∀ x y : U, (x = y) ↔ (f x = f y)) :
    encodeLearned rank u v = encodeLearned rank (f u) (f v) := by
  unfold encodeLearned learnedBit
  by_cases h : u = v
  · rw [if_pos h, if_pos ((hf u v).mp h)]
  · rw [if_neg h, if_neg (fun hc => h ((hf u v).mpr hc))]

/-! ### The Sym2 consistency claim is false -/

inductive Sym2 where | zero | one deriving DecidableEq, Fintype

/-- Coq `the_law`. -/
def theLaw : Sym2 → Sym2 → Sym2
  | .zero, .zero => .one
  | .one, .one => .zero
  | .zero, .one => .zero
  | .one, .zero => .zero

/-- Coq `relational_info_bit`: `1` only when `the_law = One`, i.e. only at `(Zero,Zero)`. -/
def relBit (ctx sym : Sym2) : ℕ := match theLaw ctx sym with | .one => 1 | .zero => 0

/-- Coq `encode_relational`. -/
def encodeRel (rank : ℕ) (ctx sym : Sym2) : ℕ := 2 * rank + relBit ctx sym

/-- Coq `same_Sym2`. -/
def sameSym2 : Sym2 → Sym2 → Bool
  | .zero, .zero => true | .one, .one => true | _, _ => false

/-- **`learned_consistent_with_sym2` is false.** `relational_info_bit` does not coincide
  with the sameness bit: at `(One,One)` the law is `Zero` (bit `0`) but they are "same"
  (bit `1`).
  ORACLE: ai-ml/learning_symbol_mapping.v : learned_consistent_with_sym2 -/
theorem coq_learned_consistent_false :
    ¬ ∀ (rank : ℕ) (a b : Sym2),
        encodeRel rank a b = 2 * rank + (if sameSym2 a b then 1 else 0) := by
  intro h
  have := h 0 Sym2.one Sym2.one
  simp [encodeRel, relBit, theLaw, sameSym2] at this

end TDLean.AIML.Codec
