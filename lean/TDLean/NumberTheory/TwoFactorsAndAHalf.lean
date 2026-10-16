/-
  TDLean.NumberTheory.TwoFactorsAndAHalf

  ORACLE: number-theory/TwoFactorsAndAHalf.v

  What the Rocq file proves. With `encode r i = 2 * r + i`, `decode_rank pos = pos / 2`,
  `decode_info pos = pos % 2`, `decode_doubled pos = pos - pos % 2` on `ℕ`:
  division with remainder by 2, i.e. `pos = 2 * (pos / 2) + pos % 2` with `pos % 2 < 2`
  (`Nat.div_add_mod`), and its uniqueness (`encode` is injective on `ℕ × {0, 1}`).

  mathlib identification.
  * `twoFactorsEquiv : ℕ ≃ ℕ × Fin 2` is mathlib's `Nat.divModEquiv 2`; its forward map is
    `(decode_rank, decode_info)` and its inverse is `encode` (`twoFactorsEquiv_apply`,
    `twoFactorsEquiv_symm_apply`). The whole file is this one bijection.
  * `encode r i = Nat.bit b r` for the bit `b` with `b.toNat = i` (`encode_eq_bit`), so
    `decode_rank = Nat.div2` and `decode_info = (Nat.bodd ·).toNat` (`decode_rank_eq_div2`,
    `decode_info_eq_bodd`).

  Findings.
  * "Three ingredients, each recovered independently": only two are independent. The
    "doubled component" is `decode_doubled pos = 2 * decode_rank pos` (`decode_doubled_eq`):
    the factor 2 is a constant, not a recovered datum.
  * The bound `i ≤ 1` in `recover_*` / `encoding_injective` is essential:
    `encode 0 2 = encode 1 0` (`encode_not_injective_without_bound`).
  * `half_step_doesnt_affect_rank` and `rank_doesnt_affect_half_step` are corollaries of
    `recover_rank` / `recover_info` (both sides reduce to the same literal).
  * Interpretations ("I-axis coordinate", "orthogonal selector", "those three operations
    span the framework") are prose; nothing beyond `Nat.divModEquiv 2` is proved.
-/
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TDLean.NumberTheory.TwoFactorsAndAHalf

/-! ## Part 1: the encoding and the three decoders (verbatim) -/

/-- ORACLE: number-theory/TwoFactorsAndAHalf.v : encode. -/
def encode (rank info_bit : ℕ) : ℕ := 2 * rank + info_bit

/-- ORACLE: number-theory/TwoFactorsAndAHalf.v : decode_rank. -/
def decode_rank (pos : ℕ) : ℕ := pos / 2

/-- ORACLE: number-theory/TwoFactorsAndAHalf.v : decode_info. -/
def decode_info (pos : ℕ) : ℕ := pos % 2

/-- ORACLE: number-theory/TwoFactorsAndAHalf.v : decode_doubled. -/
def decode_doubled (pos : ℕ) : ℕ := pos - pos % 2

/-! ## Part 2: recovery -/

/-- ORACLE: number-theory/TwoFactorsAndAHalf.v : recover_rank. -/
theorem recover_rank (r i : ℕ) (hi : i ≤ 1) : decode_rank (encode r i) = r := by
  unfold decode_rank encode; omega

/-- ORACLE: number-theory/TwoFactorsAndAHalf.v : recover_info. -/
theorem recover_info (r i : ℕ) (hi : i ≤ 1) : decode_info (encode r i) = i := by
  unfold decode_info encode; omega

/-- ORACLE: number-theory/TwoFactorsAndAHalf.v : recover_doubled. -/
theorem recover_doubled (r i : ℕ) (hi : i ≤ 1) : decode_doubled (encode r i) = 2 * r := by
  unfold decode_doubled encode; omega

/-- The "doubled component" carries no information of its own: it is twice the rank. -/
theorem decode_doubled_eq (pos : ℕ) : decode_doubled pos = 2 * decode_rank pos := by
  unfold decode_doubled decode_rank; omega

/-! ## Part 3: independence -/

/-- ORACLE: number-theory/TwoFactorsAndAHalf.v : half_step_doesnt_affect_rank.
  Both sides equal `r` by `recover_rank`. -/
theorem half_step_doesnt_affect_rank (r : ℕ) :
    decode_rank (encode r 0) = decode_rank (encode r 1) := by
  rw [recover_rank r 0 (by omega), recover_rank r 1 le_rfl]

/-- ORACLE: number-theory/TwoFactorsAndAHalf.v : rank_doesnt_affect_half_step.
  Both sides equal `i` by `recover_info`. -/
theorem rank_doesnt_affect_half_step (r1 r2 i : ℕ) (hi : i ≤ 1) :
    decode_info (encode r1 i) = decode_info (encode r2 i) := by
  rw [recover_info r1 i hi, recover_info r2 i hi]

/-! ## Part 4: reconstruction -/

/-- ORACLE: number-theory/TwoFactorsAndAHalf.v : reconstruct.
  This is `Nat.div_add_mod pos 2`, read backwards. -/
theorem reconstruct (pos : ℕ) : pos = encode (decode_rank pos) (decode_info pos) :=
  (Nat.div_add_mod pos 2).symm

/-! ## Part 5: injectivity -/

/-- ORACLE: number-theory/TwoFactorsAndAHalf.v : encoding_injective. -/
theorem encoding_injective (r1 r2 i1 i2 : ℕ) (h1 : i1 ≤ 1) (h2 : i2 ≤ 1)
    (heq : encode r1 i1 = encode r2 i2) : r1 = r2 ∧ i1 = i2 := by
  unfold encode at heq; exact ⟨by omega, by omega⟩

/-- The bound `i ≤ 1` cannot be dropped: `encode 0 2 = encode 1 0`. -/
theorem encode_not_injective_without_bound :
    encode 0 2 = encode 1 0 ∧ (0, 2) ≠ (1, 0) := by
  decide

/-! ## Part 6: the grand theorem -/

/-- ORACLE: number-theory/TwoFactorsAndAHalf.v : two_factors_and_a_half_step.
  Division with remainder by 2; the second and third conjuncts are definitional. -/
theorem two_factors_and_a_half_step (pos : ℕ) :
    let r := decode_rank pos
    let b := decode_info pos
    pos = 2 * r + b ∧ r = pos / 2 ∧ b = pos % 2 ∧ (b = 0 ∨ b = 1) ∧ pos = encode r b := by
  intro r b
  refine ⟨reconstruct pos, rfl, rfl, Nat.mod_two_eq_zero_or_one pos, reconstruct pos⟩

/-! ## mathlib identification -/

/-- The whole file as one bijection: mathlib's `Nat.divModEquiv 2 : ℕ ≃ ℕ × Fin 2`. -/
def twoFactorsEquiv : ℕ ≃ ℕ × Fin 2 := Nat.divModEquiv 2

/-- The forward map of `Nat.divModEquiv 2` is `(decode_rank, decode_info)`. -/
theorem twoFactorsEquiv_apply (pos : ℕ) :
    twoFactorsEquiv pos = (decode_rank pos, ⟨decode_info pos, Nat.mod_lt _ (by norm_num)⟩) := by
  ext <;> simp [twoFactorsEquiv, decode_rank, decode_info]

/-- The inverse map of `Nat.divModEquiv 2` is `encode`. -/
theorem twoFactorsEquiv_symm_apply (r : ℕ) (i : Fin 2) :
    twoFactorsEquiv.symm (r, i) = encode r i := by
  simp [twoFactorsEquiv, encode, Nat.mul_comm]

/-- `encode` is mathlib's `Nat.bit`. -/
theorem encode_eq_bit (b : Bool) (r : ℕ) : encode r b.toNat = Nat.bit b r :=
  (Nat.bit_val b r).symm

/-- `decode_rank` is `Nat.div2`. -/
theorem decode_rank_eq_div2 (pos : ℕ) : decode_rank pos = Nat.div2 pos :=
  (Nat.div2_val pos).symm

/-- `decode_info` is the parity bit `Nat.bodd`. -/
theorem decode_info_eq_bodd (pos : ℕ) : decode_info pos = (Nat.bodd pos).toNat :=
  Nat.mod_two_of_bodd pos

end TDLean.NumberTheory.TwoFactorsAndAHalf
