/-
  TDLean.NumberTheory.CoqCover1 -- unnamed results of
  `number-systems/{BitwiseArbitraryInt,BigIntArith,NaturalNumbersPyramid}.v`.

  Core Lean only (no mathlib import). The Rocq bit-list library (LSB-first `list bool`)
  is transcribed definition by definition, so the statements below are about the same
  functions as in Rocq.

  Findings recorded here:
  * `BigIntArith.v : sub_self_zero` (Admitted, "requires a careful MSB-drop lemma") is
    TRUE: `a + twos_complement a` is always the list `0…01` (`add_twosComplement_self`).
  * `sub_bits_via_twos_complement`, `sub_uses_n_strand`, `div_step_remainder_bound`
    (all Admitted) are FALSE (`*_false`). The last one fails at the first step of a long
    division: partial remainder 1, next bit 1, divisor 1 gives remainder 1.
  * `sub_bits_nat` is not subtraction: `1 − 0` evaluates to `0` (`subBitsNat_one_zero`).
  * Rocq never proves that `big_mul_pos` multiplies; `mulAux_value` does.
  * `compare_bits_lsb_first` is not a comparison of values on non-trimmed lists
    (`compareBits_not_value`).
  * `NaturalNumbersPyramid.v`'s "square observer" `cell_of` does not determine `n mod 6`
    (`cell_of 0 = cell_of 2`), although the file says the square reads the full CRT
    position; the symbol `sym_of` does carry the CRT information of `ℤ/6`.
-/

namespace TDLean.NumberTheory.CoqCover1

/-! ## The three symbols of `BitwiseArbitraryInt.v` -/

inductive Sym3 where
  | I | N | F
  deriving DecidableEq, Repr

/-- Rocq's `triadic_op`. -/
def triadicOp : Sym3 → Sym3 → Sym3
  | .I, x => x
  | x, .I => x
  | .N, .N => .I
  | .F, _ => .F
  | _, .F => .F

/-- The value of a symbol in `({0, ±1}, ×)`: `F ↦ 0`, `I ↦ 1`, `N ↦ −1`. -/
def Sym3.toInt : Sym3 → Int
  | .I => 1
  | .N => -1
  | .F => 0

/-- The whole `triadic_op` table: `I` is a two-sided identity, `N ∘ N = I`, `F` absorbs.
ORACLE: number-systems/BitwiseArbitraryInt.v : triadic_I_left triadic_I_right triadic_N_involutive triadic_F_absorbs_left triadic_F_absorbs_right -/
theorem triadicOp_table :
    (∀ s, triadicOp .I s = s ∧ triadicOp s .I = s ∧ triadicOp .F s = .F ∧ triadicOp s .F = .F)
      ∧ triadicOp .N .N = .I := by
  refine ⟨fun s => ?_, rfl⟩
  cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- What the table is: multiplication on `{0, ±1}` (so it is associative and commutative,
which Rocq never checks). -/
theorem triadicOp_toInt (a b : Sym3) : (triadicOp a b).toInt = a.toInt * b.toInt := by
  cases a <;> cases b <;> rfl

/-! ## Half-step positions -/

def encodePos (rank infoBit : Nat) : Nat := 2 * rank + infoBit
def decodeRank (h : Nat) : Nat := h / 2
def decodeInfo (h : Nat) : Nat := h % 2

/-- ORACLE: number-systems/BitwiseArbitraryInt.v : encode_decode_rank encode_decode_info spec_encoding_unique -/
theorem encode_decode (r i : Nat) (hi : i ≤ 1) :
    decodeRank (encodePos r i) = r ∧ decodeInfo (encodePos r i) = i ∧
      ∀ r' i', i' ≤ 1 → encodePos r i = encodePos r' i' → r = r' ∧ i = i' := by
  unfold decodeRank decodeInfo encodePos
  refine ⟨by omega, by omega, fun r' i' _ h => ⟨by omega, by omega⟩⟩

/-! ## Bit lists (LSB first) -/

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * bitsToNat rest

structure BigInt where
  sign : Bool
  bits : List Bool

def BigZero : BigInt := ⟨false, []⟩

def getBit : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: rest, k + 1 => getBit rest k

def bitPosition (n : BigInt) (k : Nat) : Nat :=
  encodePos k (if getBit n.bits k then 1 else 0)

/-- ORACLE: number-systems/BitwiseArbitraryInt.v : bit_position_info_is_bit bit_position_rank_is_k -/
theorem bitPosition_decode (n : BigInt) (k : Nat) :
    decodeInfo (bitPosition n k) = (if getBit n.bits k then 1 else 0) ∧
      decodeRank (bitPosition n k) = k := by
  unfold bitPosition decodeInfo decodeRank encodePos
  generalize getBit n.bits k = b
  cases b
  · show (2 * k + 0) % 2 = 0 ∧ (2 * k + 0) / 2 = k
    exact ⟨by omega, by omega⟩
  · show (2 * k + 1) % 2 = 1 ∧ (2 * k + 1) / 2 = k
    exact ⟨by omega, by omega⟩

/-- ORACLE: number-systems/BitwiseArbitraryInt.v : beyond_bit_length_is_zero -/
theorem beyond_bit_length_is_zero (bits : List Bool) (k : Nat) (hk : bits.length ≤ k) :
    getBit bits k = false := by
  induction bits generalizing k with
  | nil => cases k <;> rfl
  | cons b rest ih =>
    cases k with
    | zero => simp at hk
    | succ k => exact ih k (by simp at hk; omega)

/-! ### Bitwise operations -/

def orBits : List Bool → List Bool → List Bool
  | [], bs => bs
  | a :: as, [] => a :: as
  | x :: xs, y :: ys => (x || y) :: orBits xs ys

def andBits : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, y :: ys => (x && y) :: andBits xs ys

def xorBits : List Bool → List Bool → List Bool
  | [], bs => bs
  | a :: as, [] => a :: as
  | x :: xs, y :: ys => (x ^^ y) :: xorBits xs ys

/-- ORACLE: number-systems/BitwiseArbitraryInt.v : bitwise_or_idempotent bitwise_or_comm bitwise_or_zero_right spec_or_comm -/
theorem orBits_laws :
    (∀ a, orBits a a = a) ∧ (∀ a b, orBits a b = orBits b a) ∧ (∀ a, orBits a [] = a) := by
  refine ⟨fun a => ?_, fun a b => ?_, fun a => ?_⟩
  · induction a with
    | nil => rfl
    | cons x xs ih => simp [orBits, ih]
  · induction a generalizing b with
    | nil => cases b <;> rfl
    | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys => simp [orBits, ih ys, Bool.or_comm]
  · cases a <;> rfl

/-- ORACLE: number-systems/BitwiseArbitraryInt.v : bitwise_and_idempotent bitwise_and_comm spec_and_comm -/
theorem andBits_laws : (∀ a, andBits a a = a) ∧ (∀ a b, andBits a b = andBits b a) := by
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · induction a with
    | nil => rfl
    | cons x xs ih => simp [andBits, ih]
  · induction a generalizing b with
    | nil => cases b <;> rfl
    | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys => simp [andBits, ih ys, Bool.and_comm]

/-- ORACLE: number-systems/BitwiseArbitraryInt.v : bitwise_xor_self_zero bitwise_xor_comm bitwise_xor_assoc spec_xor_self_zero -/
theorem xorBits_laws :
    (∀ a, xorBits a a = a.map (fun _ => false)) ∧ (∀ a b, xorBits a b = xorBits b a) ∧
      (∀ a b c, xorBits (xorBits a b) c = xorBits a (xorBits b c)) ∧
      (∀ a k, getBit (xorBits a a) k = false) := by
  have hself : ∀ a, xorBits a a = a.map (fun _ => false) := by
    intro a
    induction a with
    | nil => rfl
    | cons x xs ih => simp [xorBits, ih]
  refine ⟨hself, fun a b => ?_, fun a b c => ?_, fun a k => ?_⟩
  · induction a generalizing b with
    | nil => cases b <;> rfl
    | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys => simp [xorBits, ih ys, Bool.xor_comm]
  · induction a generalizing b c with
    | nil => rfl
    | cons x xs ih =>
      cases b with
      | nil => cases c <;> rfl
      | cons y ys =>
        cases c with
        | nil => rfl
        | cons z zs => simp [xorBits, ih ys zs]
  · rw [hself]
    induction a generalizing k with
    | nil => cases k <;> rfl
    | cons x xs ih => cases k with
      | zero => rfl
      | succ k => exact ih k

/-! ### Shifts -/

def prependZeros : Nat → List Bool → List Bool
  | 0, bits => bits
  | k + 1, bits => false :: prependZeros k bits

def dropBits : Nat → List Bool → List Bool
  | 0, bs => bs
  | _ + 1, [] => []
  | k + 1, _ :: rest => dropBits k rest

def bigShl (n : BigInt) (k : Nat) : BigInt := ⟨n.sign, prependZeros k n.bits⟩
def bigShr (n : BigInt) (k : Nat) : BigInt := ⟨n.sign, dropBits k n.bits⟩

/-- ORACLE: number-systems/BitwiseArbitraryInt.v : shl_then_shr big_shl_shr_identity shl_bit_length spec_shl_shr spec_shl_bit_length -/
theorem shl_shr (n : BigInt) (k : Nat) :
    dropBits k (prependZeros k n.bits) = n.bits ∧ bigShr (bigShl n k) k = n ∧
      (bigShl n k).bits.length = n.bits.length + k := by
  have h1 : ∀ bits, dropBits k (prependZeros k bits) = bits := by
    induction k with
    | zero => intro bits; rfl
    | succ k ih => intro bits; exact ih bits
  have h2 : ∀ bits, (prependZeros k bits).length = bits.length + k := by
    clear h1
    induction k with
    | zero => intro bits; rfl
    | succ k ih =>
      intro bits
      show (false :: prependZeros k bits).length = _
      rw [List.length_cons, ih]; omega
  refine ⟨h1 _, ?_, h2 _⟩
  cases n with
  | mk s b => simp [bigShr, bigShl, h1]

theorem bitsToNat_prependZeros (k : Nat) (bits : List Bool) :
    bitsToNat (prependZeros k bits) = bitsToNat bits * 2 ^ k := by
  induction k with
  | zero => simp [prependZeros]
  | succ k ih => simp [prependZeros, bitsToNat, ih, Nat.pow_succ]; rw [Nat.mul_comm 2, Nat.mul_assoc]

/-! ### Addition -/

def fullAdder (a b carry : Bool) : Bool × Bool :=
  ((a ^^ b) ^^ carry, (a && b) || ((a ^^ b) && carry))

def bv (b : Bool) : Nat := if b then 1 else 0

theorem bv_le (b : Bool) : bv b ≤ 1 := by cases b <;> decide

/-- ORACLE: number-systems/BitwiseArbitraryInt.v : full_adder_correct
ORACLE: number-systems/BigIntArith.v : full_adder_correct -/
theorem fullAdder_correct (a b c : Bool) :
    bv (fullAdder a b c).1 + 2 * bv (fullAdder a b c).2 = bv a + bv b + bv c := by
  cases a <;> cases b <;> cases c <;> rfl

def addCarryBits : List Bool → Bool → List Bool
  | [], carry => if carry then [true] else []
  | y :: ys, carry => (fullAdder false y carry).1 :: addCarryBits ys (fullAdder false y carry).2

def addBits : List Bool → List Bool → Bool → List Bool
  | [], bs, carry => addCarryBits bs carry
  | x :: xs, [], carry => (fullAdder x false carry).1 :: addBits xs [] (fullAdder x false carry).2
  | x :: xs, y :: ys, carry => (fullAdder x y carry).1 :: addBits xs ys (fullAdder x y carry).2

theorem bitsToNat_cons (b : Bool) (rest : List Bool) :
    bitsToNat (b :: rest) = bv b + 2 * bitsToNat rest := rfl

theorem addCarryBits_correct (b : List Bool) (carry : Bool) :
    bitsToNat (addCarryBits b carry) = bitsToNat b + bv carry := by
  induction b generalizing carry with
  | nil => cases carry <;> rfl
  | cons y ys ih =>
    simp only [addCarryBits, bitsToNat_cons, ih]
    cases y <;> cases carry <;> simp [fullAdder, bv] <;> omega

/-- Ripple-carry addition is addition.
ORACLE: number-systems/BitwiseArbitraryInt.v : add_bits_correct
ORACLE: number-systems/BigIntArith.v : add_bits_correct -/
theorem addBits_correct (a b : List Bool) (carry : Bool) :
    bitsToNat (addBits a b carry) = bitsToNat a + bitsToNat b + bv carry := by
  induction a generalizing b carry with
  | nil => simp only [addBits, addCarryBits_correct]; simp [bitsToNat]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [addBits, bitsToNat_cons, ih]
      cases x <;> cases carry <;> simp [fullAdder, bv, bitsToNat] <;> omega
    | cons y ys =>
      simp only [addBits, bitsToNat_cons, ih]
      cases x <;> cases y <;> cases carry <;> simp [fullAdder, bv] <;> omega

def bigAddPos (a b : BigInt) : BigInt := ⟨false, addBits a.bits b.bits false⟩

/-- ORACLE: number-systems/BitwiseArbitraryInt.v : big_add_pos_correct spec_add_correct -/
theorem bigAddPos_correct (a b : BigInt) :
    bitsToNat (bigAddPos a b).bits = bitsToNat a.bits + bitsToNat b.bits := by
  simp [bigAddPos, addBits_correct, bv]

/-! ### NOT and two's complement -/

def bitsNot (bits : List Bool) : List Bool := bits.map (!·)

def bigNot (n : BigInt) : BigInt := ⟨!n.sign, bitsNot n.bits⟩

/-- ORACLE: number-systems/BitwiseArbitraryInt.v : bitwise_not_involutive big_not_involutive spec_not_involutive
ORACLE: number-systems/BigIntArith.v : bits_not_involutive -/
theorem bitsNot_involutive (bits : List Bool) (n : BigInt) :
    bitsNot (bitsNot bits) = bits ∧ bigNot (bigNot n) = n := by
  have h : ∀ l : List Bool, bitsNot (bitsNot l) = l := by
    intro l; simp [bitsNot, List.map_map, Function.comp_def]
  refine ⟨h bits, ?_⟩
  cases n with
  | mk s b => simp [bigNot, h]

def twosComplement (bits : List Bool) : List Bool := addBits (bitsNot bits) [] true

theorem bitsToNat_not_add (bits : List Bool) :
    bitsToNat (bitsNot bits) + bitsToNat bits + 1 = 2 ^ bits.length := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    simp only [bitsNot, List.map_cons, List.length_cons, Nat.pow_succ] at ih ⊢
    simp only [bitsToNat_cons]
    cases b <;> simp only [bv, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true,
      if_false] <;> omega

/-- ORACLE: number-systems/BigIntArith.v : twos_complement_value -/
theorem twos_complement_value (bits : List Bool) :
    bitsToNat (twosComplement bits) + bitsToNat bits = 2 ^ bits.length := by
  have := bitsToNat_not_add bits
  simp only [twosComplement, addBits_correct, bv, bitsToNat, if_true]
  omega

/-- Rocq's `sub_bits_nat`: add the two's complement, then drop the last (most significant)
list entry. -/
def subBitsNat (a b : List Bool) : List Bool :=
  match (addBits a (twosComplement b) false).reverse with
  | [] => []
  | _ :: r => r.reverse

/-- `sub_bits_nat` is not subtraction: it computes `1 − 0 = 0` (it drops the top entry even
when it is a data bit, not an overflow carry). -/
theorem subBitsNat_one_zero : bitsToNat (subBitsNat [true] []) = 0 := by decide

/-- The two's-complement sum `a + (¬a) + 1`, with two carry chains in flight, is `0…01`. -/
theorem add_not_add_carry (a : List Bool) (c d : Bool) (hcd : c ≠ d) :
    addBits a (addBits (bitsNot a) [] c) d = List.replicate a.length false ++ [true] := by
  induction a generalizing c d with
  | nil => cases c <;> cases d <;> simp_all [addBits, addCarryBits, bitsNot, fullAdder]
  | cons x xs ih =>
    simp only [bitsNot, List.map_cons] at ih ⊢
    cases x <;> cases c <;> cases d <;> simp_all [addBits, fullAdder, List.replicate_succ]

theorem add_twosComplement_self (a : List Bool) :
    addBits a (twosComplement a) false = List.replicate a.length false ++ [true] :=
  add_not_add_carry a true false (by decide)

theorem bitsToNat_replicate_false (n : Nat) : bitsToNat (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitsToNat, ih]

/-- **True, although Admitted in Rocq**: `a − a = 0` for the bit-list subtraction.
ORACLE: number-systems/BigIntArith.v : sub_self_zero -/
theorem sub_self_zero (bits : List Bool) : bitsToNat (subBitsNat bits bits) = 0 := by
  unfold subBitsNat
  rw [add_twosComplement_self]
  simp [List.reverse_append, List.reverse_replicate, bitsToNat_replicate_false]

/-- ORACLE: number-systems/BigIntArith.v : sub_semantic_self_zero spec_sub_self -/
theorem sub_semantic_self_zero (n : Nat) : n - n = 0 := Nat.sub_self n

/-- The statement never mentions a two's complement: it is `x = x + c − c` (name overclaims).
ORACLE: number-systems/BigIntArith.v : sub_is_add_twos_complement -/
theorem sub_is_add_twos_complement (a b : List Bool) (_h : bitsToNat b ≤ bitsToNat a) :
    bitsToNat a - bitsToNat b =
      bitsToNat a + 2 ^ b.length - 2 ^ b.length - bitsToNat b := by
  omega

/-- **False** (Rocq's own comment says so): `a = 15, b = 1` gives `14 ≠ 0`.
ORACLE: number-systems/BigIntArith.v : sub_bits_via_twos_complement -/
theorem sub_bits_via_twos_complement_false :
    ¬ ∀ a b : List Bool, bitsToNat a ≥ bitsToNat b →
      bitsToNat a - bitsToNat b = (bitsToNat a + bitsToNat (twosComplement b)) % 2 ^ b.length := by
  intro h
  have := h [true, true, true, true] [true] (by decide)
  revert this; decide

/-- **False** (Rocq's own comment says so): `a = 4, b = 1` gives `5`, not a multiple of `2`.
ORACLE: number-systems/BigIntArith.v : sub_uses_n_strand -/
theorem sub_uses_n_strand_false :
    ¬ ∀ a b : List Bool, bitsToNat a ≥ bitsToNat b → ∃ k,
      bitsToNat a - bitsToNat b + bitsToNat b + bitsToNat (bitsNot b) + 1 = k * 2 ^ b.length := by
  intro h
  obtain ⟨k, hk⟩ := h [false, false, true] [true] (by decide)
  have : (5 : Nat) = k * 2 := hk
  omega

/-- The true form: subtraction by complement modulo `2ⁿ` when both operands are `< 2ⁿ`.
ORACLE: number-systems/BigIntArith.v : spec_sub_twos_complement -/
theorem spec_sub_twos_complement (a b n : Nat) (hb : b < 2 ^ n) (ha : a < 2 ^ n) (hab : a ≥ b) :
    a - b = (a + (2 ^ n - b)) % 2 ^ n := by
  have e : a + (2 ^ n - b) = (a - b) + 2 ^ n := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

def hasBorrow (a b : Nat) : Bool := decide (a < b)

/-- ORACLE: number-systems/BigIntArith.v : borrow_is_n_strand -/
theorem borrow_is_n_strand (a b : Nat) : hasBorrow a b = true ↔ a < b := by
  simp [hasBorrow]

/-! ### Comparison -/

inductive Cmp3 where
  | LT | EQ | GT
  deriving DecidableEq, Repr

def compareBits : List Bool → List Bool → Cmp3
  | [], [] => .EQ
  | [], _ :: _ => .LT
  | _ :: _, [] => .GT
  | x :: xs, y :: ys =>
    match compareBits xs ys with
    | .EQ => if x == y then .EQ else if x then .GT else .LT
    | c => c

def bigCompare (a b : BigInt) : Cmp3 :=
  match a.sign, b.sign with
  | true, true => compareBits b.bits a.bits
  | true, false => .LT
  | false, true => .GT
  | false, false => compareBits a.bits b.bits

/-- ORACLE: number-systems/BitwiseArbitraryInt.v : compare_bits_refl big_compare_refl spec_compare_refl -/
theorem compare_refl (bits : List Bool) (n : BigInt) :
    compareBits bits bits = .EQ ∧ bigCompare n n = .EQ := by
  have h : ∀ l, compareBits l l = .EQ := by
    intro l
    induction l with
    | nil => rfl
    | cons b rest ih => simp [compareBits, ih]
  refine ⟨h bits, ?_⟩
  cases n with
  | mk s b => cases s <;> simp [bigCompare, h]

/-- Only reflexivity is proved in Rocq, and that is all there is: on untrimmed lists the
comparison is not by value (`[false]` and `[]` both denote `0`). -/
theorem compareBits_not_value :
    bitsToNat [false] = bitsToNat [] ∧ compareBits [false] [] = .GT := by decide

/-! ### Parity -/

def bigParity (n : BigInt) : Bool :=
  match n.bits with
  | [] => false
  | b :: _ => b

/-- ORACLE: number-systems/BitwiseArbitraryInt.v : parity_is_info_bit spec_parity_is_field -/
theorem parity_is_info_bit (n : BigInt) :
    (if bigParity n then 1 else 0) = decodeInfo (bitPosition n 0) := by
  cases n with
  | mk s bits =>
    cases bits with
    | nil => rfl
    | cons b rest => cases b <;> rfl

/-! ### Multiplication -/

def mulAux (n : BigInt) : List Bool → Nat → BigInt
  | [], _ => BigZero
  | b :: rest, shift =>
    bigAddPos (if b then bigShl n shift else BigZero) (mulAux n rest (shift + 1))

def bigMulPos (a b : BigInt) : BigInt := mulAux a b.bits 0

/-- Shift-and-add multiplication multiplies (Rocq stops at the unevaluated sum
`mul_shift_add_structure` and never proves `big_mul_pos` correct).
ORACLE: number-systems/BitwiseArbitraryInt.v : mul_shift_add_structure big_mul_pos_zero_right -/
theorem mulAux_value (n : BigInt) (m : List Bool) (k : Nat) :
    bitsToNat (mulAux n m k).bits = bitsToNat n.bits * bitsToNat m * 2 ^ k := by
  induction m generalizing k with
  | nil => simp [mulAux, BigZero, bitsToNat]
  | cons b rest ih =>
    simp only [mulAux, bigAddPos_correct, ih, bitsToNat_cons]
    cases b
    · simp only [Bool.false_eq_true, if_false, BigZero, bitsToNat, bv, Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_assoc (bitsToNat n.bits)]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    · simp only [if_true, bigShl, bitsToNat_prependZeros, bv, Nat.pow_succ]
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm]

theorem bigMulPos_correct (a b : BigInt) :
    bitsToNat (bigMulPos a b).bits = bitsToNat a.bits * bitsToNat b.bits := by
  simp [bigMulPos, mulAux_value]

/-! ## `BigIntArith.v`: trimming, long division, mod -/

def trim : List Bool → List Bool
  | [] => []
  | b :: rest =>
    match trim rest with
    | [] => if b then [true] else []
    | c :: cs => b :: c :: cs

/-- ORACLE: number-systems/BigIntArith.v : trim_value -/
theorem trim_value (bits : List Bool) : bitsToNat (trim bits) = bitsToNat bits := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    simp only [trim]
    split
    · next h =>
      rw [h] at ih
      have h0 : bitsToNat rest = 0 := ih.symm
      cases b <;> rw [bitsToNat_cons, h0] <;> rfl
    · next c cs h => rw [h] at ih; simp only [bitsToNat_cons]; rw [← ih]; rfl

def leBits (a b : List Bool) : Bool := decide (bitsToNat a ≤ bitsToNat b)

/-- Rocq's `div_step` (note `partial ++ [false]` appends a high zero, it does not shift). -/
def divStep (part : List Bool) (d : Bool) (b : List Bool) : List Bool × Bool :=
  let shifted := trim (addBits (part ++ [false]) [d] false)
  if leBits b shifted then (trim (subBitsNat shifted b), true) else (shifted, false)

/-- **False**: partial remainder `1`, next bit `1`, divisor `1` gives remainder `1`.
ORACLE: number-systems/BigIntArith.v : div_step_remainder_bound -/
theorem div_step_remainder_bound_false :
    ¬ ∀ part d b, bitsToNat b > 0 → bitsToNat (divStep part d b).1 < bitsToNat b := by
  intro h
  have := h [true] true [true] (by decide)
  revert this; decide

/-- Euclidean division on `ℕ` (core `Nat.div_add_mod`, `Nat.mod_lt`, `Nat.dvd_iff_mod_eq_zero`).
ORACLE: number-systems/BigIntArith.v : euclidean_decomp remainder_on_90deg exact_div_on_diagonal quotient_on_0deg div_mod_reconstruct triadic_division_decomp spec_euclidean spec_remainder_bounded -/
theorem euclidean_division (a b : Nat) (hb : b > 0) :
    a = a / b * b + a % b ∧ a % b < b ∧ (a % b = 0 ↔ b ∣ a) ∧ a / b * b ≤ a := by
  refine ⟨(Nat.div_add_mod' a b).symm, Nat.mod_lt a hb, Nat.dvd_iff_mod_eq_zero.symm,
    Nat.div_mul_le_self a b⟩

/-- ORACLE: number-systems/BigIntArith.v : spec_sub_add_inverse -/
theorem spec_sub_add_inverse (a b : Nat) (h : a ≥ b) : a - b + b = a := Nat.sub_add_cancel h

/-- ORACLE: number-systems/BigIntArith.v : spec_mod_add spec_mod_mul -/
theorem spec_mod_add_mul (a b m : Nat) :
    (a + b) % m = (a % m + b % m) % m ∧ (a * b) % m = (a % m * (b % m)) % m :=
  ⟨Nat.add_mod a b m, Nat.mul_mod a b m⟩

/-- `n mod 2` and `n mod 3` take the expected values; division by 2 as encode/decode.
ORACLE: number-systems/BigIntArith.v : mod2_is_info_bit mod3_is_field_class spec_mod3_drives_field encode_is_div_mod decode_rank_is_div2 decode_info_is_mod2 div_mod_is_encode_decode -/
theorem mod_small_cases (n : Nat) :
    (n % 2 = 0 ∨ n % 2 = 1) ∧ (n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) ∧
      n = 2 * (n / 2) + n % 2 ∧ n / 2 = (n - n % 2) / 2 ∧ n % 2 = n - 2 * (n / 2) ∧
      n % 2 < 2 := by
  refine ⟨?_, ?_, by omega, by omega, by omega, by omega⟩
  · rcases Nat.lt_or_ge (n % 2) 1 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases Nat.lt_or_ge (n % 3) 1 with h | h
    · exact Or.inl (by omega)
    · rcases Nat.lt_or_ge (n % 3) 2 with h' | h'
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))

def lsb (bits : List Bool) : Bool :=
  match bits with
  | [] => false
  | b :: _ => b

/-- ORACLE: number-systems/BigIntArith.v : bits_mod2_is_lsb spec_mod2_is_lsb -/
theorem bits_mod2_is_lsb (bits : List Bool) :
    bitsToNat bits % 2 = if lsb bits then 1 else 0 := by
  cases bits with
  | nil => rfl
  | cons b rest => cases b <;> simp [bitsToNat, lsb] <;> omega

def spectralPair (n : Nat) : Nat × Nat := (n % 3, n % 2)

/-- The CRT table `ℤ/6 ≅ ℤ/3 × ℤ/2`.
ORACLE: number-systems/BigIntArith.v : spectral_crt_injective spectral_crt_surjective spec_spectral_crt -/
theorem spectral_crt :
    (∀ a, a < 6 → ∀ b, b < 6 → spectralPair a = spectralPair b → a = b) ∧
      (∀ r3, r3 < 3 → ∀ r2, r2 < 2 → ∃ n, n < 6 ∧ spectralPair n = (r3, r2)) := by
  decide

def div2Bits : List Bool → List Bool × Bool
  | [] => ([], false)
  | b :: rest => (rest, b)

/-- ORACLE: number-systems/BigIntArith.v : div2_correct lsb_is_mod2 spec_div2_is_shr -/
theorem div2_correct (bits : List Bool) :
    bitsToNat (div2Bits bits).1 * 2 + bv (div2Bits bits).2 = bitsToNat bits ∧
      bv (div2Bits bits).2 = bitsToNat bits % 2 ∧
      bitsToNat (div2Bits bits).1 = bitsToNat bits / 2 := by
  cases bits with
  | nil => decide
  | cons b rest =>
    simp only [div2Bits, bitsToNat_cons]
    have hb := bv_le b
    exact ⟨by omega, by omega, by omega⟩

def divk2Bits (bits : List Bool) : Nat → List Bool × List Bool
  | 0 => (bits, [])
  | n + 1 =>
    let qr := div2Bits bits
    let fr := divk2Bits qr.1 n
    (fr.1, qr.2 :: fr.2)

/-- `x mod 2M` from `x mod 2` and `(x / 2) mod M` (core's `Nat.mod_mul` uses choice). -/
theorem mod_two_mul (x M : Nat) (hM : 0 < M) : x % (2 * M) = x % 2 + 2 * (x / 2 % M) := by
  have hx : x = 2 * (x / 2) + x % 2 := by omega
  have hq := Nat.div_add_mod (x / 2) M
  have hs := Nat.mod_lt (x / 2) hM
  have hr : x % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize x / 2 / M = t at hq
  generalize x / 2 % M = s at hq hs ⊢
  generalize x / 2 = q at hq hx
  generalize x % 2 = r at hx hr ⊢
  subst hx
  subst hq
  have e : 2 * (M * t + s) + r = (r + 2 * s) + 2 * M * t := by
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- ORACLE: number-systems/BigIntArith.v : divk2_remainder_is_low_bits -/
theorem divk2_remainder_is_low_bits (bits : List Bool) (k : Nat) :
    bitsToNat (divk2Bits bits k).2 = bitsToNat bits % 2 ^ k := by
  induction k generalizing bits with
  | zero => rw [Nat.pow_zero, Nat.mod_one]; rfl
  | succ k ih =>
    simp only [divk2Bits, bitsToNat_cons, ih]
    obtain ⟨_, h2, h3⟩ := div2_correct bits
    rw [h2, h3, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, mod_two_mul _ _ (Nat.two_pow_pos k)]

/-! ## `NaturalNumbersPyramid.v` -/

structure SquareCell where
  col : Nat
  row : Nat
  deriving DecidableEq, Repr

def symOf (n : Nat) : Sym3 :=
  if n % 3 = 0 then .F else if n % 2 = 0 then .I else .N

def cellOf (n : Nat) : SquareCell := ⟨n % 2, n % 3 % 2⟩

def gaussDistSq (n : Nat) : Nat := n % 3 * (n % 3) + n % 2 * (n % 2)

def symList09 : List Sym3 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map symOf

/-- Every evaluated instance in the file, at once.
ORACLE: number-systems/NaturalNumbersPyramid.v : sym_0 sym_1 sym_2 sym_3 sym_4 sym_5 sym_6 sym_7 sym_8 sym_9 cell_0 cell_1 cell_2 cell_3 cell_4 cell_5 cell_6 cell_7 cell_8 cell_9 first_four_F_numbers first_I_numbers first_N_numbers sym_list_correct counts_0_9 gauss_dist_0 gauss_dist_1 gauss_dist_2 gauss_dist_3 gauss_dist_4 gauss_dist_5 gauss_dist_6 -/
theorem pyramid_table :
    symList09 = [.F, .N, .I, .F, .I, .N, .F, .N, .I, .F] ∧
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map cellOf =
        [⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩] ∧
      (symList09.filter (· == .F)).length = 4 ∧ (symList09.filter (· == .I)).length = 3 ∧
      (symList09.filter (· == .N)).length = 3 ∧
      [0, 1, 2, 3, 4, 5, 6].map gaussDistSq = [0, 2, 4, 1, 1, 5, 0] := by
  decide

/-- The square reading `cell_of` does not determine the CRT position (`0` and `2`). -/
theorem cellOf_not_injective_mod6 : cellOf 0 = cellOf 2 ∧ symOf 0 ≠ symOf 2 := by decide

/-- ORACLE: number-systems/NaturalNumbersPyramid.v : f_iff_div3 i_iff_even_not_div3 n_iff_odd_not_div3 sym_total sym_exclusive -/
theorem symOf_classes (n : Nat) :
    (symOf n = .F ↔ n % 3 = 0) ∧ (symOf n = .I ↔ n % 3 ≠ 0 ∧ n % 2 = 0) ∧
      (symOf n = .N ↔ n % 3 ≠ 0 ∧ n % 2 = 1) ∧
      (symOf n = .F ∨ symOf n = .I ∨ symOf n = .N) ∧
      ¬ (symOf n = .F ∧ symOf n = .I) ∧ ¬ (symOf n = .F ∧ symOf n = .N) ∧
      ¬ (symOf n = .I ∧ symOf n = .N) := by
  unfold symOf
  by_cases h3 : n % 3 = 0
  · simp [h3]
  · by_cases h2 : n % 2 = 0
    · simp [h3, h2]
    · have h1 : n % 2 = 1 := by omega
      simp [h3, h1]

/-- ORACLE: number-systems/NaturalNumbersPyramid.v : f_numbers_in_row0 i_numbers_in_col0 n_numbers_in_col1 -/
theorem symOf_cells (n : Nat) :
    (symOf n = .F → (cellOf n).row = 0) ∧ (symOf n = .I → (cellOf n).col = 0) ∧
      (symOf n = .N → (cellOf n).col = 1) := by
  obtain ⟨hF, hI, hN, -⟩ := symOf_classes n
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [cellOf, hF.1 h]
  · exact (hI.1 h).2
  · exact (hN.1 h).2

/-- ORACLE: number-systems/NaturalNumbersPyramid.v : sym_period_6 -/
theorem sym_period_6 (n : Nat) : symOf (n + 6) = symOf n := by
  have h3 : (n + 6) % 3 = n % 3 := by omega
  have h2 : (n + 6) % 2 = n % 2 := by omega
  simp only [symOf, h3, h2]

/-- ORACLE: number-systems/NaturalNumbersPyramid.v : ten_naturals_pyramid -/
theorem ten_naturals_pyramid :
    symList09 = [.F, .N, .I, .F, .I, .N, .F, .N, .I, .F] ∧
      (∀ n, symOf (n + 6) = symOf n) ∧ (∀ n, symOf n = .F ↔ n % 3 = 0) ∧
      (∀ n, symOf n = .I → (cellOf n).col = 0) ∧ (∀ n, symOf n = .N → (cellOf n).col = 1) ∧
      (∀ n, symOf n = .F ∨ symOf n = .I ∨ symOf n = .N) :=
  ⟨pyramid_table.1, sym_period_6, fun n => (symOf_classes n).1,
    fun n => (symOf_cells n).2.1, fun n => (symOf_cells n).2.2,
    fun n => (symOf_classes n).2.2.2.1⟩

end TDLean.NumberTheory.CoqCover1
