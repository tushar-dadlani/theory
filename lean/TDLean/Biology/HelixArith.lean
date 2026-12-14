/-
  TDLean.Biology.HelixArith -- binary arithmetic on "helix bits":
  `biology/HelixArithClosed.v` and `biology/HelixHigherOrder.v`.

  ORACLE: biology/HelixArithClosed.v, biology/HelixHigherOrder.v

  WHAT THE ROCQ FILES PROVE.
  * `HelixArithClosed.v` (banner "ALL PROOFS ZERO Admitted"; 6 Admitted): a ripple-carry
    adder built from the full adder of `NANDDoubleHelix.v` is correct (`add_bits_helix_correct`,
    proved), `x + ¬x + 1 = 2^len`, and the remainder of shift-subtract division stays below the
    divisor. Of the 6 admits, 5 are **false**:
    - `twos_comp_self_is_zero` fails at `n = 0`;
    - `helix_geq_carry_correct` fails at `a = 1, b = 0, n = 1` (the overflow test is
      reversed: overflow means `a > b`, and the function then answers `false`);
    - `helix_full_subtractor_correct` fails at `a = 1, b = 0, borrow = 0`;
    - `borrow_is_negb_carry` says `x = ¬x` (the subtractor IS that adder);
    - `div_loop_correct` fails at dividend `10₂`, divisor 1: `div_loop_semantic` gives the
      first quotient bit weight 1 instead of the highest weight.
    The sixth (`gap1_closed`-style `a - a = 0`) is trivial and proved.
  * `HelixHigherOrder.v` (banner "ALL PROOFS ZERO Admitted"; 2 Admitted): a fuel-driven
    binary GCD that is never related to `gcd`; `horner_at_2_mod3` (admitted, true); the
    "prime filter" `odd ∧ 3 ∤ n → n ≡ ±1 (mod 6)` (admitted, true; `n > 3` is not needed);
    the rest is reflexivity (`conv_uses_f_strand_and`, `nand_is_universal`, whose conjuncts
    are `x = x`) or constructor discrimination.

  HERE. Every true admit is proved, every false one refuted at a named point with its true
  form proved: two's complement for `n > 0`, the comparison `b ≤ a ↔ 2ⁿ ≤ a + (2ⁿ − b)`, the
  subtractor identity `a + 2·borrow = b + bin + diff`, and an accumulator long division whose
  quotient and remainder satisfy `q·b + r = value`, `r < b`. The binary GCD equals `Nat.gcd`
  whenever the fuel exceeds `a + b` (absent in Rocq).
-/
import TDLean.Biology.Helix
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Ring

namespace TDLean.Biology.HelixArith

open TDLean.Biology.Helix

/-! ## Ripple-carry addition (`HelixArithClosed.v`) -/

/-- Little-endian bits to a number.
  ORACLE: biology/HelixArithClosed.v : bits_to_nat -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: rest => b.toNat + 2 * bitsToNat rest

/-- ORACLE: biology/HelixArithClosed.v : all_ones_value, all_zeros_value -/
theorem allOnes_value (n : Nat) :
    bitsToNat (List.replicate n true) = 2 ^ n - 1 ∧ bitsToNat (List.replicate n false) = 0 := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
      refine ⟨?_, ?_⟩
      · simp only [List.replicate_succ, bitsToNat, ih.1, Bool.toNat_true]
        have := Nat.one_le_two_pow (n := n); rw [pow_succ]; omega
      · simp [List.replicate_succ, bitsToNat, ih.2]

/-- ORACLE: biology/HelixArithClosed.v : add_carry_bits -/
def addCarryBits : List Bool → Bool → List Bool
  | [], c => if c then [true] else []
  | y :: ys, c =>
      let r := helixFullAdder (makeHelix false 0) (makeHelix y 0) c
      r.1 :: addCarryBits ys r.2

/-- ORACLE: biology/HelixArithClosed.v : add_bits_helix -/
def addBitsHelix : List Bool → List Bool → Bool → List Bool
  | [], b, c => addCarryBits b c
  | x :: xs, [], c =>
      let r := helixFullAdder (makeHelix x 0) (makeHelix false 0) c
      r.1 :: addBitsHelix xs [] r.2
  | x :: xs, y :: ys, c =>
      let r := helixFullAdder (makeHelix x xs.length) (makeHelix y xs.length) c
      r.1 :: addBitsHelix xs ys r.2

/-- ORACLE: biology/HelixArithClosed.v -- auxiliary to this port -/
theorem adder_step (x y c : Bool) (k : Nat) (rest : Nat → Nat)
    (hrest : ∀ c' : Bool, rest c'.toNat = rest 0 + c'.toNat) :
    (helixFullAdder (makeHelix x k) (makeHelix y k) c).1.toNat +
        2 * rest (helixFullAdder (makeHelix x k) (makeHelix y k) c).2.toNat =
      x.toNat + y.toNat + c.toNat + 2 * rest 0 := by
  have h := helixFullAdder_correct x y c k
  rw [hrest]; omega

/-- ORACLE: biology/HelixArithClosed.v : add_carry_bits_correct -/
theorem addCarryBits_correct : ∀ (b : List Bool) (c : Bool),
    bitsToNat (addCarryBits b c) = bitsToNat b + c.toNat
  | [], c => by cases c <;> rfl
  | y :: ys, c => by
      simp only [addCarryBits, bitsToNat]
      rw [addCarryBits_correct ys]
      have h := helixFullAdder_correct false y c 0
      simp only [Bool.toNat_false] at h
      omega

/-- The helix ripple-carry adder adds.
  ORACLE: biology/HelixArithClosed.v : add_bits_helix_correct -/
theorem addBitsHelix_correct : ∀ (a b : List Bool) (c : Bool),
    bitsToNat (addBitsHelix a b c) = bitsToNat a + bitsToNat b + c.toNat
  | [], b, c => by simp [addBitsHelix, addCarryBits_correct, bitsToNat]
  | x :: xs, [], c => by
      simp only [addBitsHelix, bitsToNat]
      rw [addBitsHelix_correct xs []]
      have h := helixFullAdder_correct x false c 0
      simp only [Bool.toNat_false, bitsToNat] at h ⊢
      omega
  | x :: xs, y :: ys, c => by
      simp only [addBitsHelix, bitsToNat]
      rw [addBitsHelix_correct xs ys]
      have h := helixFullAdder_correct x y c xs.length
      omega

/-- `x + ¬x + 1 = 2^len`, hence `≡ 0 (mod 2^len)`.
  ORACLE: biology/HelixArithClosed.v : bits_plus_complement_is_all_ones,
  add_complement_plus_one_is_pow2, sub_self_zero_via_helix, all_ones_plus_one -/
theorem complement_sum (bits : List Bool) :
    bitsToNat bits + bitsToNat (bits.map (!·)) + 1 = 2 ^ bits.length ∧
      bitsToNat (addBitsHelix bits (bits.map (!·)) false) = 2 ^ bits.length - 1 := by
  have key : bitsToNat bits + bitsToNat (bits.map (!·)) + 1 = 2 ^ bits.length := by
    induction bits with
    | nil => rfl
    | cons b rest ih =>
        simp only [List.map_cons, bitsToNat, List.length_cons, pow_succ]
        cases b <;> simp <;> omega
  refine ⟨key, ?_⟩
  rw [addBitsHelix_correct]; simp only [Bool.toNat_false]; omega

/-- ORACLE: biology/HelixArithClosed.v : helix_xor_self_is_zero, helix_nand_with_complement,
  helix_xor_complement, helix_and_complement -/
theorem complement_gates (a : Bool) (k : Nat) :
    helixXor (makeHelix a k) (makeHelix a k) = false ∧
      helixNand (makeHelix a k) (makeHelix (!a) k) = true ∧
      helixXor (makeHelix a k) (makeHelix (!a) k) = true := by
  cases a <;> exact ⟨rfl, rfl, rfl⟩

/-! ## Two's complement and comparison -/

/-- Rocq's `Nat.log2_up`: `⌈log₂ a⌉` (and 0 for `a ≤ 1`).
  ORACLE: biology/HelixArithClosed.v -- auxiliary to this port -/
def log2Up (a : Nat) : Nat := if 1 < a then Nat.log2 (a - 1) + 1 else 0

/-- **False at `n = 0`**: `0 + (2 − 0) mod 2 = 0 ≠ 2`.
  ORACLE: biology/HelixArithClosed.v:307 twos_comp_self_is_zero -/
theorem twos_comp_self_is_zero_false :
    ¬ ∀ n : Nat, n + (2 ^ (log2Up n + 1) - n) % 2 ^ (log2Up n + 1) = 2 ^ (log2Up n + 1) := by
  intro h; have := h 0; revert this; decide

/-- ORACLE: biology/HelixArithClosed.v -- auxiliary to this port -/
theorem lt_two_pow_log2Up (n : Nat) : n < 2 ^ (log2Up n + 1) := by
  unfold log2Up
  split
  · have h := Nat.lt_log2_self (n := n - 1)
    rw [pow_succ]; omega
  · simp; omega

/-- True for every `n > 0`.
  ORACLE: biology/HelixArithClosed.v:307 twos_comp_self_is_zero -/
theorem twos_comp_self (n : Nat) (hn : 0 < n) :
    n + (2 ^ (log2Up n + 1) - n) % 2 ^ (log2Up n + 1) = 2 ^ (log2Up n + 1) := by
  have h := lt_two_pow_log2Up n
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- ORACLE: biology/HelixArithClosed.v : helix_geq_carry -/
def helixGeqCarry (a b n : Nat) : Bool :=
  if 2 ^ n < a + (2 ^ n - b) then false else decide (b ≤ a)

/-- **False**: at `a = 1, b = 0, n = 1` the sum overflows (`a > b`) and the answer is `false`.
  ORACLE: biology/HelixArithClosed.v:364 helix_geq_carry_correct -/
theorem helix_geq_carry_correct_false :
    ¬ ∀ a b n : Nat, b ≤ 2 ^ n → a < 2 ^ n → (helixGeqCarry a b n = true ↔ b ≤ a) := by
  intro h; have := h 1 0 1 (by decide) (by decide); revert this; decide

/-- The carry-out of `a + (2ⁿ − b)` decides `b ≤ a` (no `b > 0` or `a < 2ⁿ` needed).
  ORACLE: biology/HelixArithClosed.v : helix_nand_drives_comparison -/
theorem carry_decides_ge (a b n : Nat) (hb : b ≤ 2 ^ n) : b ≤ a ↔ 2 ^ n ≤ a + (2 ^ n - b) := by
  constructor <;> intro h <;> omega

/-- ORACLE: biology/HelixArithClosed.v : helix_full_subtractor -/
def helixFullSubtractor (ha hb : HelixBit) (bin : Bool) : Bool × Bool :=
  helixFullAdder ha ⟨hb.n, hb.f, hb.rank⟩ (!bin)

/-- **False** at `a = 1, b = 0, bin = 0`.
  ORACLE: biology/HelixArithClosed.v:416 helix_full_subtractor_correct -/
theorem helix_full_subtractor_correct_false :
    ¬ ∀ (a b bin : Bool) (k : Nat),
      let r := helixFullSubtractor (makeHelix a k) (makeHelix b k) bin
      r.1.toNat + a.toNat + bin.toNat = b.toNat + r.1.toNat + 2 * (!r.2).toNat := by
  intro h; have := h true false false 0; revert this; decide

/-- The subtractor identity: `a − b − bin = diff − 2·borrow` with `borrow = ¬carry`.
  ORACLE: biology/HelixArithClosed.v:416 helix_full_subtractor_correct -/
theorem helixFullSubtractor_correct (a b bin : Bool) (k : Nat) :
    let r := helixFullSubtractor (makeHelix a k) (makeHelix b k) bin
    a.toNat + 2 * (!r.2).toNat = b.toNat + bin.toNat + r.1.toNat := by
  cases a <;> cases b <;> cases bin <;> rfl

/-- **False for every input**: the subtractor is defined as that adder, so this says `x = ¬x`.
  ORACLE: biology/HelixArithClosed.v:426 borrow_is_negb_carry -/
theorem borrow_is_negb_carry_false (a b bin : Bool) (k : Nat) :
    (helixFullSubtractor (makeHelix a k) (makeHelix b k) bin).2 ≠
      !(helixFullAdder (makeHelix a k) ⟨(makeHelix b k).n, (makeHelix b k).f, k⟩ (!bin)).2 := by
  have key : ∀ x : Bool, x ≠ !x := by decide
  exact key _

/-! ## Shift-subtract division -/

/-- `2p + d`. ORACLE: biology/HelixArithClosed.v : shift_or, shifted_val -/
def shiftedVal (p : Nat) (d : Bool) : Nat := 2 * p + d.toNat

/-- The remainder loop. ORACLE: biology/HelixArithClosed.v : div_loop_remainder_bounded -/
def remLoop (b : Nat) : List Bool → Nat → Nat
  | [], p => p
  | d :: rest, p =>
      let sv := shiftedVal p d
      remLoop b rest (if b ≤ sv then sv - b else sv)

/-- One step keeps the partial remainder below the divisor; so does the loop.
  ORACLE: biology/HelixArithClosed.v : div_step_bound, div_step_preserves_invariant,
  div_invariant_initial, div_loop_remainder_bounded, remainder_lt_divisor -/
theorem remLoop_lt (b : Nat) : ∀ (bits : List Bool) (p : Nat), p < b → remLoop b bits p < b
  | [], _, hp => hp
  | d :: rest, p, hp => by
      apply remLoop_lt b rest
      have : shiftedVal p d < 2 * b := by
        unfold shiftedVal; cases d <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      split <;> omega

/-- The value of an MSB-first bit list read after `p`.
  ORACLE: biology/HelixArithClosed.v : div_loop_correct -/
def valBits : List Bool → Nat → Nat
  | [], p => p
  | d :: rest, p => valBits rest (shiftedVal p d)

/-- ORACLE: biology/HelixArithClosed.v : div_loop_semantic -/
def divLoopSemantic (b : Nat) : List Bool → Nat → Nat × Nat
  | [], p => (0, p)
  | d :: rest, p =>
      let sv := shiftedVal p d
      let qbit := decide (b ≤ sv)
      let r := divLoopSemantic b rest (if qbit then sv - b else sv)
      (r.1 * 2 + qbit.toNat, r.2)

/-- **False**: dividend `[1, 0]` (= 2), divisor 1 gives quotient 1. The first (most
  significant) quotient bit gets weight 1.
  ORACLE: biology/HelixArithClosed.v:583 div_loop_correct -/
theorem div_loop_correct_false :
    ¬ ∀ (bits : List Bool) (b p : Nat), 0 < b → p < b →
      (divLoopSemantic b bits p).1 * b + (divLoopSemantic b bits p).2 = valBits bits p ∧
        (divLoopSemantic b bits p).2 < b := by
  intro h; have := h [true, false] 1 0 (by decide) (by decide); revert this; decide

/-- Long division with a quotient accumulator.
  ORACLE: biology/HelixArithClosed.v -- auxiliary to this port -/
def divLoop (b : Nat) : List Bool → Nat → Nat → Nat × Nat
  | [], p, q => (q, p)
  | d :: rest, p, q =>
      let sv := shiftedVal p d
      if b ≤ sv then divLoop b rest (sv - b) (2 * q + 1) else divLoop b rest sv (2 * q)

/-- The corrected division: `q·b + r = value`, `r < b`.
  ORACLE: biology/HelixArithClosed.v:583 div_loop_correct -/
theorem divLoop_correct (b : Nat) : ∀ (bits : List Bool) (p q : Nat), p < b →
    (divLoop b bits p q).1 * b + (divLoop b bits p q).2 = valBits bits (q * b + p) ∧
      (divLoop b bits p q).2 < b
  | [], p, q, hp => ⟨rfl, hp⟩
  | d :: rest, p, q, hp => by
      have hsv : shiftedVal p d < 2 * b := by
        unfold shiftedVal; cases d <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      simp only [divLoop, valBits]
      split
      · rename_i h
        rw [(divLoop_correct b rest _ _ (by omega)).1]
        refine ⟨?_, (divLoop_correct b rest _ _ (by omega)).2⟩
        congr 1; unfold shiftedVal at *
        rw [show (2 * q + 1) * b = 2 * (q * b) + b by ring]; omega
      · rename_i h
        rw [(divLoop_correct b rest _ _ (by omega)).1]
        refine ⟨?_, (divLoop_correct b rest _ _ (by omega)).2⟩
        congr 1; unfold shiftedVal at *; ring

/-- Starting from `p = q = 0`: quotient and remainder of the value by `b`.
  ORACLE: biology/HelixArithClosed.v -- auxiliary to this port -/
theorem divLoop_div_mod (b : Nat) (hb : 0 < b) (bits : List Bool) :
    divLoop b bits 0 0 = (valBits bits 0 / b, valBits bits 0 % b) := by
  obtain ⟨h1, h2⟩ := divLoop_correct b bits 0 0 hb
  simp only [Nat.zero_mul, Nat.add_zero] at h1
  have hq : valBits bits 0 / b = (divLoop b bits 0 0).1 := by
    rw [← h1, Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt h2, zero_add]
  have hr : valBits bits 0 % b = (divLoop b bits 0 0).2 := by
    rw [← h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
  rw [hq, hr]

/-! ## `HelixHigherOrder.v` -/

/-- ORACLE: biology/HelixHigherOrder.v : bin_gcd_fuel, classify_gcd_step -/
def binGcd : Nat → Nat → Nat → Nat
  | _, _, 0 => 1
  | a, b, f + 1 =>
      if a = 0 then b else if b = 0 then a else
        match a % 2 == 1, b % 2 == 1 with
        | false, false => 2 * binGcd (a / 2) (b / 2) f
        | false, true => binGcd (a / 2) b f
        | true, false => binGcd a (b / 2) f
        | true, true => if a ≤ b then binGcd a (b - a) f else binGcd (a - b) b f

/-- ORACLE: biology/HelixHigherOrder.v -- auxiliary to this port -/
theorem gcd_half_odd {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 1) :
    Nat.gcd (a / 2) b = Nat.gcd a b := by
  have hc : Nat.Coprime 2 b := by
    show Nat.gcd 2 b = 1
    rw [Nat.gcd_rec, hb]; rfl
  conv_rhs => rw [show a = 2 * (a / 2) by omega]
  exact (Nat.Coprime.gcd_mul_left_cancel (a / 2) hc).symm

/-- The binary GCD computes `gcd` once the fuel exceeds `a + b`. Absent in Rocq (which never
  relates `bin_gcd_fuel` to `gcd`).
  ORACLE: biology/HelixHigherOrder.v : bin_gcd_fuel -/
theorem binGcd_eq_gcd : ∀ (f a b : Nat), a + b < f → binGcd a b f = Nat.gcd a b
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, a, b, h => by
      unfold binGcd
      by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [ha, hb]
      simp only [ha, hb, if_false]
      rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;> simp only [ha2, hb2, Nat.reduceBEq]
      · rw [binGcd_eq_gcd f _ _ (by omega)]
        rw [show a = 2 * (a / 2) by omega, show b = 2 * (b / 2) by omega, Nat.gcd_mul_left]
        simp
      · rw [binGcd_eq_gcd f _ _ (by omega), gcd_half_odd ha2 hb2]
      · rw [binGcd_eq_gcd f _ _ (by omega), Nat.gcd_comm, gcd_half_odd hb2 ha2, Nat.gcd_comm]
      · split
        · rw [binGcd_eq_gcd f _ _ (by omega), Nat.gcd_sub_self_right (by omega)]
        · rw [binGcd_eq_gcd f _ _ (by omega), Nat.gcd_sub_self_left (by omega)]

/-- ORACLE: biology/HelixHigherOrder.v : horner_t_strand_weight -/
def weight (k : Nat) : Nat := if k % 2 = 0 then 1 else 2

/-- `Σ bᵢ 2^(k+i)`. ORACLE: biology/HelixHigherOrder.v : horner_at_2_mod3 -/
def powSum : List Bool → Nat → Nat
  | [], _ => 0
  | b :: rest, k => (if b then 2 ^ k else 0) + powSum rest (k + 1)

/-- `Σ bᵢ w(k+i)`. ORACLE: biology/HelixHigherOrder.v : horner_at_2_mod3 -/
def weightSum : List Bool → Nat → Nat
  | [], _ => 0
  | b :: rest, k => (if b then weight k else 0) + weightSum rest (k + 1)

/-- ORACLE: biology/HelixHigherOrder.v -- auxiliary to this port -/
theorem two_pow_mod_three (k : Nat) : 2 ^ k % 3 = weight k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      unfold weight at *
      rw [pow_succ, Nat.mul_mod, ih]
      split <;> split <;> omega

/-- `Σ bᵢ 2^i ≡ Σ bᵢ w(i) (mod 3)` (`w = 1, 2, 1, 2, …`), for every starting index.
  Admitted in Rocq; proved here.
  ORACLE: biology/HelixHigherOrder.v:272 horner_at_2_mod3 -/
theorem horner_mod3 (bits : List Bool) (k : Nat) : powSum bits k % 3 = weightSum bits k % 3 := by
  induction bits generalizing k with
  | nil => rfl
  | cons b rest ih =>
      simp only [powSum, weightSum]
      rw [Nat.add_mod, ih, ← two_pow_mod_three k]
      cases b <;> simp [Nat.add_mod]

/-- An odd `n` not divisible by 3 is `±1 mod 6` (the hypothesis `n > 3` is unnecessary).
  Admitted in Rocq; proved here.
  ORACLE: biology/HelixHigherOrder.v:439 helix_filters_accept_one_third, nand_is_universal -/
theorem filter_mod_six (n : Nat) (h1 : n % 2 = 1) (h2 : n % 3 ≠ 0) :
    n % 6 = 1 ∨ n % 6 = 5 := by omega

/-- ORACLE: biology/HelixHigherOrder.v : mod4_from_two_strand_reads -/
theorem mod4_two_reads (n : Nat) : n % 4 = n % 2 + 2 * ((n / 2) % 2) := by omega

/-- ORACLE: biology/HelixHigherOrder.v : poly_horner -/
def polyHorner : List Nat → Nat → Nat
  | [], _ => 0
  | c :: rest, x => c + x * polyHorner rest x

/-- ORACLE: biology/HelixHigherOrder.v : poly_at_2_is_bits_to_nat -/
theorem polyHorner_two (bits : List Bool) :
    polyHorner (bits.map Bool.toNat) 2 = bitsToNat bits := by
  induction bits with
  | nil => rfl
  | cons b rest ih => simp [polyHorner, bitsToNat, ih]

end TDLean.Biology.HelixArith
