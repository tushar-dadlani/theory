/-
  TDLean.ARC.AIMO -- the AIMO-3 "round trip" and "symbol geometry" on the half-step line.

  ORACLE: arc-agi/aimo3_roundtrip.v, arc-agi/aimo3_symbol_geometry.v

  WHAT THE ROCQ FILES PROVE. All of it is correct and elementary:
  * `encode_sym r i = 2r + (i mod 2)` with `decode_rank = /2`, `decode_info = mod 2`: the
    division algorithm (`Nat.div_add_mod`).
  * `gap p a = |a − p|` (`Nat.dist`) with a sign bit; from `p`, the gap and the sign one
    recovers `a`, and conversely (`cert_determines_A/P`, `full_roundtrip`).
  * parity: the gap is even iff `p ≡ a (mod 2)`; `pos_axis h = h mod 3` relabelled.
  * concrete certificates for eight (problem, answer) pairs, evaluated.

  WHAT IS OVERSTATED.
  * `aimo3_symbol_geometry.v`: "This triple [gap, axis, bitlength] uniquely characterizes the
    geometric relationship between the problem and its answer". Its own
    `cert_determined_by_pair` shows the triple is a function of the gap alone, so it cannot
    tell `(0, 1)` from `(1, 0)` or from `(5, 6)` (`encodePair_not_injective`).
  * The "Gaussian (45°) axis", "Gaussian rotation" and "Gaussian prime structure" are the
    residue `gap mod 3`; no Gaussian integer occurs in either file.
  * `bit_length` is NOT the bit length: `bit_length (S n) = 1 + bit_length (n / 2)` gives
    `⌊log₂ (n + 1)⌋` (`bitLength_eq_log`), so the comment's "Expected outputs" (bits 5, 15,
    15, 15, 8, 9, 8, 8) are each one too large (`bitLength_comment_wrong`), and its sign for
    the tournament pair is wrong (`reference_certs`).
-/
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import TDLean.Core.NatLogSqrt

namespace TDLean.ARC.AIMO

/-! ## Encoding -/

/-- ORACLE: arc-agi/aimo3_roundtrip.v : encode_sym
  ORACLE: arc-agi/aimo3_symbol_geometry.v : encode_char -/
def encodeSym (rank info : ℕ) : ℕ := 2 * rank + info % 2

/-- ORACLE: arc-agi/aimo3_roundtrip.v : encode_injective -/
theorem encode_injective {r₁ r₂ i₁ i₂ : ℕ} (h₁ : i₁ ≤ 1) (h₂ : i₂ ≤ 1)
    (h : encodeSym r₁ i₁ = encodeSym r₂ i₂) : r₁ = r₂ ∧ i₁ = i₂ := by
  unfold encodeSym at h; constructor <;> omega

/-- ORACLE: arc-agi/aimo3_roundtrip.v : decode_encode_rank, decode_encode_info, perfect_roundtrip -/
theorem decode_encode (r i : ℕ) (h : i ≤ 1) :
    encodeSym r i / 2 = r ∧ encodeSym r i % 2 = i := by
  unfold encodeSym; constructor <;> omega

/-- ORACLE: arc-agi/aimo3_roundtrip.v : encode_decode -/
theorem encode_decode (h : ℕ) : encodeSym (h / 2) (h % 2) = h := by
  unfold encodeSym; omega

/-! ## The gap and the certificate -/

/-- ORACLE: arc-agi/aimo3_roundtrip.v : gap
  ORACLE: arc-agi/aimo3_symbol_geometry.v : gap -/
def gap (p a : ℕ) : ℕ := if p ≤ a then a - p else p - a

/-- ORACLE: arc-agi/aimo3_symbol_geometry.v -- auxiliary to this port -/
theorem gap_eq_dist (p a : ℕ) : gap p a = Nat.dist p a := by
  unfold gap Nat.dist; split <;> omega

/-- ORACLE: arc-agi/aimo3_symbol_geometry.v : gap_zero_iff_equal -/
theorem gap_zero_iff (p a : ℕ) : gap p a = 0 ↔ p = a := by
  unfold gap; split <;> (constructor <;> intro <;> omega)

/-- ORACLE: arc-agi/aimo3_symbol_geometry.v : gap_symmetric, gap_axis_well_defined -/
theorem gap_comm (p a : ℕ) : gap p a = gap a p := by unfold gap; split <;> split <;> omega

/-- ORACLE: arc-agi/aimo3_roundtrip.v : transit_P_to_A -/
def transitPA (p g : ℕ) (s : Bool) : ℕ := if s then p + g else p - g

/-- ORACLE: arc-agi/aimo3_roundtrip.v : transit_A_to_P -/
def transitAP (a g : ℕ) (s : Bool) : ℕ := if s then a - g else a + g

/-- ORACLE: arc-agi/aimo3_roundtrip.v : cert_determines_A, cert_determines_P, full_roundtrip,
  roundtrip_P_to_A_to_P, roundtrip_A_to_P_to_A, information_preserved,
  information_preserved_reverse -/
theorem roundtrip (p a : ℕ) :
    transitPA p (gap p a) (decide (p ≤ a)) = a ∧ transitAP a (gap p a) (decide (p ≤ a)) = p := by
  unfold transitPA transitAP gap
  by_cases h : p ≤ a <;>
    simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> omega

/-- ORACLE: arc-agi/aimo3_roundtrip.v : cert_captures_parity, parity_diff -/
theorem gap_parity (p a : ℕ) : (p % 2 + a % 2) % 2 = gap p a % 2 := by
  unfold gap; split <;> omega

/-- ORACLE: arc-agi/aimo3_roundtrip.v : even_gap_same_parity
  ORACLE: arc-agi/aimo3_symbol_geometry.v : halfstep_match_iff_even_gap, even_gap_mod -/
theorem even_gap_iff (p a : ℕ) : gap p a % 2 = 0 ↔ p % 2 = a % 2 := by
  unfold gap; split <;> (constructor <;> intro <;> omega)

/-- ORACLE: arc-agi/aimo3_roundtrip.v : Axis
  ORACLE: arc-agi/aimo3_symbol_geometry.v : Axis -/
inductive Axis | I | N | three
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/aimo3_roundtrip.v : pos_axis
  ORACLE: arc-agi/aimo3_symbol_geometry.v : pos_axis -/
def posAxis (h : ℕ) : Axis :=
  match h % 3 with
  | 0 => .I
  | 1 => .N
  | _ => .three

/-- ORACLE: arc-agi/aimo3_symbol_geometry.v : gaussian_axis_iff_mod3_zero -/
theorem posAxis_I_iff (h : ℕ) : posAxis h = .I ↔ h % 3 = 0 := by
  unfold posAxis
  have : h % 3 < 3 := Nat.mod_lt _ (by decide)
  rcases hh : h % 3 with _ | _ | _ | k <;> simp_all

/-- The Rocq `Program Fixpoint bit_length` (`bit_length (S n) = 1 + bit_length (n / 2)`),
  with fuel `f` in place of the measure.
  ORACLE: arc-agi/aimo3_roundtrip.v : bit_length
  ORACLE: arc-agi/aimo3_symbol_geometry.v : bit_length -/
def bitLengthF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | f + 1, n + 1 => 1 + bitLengthF f (n / 2)

/-- ORACLE: arc-agi/aimo3_roundtrip.v : bit_length -/
def bitLength (n : ℕ) : ℕ := bitLengthF n n

/-- ORACLE: arc-agi/aimo3_roundtrip.v -- auxiliary to this port -/
theorem bitLengthF_eq : ∀ f n : ℕ, n ≤ f → bitLengthF f n = Nat.log 2 (n + 1)
  | 0, 0, _ => by rw [bitLengthF, TDLean.Core.NatLogSqrt.log_one_right]
  | 0, _ + 1, h => absurd h (by omega)
  | _ + 1, 0, _ => by rw [bitLengthF, TDLean.Core.NatLogSqrt.log_one_right]
  | f + 1, n + 1, h => by
      rw [bitLengthF, bitLengthF_eq f (n / 2) (by omega),
        TDLean.Core.NatLogSqrt.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ n + 1 + 1)]
      have : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
      rw [this]; ring

/-- **Correction.** Rocq's `bit_length n` is `⌊log₂ (n + 1)⌋`, one less than the number of
  binary digits whenever `n + 1` is not a power of 2; it is not the bit length.
  ORACLE: arc-agi/aimo3_roundtrip.v : bit_length -/
theorem bitLength_eq_log (n : ℕ) : bitLength n = Nat.log 2 (n + 1) :=
  bitLengthF_eq n n le_rfl

/-- The Rocq comments' "Expected outputs" give `bits = 5, 15, 15, 15, 8, 9, 8, 8` for the
  eight reference gaps; `bit_length` computes `4, 14, 14, 14, 7, 8, 7, 7` (the numbers of
  binary digits are the expected values: `Nat.size`).
  ORACLE: arc-agi/aimo3_roundtrip.v : make_cert -/
theorem bitLength_comment_wrong :
    [24, 32664, 21400, 31895, 171, 316, 245, 231].map bitLength = [4, 14, 14, 14, 7, 8, 7, 7] ∧
    [24, 32664, 21400, 31895, 171, 316, 245, 231].map Nat.size = [5, 15, 15, 15, 8, 9, 8, 8] := by
  constructor
  · decide +kernel
  · decide +kernel

/-- The Rocq `GeoCertificate` of `aimo3_symbol_geometry.v`.
  ORACLE: arc-agi/aimo3_symbol_geometry.v : GeoCertificate, encode_pair -/
def encodePair (p a : ℕ) : ℕ × Axis × ℕ := (gap p a, posAxis (gap p a), bitLength (gap p a))

/-- ORACLE: arc-agi/aimo3_symbol_geometry.v : cert_determined_by_pair -/
theorem encodePair_of_gap {p₁ a₁ p₂ a₂ : ℕ} (h : gap p₁ a₁ = gap p₂ a₂) :
    encodePair p₁ a₁ = encodePair p₂ a₂ := by simp [encodePair, h]

/-- **Correction.** The certificate does not "uniquely characterize" the pair.
  ORACLE: arc-agi/aimo3_symbol_geometry.v : encode_pair -/
theorem encodePair_not_injective :
    encodePair 0 1 = encodePair 1 0 ∧ encodePair 0 1 = encodePair 5 6 := by decide

/-- The eight reference certificates `(gap, sign, axis, bit_length)`, evaluated. The
  comment's "Expected outputs" also give the wrong sign for the tournament pair
  (`418 ≤ 21818`, so `sign = true`, not `false`).
  ORACLE: arc-agi/aimo3_roundtrip.v : make_cert, triangle_roundtrip, alicebob_roundtrip,
  funceq_roundtrip
  ORACLE: arc-agi/aimo3_symbol_geometry.v : alice_bob_on_gaussian, triangle_on_gaussian -/
theorem reference_certs :
    [(312, 336), (287, 32951), (418, 21818), (298, 32193), (221, 50), (264, 580),
      (275, 520), (391, 160)].map (fun pa => (gap pa.1 pa.2, decide (pa.1 ≤ pa.2),
        posAxis (gap pa.1 pa.2), bitLength (gap pa.1 pa.2))) =
    [(24, true, .I, 4), (32664, true, .I, 14), (21400, true, .N, 14),
      (31895, true, .three, 14), (171, false, .I, 7), (316, true, .N, 8),
      (245, true, .three, 7), (231, false, .I, 7)] := by decide +kernel

end TDLean.ARC.AIMO
