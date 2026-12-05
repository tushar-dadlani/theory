import TDLean.Millennium.BSDp1SmallS1
import TDLean.Millennium.BSDp1SmallS2
import TDLean.Millennium.BSDp1SmallS3
import TDLean.Millennium.BSDp1SmallS4
import TDLean.Millennium.BSDp1SmallS5
import TDLean.Millennium.BSDp1SmallS6
import TDLean.Millennium.BSDp1SmallS7
import TDLean.Millennium.BSDp1SmallS8
import TDLean.Millennium.BSDp1SmallS9
import TDLean.Millennium.BSDp1SmallS10
import TDLean.Millennium.BSDp1SmallS11
import TDLean.Millennium.BSDp1SmallS12
import TDLean.Millennium.BSDp1SmallS13
import TDLean.Millennium.BSDp1ZhaoIff

/-!
# `S_p ≠ 0` for every prime `p ≡ 1 (mod 8)` with `Zhao p` below `5000` (choice-free)

`zhaoL5000`: the 80 primes `p ≡ 1 (mod 8)`, `p < 5000`, with `(−4)^((p−1)/8) ≢ 1 (mod p)`.
Birch's sum `K41.S p` was evaluated by the kernel in blocks of at most `1000` terms
(`BSDp1SmallS1`–`BSDp1SmallS13`): `S_p = 16` for most of them, `144` for a few.

* **`S_ne_zhaoL5000`**: `∀ p ∈ zhaoL5000, K41.S p ≠ (0, 0)`;
* **`mem_zhaoL5000`**: a prime `p ≡ 1 (mod 8)` below `5000` with `Zhao p` is in the list (kernel
  check `mRange 0 5000`, with `zv_sound` for the excluded `p`);
* **`S_ne_lt5000`**: `p < 5000`, `p` prime, `p ≡ 1 (8)`, `Zhao p` ⟹ `K41.S p ≠ (0, 0)`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.ZC

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.ClassNo (hasDiv hasDiv_sound)
open TDLean.Millennium.BSD.P1 (Zhao)

/-- The primes `p ≡ 1 (mod 8)` below `5000` with `Zhao p`. -/
def zhaoL5000 : List Nat :=
  [17, 73, 89, 97, 193, 233, 241, 281, 401, 433, 449, 601, 617, 641, 673, 769, 929, 937, 977,
   1009, 1033, 1049, 1097, 1193, 1289, 1297, 1361, 1409, 1433, 1481, 1489, 1609, 1697, 1721, 1753,
   1801, 1873, 1913, 2017, 2081, 2089, 2161, 2281, 2393, 2417, 2441, 2473, 2609, 2753, 2801, 2857,
   2897, 2969, 3041, 3049, 3169, 3257, 3329, 3449, 3457, 3529, 3617, 3673, 3697, 3793, 3833, 3889,
   4057, 4129, 4153, 4201, 4217, 4241, 4297, 4337, 4409, 4457, 4561, 4673, 4937]

theorem forall_mem_cons {P : Nat → Prop} {a : Nat} {l : List Nat} (ha : P a)
    (hl : ∀ p ∈ l, P p) : ∀ p ∈ a :: l, P p := by
  intro p h
  cases h with
  | head => exact ha
  | tail _ h => exact hl p h

/-- **`S_p ≠ 0`** for the 80 listed primes. -/
theorem S_ne_zhaoL5000 : ∀ p ∈ zhaoL5000, K41.S p ≠ (0, 0) :=
  forall_mem_cons (S_ne_of_eq S_val_17 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_73 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_89 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_97 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_193 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_233 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_241 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_281 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_401 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_433 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_449 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_601 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_617 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_641 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_673 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_769 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_929 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_937 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_977 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1009 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1033 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1049 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1097 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1193 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1289 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1297 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1361 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1409 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1433 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1481 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1489 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1609 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1697 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1721 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1753 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1801 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1873 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_1913 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2017 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2081 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2089 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2161 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2281 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2393 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2417 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2441 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2473 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2609 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2753 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2801 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2857 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2897 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_2969 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3041 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3049 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3169 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3257 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3329 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3449 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3457 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3529 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3617 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3673 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3697 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3793 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3833 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_3889 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_4057 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_4129 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_4153 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_4201 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_4217 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_4241 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_4297 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_4337 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_4409 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_4457 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_4561 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_4673 (by decide)) <|
  forall_mem_cons (S_ne_of_eq S_val_4937 (by decide)) <|
  fun _ h => nomatch h

/-! ## Completeness of the list -/

/-- `p` is excluded (not `≡ 1 mod 8`, not prime, or `(−4)^((p−1)/8) ≡ 1`), or listed. -/
def memChk (p : Nat) : Bool :=
  p % 8 != 1 || hasDiv p || decide (p < 5) || zv p || zhaoL5000.elem p

def mRange (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => memChk lo && mRange (lo + 1) k

theorem mRange_spec (k : Nat) : ∀ lo, mRange lo k = true → ∀ i, lo ≤ i → i < lo + k →
    memChk i = true := by
  induction k with
  | zero => intro lo _ i h1 h2; exact (show False by omega).elim
  | succ k ih =>
    intro lo h i h1 h2
    change (memChk lo && mRange (lo + 1) k) = true at h
    rw [Bool.and_eq_true] at h
    cases Nat.lt_or_ge lo i with
    | inl hlt => exact ih (lo + 1) h.2 i hlt (by omega)
    | inr hge =>
      have : i = lo := Nat.le_antisymm hge h1
      rw [this]; exact h.1

set_option maxRecDepth 100000 in
theorem mRange_5000 : mRange 0 5000 = true := by decide +kernel

theorem mem_zhaoL5000 {p : Nat} (hlt : p < 5000) (hp : IsPrime p) (h8 : p % 8 = 1)
    (hQ : Zhao p) : p ∈ zhaoL5000 := by
  have h := mRange_spec 5000 0 mRange_5000 p (Nat.zero_le p) hlt
  simp only [memChk, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · exact absurd h8 h
  · exact absurd hp (hasDiv_sound h)
  · exact (show False by have := hp.1; have : p % 8 = 1 := h8; omega).elim
  · exact absurd (zv_sound (by have := hp.1; omega) h) hQ
  · exact List.mem_of_elem_eq_true h

/-- **`S_p ≠ 0` for every prime `p ≡ 1 (mod 8)` below `5000` with `Zhao p`.** -/
theorem S_ne_lt5000 {p : Nat} (hlt : p < 5000) (hp : IsPrime p) (h8 : p % 8 = 1)
    (hQ : Zhao p) : K41.S p ≠ (0, 0) :=
  S_ne_zhaoL5000 p (mem_zhaoL5000 hlt hp h8 hQ)

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_ne_zhaoL5000' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_ne_zhaoL5000

/-- info: 'TDLean.Millennium.BSD.ZC.mem_zhaoL5000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.mem_zhaoL5000

/-- info: 'TDLean.Millennium.BSD.ZC.S_ne_lt5000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_ne_lt5000
