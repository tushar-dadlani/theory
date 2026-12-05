import TDLean.Millennium.BSDp1FastS1
import TDLean.Millennium.BSDp1FastS2
import TDLean.Millennium.BSDp1FastS3
import TDLean.Millennium.BSDp1FastS4
import TDLean.Millennium.BSDp1FastS5
import TDLean.Millennium.BSDp1FastS6
import TDLean.Millennium.BSDp1FastS7
import TDLean.Millennium.BSDp1FastS8
import TDLean.Millennium.BSDp1FastS9
import TDLean.Millennium.BSDp1FastS10
import TDLean.Millennium.BSDp1FastS11
import TDLean.Millennium.BSDp1FastS12
import TDLean.Millennium.BSDp1FastS13
import TDLean.Millennium.BSDp1FastS14
import TDLean.Millennium.BSDp1SmallSAll

/-!
# `S_p ≠ 0` for every prime `p ≡ 1 (mod 8)` with `Zhao p` below `20000` (choice-free)

`zhaoL20000F`: the 205 primes `p ≡ 1 (mod 8)`, `5000 ≤ p < 20000`, with
`(−4)^((p−1)/8) ≢ 1 (mod p)`. For each, `fastNe p = true` (`BSDp1FastS1`–`BSDp1FastS14`:
Birch's sum evaluated by the fast kernel evaluator `BSDp1FastS` in `ℤ/M`, blocks of `1000` terms),
so `K41.S p ≠ (0, 0)` by `fastNe_sound`.

* **`S_ne_zhaoL20000F`**: `∀ p ∈ zhaoL20000F, K41.S p ≠ (0, 0)`;
* **`mem_zhaoL20000F`**: a prime `p ≡ 1 (mod 8)` with `Zhao p` and `5000 ≤ p < 20000` is in the
  list (kernel checks `fRange 5000 5000`, `fRange 10000 5000`, `fRange 15000 5000`);
* **`S_ne_lt20000`**: `p < 20000`, `p` prime, `p ≡ 1 (8)`, `Zhao p` ⟹ `K41.S p ≠ (0, 0)` (below
  `5000` this is `ZC.S_ne_lt5000`).

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.ZF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.ClassNo (hasDiv hasDiv_sound)
open TDLean.Millennium.BSD.P1 (Zhao)
open TDLean.Millennium.BSD.ZC (forall_mem_cons zv zv_sound)

/-- The primes `p ≡ 1 (mod 8)`, `5000 ≤ p < 20000`, with `Zhao p`. -/
def zhaoL20000F : List Nat :=
  [5009, 5081, 5113, 5153, 5209, 5281, 5441, 5521, 5689, 5737, 5857, 5881, 5953, 6089, 6113,
   6121, 6257, 6337, 6361, 6521, 6553, 6569, 6577, 6673, 6737, 6761, 6793, 6833, 6841, 6857,
   6961, 6977, 7057, 7129, 7297, 7457, 7481, 7529, 7537, 7577, 7649, 7681, 7753, 7817, 7873,
   7937, 7993, 8017, 8233, 8353, 8513, 8537, 8641, 8689, 8713, 8737, 8753, 8761, 8849, 8929,
   8969, 9001, 9041, 9209, 9241, 9337, 9721, 9769, 9857, 10193, 10273, 10289, 10321, 10457,
   10529, 10753, 10889, 10937, 11113, 11161, 11177, 11257, 11321, 11393, 11489, 11657, 11681,
   11801, 11953, 12041, 12073, 12097, 12113, 12289, 12329, 12377, 12401, 12409, 12433, 12457,
   12473, 12553, 12569, 12689, 12697, 12713, 12721, 12841, 13009, 13049, 13249, 13297, 13313,
   13337, 13417, 13457, 13537, 13553, 13649, 13681, 13697, 13729, 13873, 13913, 14033, 14081,
   14177, 14249, 14537, 14561, 14633, 14657, 14713, 14969, 15017, 15137, 15193, 15233, 15241,
   15289, 15329, 15377, 15473, 15601, 15649, 15881, 15889, 15937, 16001, 16033, 16097, 16249,
   16273, 16361, 16369, 16481, 16529, 16553, 16561, 16633, 16649, 16657, 16729, 16993, 17033,
   17041, 17209, 17321, 17393, 17417, 17489, 17497, 17569, 17609, 17681, 17713, 17737, 17761,
   17881, 17921, 17929, 18041, 18049, 18097, 18121, 18169, 18233, 18401, 18521, 18617, 18713,
   18913, 19009, 19073, 19289, 19417, 19433, 19489, 19553, 19577, 19681, 19697, 19889, 19937,
   19993]

set_option maxRecDepth 10000 in
/-- **`S_p ≠ 0`** for the 205 listed primes. -/
theorem S_ne_zhaoL20000F : ∀ p ∈ zhaoL20000F, K41.S p ≠ (0, 0) :=
  forall_mem_cons (fastNe_sound fne_5009 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_5081 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_5113 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_5153 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_5209 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_5281 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_5441 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_5521 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_5689 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_5737 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_5857 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_5881 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_5953 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6089 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6113 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6121 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6257 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6337 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6361 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6521 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6553 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6569 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6577 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6673 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6737 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6761 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6793 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6833 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6841 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6857 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6961 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_6977 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7057 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7129 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7297 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7457 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7481 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7529 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7537 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7577 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7649 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7681 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7753 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7817 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7873 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7937 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_7993 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8017 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8233 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8353 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8513 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8537 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8641 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8689 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8713 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8737 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8753 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8761 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8849 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8929 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_8969 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_9001 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_9041 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_9209 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_9241 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_9337 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_9721 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_9769 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_9857 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_10193 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_10273 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_10289 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_10321 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_10457 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_10529 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_10753 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_10889 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_10937 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_11113 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_11161 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_11177 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_11257 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_11321 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_11393 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_11489 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_11657 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_11681 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_11801 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_11953 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12041 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12073 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12097 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12113 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12289 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12329 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12377 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12401 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12409 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12433 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12457 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12473 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12553 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12569 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12689 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12697 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12713 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12721 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_12841 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13009 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13049 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13249 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13297 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13313 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13337 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13417 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13457 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13537 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13553 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13649 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13681 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13697 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13729 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13873 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_13913 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_14033 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_14081 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_14177 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_14249 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_14537 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_14561 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_14633 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_14657 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_14713 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_14969 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15017 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15137 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15193 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15233 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15241 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15289 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15329 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15377 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15473 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15601 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15649 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15881 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15889 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_15937 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16001 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16033 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16097 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16249 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16273 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16361 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16369 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16481 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16529 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16553 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16561 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16633 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16649 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16657 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16729 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_16993 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17033 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17041 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17209 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17321 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17393 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17417 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17489 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17497 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17569 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17609 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17681 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17713 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17737 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17761 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17881 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17921 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_17929 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_18041 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_18049 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_18097 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_18121 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_18169 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_18233 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_18401 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_18521 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_18617 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_18713 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_18913 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_19009 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_19073 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_19289 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_19417 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_19433 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_19489 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_19553 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_19577 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_19681 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_19697 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_19889 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_19937 (by decide)) <|
  forall_mem_cons (fastNe_sound fne_19993 (by decide)) <|
  fun _ h => nomatch h

/-! ## Completeness of the list -/

/-- `p` is excluded (not `≡ 1 mod 8`, not prime, or `(−4)^((p−1)/8) ≡ 1`), or listed. -/
def fChk (p : Nat) : Bool :=
  p % 8 != 1 || hasDiv p || decide (p < 5) || zv p || zhaoL20000F.elem p

def fRange (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => fChk lo && fRange (lo + 1) k

theorem fRange_spec (k : Nat) : ∀ lo, fRange lo k = true → ∀ i, lo ≤ i → i < lo + k →
    fChk i = true := by
  induction k with
  | zero => intro lo _ i h1 h2; exact (show False by omega).elim
  | succ k ih =>
    intro lo h i h1 h2
    change (fChk lo && fRange (lo + 1) k) = true at h
    rw [Bool.and_eq_true] at h
    cases Nat.lt_or_ge lo i with
    | inl hlt => exact ih (lo + 1) h.2 i hlt (by omega)
    | inr hge =>
      have : i = lo := Nat.le_antisymm hge h1
      rw [this]; exact h.1

set_option maxRecDepth 100000 in
theorem fRange_5000 : fRange 5000 5000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem fRange_10000 : fRange 10000 5000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem fRange_15000 : fRange 15000 5000 = true := by decide +kernel

theorem fChk_of {i : Nat} (h1 : 5000 ≤ i) (h2 : i < 20000) : fChk i = true := by
  cases Nat.lt_or_ge i 10000 with
  | inl h => exact fRange_spec 5000 5000 fRange_5000 i h1 h
  | inr h =>
    cases Nat.lt_or_ge i 15000 with
    | inl h' => exact fRange_spec 5000 10000 fRange_10000 i h h'
    | inr h' => exact fRange_spec 5000 15000 fRange_15000 i h' h2

theorem mem_zhaoL20000F {p : Nat} (hge : 5000 ≤ p) (hlt : p < 20000) (hp : IsPrime p)
    (h8 : p % 8 = 1) (hQ : Zhao p) : p ∈ zhaoL20000F := by
  have h := fChk_of hge hlt
  simp only [fChk, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · exact absurd h8 h
  · exact absurd hp (hasDiv_sound h)
  · exact (show False by omega).elim
  · exact absurd (zv_sound (by omega) h) hQ
  · exact List.mem_of_elem_eq_true h

/-- **`S_p ≠ 0` for every prime `p ≡ 1 (mod 8)` below `20000` with `Zhao p`.** -/
theorem S_ne_lt20000 {p : Nat} (hlt : p < 20000) (hp : IsPrime p) (h8 : p % 8 = 1)
    (hQ : Zhao p) : K41.S p ≠ (0, 0) := by
  cases Nat.lt_or_ge p 5000 with
  | inl h => exact ZC.S_ne_lt5000 h hp h8 hQ
  | inr h => exact S_ne_zhaoL20000F p (mem_zhaoL20000F h hlt hp h8 hQ)

end TDLean.Millennium.BSD.ZF

/-- info: 'TDLean.Millennium.BSD.ZF.S_ne_zhaoL20000F' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZF.S_ne_zhaoL20000F

/-- info: 'TDLean.Millennium.BSD.ZF.mem_zhaoL20000F' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZF.mem_zhaoL20000F

/-- info: 'TDLean.Millennium.BSD.ZF.S_ne_lt20000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZF.S_ne_lt20000
