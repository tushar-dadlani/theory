/-
  TDLean.Millennium.BSDkBirchSum4 -- **`S_n ≠ 0` for every Iskra triple `n = p₁p₂p₃ < 10000`**, choice-free.

  `triplesLt10000`: the 17 ordered triples `[p₁, p₂, p₃]` of primes `≡ 3 (mod 8)` with
  `(p_j/p_i) = −1` for `j < i` and `p₁p₂p₃ < 10000` (each set of three primes has at most one such ordering,
  the tournament being transitive). Kernel values (`BSDkBirchSum1–3`): `S_n = 64i` for 14 of them and
  `S_n = 576i` for `n = 3363, 8987, 9291`. **`SK_ne_lt10000`**: `S_n ≠ 0` for all of them.
-/
import TDLean.Millennium.BSDkBirchSum1
import TDLean.Millennium.BSDkBirchSum2
import TDLean.Millennium.BSDkBirchSum3

namespace TDLean.Millennium.BSD.MCx

/-- The 17 Iskra triples with `n < 10000`, in Iskra order. -/
def triplesLt10000 : List (List Nat) :=
  [[11, 59, 3], [11, 3, 67], [3, 19, 43], [83, 11, 3], [59, 3, 19], [107, 11, 3], [3, 67, 19],
   [131, 11, 3], [11, 3, 163], [11, 179, 3], [107, 3, 19], [227, 11, 3], [3, 19, 139], [11, 251, 3],
   [3, 43, 67], [19, 43, 11], [3, 19, 163]]

/-- The primes `≡ 3 (mod 8)` below `1112`. -/
def P3lt1112 : List Nat :=
  [3, 11, 19, 43, 59, 67, 83, 107, 131, 139, 163, 179, 211, 227, 251, 283, 307, 331, 347, 379, 419, 443,
   467, 491, 499, 523, 547, 563, 571, 587, 619, 643, 659, 683, 691, 739, 787, 811, 827, 859, 883, 907, 947,
   971, 1019, 1051, 1091]

theorem ne_of_eqK {ps : List Nat} {v : K41.GI} (h : SK ps = v) (hv : v ≠ (0, 0)) : SK ps ≠ (0, 0) :=
  h ▸ hv

/-- **`S_n ≠ 0` for every listed Iskra triple.** -/
theorem SK_ne_lt10000 : ∀ ps ∈ triplesLt10000, SK ps ≠ (0, 0) := by
  intro ps h
  simp only [triplesLt10000, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact ne_of_eqK SK_11_59_3 (by decide)
  · exact ne_of_eqK SK_11_3_67 (by decide)
  · exact ne_of_eqK SK_3_19_43 (by decide)
  · exact ne_of_eqK SK_83_11_3 (by decide)
  · exact ne_of_eqK SK_59_3_19 (by decide)
  · exact ne_of_eqK SK_107_11_3 (by decide)
  · exact ne_of_eqK SK_3_67_19 (by decide)
  · exact ne_of_eqK SK_131_11_3 (by decide)
  · exact ne_of_eqK SK_11_3_163 (by decide)
  · exact ne_of_eqK SK_11_179_3 (by decide)
  · exact ne_of_eqK SK_107_3_19 (by decide)
  · exact ne_of_eqK SK_227_11_3 (by decide)
  · exact ne_of_eqK SK_3_19_139 (by decide)
  · exact ne_of_eqK SK_11_251_3 (by decide)
  · exact ne_of_eqK SK_3_43_67 (by decide)
  · exact ne_of_eqK SK_19_43_11 (by decide)
  · exact ne_of_eqK SK_3_19_163 (by decide)

end TDLean.Millennium.BSD.MCx
