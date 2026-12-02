import TDLean.Millennium.BSDeBirch2

/-!
# Birch's sums of `E_{2p}` and `E_{2pq}` are nonzero below a bound (kernel checks), choice-free

* `ok2P_p : (S2P p).1 % 32 = 16` for every prime `p ≡ 5 (mod 8)`, `p < 500` (24 primes, listed in `primes2P`);
* `ok2PQ_p_q : (S2PQ p q).1 % 128 = 64` for every pair of primes `p < q`,
  `p ≡ q ≡ 5 (mod 8)`, `pq < 500` (7 pairs, `pairs2PQ`);
* `S2P_ne_of_ok`, `S2PQ_ne_of_ok`: these force `S ≠ 0`.

Numerically (outside Lean, `p < 3000`, `pq < 6000`): `S2P p = 16·k²` and `S2PQ p q = 64·k²` with `k` odd
(`Ш` of odd order), so `S2P p ≡ 16 (mod 32)`, `S2PQ p q ≡ 64 (mod 128)`. One declaration per check (the kernel
keeps the intermediate values of a `decide +kernel` until the declaration is done).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

set_option maxRecDepth 100000

/-- The primes `p ≡ 5 (mod 8)` below the bound. -/
def primes2P : List Nat := [5, 13, 29, 37, 53, 61, 101, 109, 149, 157, 173, 181, 197, 229, 269, 277, 293, 317, 349, 373, 389, 397, 421, 461]

/-- The pairs of primes `p < q`, `p ≡ q ≡ 5 (mod 8)`, below the bound. -/
def pairs2PQ : List (Nat × Nat) := [(5, 13), (5, 29), (5, 37), (5, 53), (5, 61), (13, 29), (13, 37)]

theorem S2P_ne_of_ok {p : Nat} (h : (S2P p).1 % 32 = 16) : S2P p ≠ (0, 0) := fun h0 => by
  rw [h0] at h; exact absurd h (by decide)

theorem S2PQ_ne_of_ok {p q : Nat} (h : (S2PQ p q).1 % 128 = 64) : S2PQ p q ≠ (0, 0) := fun h0 => by
  rw [h0] at h; exact absurd h (by decide)

theorem ok2P_5 : (S2P 5).1 % 32 = 16 := by decide +kernel
theorem ok2P_13 : (S2P 13).1 % 32 = 16 := by decide +kernel
theorem ok2P_29 : (S2P 29).1 % 32 = 16 := by decide +kernel
theorem ok2P_37 : (S2P 37).1 % 32 = 16 := by decide +kernel
theorem ok2P_53 : (S2P 53).1 % 32 = 16 := by decide +kernel
theorem ok2P_61 : (S2P 61).1 % 32 = 16 := by decide +kernel
theorem ok2P_101 : (S2P 101).1 % 32 = 16 := by decide +kernel
theorem ok2P_109 : (S2P 109).1 % 32 = 16 := by decide +kernel
theorem ok2P_149 : (S2P 149).1 % 32 = 16 := by decide +kernel
theorem ok2P_157 : (S2P 157).1 % 32 = 16 := by decide +kernel
theorem ok2P_173 : (S2P 173).1 % 32 = 16 := by decide +kernel
theorem ok2P_181 : (S2P 181).1 % 32 = 16 := by decide +kernel
theorem ok2P_197 : (S2P 197).1 % 32 = 16 := by decide +kernel
theorem ok2P_229 : (S2P 229).1 % 32 = 16 := by decide +kernel

end TDLean.Millennium.BSD.MCx
