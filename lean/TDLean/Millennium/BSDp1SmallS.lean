import TDLean.Millennium.BSD41Kappa
import Mathlib.Tactic.Ring

/-!
# Birch's sum `S_p` in blocks, for kernel evaluation (choice-free)

`K41.S p = Σ_{a=1}^{p−1} (a/p) κ(4a/p)` is a single recursion of depth `p − 1`; evaluating it in
one `decide +kernel` declaration costs about `1 GB` of kernel memory per `1000` terms at
`p ≈ 5000`. This file splits it into blocks:

* `Sblk n lo m = Σ_{a=lo+1}^{lo+m} (a/n) κ(4a/n)`, **`Ssum_blk`**:
  `Ssum n (lo + m) = Ssum n lo + Sblk n lo m`;
* `Sch n lo ms`: consecutive blocks of lengths `ms`; **`S_eq_ch`**: `ms.sum = n − 1` ⟹
  `S n = Sch n 0 ms`.

The block values for the primes `p ≡ 1 (mod 8)` with `Zhao p` below `5000` are kernel-checked in
`BSDp1SmallS1`–`BSDp1SmallS13`, assembled in `BSDp1SmallSAll`.

Tier `[propext]` or less.
-/

namespace TDLean.Millennium.BSD.ZC

/-- Addition in `ℤ[i]`. -/
def gaddZ (x y : K41.GI) : K41.GI := (x.1 + y.1, x.2 + y.2)

/-- The block `Σ_{a=lo+1}^{lo+m} (a/n) κ(4a/n)`. -/
def Sblk (n lo : Nat) : Nat → K41.GI
  | 0 => (0, 0)
  | m + 1 => let s := Sblk n lo m; let c := K41.kappa (lo + m + 1) n
    (s.1 + K41.leg (lo + m + 1) n * c.1, s.2 + K41.leg (lo + m + 1) n * c.2)

/-- Consecutive blocks of lengths `ms`, starting after `lo`. -/
def Sch (n : Nat) : Nat → List Nat → K41.GI
  | _, [] => (0, 0)
  | lo, m :: ms => gaddZ (Sblk n lo m) (Sch n (lo + m) ms)

theorem Ssum_blk (n lo : Nat) : ∀ m, K41.Ssum n (lo + m) = gaddZ (K41.Ssum n lo) (Sblk n lo m)
  | 0 => by
    change K41.Ssum n lo = ((K41.Ssum n lo).1 + 0, (K41.Ssum n lo).2 + 0)
    rw [Int.add_zero, Int.add_zero]
  | m + 1 => by
    change ((K41.Ssum n (lo + m)).1 + K41.leg (lo + m + 1) n * (K41.kappa (lo + m + 1) n).1,
      (K41.Ssum n (lo + m)).2 + K41.leg (lo + m + 1) n * (K41.kappa (lo + m + 1) n).2) =
      gaddZ (K41.Ssum n lo)
        ((Sblk n lo m).1 + K41.leg (lo + m + 1) n * (K41.kappa (lo + m + 1) n).1,
        (Sblk n lo m).2 + K41.leg (lo + m + 1) n * (K41.kappa (lo + m + 1) n).2)
    rw [Ssum_blk n lo m]
    unfold gaddZ
    simp only [Prod.mk.injEq]
    constructor <;> ring

theorem Ssum_ch (n : Nat) : ∀ (ms : List Nat) (lo : Nat),
    K41.Ssum n (lo + ms.sum) = gaddZ (K41.Ssum n lo) (Sch n lo ms)
  | [], lo => by
    change K41.Ssum n (lo + 0) = ((K41.Ssum n lo).1 + 0, (K41.Ssum n lo).2 + 0)
    rw [Nat.add_zero, Int.add_zero, Int.add_zero]
  | m :: ms, lo => by
    rw [List.sum_cons, ← Nat.add_assoc, Ssum_ch n ms (lo + m), Ssum_blk n lo m]
    change gaddZ (gaddZ (K41.Ssum n lo) (Sblk n lo m)) (Sch n (lo + m) ms) =
      gaddZ (K41.Ssum n lo) (gaddZ (Sblk n lo m) (Sch n (lo + m) ms))
    unfold gaddZ
    simp only [Prod.mk.injEq]
    constructor <;> ring

/-- **`S_n` as a sum of blocks.** -/
theorem S_eq_ch (n : Nat) (ms : List Nat) (h : ms.sum = n - 1) : K41.S n = Sch n 0 ms := by
  have e := Ssum_ch n ms 0
  rw [Nat.zero_add, h] at e
  unfold K41.S
  rw [e]
  change ((0 : Int) + (Sch n 0 ms).1, (0 : Int) + (Sch n 0 ms).2) = Sch n 0 ms
  rw [Int.zero_add, Int.zero_add]

theorem S_ne_of_eq {n : Nat} {v : K41.GI} (h : K41.S n = v) (hv : v ≠ (0, 0)) :
    K41.S n ≠ (0, 0) :=
  h ▸ hv

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.S_eq_ch' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.S_eq_ch
