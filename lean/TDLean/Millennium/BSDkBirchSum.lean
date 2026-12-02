/-
  TDLean.Millennium.BSDkBirchSum -- **Birch's sum `S_n` for Iskra triples**, evaluated in blocks; choice-free.

  `SK ps = Σ_{a=1}^{n−1} (a/n) κ(4a/n)` (`BSDkBirch`) recurses `n − 1` levels deep, too deep for the kernel at
  `n ≈ 10⁴`. `SKblk ps lo m` is the block `Σ_{a=lo+1}^{lo+m}` and `SKch ps lo ms` the sum of consecutive blocks of
  the lengths `ms`; **`SK_eq_ch`**: `SK ps = SKch ps 0 ms` whenever `ms.sum = n − 1`.

  Numerics (scratch, not formal): for the Iskra triples `n = p₁p₂p₃ < 12000` (all `pᵢ ≡ 3 mod 8`) the values are
  `S_n = 64i` or `576i = 64·9i` (`v₂ = 6 = 2k`); for Iskra quadruples (`n ≥ 161601`) `S_n = 256·{1, 9, 25}`
  (`v₂ = 8`). A uniform proof would need `κ` modulo `2^{2k+1}`; not attempted.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDkBirch

namespace TDLean.Millennium.BSD.MCx

/-- Addition in `ℤ[i]`. -/
def gaddK (x y : K41.GI) : K41.GI := (x.1 + y.1, x.2 + y.2)

/-- The block `Σ_{a=lo+1}^{lo+m} (a/n) κ(4a/n)`. -/
def SKblk (ps : List Nat) (lo : Nat) : Nat → K41.GI
  | 0 => (0, 0)
  | m + 1 => let s := SKblk ps lo m; let c := K41.kappa (lo + m + 1) ps.prod; let j := jacK ps (lo + m + 1)
    (s.1 + j * c.1, s.2 + j * c.2)

/-- Consecutive blocks of lengths `ms`, starting after `lo`. -/
def SKch (ps : List Nat) : Nat → List Nat → K41.GI
  | _, [] => (0, 0)
  | lo, m :: ms => gaddK (SKblk ps lo m) (SKch ps (lo + m) ms)

theorem SKsum_blk (ps : List Nat) (lo : Nat) : ∀ m, SKsum ps (lo + m) = gaddK (SKsum ps lo) (SKblk ps lo m)
  | 0 => by
    show SKsum ps lo = ((SKsum ps lo).1 + 0, (SKsum ps lo).2 + 0)
    rw [Int.add_zero, Int.add_zero]
  | m + 1 => by
    show ((SKsum ps (lo + m)).1 + jacK ps (lo + m + 1) * (K41.kappa (lo + m + 1) ps.prod).1,
      (SKsum ps (lo + m)).2 + jacK ps (lo + m + 1) * (K41.kappa (lo + m + 1) ps.prod).2) =
      gaddK (SKsum ps lo) ((SKblk ps lo m).1 + jacK ps (lo + m + 1) * (K41.kappa (lo + m + 1) ps.prod).1,
        (SKblk ps lo m).2 + jacK ps (lo + m + 1) * (K41.kappa (lo + m + 1) ps.prod).2)
    rw [SKsum_blk ps lo m]
    unfold gaddK
    simp only [Prod.mk.injEq]
    constructor <;> ring

theorem SKsum_ch (ps : List Nat) : ∀ (ms : List Nat) (lo : Nat),
    SKsum ps (lo + ms.sum) = gaddK (SKsum ps lo) (SKch ps lo ms)
  | [], lo => by
    show SKsum ps (lo + 0) = ((SKsum ps lo).1 + 0, (SKsum ps lo).2 + 0)
    rw [Nat.add_zero, Int.add_zero, Int.add_zero]
  | m :: ms, lo => by
    rw [List.sum_cons, ← Nat.add_assoc, SKsum_ch ps ms (lo + m), SKsum_blk ps lo m]
    show gaddK (gaddK (SKsum ps lo) (SKblk ps lo m)) (SKch ps (lo + m) ms) =
      gaddK (SKsum ps lo) (gaddK (SKblk ps lo m) (SKch ps (lo + m) ms))
    unfold gaddK
    simp only [Prod.mk.injEq]
    constructor <;> ring

/-- **`S_n` as a sum of blocks.** -/
theorem SK_eq_ch (ps : List Nat) (ms : List Nat) (h : ms.sum = ps.prod - 1) : SK ps = SKch ps 0 ms := by
  have e := SKsum_ch ps ms 0
  rw [Nat.zero_add, h] at e
  unfold SK
  rw [e]
  show ((0 : Int) + (SKch ps 0 ms).1, (0 : Int) + (SKch ps 0 ms).2) = SKch ps 0 ms
  rw [Int.zero_add, Int.zero_add]

end TDLean.Millennium.BSD.MCx
