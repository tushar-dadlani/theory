/-
  TDLean.Constructive.Continuous -- uniformly continuous functions, with the modulus as data.

  Third rung of the constructive ladder. A function on the reals is not given pointwise (that
  would need a limit, i.e. a choice); it is a function on RATIONALS together with a modulus of
  uniform continuity `ω`:

      |a − b| ≤ 1/(ω k + 1)   ⟹   |f a − f b| ≤ 1/(k + 1),

  and its value at a real `x` is the computed sequence `(f x)ₙ = f (x_{2 ω(2n+1) + 1})`. Regularity
  of that sequence is proved by comparing both indices with a common far index `r`. Nothing here
  uses `Classical.choice`.
-/
import TDLean.Constructive.Real

namespace TDLean.Constructive

open Q

/-- A uniformly continuous function on the rationals, with its modulus. -/
structure UCFun where
  f : Q → Q
  ω : Nat → Nat
  cont : ∀ k a b, Le (abs (a - b)) (invSucc (ω k)) → Le (abs (f a - f b)) (invSucc k)

namespace UCFun

/-- The index at which the input is read: `2 ω(2n+1) + 1`. -/
def idx (F : UCFun) (n : Nat) : Nat := 2 * F.ω (2 * n + 1) + 1

/-- `|x_{idx n} − x_r| ≤ 1/(ω(2n+1) + 1)` once `r ≥ idx n`. -/
theorem close (F : UCFun) (x : R) (n r : Nat) (hr : F.idx n ≤ r) :
    Le (abs (x.seq (F.idx n) - x.seq r)) (invSucc (F.ω (2 * n + 1))) :=
  le_of_le_of_eqv
    (Q.le_trans (x.reg (F.idx n) r) (Q.add_le_add (Q.le_refl _) (invSucc_anti hr)))
    (invSucc_double _)

theorem close' (F : UCFun) (x : R) (n r : Nat) (hr : F.idx n ≤ r) :
    Le (abs (x.seq r - x.seq (F.idx n))) (invSucc (F.ω (2 * n + 1))) :=
  le_of_le_of_eqv
    (Q.le_trans (x.reg r (F.idx n)) (Q.add_le_add (invSucc_anti hr) (Q.le_refl _)))
    (Q.eqv_trans (Q.add_comm _ _) (invSucc_double _))

/-- **The extension of `F` to the reals.** -/
def apply (F : UCFun) (x : R) : R where
  seq n := F.f (x.seq (F.idx n))
  reg m n := by
    -- through `r = idx m + idx n`: each half is within `1/(2·+2)`, together `≤ 1/(m+1) + 1/(n+1)`
    let r := F.idx m + F.idx n
    have h1 : Le (abs (F.f (x.seq (F.idx m)) - F.f (x.seq r))) (invSucc (2 * m + 1)) :=
      F.cont _ _ _ (F.close x m r (Nat.le_add_right _ _))
    have h2 : Le (abs (F.f (x.seq r) - F.f (x.seq (F.idx n)))) (invSucc (2 * n + 1)) :=
      F.cont _ _ _ (F.close' x n r (Nat.le_add_left _ _))
    have h3 := Q.le_trans
      (le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_split (F.f (x.seq (F.idx m)))
        (F.f (x.seq r)) (F.f (x.seq (F.idx n)))))) (Q.abs_add_le _ _))
      (Q.add_le_add h1 h2)
    exact Q.le_trans h3 (Q.add_le_add (invSucc_anti (by omega)) (invSucc_anti (by omega)))

/-! ## A first example: `x ↦ 2x` -/

/-- `q ↦ q + q`, with modulus `ω k = 2k + 1`. -/
def double : UCFun where
  f q := q + q
  ω k := 2 * k + 1
  cont k a b h := by
    -- `|(a+a) − (b+b)| ≤ |a − b| + |a − b| ≤ 2/(2k+2) = 1/(k+1)`
    have e := abs_respects (sub_add_sub a a b b)
    have t := Q.le_trans (le_of_eqv_of_le (Q.eqv_symm e) (Q.abs_add_le _ _)) (Q.add_le_add h h)
    exact le_of_le_of_eqv t (invSucc_double k)

end UCFun

end TDLean.Constructive
