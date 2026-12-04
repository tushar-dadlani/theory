/-
  TDLean.Millennium.BSDp5Gen5 -- **the rational check `T ≤ Cc4 …` of `BSDp5Gen4` in pieces**.

  `BSDp5Gen4.LamPD_one_ge4` needs `Q.Le (mq T) (Cc4 q a b U L tb N0)`. For long heads (`N0 ≳ 2300`) one
  `decide +kernel` on `Cc4` holds the whole evaluation of `Lw4 … N0` at once (≈ 16 GB at `p = 349`).
  Here `Lw4` is continued from a checkpoint (`LwF`, `Lw4_LwF`), monotonically in the starting value
  (`LwF_mono`), so the check splits into lower bounds `Xᵢ ≤ Lw4 … Nᵢ`, each a separate `decide +kernel`
  (`Lw4_ge_step`), and a last check on `X + tail` (`Cc4_of_Lw`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen4

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- `Lw4` continued for `k` more steps from the value `x` at `N`. -/
def LwF (q : Nat) (U L : List Q) (tb : List (Nat × Int × Nat)) (x : Q) (N : Nat) : Nat → Q
  | 0 => x
  | k + 1 => if tbD tb (N + k + 1 + 1) = 0 then LwF q U L tb x N k
      else LwF q U L tb x N k + hd4 q U L tb (N + k + 1)

theorem Lw4_LwF (q : Nat) (U L : List Q) (tb : List (Nat × Int × Nat)) (N : Nat) :
    ∀ k, Lw4 q U L tb (N + k) = LwF q U L tb (Lw4 q U L tb N) N k
  | 0 => rfl
  | k + 1 => by
    show (if tbD tb (N + k + 1 + 1) = 0 then Lw4 q U L tb (N + k)
      else Lw4 q U L tb (N + k) + hd4 q U L tb (N + k + 1)) = _
    rw [Lw4_LwF q U L tb N k]; rfl

theorem LwF_mono (q : Nat) (U L : List Q) (tb : List (Nat × Int × Nat)) {x y : Q} (h : Q.Le x y) (N : Nat) :
    ∀ k, Q.Le (LwF q U L tb x N k) (LwF q U L tb y N k)
  | 0 => h
  | k + 1 => by
    show Q.Le (if tbD tb (N + k + 1 + 1) = 0 then LwF q U L tb x N k
        else LwF q U L tb x N k + hd4 q U L tb (N + k + 1))
      (if tbD tb (N + k + 1 + 1) = 0 then LwF q U L tb y N k
        else LwF q U L tb y N k + hd4 q U L tb (N + k + 1))
    by_cases hz : tbD tb (N + k + 1 + 1) = 0
    · rw [if_pos hz, if_pos hz]; exact LwF_mono q U L tb h N k
    · rw [if_neg hz, if_neg hz]; exact Q.add_le_add (LwF_mono q U L tb h N k) (Q.le_refl _)

/-- One checkpoint step: `x ≤ Lw4 N` and `X ≤ LwF x N k` give `X ≤ Lw4 (N + k)`. -/
theorem Lw4_ge_step (q : Nat) {U L : List Q} {tb : List (Nat × Int × Nat)} {N k : Nat} {x X : Q}
    (h1 : Q.Le x (Lw4 q U L tb N)) (h2 : Q.Le X (LwF q U L tb x N k)) : Q.Le X (Lw4 q U L tb (N + k)) := by
  rw [Lw4_LwF q U L tb N k]; exact Q.le_trans h2 (LwF_mono q U L tb h1 N k)

/-- The last check: `X ≤ Lw4 N` and `T ≤ X − Kt·A·r^{N+2}` give `T ≤ Cc4 … N`. -/
theorem Cc4_of_Lw (q : Nat) {a b : Nat} {U L : List Q} {tb : List (Nat × Int × Nat)} {N : Nat} {X T : Q}
    (hX : Q.Le X (Lw4 q U L tb N)) (hT : Q.Le T (X + -(Ktg a b * Atg q * pwQ (rr a b) (N + 2)))) :
    Q.Le T (Cc4 q a b U L tb N) :=
  Q.le_trans hT (Q.add_le_add hX (Q.le_refl _))

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.Lw4_ge_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lw4_ge_step

/-- info: 'TDLean.Millennium.BSD.MCx.Cc4_of_Lw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc4_of_Lw
