/-
  TDLean.Constructive.CxRHModulusGood -- **The target as one Π⁰₁ sentence, given height data.**

  `Cx.HData n` packages what `Cx.mod_band` needs at box `n`: a rectangle containing `[0, 1] × [−T, T]` (in `w = s/2`)
  with margin, `n + 4 ≤ 2T`, an edge lower bound `|ξ| ≥ 1/(c+1)`, an exact zero count `N` (winding number `2πi·N`) and
  the `N` zeros as located points `1/(A+1)` apart. **It does not say that the zeros are on the line**: that is
  `Cx.OnLine`, the RH content. `Cx.GoodHeights` is height data for every `n`.

  * `Cx.Kexp G n = 3·(KA + modKB (modMx A N D c n) T + 1) + 2`, read off the data: an explicit level for every box.
  * `Cx.pi01_of_online`: `OnLine` at every height gives `rhTest n (Kexp G n) = true` for every `n`, a single
    decidable statement per `n`; with `Cx.rh_of_bound` this gives RH.
  * `Cx.good_pi01`: if RH puts the listed zeros on the line, then
    **`RiemannHypothesis ↔ ∀ n, rhTest n (Kexp G n) = true`** — RH as a Π⁰₁ sentence with an explicit modulus.

  **What is not formalized.** `GoodHeights` is height data for *all* `n`. Classically it exists unconditionally: the
  zeros of `ξ` up to any height are finitely many and can be counted and located, and good heights `T` with an
  explicit lower bound on `|ξ|` along the horizontal edges exist in every `[n, n + 1]` (a Jensen-type density
  argument). Neither is proved here; at height `308` the data is supplied by W739 (`Cx.rh_prefix_ext`). The step
  "RH puts the listed zeros on the line" (hypothesis of `Cx.good_pi01`) is also not formalized; it needs the
  factorisation `ξ(w) = w π^{−w} Γ(w) (s−1)ζ(s)` off `w = ½` and the symmetry `ξ(½ − w) = ξ(w)`. RH remains open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHModulusBox

namespace TDLean.Constructive

open Q

namespace Cx

/-- **Height data for box `n`**: the data of `Cx.mod_band` except the location of the zeros on the line. -/
structure HData (n : Nat) where
  r : Rct
  M : Nat
  hM : r.Bd M
  hM1 : 1 ≤ M
  x0 : Q
  y0 : Q
  K : Nat
  hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))
  B0 : Nat
  hx0 : Q.Le (Q.abs x0) (mq B0)
  hy0 : Q.Le (Q.abs y0) (mq B0)
  A : Nat
  N : Nat
  zs : Nat → ZPt r M
  h0s : ∀ i, i < N → Eqv (Xi (zs i).z) (ofR (R.ofQ 0))
  hap : ∀ i j, i < N → j < N → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z))
  c : Nat
  hlow : BdLowF r Xi c
  hcount : Eqv (xiCount hM c) (c2pi * ofR (R.ofQ (mq N)))
  D : Nat
  hD1 : 1 ≤ D
  hW : Q.Le ((r.x2 + -r.x1) + (r.y2 + -r.y1)) (mq D)
  T : Nat
  hx1 : Q.Le (r.x1 + invSucc 3) 0
  hx2 : Q.Le (mq 3 * invSucc 3 + invSucc 3) r.x2
  hy1 : Q.Le (r.y1 + invSucc 3) (-mq T)
  hy2 : Q.Le (mq T + invSucc 3) r.y2
  hST : n + 4 ≤ 2 * T

/-- **The listed zeros are on the line** (the RH content of the height data). -/
def OnLine {n : Nat} (H : HData n) : Prop := ∀ i, i < H.N → R.Eqv (H.zs i).z.re (R.ofQ (invSucc 3))

/-- **Good heights**: height data for every box. -/
def GoodHeights : Type := ∀ n, HData n

/-- **The explicit modulus** read off the height data. -/
def Kexp (G : GoodHeights) (n : Nat) : Nat :=
  3 * modKbox (modKB (modMx (G n).A (G n).N (G n).D (G n).c n) (G n).T) + 2

/-- With the zeros on the line, box `n` passes at the explicit level `Kexp G n`. -/
theorem kexp_pass {n : Nat} (H : HData n) (hL : OnLine H) :
    rhTest n (3 * modKbox (modKB (modMx H.A H.N H.D H.c n) H.T) + 2) = true :=
  loc_modulus_gen (mod_band H.hM H.hM1 H.hin H.hx0 H.hy0 H.N H.zs H.h0s hL H.hap H.hlow H.hcount H.hD1 H.hW
    H.hx1 H.hx2 H.hy1 H.hy2 (m := n) (S := n) H.hST)

/-- **Π⁰₁ from good heights**: the zeros on the line at every height give `rhTest n (Kexp G n)` for every `n`. -/
theorem pi01_of_online (G : GoodHeights) (hL : ∀ n, OnLine (G n)) : ∀ n, rhTest n (Kexp G n) = true :=
  fun n => kexp_pass (G n) (hL n)

theorem rh_of_good (G : GoodHeights) (hL : ∀ n, OnLine (G n)) : RiemannHypothesis :=
  rh_of_bound (Kexp G) (pi01_of_online G hL)

/-- **RH as one Π⁰₁ sentence with an explicit modulus**, given good heights and that RH puts the listed zeros on
  the line. -/
theorem good_pi01 (G : GoodHeights) (hRL : RiemannHypothesis → ∀ n, OnLine (G n)) :
    RiemannHypothesis ↔ ∀ n, rhTest n (Kexp G n) = true :=
  ⟨fun h => pi01_of_online G (hRL h), rh_of_bound (Kexp G)⟩

end Cx

end TDLean.Constructive
