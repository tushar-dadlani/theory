/-
  TDLean.PureReal.ZLine308 -- **`Re ζ(σ + 308i) ≥ 1/2` for every real `σ ∈ [1/2, 33/16]`, with no axioms at all**: the
  bottom edge of Turing's rectangle at height 308 (W739), on the axiom-free tower.

  `ζ` is the Euler–Maclaurin continuation `C.zetaE` (F6) with the cut `618`; it does not depend on the cut (`C.zetaE_cut`)
  nor on the bounds carried by its proof data (`C.zetaE_congr`), and it is the Dirichlet series on `Re s ≥ 2`
  (`C.zetaE_eq_zeta2`). The 54 overlapping pieces of the W739 certificate: pieces 0–52 by the Euler–Maclaurin
  certificate (`PZE308Pk.re_zeta_ge`, F9–F10), piece 53 by the Dirichlet series (`PZSeg308P53.re_zeta_ge`, E2). A real
  `σ` is placed in a piece by cotransitivity along the overlaps (`R.walk`): no decision on reals is needed.

  Guards: `TDLean/Audit/PureRealWave38.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.ZE308P0
import TDLean.PureReal.ZE308P1
import TDLean.PureReal.ZE308P2
import TDLean.PureReal.ZE308P3
import TDLean.PureReal.ZE308P4
import TDLean.PureReal.ZE308P5
import TDLean.PureReal.ZE308P6
import TDLean.PureReal.ZE308P7
import TDLean.PureReal.ZE308P8
import TDLean.PureReal.ZE308P9
import TDLean.PureReal.ZE308P10
import TDLean.PureReal.ZE308P11
import TDLean.PureReal.ZE308P12
import TDLean.PureReal.ZE308P13
import TDLean.PureReal.ZE308P14
import TDLean.PureReal.ZE308P15
import TDLean.PureReal.ZE308P16
import TDLean.PureReal.ZE308P17
import TDLean.PureReal.ZE308P18
import TDLean.PureReal.ZE308P19
import TDLean.PureReal.ZE308P20
import TDLean.PureReal.ZE308P21
import TDLean.PureReal.ZE308P22
import TDLean.PureReal.ZE308P23
import TDLean.PureReal.ZE308P24
import TDLean.PureReal.ZE308P25
import TDLean.PureReal.ZE308P26
import TDLean.PureReal.ZE308P27
import TDLean.PureReal.ZE308P28
import TDLean.PureReal.ZE308P29
import TDLean.PureReal.ZE308P30
import TDLean.PureReal.ZE308P31
import TDLean.PureReal.ZE308P32
import TDLean.PureReal.ZE308P33
import TDLean.PureReal.ZE308P34
import TDLean.PureReal.ZE308P35
import TDLean.PureReal.ZE308P36
import TDLean.PureReal.ZE308P37
import TDLean.PureReal.ZE308P38
import TDLean.PureReal.ZE308P39
import TDLean.PureReal.ZE308P40
import TDLean.PureReal.ZE308P41
import TDLean.PureReal.ZE308P42
import TDLean.PureReal.ZE308P43
import TDLean.PureReal.ZE308P44
import TDLean.PureReal.ZE308P45
import TDLean.PureReal.ZE308P46
import TDLean.PureReal.ZE308P47
import TDLean.PureReal.ZE308P48
import TDLean.PureReal.ZE308P49
import TDLean.PureReal.ZE308P50
import TDLean.PureReal.ZE308P51
import TDLean.PureReal.ZE308P52
import TDLean.PureReal.ZPiece308P53

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Limits of equal sequences -/

theorem CauchySeq.lim_congr (X Y : CauchySeq) (h : ∀ i, R.Eqv (X.xs i) (Y.xs i)) : R.Eqv X.lim Y.lim := by
  have hz : R.Le (R.abs (X.lim + -Y.lim)) (R.ofQ 0) := R.le_of_le_add_small (c := 2) fun j => by
    have nx := CauchySeq.lim_spec X j (X.μ j + Y.μ j) (Nat.le_add_right _ _)
    have ny := CauchySeq.lim_spec Y j (X.μ j + Y.μ j) (Nat.le_add_left _ _)
    have dx := R.abs_sub_le_of (R.le_of_near (R.near_symm nx)) (R.le_of_near nx)
    have dy := R.abs_sub_le_of (R.le_of_near ny) (R.le_of_near (R.near_symm ny))
    generalize X.μ j + Y.μ j = i at dx dy
    have t : R.Le (R.abs (X.lim + -Y.lim))
        (R.abs (X.lim + -X.xs i) + (R.abs (X.xs i + -Y.xs i) + R.abs (Y.xs i + -Y.lim))) :=
      RE.le [X.lim, X.xs i, Y.xs i, Y.lim] (e1 := .abs (.add (.var 0) (.neg (.var 3))))
        (e2 := .add (.abs (.add (.var 0) (.neg (.var 1)))) (.add (.abs (.add (.var 1) (.neg (.var 2))))
          (.abs (.add (.var 2) (.neg (.var 3)))))) fun v => by
          show Q.Le (Q.abs (v 0 + -v 3)) (Q.abs (v 0 + -v 1) + (Q.abs (v 1 + -v 2) + Q.abs (v 2 + -v 3)))
          refine Q.le_trans (Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv ((v 0 + -v 1) + ((v 1 + -v 2) + (v 2 + -v 3))) (v 0 + -v 3) by
            generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; generalize v 3 = e; pring)) (Q.abs_add_le _ _))
            (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _))
    have mid : R.Le (R.abs (X.xs i + -Y.xs i)) (R.ofQ 0) :=
      R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (h i) (R.eqv_refl _))
        (RE.eqv [Y.xs i] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by
          show Q.Eqv (v 0 + -v 0) 0; generalize v 0 = a; pring))) R.abs_zero_eqv)
    refine R.le_trans t (R.le_trans (R.add_le_add dx (R.add_le_add mid dy)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (invSucc j)) (.add (.const 0) (.const (invSucc j))))
      (e2 := .add (.const 0) (.mul (.const (qn 2)) (.const (invSucc j)))) fun _ =>
        show Q.Eqv (invSucc j + (0 + invSucc j)) (0 + qn 2 * invSucc j) by pring
  have z := R.eqv_zero_of_abs_le hz
  exact R.eqv_trans (RE.eqv [X.lim, Y.lim] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
      show Q.Eqv (v 0) (v 0 + -v 1 + v 1); generalize v 0 = a; generalize v 1 = b; pring)
    (R.eqv_trans (R.add_respects z (R.eqv_refl _)) (RE.eqv [Y.lim] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (0 + v 0) (v 0); generalize v 0 = a; pring))

namespace C

/-- **`ζ_E` does not depend on the bounds carried by its proof data.** -/
theorem zetaE_congr (s : C) {σS σS' : Q} (h0 : Q.Le 0 σS) (h0' : Q.Le 0 σS') (hS : R.Le (n1 s) (R.ofQ σS))
    (hS' : R.Le (n1 s) (R.ofQ σS')) (hσ hσ' : R.Le (R.ofQ 0) s.re) (a : CApart (s + -one)) (N0 : Nat)
    (hN : Q.Le (σS + 2) (qn (N0 + 2))) (hN' : Q.Le (σS' + 2) (qn (N0 + 2))) :
    Eqv (zetaE s h0 hS hσ a N0 hN) (zetaE s h0' hS' hσ' a N0 hN') :=
  add_respects (eqv_refl _) ⟨CauchySeq.lim_congr _ _ fun _ => R.eqv_refl _, CauchySeq.lim_congr _ _ fun _ => R.eqv_refl _⟩

end C

/-! ### Walking along overlapping pieces -/

theorem idx_comm (k : Nat) : ∀ d, k + 1 + d = k + (d + 1)
  | 0 => rfl
  | d + 1 => congrArg Nat.succ (idx_comm k d)

/-- **Placing a real in one of overlapping pieces** by cotransitivity: pieces `[a k, b k]`, `k ≤ M`, with
`a (k+1) + 2/10⁴ < b k`. -/
theorem R.walk {P : Prop} {x : R} (a b : Nat → Q) (M : Nat)
    (hov : ∀ k, k < M → Q.Lt (a (k + 1) + (invSucc 9999 + invSucc 9999)) (b k))
    (hP : ∀ k, k ≤ M → R.Le (R.ofQ (a k)) x → R.Le x (R.ofQ (b k)) → P) (hxM : R.Le x (R.ofQ (b M))) :
    ∀ d k, k + d = M → R.Le (R.ofQ (a k)) x → P
  | 0, k, hk, hx => by
    have e : k = M := hk
    subst e
    exact hP k (Nat.le_refl k) hx hxM
  | d + 1, k, hk, hx =>
    have hlt : k < M := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right k d)) (Nat.le_of_eq hk)
    match R.Lt.cotrans (⟨9999, hov k hlt⟩ :
        R.Lt (R.ofQ (a (k + 1))) (R.ofQ (b k))) x with
    | .inl h => R.walk a b M hov hP hxM d (k + 1) ((idx_comm k d).trans hk) (R.le_of_lt h)
    | .inr h => hP k (Nat.le_of_lt hlt) hx (R.le_of_lt h)

namespace PZLine308

abbrev tau : Q := (Q.frac (Z.ofNat 308) 0)
abbrev sL : Q := (Q.frac (Z.ofNat 1) 1)
abbrev sR : Q := (Q.frac (Z.ofNat 33) 15)

def aP : Nat → Q
  | 0 => PZE308P0.sa
  | 1 => PZE308P1.sa
  | 2 => PZE308P2.sa
  | 3 => PZE308P3.sa
  | 4 => PZE308P4.sa
  | 5 => PZE308P5.sa
  | 6 => PZE308P6.sa
  | 7 => PZE308P7.sa
  | 8 => PZE308P8.sa
  | 9 => PZE308P9.sa
  | 10 => PZE308P10.sa
  | 11 => PZE308P11.sa
  | 12 => PZE308P12.sa
  | 13 => PZE308P13.sa
  | 14 => PZE308P14.sa
  | 15 => PZE308P15.sa
  | 16 => PZE308P16.sa
  | 17 => PZE308P17.sa
  | 18 => PZE308P18.sa
  | 19 => PZE308P19.sa
  | 20 => PZE308P20.sa
  | 21 => PZE308P21.sa
  | 22 => PZE308P22.sa
  | 23 => PZE308P23.sa
  | 24 => PZE308P24.sa
  | 25 => PZE308P25.sa
  | 26 => PZE308P26.sa
  | 27 => PZE308P27.sa
  | 28 => PZE308P28.sa
  | 29 => PZE308P29.sa
  | 30 => PZE308P30.sa
  | 31 => PZE308P31.sa
  | 32 => PZE308P32.sa
  | 33 => PZE308P33.sa
  | 34 => PZE308P34.sa
  | 35 => PZE308P35.sa
  | 36 => PZE308P36.sa
  | 37 => PZE308P37.sa
  | 38 => PZE308P38.sa
  | 39 => PZE308P39.sa
  | 40 => PZE308P40.sa
  | 41 => PZE308P41.sa
  | 42 => PZE308P42.sa
  | 43 => PZE308P43.sa
  | 44 => PZE308P44.sa
  | 45 => PZE308P45.sa
  | 46 => PZE308P46.sa
  | 47 => PZE308P47.sa
  | 48 => PZE308P48.sa
  | 49 => PZE308P49.sa
  | 50 => PZE308P50.sa
  | 51 => PZE308P51.sa
  | 52 => PZE308P52.sa
  | _ => PZSeg308P53.sa

def bP : Nat → Q
  | 0 => PZE308P0.sb
  | 1 => PZE308P1.sb
  | 2 => PZE308P2.sb
  | 3 => PZE308P3.sb
  | 4 => PZE308P4.sb
  | 5 => PZE308P5.sb
  | 6 => PZE308P6.sb
  | 7 => PZE308P7.sb
  | 8 => PZE308P8.sb
  | 9 => PZE308P9.sb
  | 10 => PZE308P10.sb
  | 11 => PZE308P11.sb
  | 12 => PZE308P12.sb
  | 13 => PZE308P13.sb
  | 14 => PZE308P14.sb
  | 15 => PZE308P15.sb
  | 16 => PZE308P16.sb
  | 17 => PZE308P17.sb
  | 18 => PZE308P18.sb
  | 19 => PZE308P19.sb
  | 20 => PZE308P20.sb
  | 21 => PZE308P21.sb
  | 22 => PZE308P22.sb
  | 23 => PZE308P23.sb
  | 24 => PZE308P24.sb
  | 25 => PZE308P25.sb
  | 26 => PZE308P26.sb
  | 27 => PZE308P27.sb
  | 28 => PZE308P28.sb
  | 29 => PZE308P29.sb
  | 30 => PZE308P30.sb
  | 31 => PZE308P31.sb
  | 32 => PZE308P32.sb
  | 33 => PZE308P33.sb
  | 34 => PZE308P34.sb
  | 35 => PZE308P35.sb
  | 36 => PZE308P36.sb
  | 37 => PZE308P37.sb
  | 38 => PZE308P38.sb
  | 39 => PZE308P39.sb
  | 40 => PZE308P40.sb
  | 41 => PZE308P41.sb
  | 42 => PZE308P42.sb
  | 43 => PZE308P43.sb
  | 44 => PZE308P44.sb
  | 45 => PZE308P45.sb
  | 46 => PZE308P46.sb
  | 47 => PZE308P47.sb
  | 48 => PZE308P48.sb
  | 49 => PZE308P49.sb
  | 50 => PZE308P50.sb
  | 51 => PZE308P51.sb
  | 52 => PZE308P52.sb
  | _ => PZSeg308P53.sb

theorem overlaps : ∀ k, k < 53 → Q.Lt (aP (k + 1) + (invSucc 9999 + invSucc 9999)) (bP k) := by decide +kernel

theorem h0 : Q.Le 0 (sR + tau) := by decide
theorem hN : Q.Le (sR + tau + 2) (qn (618 + 2)) := by decide
theorem hS {x : R} (hx1 : R.Le (R.ofQ sL) x) (hx2 : R.Le x (R.ofQ sR)) : R.Le (C.n1 (⟨x, R.ofQ tau⟩ : C)) (R.ofQ (sR + tau)) :=
  R.le_of_le_of_eqv (R.add_le_add (R.abs_le_of_two (R.le_trans (R.ofQ_le (by decide)) hx1) hx2)
    (R.le_of_eqv (R.eqv_trans (R.abs_ofQ_eqv tau) (R.ofQ_eqv (Q.abs_of_nonneg (by decide))))))
    (RE.eqv [] (e1 := .add (.const sR) (.const tau)) (e2 := .const (sR + tau)) fun _ => Q.eqv_refl' _)
theorem hσ {x : R} (hx1 : R.Le (R.ofQ sL) x) : R.Le (R.ofQ 0) (⟨x, R.ofQ tau⟩ : C).re := R.le_trans (R.ofQ_le (by decide)) hx1

set_option maxHeartbeats 4000000 in
/-- **`1/2 ≤ Re ζ(x + 308i)` for every real `x ∈ [1/2, 33/16]`** (any apartness datum of `s − 1`), `ζ` the
axiom-free Euler–Maclaurin continuation with the cut `618`. -/
theorem re_zeta_ge {x : R} (hx1 : R.Le (R.ofQ sL) x) (hx2 : R.Le x (R.ofQ sR)) (a : C.CApart ((⟨x, R.ofQ tau⟩ : C) + -C.one)) :
    R.Le (R.ofQ (Q.frac 1 1)) (C.zetaE ⟨x, R.ofQ tau⟩ h0 (hS hx1 hx2) (hσ hx1) a 618 hN).re := by
  refine R.walk aP bP 53 overlaps ?_ hx2 53 0 (Nat.zero_add _) hx1
  intro k hk
  match k, hk with
  | 0, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P0.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 1, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P1.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 2, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P2.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 3, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P3.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 4, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P4.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 5, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P5.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 6, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P6.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 7, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P7.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 8, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P8.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 9, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P9.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 10, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P10.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 11, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P11.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 12, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P12.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 13, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P13.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 14, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P14.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 15, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P15.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 16, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P16.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 17, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P17.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 18, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P18.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 19, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P19.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 20, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P20.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 21, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P21.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 22, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P22.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 23, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P23.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 24, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P24.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 25, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P25.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 26, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P26.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 27, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P27.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 28, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P28.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 29, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P29.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 30, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P30.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 31, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P31.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 32, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P32.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 33, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P33.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 34, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P34.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 35, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P35.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 36, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P36.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 37, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P37.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 38, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P38.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 39, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P39.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 40, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P40.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 41, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P41.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 42, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P42.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 43, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P43.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 44, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P44.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 45, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P45.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 46, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P46.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 47, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P47.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 48, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P48.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 49, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P49.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 50, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P50.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 51, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P51.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 52, _ => exact fun h1 h2 => R.le_of_le_of_eqv (PZE308P52.re_zeta_ge h1 h2 a) (C.zetaE_congr _ _ _ _ _ _ _ _ _ _ _).1
  | 53, _ => exact fun h1 h2 => R.le_trans (PZSeg308P53.re_zeta_ge h1 h2) (R.le_of_eqv (R.eqv_symm (C.zetaE_eq_zeta2 ⟨x, R.ofQ tau⟩ h0 (hS hx1 hx2) (hσ hx1) a 618 hN (PZSeg308P53.two_le h1)).1))
  | n + 54, h => exact absurd h (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 53) (Nat.le_add_left 54 n)))

end PZLine308

end TDLean.PureReal
