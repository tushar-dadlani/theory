/-
  TDLean.PureReal.ZPiece308P53 -- **E2: `Re ζ(σ + 308i) ≥ 1/2` for every real `σ ∈ [2055/1024, 33/16]`, with no
  axioms at all**: one whole piece of the W739 certificate, about `ζ` itself.

  `ζ` is the pure Dirichlet series of E1 (`C.zeta2`, on `Re s ≥ 2`; here `σ ≥ 2055/1024 > 2`). The `620` term
  boxes of D6 (`PZSeg308P53.terms_in_box`) add up to a box of the partial sum (`C.zp_box`); the tail after `620`
  terms is at most `1/620` (`C.zeta2_box`). One kernel check (`sum_ok`) evaluates the box sum and compares its
  lower real edge, less `1/620`, with `1/2`. The constructive piece (`Cx.piece308_53`) uses the
  Euler–Maclaurin continuation instead; on `Re s ≥ 2` the plain series suffices.

  Guards: `TDLean/Audit/PureRealWave27.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.ZSeg308P53
import TDLean.PureReal.Zeta2

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace PZSeg308P53

/-- The box of the first `620` terms. -/
def sumBox : TC.PBox := C.sumB (fun n => getL bs n b0) 620

/-- The box of `ζ`: the term boxes summed, widened by the tail bound `1/620`. -/
def zBox : TC.PBox := C.widen sumBox (invSucc 619)

theorem two_le_sa : Q.Le 2 sa := by decide

theorem two_le {x : R} (hx1 : R.Le (R.ofQ sa) x) : R.Le (R.ofQ 2) x := R.le_trans (R.ofQ_le two_le_sa) hx1

/-- **`ζ(x + 308i)` lies in `zBox`** for every real `x ∈ [2055/1024, 33/16]`. -/
theorem zeta_in_box {x : R} (hx1 : R.Le (R.ofQ sa) x) (hx2 : R.Le x (R.ofQ sb)) :
    TC.InPB (C.zeta2 ⟨x, R.ofQ tau⟩ (two_le hx1)) zBox :=
  C.zeta2_box (s := ⟨x, R.ofQ tau⟩) (two_le hx1) (k := 619)
    (C.zp_box (s := ⟨x, R.ofQ tau⟩) (f := fun n => getL bs n b0) (619 + 1) fun n hn => terms_in_box hx1 hx2 n hn)

/-- One kernel check: the lower real edge of `zBox` is at least `1/2`. -/
theorem sum_ok : Q.Le (Q.frac 1 1) zBox.1.1 := by decide +kernel

/-- **`1/2 ≤ Re ζ(x + 308i)` for every real `x ∈ [2055/1024, 33/16]`**, `ζ` the pure Dirichlet series. -/
theorem re_zeta_ge {x : R} (hx1 : R.Le (R.ofQ sa) x) (hx2 : R.Le x (R.ofQ sb)) :
    R.Le (R.ofQ (Q.frac 1 1)) (C.zeta2 ⟨x, R.ofQ tau⟩ (two_le hx1)).re :=
  R.le_trans (R.ofQ_le sum_ok) (zeta_in_box hx1 hx2).1

end PZSeg308P53

end TDLean.PureReal
