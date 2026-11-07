/-
  TDLean.PureReal.CXiLine -- **H140: the hole at `1/2 + 14.1347i` as a certified disc, with no axioms at all** (the
  parts of `TDLean.Constructive.CxXiLine` the RH chain uses): the certificate `C.H1` (a `C.HoleCert`) packages the
  centre `w₀ = 1/4 + 45i/8` with its theta run and table, the hole centre `u_z = 1.442362i` (`s = 1/2 + 14.134724i`),
  the scale `K = 48000`, the radius `1/48` and the Lipschitz constants `α = 1/3`, `β = 22`; the two numeric
  conditions that need the full table are checked by the kernel (`C.H1_K`, `C.H1_I`). Hence on the hole of `C.xi_box`:
  `‖a − b‖ ≤ K‖ξ(2a) − ξ(2b)‖` for real or imaginary `a − b` (`C.hole_inj`); every zero has **`Re s = 1/2`**
  (**`C.hole_line`**) and there is **at most one** (**`C.hole_unique`**).

  Guards: `TDLean/Audit/PureRealWave180.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiHole
import TDLean.PureReal.CXiBox

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- The hole centre `w_z = w₀ + u_z`. -/
abbrev wZc : C := vB bC1 + cqc uzC1
/-- The hole radius `hR + η` of W282. -/
abbrev rH : Q := hRC1 + etaL
abbrev KF : Nat := 48000

theorem H1_K : Q.Le (qn KF * tileErr bC1 uzC1 (invSucc 3) EbC) (qn 1) := by decide +kernel

theorem H1_I : Q.Le 1 (qn KF * lowL (invSucc (4 * 11 + 3)) (shiftP uzC1 (Qhat bC1 tabC1)) + -(qn (2 * (1 * 2)) * qn 22)) := by
  decide +kernel

/-- **The certified disc around `1/2 + 14.1347i`.** -/
noncomputable abbrev H1 : HoleCert where
  b := bC1
  ps := datP1
  tab := tabC1
  tol := tolC
  Eb := EbC
  uz := uzC1
  T0 := 8
  K := KF
  r := invSucc (4 * 11 + 3)
  α := invSucc 2
  β := qn 22
  hrun := datP1_ok
  hl := datP1_len
  ht := tabC1_ok
  heR := eRm_ok
  hEb := EbC1_ok
  hc := ctrC1_ok
  huz := by decide +kernel
  hball := by decide +kernel
  hρ := by decide
  hK := H1_K
  hr48 := by decide
  hr0 := by decide
  hα := by decide
  hβ := by decide
  hc1 := by decide
  hc2 := by decide
  hcI := H1_I

theorem rH_le : Q.Le rH (invSucc (4 * 11 + 3)) := by decide

/-- **`ξ` is injective on the hole.** -/
theorem hole_inj {a b : C} (ha : R.Le (n1 (a + -wZc)) (R.ofQ rH)) (hb : R.Le (n1 (b + -wZc)) (R.ofQ rH))
    (hd : ∀ z, R.Eqv (n1 ((a + -b) * z)) (n1 (a + -b) * n1 z)) :
    R.Le (n1 (a + -b)) (R.ofQ (qn KF) * n1 (Xi a + -Xi b)) :=
  H1.inj.mono rH_le a b ha hb hd

/-- **A zero of `ξ` in the hole lies on the critical line**: `Re w = 1/4`, i.e. `Re s = 1/2`. -/
theorem hole_line {w : C} (hw : R.Le (n1 (w + -wZc)) (R.ofQ rH)) (hz : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) :=
  inj_line (H1.inj.mono rH_le) H1.c_re hw hz

/-- **Two zeros of `ξ` in the hole coincide.** -/
theorem hole_unique {a b : C} (ha : R.Le (n1 (a + -wZc)) (R.ofQ rH)) (hb : R.Le (n1 (b + -wZc)) (R.ofQ rH))
    (hza : Eqv (Xi a) (ofR (R.ofQ 0))) (hzb : Eqv (Xi b) (ofR (R.ofQ 0))) : Eqv a b :=
  inj_unique (H1.inj.mono rH_le) H1.c_re ha hb hza hzb

end C

end TDLean.PureReal
