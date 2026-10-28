/-
  TDLean.Constructive.CxXiLine3 -- **W566: the hole at `1/2 + 25.0109i` as a certified disc**.

  The certificate `Cx.H3c` (a `Cx.HoleCert`, W286) packages the centre `w₀ = 1/4 + 101i/8` with its theta
  run and table, the hole centre `u_z₃ = −0.119606i` (`s = 1/2 + 25.0109i`), the scale `K = 60000000`,
  the radius `1/48` and the Lipschitz constants `α = 1/3`, `β = 22`; the two numeric conditions that
  need the full table are checked by the kernel (`Cx.H3_K`, `Cx.H3_I`). The scale is about `17` times
  that of the second zero (`Cx.H2c`, `K = 3.5·10⁶`), because `|ξ′|` at the third zero is `14` times
  smaller; it is affordable only with the model error of W566 (`Eb₃ = 1.2·10⁻¹¹` against `1.3·10⁻¹⁰`).
  Hence on the hole of W566 (`‖w − w_z₃‖ ≤ rH₃`):
  * **`‖a − b‖ ≤ K‖ξ(2a) − ξ(2b)‖`** for real or imaginary `a − b` (`Cx.hole3_inj`);
  * every zero has **`Re s = 1/2`** (`Cx.hole3_line`) and there is **at most one** (`Cx.hole3_unique`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiBox3
import TDLean.Constructive.CxXiLine2

namespace TDLean.Constructive

open Q

namespace Cx

abbrev KF3 : Nat := 60000000

theorem H3_K : Q.Le (mq KF3 * tileErr bC3 uzC3 (invSucc 3) EbC3) (mq 1) := by decide +kernel

theorem H3_I : Q.Le 1 (mq KF3 * lowL (invSucc (4 * 11 + 3)) (shiftP uzC3 (Qhat bC3 tabC3)) + -(mq (2 * (1 * 2)) * mq 22)) := by
  decide +kernel

/-- **The certified disc around `1/2 + 25.0109i`.** -/
abbrev H3c : HoleCert where
  b := bC3
  ps := datP3
  tab := tabC3
  tol := tolC
  Eb := EbC3
  uz := uzC3
  T0 := 13
  K := KF3
  r := invSucc (4 * 11 + 3)
  α := invSucc 2
  β := mq 22
  hrun := datP3_ok
  hl := datP3_len
  ht := tabC3_ok
  heR := eRm_ok
  hEb := EbC3_ok
  hc := ctrC3_ok
  huz := by decide
  hball := by decide
  hρ := by decide
  hK := H3_K
  hr48 := by decide
  hr0 := by decide
  hα := by decide
  hβ := by decide
  hc1 := by decide
  hc2 := by decide
  hcI := H3_I

theorem rH3_le : Q.Le rH3 (invSucc (4 * 11 + 3)) := by decide

/-- **`ξ` is injective on the third hole.** -/
theorem hole3_inj {a b : Cx} (ha : R.Le (norm (a + -wZc3)) (R.ofQ rH3)) (hb : R.Le (norm (b + -wZc3)) (R.ofQ rH3))
    (hd : ∀ z, R.Eqv (norm ((a + -b) * z)) (norm (a + -b) * norm z)) :
    R.Le (norm (a + -b)) (R.ofQ (mq KF3) * norm (Xi a + -Xi b)) :=
  H3c.inj.mono rH3_le a b ha hb hd

/-- **A zero of `ξ` in the third hole lies on the critical line.** -/
theorem hole3_line {w : Cx} (hw : R.Le (norm (w + -wZc3)) (R.ofQ rH3)) (hz : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) :=
  inj_line (H3c.inj.mono rH3_le) H3c.c_re hw hz

/-- **Two zeros of `ξ` in the third hole coincide.** -/
theorem hole3_unique {a b : Cx} (ha : R.Le (norm (a + -wZc3)) (R.ofQ rH3)) (hb : R.Le (norm (b + -wZc3)) (R.ofQ rH3))
    (hza : Eqv (Xi a) (ofR (R.ofQ 0))) (hzb : Eqv (Xi b) (ofR (R.ofQ 0))) : Eqv a b :=
  inj_unique (H3c.inj.mono rH3_le) H3c.c_re ha hb hza hzb

end Cx

end TDLean.Constructive
