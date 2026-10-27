/-
  TDLean.Constructive.CxXiLine2 -- **W565: the hole at `1/2 + 21.0220i` as a certified disc**.

  The certificate `Cx.H2c` (a `Cx.HoleCert`, W286) packages the centre `w₀ = 1/4 + 75i/8` with its theta
  run and table, the hole centre `u_z₂ = 1.136020i` (`s = 1/2 + 21.02204i`), the scale `K = 3500000`,
  the radius `1/48` and the Lipschitz constants `α = 1/3`, `β = 22`; the two numeric conditions that
  need the full table are checked by the kernel (`Cx.H2_K`, `Cx.H2_I`). The scale is about `60` times
  that of the first zero (`Cx.H1`, `K = 48000`), because `|ξ′|` at the second zero is about `60` times
  smaller; it is affordable only with the model error of W564 (`Eb₂ = 1.3·10⁻¹⁰` against `9.5·10⁻⁸`).
  Hence on the hole of W565 (`‖w − w_z₂‖ ≤ rH₂`):
  * **`‖a − b‖ ≤ K‖ξ(2a) − ξ(2b)‖`** for real or imaginary `a − b` (`Cx.hole2_inj`);
  * every zero has **`Re s = 1/2`** (`Cx.hole2_line`) and there is **at most one** (`Cx.hole2_unique`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiBox2

namespace TDLean.Constructive

open Q

namespace Cx

abbrev KF2 : Nat := 3500000

theorem H2_K : Q.Le (mq KF2 * tileErr bC2 uzC2 (invSucc 3) EbC2) (mq 1) := by decide +kernel

theorem H2_I : Q.Le 1 (mq KF2 * lowL (invSucc (4 * 11 + 3)) (shiftP uzC2 (Qhat bC2 tabC2)) + -(mq (2 * (1 * 2)) * mq 22)) := by
  decide +kernel

/-- **The certified disc around `1/2 + 21.0220i`.** -/
abbrev H2c : HoleCert where
  b := bC2
  ps := datP2
  tab := tabC2
  tol := tolC
  Eb := EbC2
  uz := uzC2
  T0 := 11
  K := KF2
  r := invSucc (4 * 11 + 3)
  α := invSucc 2
  β := mq 22
  hrun := datP2_ok
  hl := datP2_len
  ht := tabC2_ok
  heR := eRm_ok
  hEb := EbC2_ok
  hc := ctrC2_ok
  huz := by decide
  hball := by decide
  hρ := by decide
  hK := H2_K
  hr48 := by decide
  hr0 := by decide
  hα := by decide
  hβ := by decide
  hc1 := by decide
  hc2 := by decide
  hcI := H2_I

theorem rH2_le : Q.Le rH2 (invSucc (4 * 11 + 3)) := by decide

/-- **`ξ` is injective on the second hole.** -/
theorem hole2_inj {a b : Cx} (ha : R.Le (norm (a + -wZc2)) (R.ofQ rH2)) (hb : R.Le (norm (b + -wZc2)) (R.ofQ rH2))
    (hd : ∀ z, R.Eqv (norm ((a + -b) * z)) (norm (a + -b) * norm z)) :
    R.Le (norm (a + -b)) (R.ofQ (mq KF2) * norm (Xi a + -Xi b)) :=
  H2c.inj.mono rH2_le a b ha hb hd

/-- **A zero of `ξ` in the second hole lies on the critical line.** -/
theorem hole2_line {w : Cx} (hw : R.Le (norm (w + -wZc2)) (R.ofQ rH2)) (hz : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) :=
  inj_line (H2c.inj.mono rH2_le) H2c.c_re hw hz

/-- **Two zeros of `ξ` in the second hole coincide.** -/
theorem hole2_unique {a b : Cx} (ha : R.Le (norm (a + -wZc2)) (R.ofQ rH2)) (hb : R.Le (norm (b + -wZc2)) (R.ofQ rH2))
    (hza : Eqv (Xi a) (ofR (R.ofQ 0))) (hzb : Eqv (Xi b) (ofR (R.ofQ 0))) : Eqv a b :=
  inj_unique (H2c.inj.mono rH2_le) H2c.c_re ha hb hza hzb

end Cx

end TDLean.Constructive
