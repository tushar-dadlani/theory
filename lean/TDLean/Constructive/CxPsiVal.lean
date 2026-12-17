/-
  TDLean.Constructive.CxPsiVal -- **W902: the digamma term of the explicit formula in closed form** (Move 10,
  digamma identity, stage D, part 3).

  **`Cx.wPsi_val`**: `wPsi ≈ (2π/3)(S − γ) − (3π/8)ζ(4,¼) + (π/2)ζ(3,¼) + (π/8)G` (`Cx.wPsiR`), with
  `S = digS`, `ζ(e+2,¼) = hurQ e`, `γ = Re Cx.eulerGamma` and `G = Cx.wG`; from `Cx.wPsi_split` (W894),
  `Cx.wsF_split` (W900) and the sums `Cx.tser_dlim`, `Cx.wG_eqv` (W901).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiDB
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The closed form** `(2π/3)(S − γ) − (3π/8)ζ(4,¼) + (π/2)ζ(3,¼) + (π/8)G`. -/
abbrev wPsiR : R :=
  R.ofQ (mq 2 * invSucc 2) * R.pi * (digS + -eulerGamma.re) + -(R.ofQ (mq 3 * invSucc 7) * R.pi * hurQ 2) +
    R.ofQ (invSucc 1) * R.pi * hurQ 1 + R.ofQ (invSucc 7) * R.pi * wG

theorem wPsiR_alg :
    R.Eqv ((wc1 * sqS.toR + (wc2 * (hqS 2).toR + (wc3 * (hqS 1).toR + wc4 * wG))) +
      -eulerGamma.re * (R.ofQ (invSucc 1) * (R.ofQ (mq 2) * R.pi * R.ofQ (mq 2 * invSucc 2)))) wPsiR :=
  RE.eqv [R.pi, sqS.toR, (hqS 2).toR, (hqS 1).toR, wG, eulerGamma.re] (e1 := (.add (.add (.mul (.mul (.const (-(mq 2 * invSucc 2))) (.var 0)) (.var 1)) (.add (.mul (.mul (.const (-(mq 3 * invSucc 7))) (.var 0)) (.var 2)) (.add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 3)) (.mul (.mul (.const (invSucc 7)) (.var 0)) (.var 4))))) (.mul (.neg (.var 5)) (.mul (.const (invSucc 1)) (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq 2 * invSucc 2))))))) (e2 := (.add (.add (.add (.mul (.mul (.const (mq 2 * invSucc 2)) (.var 0)) (.add (.neg (.var 1)) (.neg (.var 5)))) (.neg (.mul (.mul (.const (mq 3 * invSucc 7)) (.var 0)) (.var 2)))) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 3))) (.mul (.mul (.const (invSucc 7)) (.var 0)) (.var 4)))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv
    simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
    push_cast; iring

/-- **`wPsi = (2π/3)(S − γ) − (3π/8)ζ(4,¼) + (π/2)ζ(3,¼) + (π/8)G`.** -/
theorem wPsi_val : Eqv wPsi (ofR wPsiR) := by
  have dbR2 := DBound_add (DBound_cmul (ofR wc3) db3) (DBound_cmul (ofR wc4) db4)
  have dbR1 := DBound_add (DBound_cmul (ofR wc2) db2) dbR2
  have dbC := DBound_add (DBound_cmul (ofR wc1) db1) dbR1
  have c1 := dLim_congr (lint_dbound (fun k => (wsF_loc k).2) ws_tpb) dbC wsF_split
  have a1 := dLim_add (DBound_cmul (ofR wc1) db1) dbR1 dbC
  have a2 := dLim_add (DBound_cmul (ofR wc2) db2) dbR2 dbR1
  have a3 := dLim_add (DBound_cmul (ofR wc3) db3) (DBound_cmul (ofR wc4) db4) dbR2
  have m1 := dLim_cmul (ofR wc1) db1 (DBound_cmul (ofR wc1) db1)
  have m2 := dLim_cmul (ofR wc2) db2 (DBound_cmul (ofR wc2) db2)
  have m3 := dLim_cmul (ofR wc3) db3 (DBound_cmul (ofR wc3) db3)
  have m4 := dLim_cmul (ofR wc4) db4 (DBound_cmul (ofR wc4) db4)
  have t1 := tser_dlim sqS db1
  have t2 := tser_dlim (hqS 2) db2
  have t3 := tser_dlim (hqS 1) db3
  refine eqv_trans wPsi_split (eqv_trans (add_respects (eqv_trans c1 (eqv_trans a1 (add_respects
    (eqv_trans m1 (mul_respects (eqv_refl _) t1)) (eqv_trans a2 (add_respects (eqv_trans m2 (mul_respects (eqv_refl _) t2))
      (eqv_trans a3 (add_respects (eqv_trans m3 (mul_respects (eqv_refl _) t3))
        (eqv_trans m4 (mul_respects (eqv_refl _) wG_eqv))))))))) (eqv_refl _)) ?_)
  refine eqv_trans (rq_add (rq_add (iq_rr (rq_refl _) (rq_refl _)) (rq_add (iq_rr (rq_refl _) (rq_refl _))
    (rq_add (iq_rr (rq_refl _) (rq_refl _)) (iq_rr (rq_refl _) (rq_refl _))))) (iq_rr (iq_rneg (rq_refl _)) wInt0_val)) ?_
  exact ofR_respR wPsiR_alg

end Cx

end TDLean.Constructive
