/-
  TDLean.PureReal.CCountSides308 -- **H334: respect lemmas of the Stirling pieces and the side points of the counting
  rectangle, with no axioms at all** (the parts of `TDLean.Constructive.CxCountSides` and `TDLean.Constructive.CxXiSide`
  the height-308 chain uses): `C.wk_resp`, `C.rk_resp`, `C.rhoA_resp`, `C.phk_resp`, `C.vpc_FD`, `C.hpc_norm`, `C.hpc_FD`.

  Guards: `TDLean/Audit/PureRealWave434.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTuringGam308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem wk_resp {w w' : C} (h : Eqv w w') (k : Nat) : Eqv (wk w k) (wk w' k) := add_respects h (eqv_refl _)

theorem rk_resp {j : Nat} {w w' : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (h : Eqv w w') (k : Nat) : Eqv (rk w hd k) (rk w' hd' k) :=
  eqv_trans (rk_eqv hd k) (eqv_trans (rS_resp _ _ (wk_resp h k)) (eqv_symm (rk_eqv hd' k)))

theorem rhoA_resp {j : Nat} {w w' : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (h : Eqv w w') : Eqv (rhoA hd) (rhoA hd') :=
  dLim_congr _ _ fun k => rk_resp hd hd' h k

theorem phk_resp {j : Nat} {w w' : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (h : Eqv w w') : Eqv (phk w hd 0) (phk w' hd' 0) :=
  add_respects (mul_respects (add_respects (wk_resp h 0) (eqv_refl _)) (log_resp _ _ (wk_resp h 0)))
    (neg_respects (wk_resp h 0))

theorem vpc_FD {r : Rct} {M : Nat} (hM : r.Bd M) {x : Q} (hxM : Q.Le (Q.abs x) (qn M)) {k : Nat}
    (h14 : Q.Le (invSucc 3) x) (hk : Q.Le (invSucc k) (x + -invSucc 1)) (t : R) :
    FD (2 * 1 + 1) (M + M) k (vp x r.y1 r.y2 t) :=
  ⟨pt_re_ge (vp_re_eqv x r.y1 r.y2 t) h14,
   R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv x)) (R.ofQ_le hxM))
     (clamp_abs_le hM.y1 hM.y2 (Q.le_of_lt' r.hy) t)) (R.le_of_eqv (mq_addR _ _)),
   pt_re_le_norm (ptq_half_re (vp_re_eqv x r.y1 r.y2 t)) hk⟩

theorem hpc_norm {r : Rct} {M : Nat} (hM : r.Bd M) {y : Q} (hyM : Q.Le (Q.abs y) (qn M))
    (hc : Q.Le (Q.abs (invSucc 3)) (qn M)) (h4x : Q.Le (invSucc 3) r.x2) (t : R) :
    R.Le (n1 (hp y (invSucc 3) r.x2 t)) (R.ofQ (qn (M + M))) := by
  change R.Le (R.abs (R.clampQ (invSucc 3) r.x2 t) + R.abs (R.ofQ y)) _
  exact R.le_trans (R.add_le_add (clamp_abs_le hc hM.x2 h4x t) (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv y)) (R.ofQ_le hyM)))
    (R.le_of_eqv (mq_addR _ _))

theorem hpc_FD {r : Rct} {M : Nat} (hM : r.Bd M) {y : Q} (hyM : Q.Le (Q.abs y) (qn M)) {k : Nat}
    (hk : Q.Le (invSucc k) (Q.abs y)) (hc : Q.Le (Q.abs (invSucc 3)) (qn M)) (h4x : Q.Le (invSucc 3) r.x2) (t : R) :
    FD (2 * 1 + 1) (M + M) k (hp y (invSucc 3) r.x2 t) :=
  ⟨R.clampQ_lo _ _ t, hpc_norm hM hyM hc h4x t, pt_im_le_norm (ptq_half_im (hp_im_eqv y _ _ t)) hk⟩

end C

end TDLean.PureReal
