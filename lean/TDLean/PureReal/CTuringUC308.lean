/-
  TDLean.PureReal.CTuringUC308 -- **H331: the continuity data of Turing's bound, supplied, with no axioms at all** (the parts of `TDLean.Constructive.CxTuringUC` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave431.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTuringCert308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

section
variable {r : Rct} {F F' : C → C} (hF : HoloR r F F')

include hF in
theorem bot_uc {c : Nat} (hlow : BdLowF r F c) (M : Nat) : ∃ ω, R.UCOn (sideUs F r r.y1 c) M ω :=
  ⟨_, sideUs_ucOn hF (Q.le_refl _) (Q.le_of_lt' r.hy) (fun t => (hlow t).1) M⟩

include hF in
theorem top_uc {c : Nat} (hlow : BdLowF r F c) (M : Nat) : ∃ ω, R.UCOn (sideUs F r r.y2 c) M ω :=
  ⟨_, sideUs_ucOn hF (Q.le_of_lt' r.hy) (Q.le_refl _) (fun t => (hlow t).2.1) M⟩

include hF in
theorem vert_lin_uc {x : Q} (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2) (m M : Nat) {b : Q} {Bb : Nat}
    (hb : Q.Le (Q.abs b) (qn Bb)) :
    ∃ ω, R.UCOn (fun t => (t + -R.ofQ b) * (wF F F' m (vp x r.y1 r.y2 t)).re) M ω :=
  ⟨_, R.ucOn_mul (R.ucOn_lin b M) (reUCI (vp_uci0 (hF.ucs m).2 h1 h2 M)) (fun _ hx => lin_bdQ hb hx)
    (fun t _ => R.le_trans (abs_re_le _) (wF_bd_r hF m (vp_in r h1 h2 t)))⟩

include hF in
theorem hp_uci_ex (m : Nat) {y : Q} (h1 : Q.Le r.y1 y) (h2 : Q.Le y r.y2) (M : Nat) :
    ∃ ω, UCI (fun t => wF F F' m (hp y r.x1 r.x2 t)) M ω :=
  ⟨_, hp_uci (hF.ucs m).2 h1 h2 M⟩

end

end C

end TDLean.PureReal
