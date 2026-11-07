/-
  TDLean.PureReal.CWindPtInt308 -- **H154: `∮_{∂r} dz/(z − w) = 2πin` for `w` away from the boundary, with no axioms
  at all** (the rest of `TDLean.Constructive.CxWindPt` the height-308 chain uses).

  * **One side**: for an affine path `P` with step `D`, `e^{∫ D/(P − w)} (P(a) − w) = P(b) − w` (`C.side_exp`, from
    `C.exp_logderiv` of H153), on the horizontal and vertical sides of a rectangle (`C.wside_h`, `C.wside_v`).
  * **Integrality** (`C.wint_int`): the four sides telescope around the corners (`C.tele4`, `C.cancel_apart`), so
    `e^{∮ wkn w} = 1` and `∮_{∂r} wkn w = 2πin` for an explicit integer `n` of the tower (`C.exp_one_int`, H151);
    `w` may lie inside `r`.

  Guards: `TDLean/Audit/PureRealWave194.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CExpLogD308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- **One side**: for an affine path `P` with step `D`, `e^{∫ D/(P − w)} (P(a) − w) = P(b) − w`. -/
theorem side_exp {P : R → C} {D w : C} {a b : Q} {M c B B' : Nat} {ωg : Nat → Nat}
    (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) (hM1 : 1 ≤ M)
    (hP : ∀ t t' : Q, Q.Le a t → Q.Le t t' → Q.Le t' b →
      Eqv (P (R.ofQ t) + D * ofR (R.ofQ t' + -R.ofQ t)) (P (R.ofQ t')))
    (hPe : ∀ x y, R.Eqv x y → Eqv (P x) (P y))
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (P t + -w)))
    (hB : ∀ t, R.Le (n1 (P t + -w)) (R.ofQ (qn B))) (hD : R.Le (n1 D) (R.ofQ (qn B')))
    {K : R → C} (hK : UCI K M ωg) (hKe : ∀ t, Eqv (K t) (D * invA (P t + -w) ⟨c, hlow t⟩)) :
    Eqv (cexp (intI K hK ha hb) * (P (R.ofQ a) + -w)) (P (R.ofQ b) + -w) := by
  have hd : HasDerivI (fun t => P t + -w) (fun _ => D) a b ωg := by
    intro k t t' hat htt htb _
    refine R.le_trans (R.le_of_eqv (n1_zero_eqv ?_)) (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg _)) (R.abs_nonneg _))
    exact eqv_trans (add_respects (add_respects (add_respects (eqv_symm (hP t t' hat htt htb)) (eqv_refl _))
      (eqv_refl _)) (eqv_refl _)) (sideA _ _ _)
  have hγe : ∀ x y, R.Eqv x y → Eqv (P x + -w) (P y + -w) := fun x y h => add_respects (hPe x y h) (eqv_refl _)
  have hge : ∀ x y, R.Eqv x y → Eqv (D * invA (P x + -w) ⟨c, hlow x⟩) (D * invA (P y + -w) ⟨c, hlow y⟩) :=
    fun x y h => mul_respects (eqv_refl _) (inv_resp (hγe x y h) _ _)
  have e := exp_logderiv (γ := fun t => P t + -w) (γ' := fun _ => D) hd hγe hlow hB (fun _ => hD)
    (uci_congr hK hKe) hge hab ha hb hM1
  exact eqv_trans (mul_respects (cexp_respects (intI_congr _ _ _ _ _ _ hKe)) (eqv_refl _)) e

section Int
variable {r : Rct} {w : C} {E E' B M : Nat} (hE : E ≤ E') (hb : ∀ z, r.In z → PBox 0 0 B (z + -w))
  (hM : r.Bd M) (hM1 : 1 ≤ M) (hfar : BdFar r E w)
include hE hM1

theorem wside_h {y : Q} (h1 : Q.Le r.y1 y) (h2 : Q.Le y r.y2)
    (hf : ∀ t, Far 0 0 E (hp y r.x1 r.x2 t + -w)) :
    Eqv (cexp (intI (fun t => wkn w (E' + 1) (hp y r.x1 r.x2 t)) (hp_uci (wkn_ucs w (E' + 1) hb) h1 h2 M) hM.x1 hM.x2) *
      (hp y r.x1 r.x2 (R.ofQ r.x1) + -w)) (hp y r.x1 r.x2 (R.ofQ r.x2) + -w) :=
  side_exp (D := ofR (R.ofQ 1)) (B' := 1) r.hx hM.x1 hM.x2 hM1 (fun t t' => hp_step y t t')
    (fun _ _ h => hp_resp _ _ _ h) (fun t => far_low (hf t))
    (fun t => pb_norm (hb _ (hp_in r h1 h2 t))) one_le_mq1
    _ fun t => eqv_trans (far_wkn hE (hf t)) (eqv_symm (one_mul_eqv _))

theorem wside_v {x : Q} (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2)
    (hf : ∀ t, Far 0 0 E (vp x r.y1 r.y2 t + -w)) :
    Eqv (cexp (intI (fun t => wkn w (E' + 1) (vp x r.y1 r.y2 t) * I) (vp_uci (wkn_ucs w (E' + 1) hb) h1 h2 M) hM.y1 hM.y2) *
      (vp x r.y1 r.y2 (R.ofQ r.y1) + -w)) (vp x r.y1 r.y2 (R.ofQ r.y2) + -w) :=
  side_exp (D := I) (B' := 1) r.hy hM.y1 hM.y2 hM1 (fun t t' => vp_step x t t')
    (fun _ _ h => vp_resp _ _ _ h) (fun t => far_low (hf t))
    (fun t => pb_norm (hb _ (vp_in r h1 h2 t))) (R.le_trans n1_I_le (R.ofQ_le (by decide)))
    _ fun t => eqv_trans (mul_respects (far_wkn hE (hf t)) (eqv_refl _)) (mul_comm _ _)

include hfar in
/-- **Integrality**: `∮_{∂r} dz/(z − w) = 2πin` for `w` away from the boundary. -/
theorem wint_int : ∃ n : Z, Eqv (rint (wkn w (E' + 1)) r (wkn_ucs w (E' + 1) hb) hM)
    (c2pi * ofR (R.ofQ (Q.ofZ n))) := by
  have lx := Q.le_of_lt' r.hx
  have ly := Q.le_of_lt' r.hy
  have Sb := wside_h hE hb hM hM1 (Q.le_refl r.y1) ly fun t => (hfar t).1
  have St := wside_h hE hb hM hM1 ly (Q.le_refl r.y2) fun t => (hfar t).2.1
  have Sr := wside_v hE hb hM hM1 lx (Q.le_refl r.x2) fun t => (hfar t).2.2.2
  have Sl := wside_v hE hb hM hM1 (Q.le_refl r.x1) lx fun t => (hfar t).2.2.1
  have c21 := add_respects (corner r lx (Q.le_refl _) (Q.le_refl _) ly) (eqv_refl (-w))
  have c22 := add_respects (corner r lx (Q.le_refl _) ly (Q.le_refl _)) (eqv_refl (-w))
  have c11 := add_respects (corner r (Q.le_refl _) lx (Q.le_refl _) ly) (eqv_refl (-w))
  have c12 := add_respects (corner r (Q.le_refl _) lx ly (Q.le_refl _)) (eqv_refl (-w))
  have T := tele4 Sb (eqv_trans (mul_respects (eqv_refl _) c21) Sr) (eqv_trans St c22)
    (eqv_trans (mul_respects (eqv_refl _) c11) (eqv_trans Sl (eqv_symm c12)))
  exact exp_one_int (cancel_apart ⟨E, far_low (hfar _).1⟩ T)

end Int

end C

end TDLean.PureReal
