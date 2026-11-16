/-
  TDLean.PureReal.CGamBot308 -- **H321: the Stirling logarithm does not see its indices, and the bottom side of `G` in final form, with no axioms at all** (the parts of `TDLean.Constructive.CxGamBot` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave421.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLxiFacts308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `LD` respects equality (from `TDLean.Constructive.CxXiSide`). -/
theorem LD_respects {e S : Nat} {z z' : C} (h : Eqv z z') (hz : LD e S z) : LD e S z' :=
  ⟨R.le_trans hz.1 (R.le_of_eqv h.1), R.le_of_eqv_of_le (n1_respects (eqv_symm h)) hz.2⟩

/-- **The Stirling remainder at equal points, any indices.** -/
theorem Sx_eqv_gen {j j' : Nat} {w w' : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j' + 1))) w'.re) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w))
    (hZ' : R.Le (R.ofQ (qn Z0)) (n1 w')) (h : Eqv w w') : Eqv (Sx w hd hZ) (Sx w' hd' hZ') := by
  have wR : ∀ k, Eqv (wk w k) (wk w' k) := fun k => add_respects h (eqv_refl _)
  have lR : ∀ k, Eqv (lzk w hd k) (lzk w' hd' k) := fun k => log_resp _ _ (wR k)
  refine add_respects (add_respects (mul_respects (add_respects (wR 0) (eqv_refl _)) (lR 0)) (neg_respects (wR 0))) ?_
  unfold rhoS
  exact dLim_congr _ _ fun n =>
    add_respects (mul_respects (add_respects (wR n) (eqv_refl _)) (add_respects (lR (n + 1)) (neg_respects (lR n))))
      (eqv_refl _)

/-- **`L = Lxi u` at equal points, any indices.** -/
theorem Lxi_eqv_gen {j S e' S' j₁ S₁ e₁ S₁' : Nat} {u w w' : C} (h : Eqv w w') (h1 : LD (2 * j + 1) S w)
    (h1' : LD (2 * j₁ + 1) S₁ w') (h2 : LD e' S' (u * (w + -hf))) (h2' : LD e₁ S₁' (u * (w' + -hf)))
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (hZ' : R.Le (R.ofQ (qn Z0)) (n1 w')) :
    Eqv (Lxi u w h1 h2 hZ) (Lxi u w' h1' h2' hZ') :=
  add_respects (add_respects (add_respects (log_resp _ _ h)
    (log_resp _ _ (mul_respects (eqv_refl _) (add_respects h (eqv_refl _)))))
    (neg_respects (mul_respects h (eqv_refl _)))) (Sx_eqv_gen h1.1 h1'.1 hZ hZ' h)

/-- The corner `x + is` as a point of a vertical and of a horizontal side. -/
theorem vp_hp_eqv {x a b s a' b' : Q} (ha : Q.Le a s) (hb : Q.Le s b) (ha' : Q.Le a' x) (hb' : Q.Le x b') :
    Eqv (vp x a b (R.ofQ s)) (hp s a' b' (R.ofQ x)) :=
  ⟨R.eqv_symm (R.clampQ_eqv (R.ofQ_le ha') (R.ofQ_le hb')), R.clampQ_eqv (R.ofQ_le ha) (R.ofQ_le hb)⟩

theorem im_add_neg_eqv (A B : C) : R.Eqv (A + -B).im (A.im + -B.im) :=
  RE.eqv [A.im, B.im] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .add (.var 0) (.neg (.var 1))) fun _ => Q.eqv_refl' _

theorem add_neg_cancel_alg (a b : R) : R.Eqv a ((a + b) + -b) :=
  RE.eqvQ [a, b] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (by decide +kernel)

section
variable {jC SC : Nat} {rC r : Rct} (hC : ∀ w, rC.In w → GD jC SC w) {m : Nat}
  (hsub : ∀ z, r.In z → ∀ w, DB z m w → rC.In w)

include hsub in
/-- **The bottom side of `G`**: `Im ∫_{x₁}^{x₂} G'/G(t + iy₁) dt = Im L₁(x₂ + iy₁) − π/2 − Θ(y₁)`. -/
theorem gbot_im {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c : Nat}
    (hlow : ∀ w, r.In w → R.Le (R.ofQ (invSucc c)) (n1 (GmT hC w)))
    {ω : Nat → Nat} (hIB : UCI (fun t => wF (GmT hC) (GmTD hC) (mK c) (hp r.y1 r.x1 r.x2 t)) M ω)
    {k e : Nat} (h6 : Q.Le (invSucc (2 * 2 + 1)) r.x1) (hk : Q.Le (invSucc k) r.y1)
    (he : Q.Le (invSucc e) r.y1) (hZ : Q.Le (qn Z0) r.y1)
    {j S kw ew Sw : Nat} (hS1 : 1 ≤ S) (hSw : 1 ≤ Sw)
    (hw : ∀ s : Q, Q.Le r.x1 s → Q.Le s r.x2 → FD (2 * j + 1) S kw (hp r.y1 r.x1 r.x2 (R.ofQ s)))
    (hw2 : ∀ s : Q, Q.Le r.x1 s → Q.Le s r.x2 → LD ew Sw (-I * (hp r.y1 r.x1 r.x2 (R.ofQ s) + -hf)))
    (hwZ : ∀ s : Q, Q.Le r.x1 s → Q.Le s r.x2 → R.Le (R.ofQ (qn Z0)) (n1 (hp r.y1 r.x1 r.x2 (R.ofQ s))))
    {j₁ S₁ e₁ S₁' : Nat} {w₁ : C} (hw₁ : Eqv (hp r.y1 r.x1 r.x2 (R.ofQ r.x2)) w₁) (h1 : LD (2 * j₁ + 1) S₁ w₁)
    (h2 : LD e₁ S₁' (ofR (R.ofQ 1) * (w₁ + -hf))) (hZ1 : R.Le (R.ofQ (qn Z0)) (n1 w₁)) :
    R.Eqv (intI _ hIB hM.x1 hM.x2).im
      (((Lxi (ofR (R.ofQ 1)) w₁ h1 h2 hZ1).im + -R.piHalf) + -lftTheta hM h6 hk he hZ (R.ofQ r.y1)) := by
  have hb := hw r.x2 (Q.le_of_lt' r.hx) (Q.le_refl _)
  have ha := hw r.x1 (Q.le_refl _) (Q.le_of_lt' r.hx)
  have g := gf_side_h hC hsub hM1 (c := c) (E' := 2 * (2 * c + 1) + 1) (Nat.le_refl _) (Q.le_refl r.y1)
    (Q.le_of_lt' r.hy) (fun t => hlow _ (hp_in r (Q.le_refl _) (Q.le_of_lt' r.hy) t)) (Q.le_refl _) r.hx (Q.le_refl _)
    hM.x1 hM.x2 (u := -I) (ub := I) unit_mi_alg norm_mcI_le1 hS1 hSw hw hw2 hwZ
  have e1 := eqv_trans (intI_congr hIB _ hM.x1 hM.x2 hM.x1 hM.x2 fun x => eqv_refl _) g
  -- the right end: `Im L₋ᵢ(x₂ + iy₁) = Im L₁(x₂ + iy₁) − π/2`
  have h2h : LD e₁ S₁' (ofR (R.ofQ 1) * (hp r.y1 r.x1 r.x2 (R.ofQ r.x2) + -hf)) :=
    LD_respects (mul_respects (eqv_refl _) (add_respects (eqv_symm hw₁) (eqv_refl _))) h2
  have hrot := Lxi_rot_im ⟨hb.1, hb.2.1⟩ h2h (hw2 r.x2 (Q.le_of_lt' r.hx) (Q.le_refl _))
    (hwZ r.x2 (Q.le_of_lt' r.hx) (Q.le_refl _)) (kT := k) (R.ofQ_le hk)
  have hL1 := (Lxi_eqv_gen hw₁ ⟨hb.1, hb.2.1⟩ h1 h2h h2 (hwZ r.x2 (Q.le_of_lt' r.hx) (Q.le_refl _)) hZ1).2
  -- the left end: `L₋ᵢ(x₁ + iy₁)` is `Θ(y₁)`
  have hTh := (Lxi_eqv_gen (eqv_symm (vp_hp_eqv (Q.le_refl r.y1) (Q.le_of_lt' r.hy) (Q.le_refl r.x1)
      (Q.le_of_lt' r.hx))) ⟨ha.1, ha.2.1⟩ ⟨(vp_FDlR hM h6 hk (R.ofQ r.y1)).1, (vp_FDlR hM h6 hk (R.ofQ r.y1)).2.1⟩
    (hw2 r.x1 (Q.le_refl _) (Q.le_of_lt' r.hx)) (vp_LDmiR hM he (R.ofQ r.y1))
    (hwZ r.x1 (Q.le_refl _) (Q.le_of_lt' r.hx)) (vp_ZlR hZ (R.ofQ r.y1))).2
  refine R.eqv_trans e1.2 (R.eqv_trans (im_add_neg_eqv _ _) (R.add_respects ?_ (R.neg_respects hTh)))
  exact R.eqv_trans (add_neg_cancel_alg _ R.piHalf) (R.add_respects (R.eqv_trans (R.eqv_symm hrot) hL1) (R.eqv_refl _))

end

end C

end TDLean.PureReal
