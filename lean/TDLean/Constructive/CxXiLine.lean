/-
  TDLean.Constructive.CxXiLine -- **W283: `ξ` is injective on the hole, so its zeros there lie on
  `Re s = 1/2`, and there is at most one**.

  Near `w_z = w₀ + u_z` (`w = s/2`) write `ξ(2w) = Q̂(w − w₀) + E(w)`.
  * `E` is small on the disc `‖w − w_z‖ ≤ 1/4` (`‖K·E‖ ≤ 1` with `K = 48000`, from the model bound of
    W282, `Cx.FE_small`), and `K·E` has a uniform derivative (`ξ` and a polynomial), so by Cauchy's
    estimate (`Cx.F_eq_S`, coefficients `‖aₙ‖ ≤ 4·12ⁿ`) it is a power series, whose partial sums are
    Lipschitz with constant `4 Σ tₙ ≤ 4·17` on the hole (`Cx.psumN_lip`, `Cx.tS_le`): **`E` is
    `68/K`-Lipschitz on the hole** (`Cx.FE_lip`).
  * The polynomial `Q̂` moves at least `0.00268 ‖a − b‖` across the hole when `a − b` is real or purely
    imaginary (`Cx.lowdiff`; its derivative at `u_z` is `≈ 0.00277i`).
  * Hence `K‖ξ(2a) − ξ(2b)‖ ≥ (K·0.00268 − 68) ‖a − b‖ ≥ ‖a − b‖` (`Cx.hole_inj`). A zero `w` and its
    mirror image `1/2 − w̄` (also a zero, by `ξ(s) = ξ(1 − s)` and `ξ(s̄) = conj ξ(s)`) are a real distance
    apart, so they coincide: **`Re w = 1/4`** (`Cx.hole_line`); two zeros on the line are an imaginary
    distance apart, so they coincide too (`Cx.hole_unique`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLipQ
import TDLean.Constructive.CxXiBox
import TDLean.Constructive.CxXiTaylor
import TDLean.Constructive.CxRouchePoly
import TDLean.Constructive.CxXiConj

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The model error at a point -/

/-- **`‖ξ(2(w₀ + u)) − Q̂(u)‖ ≤ tileErr`** on `‖u − u₀‖ ≤ r` inside the model region. -/
theorem xi_err {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 1000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) (hEb : Q.Le (E1m ps + tol) Eb)
    (hc : ctrOK b = true) {u0 : CQ} {r : Q} {u : Cx} (hu : R.Le (norm (u + -cqc u0)) (R.ofQ r))
    (hρ1 : R.Le (norm u) (R.ofQ rhoM)) (hre4 : R.Le (R.abs u.re) (R.ofQ (invSucc 3))) :
    R.Le (norm (Xi (vB b + u) + -evalP (Qhat b tab) u)) (R.ofQ (tileErr b u0 r Eb)) := by
  have h4 : Q.Le (Q.abs (invSucc 3) + Q.abs b + rhoM) wN := by unfold ctrOK at hc; simpa only [decide_eq_true_eq] using hc
  have eu := udec_alg u u0
  have hρ2 : R.Le (norm (-conj u)) (R.ofQ rhoM) := R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (norm_conj _)) hρ1
  have hv1 : R.Le (vB b + u).re (R.ofQ (invSucc 1)) := by
    show R.Le (R.ofQ (invSucc 3) + u.re) _
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) hre4)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc 3)) (.const (invSucc 3))) (e2 := .const (invSucc 1))
      fun _ => show Q.Eqv (invSucc 3 + invSucc 3) (invSucc 1) by decide))
  have hv2 : R.Le (vB b + -conj u).re (R.ofQ (invSucc 1)) := by
    show R.Le (R.ofQ (invSucc 3) + -u.re) _
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_trans (R.le_abs_self' _)
      (R.le_of_eqv (R.abs_neg_eqv _))) hre4)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc 3)) (.const (invSucc 3))) (e2 := .const (invSucc 1))
      fun _ => show Q.Eqv (invSucc 3 + invSucc 3) (invSucc 1) by decide))
  have hVb : R.Le (norm (vB b)) (R.ofQ (Q.abs (invSucc 3) + Q.abs b)) := norm_cq _ _
  have hN1 : R.Le (norm (vB b + u)) (R.ofQ wN) := R.le_trans (normAddB hVb hρ1) (R.ofQ_le h4)
  have hN2 : R.Le (norm (vB b + -conj u)) (R.ofQ wN) := R.le_trans (normAddB hVb hρ2) (R.ofQ_le h4)
  have hm := xi_model hr hl ht heR hρ1 hv1 hN1 hρ2 hv2 hN2
  have t1 := I_tab hr hl ht heR hρ1 hv1 hN1
  have hE0 : Q.Le 0 (E1m ps + tol) := R.ofQ_le_reflect (R.le_trans (norm_nonneg _) t1)
  have hEb0 : Q.Le 0 (Eb + Eb) := Q.add_nonneg (Q.le_trans hE0 hEb) (Q.le_trans hE0 hEb)
  have hA : R.Le (norm (evalP (Apoly b) u)) (R.ofQ (bndP r (shiftP u0 (Apoly b)))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (evalP_respects _ eu) (eqv_symm (evalP_shift u0 _ _))))
      (evalP_bound hu _)
  have hEb' : R.Le (R.ofQ ((E1m ps + tol) + (E1m ps + tol))) (R.ofQ (Eb + Eb)) := R.ofQ_le (Q.add_le_add hEb hEb)
  exact R.le_trans hm (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) hEb') (R.le_trans
      (R.mul_le_mul_nonneg hA (R.ofQ_le hEb0)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (bndP r (shiftP u0 (Apoly b)))) (.const (Eb + Eb))) (e2 := .const (tileErr b u0 r Eb))
        fun _ => Q.eqv_refl _))))

/-! ## The scaled model error near the zero -/

/-- The hole centre `w_z = w₀ + u_z`. -/
abbrev wZc : Cx := vB bC1 + cqc uzC1
/-- `Q̂` re-centred at `u_z`. -/
abbrev QsC : List CQ := shiftP uzC1 (Qhat bC1 tabC1)
abbrev PLc : List Cx := QsC.map cqc
abbrev KF : Nat := 48000
abbrev cm1 : Cx := -ofR (R.ofQ 1)
/-- The hole radius `hR + η`. -/
abbrev rH : Q := hRC1 + etaL

/-- **`K·(ξ(2z) − Q̂(z − w₀))`**, written with the re-centred polynomial. -/
abbrev FE (z : Cx) : Cx := ofR (R.ofQ (mq KF)) * (Xi z + cm1 * peval PLc (z + -wZc))
abbrev FE' (z : Cx) : Cx := ofR (R.ofQ (mq KF)) * (Xid z + cm1 * peval (pder PLc) (z + -wZc))

theorem evalP_peval : ∀ (p : List CQ) (v : Cx), Eqv (evalP p v) (peval (p.map cqc) v)
  | [], _ => eqv_refl _
  | _ :: cs, v => add_respects (eqv_refl _) (mul_respects (eqv_refl _) (evalP_peval cs v))

theorem zsh_alg (z h c : Cx) : Eqv ((z + h) + -c) ((z + -c) + h) :=
  ⟨RE.eqv [(z).re, (z).im, (h).re, (h).im, (c).re, (c).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 4))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.var 2)))
      fun v => by qrc,
    RE.eqv [(z).re, (z).im, (h).re, (h).im, (c).re, (c).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 5))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.var 3)))
      fun v => by qrc⟩

theorem db_le1 {z : Cx} (h : DB wZc 11 z) : R.Le (norm (z + -wZc)) (R.ofQ 1) :=
  R.le_trans h (R.ofQ_le (by unfold Q.Le mq ofInt rho invSucc; decide))

theorem db_lem1 {z : Cx} (h : DB wZc 11 z) : R.Le (norm (z + -wZc)) (R.ofQ (mq 1)) :=
  R.le_trans h (R.ofQ_le (by unfold Q.Le mq ofInt rho invSucc; decide))

theorem ds_db {z : Cx} (h : DS wZc 11 z) : DB wZc 11 z :=
  R.le_trans h (R.ofQ_le (by unfold Q.Le mq ofInt rho invSucc; decide))

theorem zC_ball : Ball 8 wZc :=
  R.le_trans (normAddB (norm_cq _ _) (norm_cq _ _)) (R.ofQ_le (by decide))

/-- The re-centred polynomial has a uniform derivative on `DB`. -/
theorem polyz_hasDeriv : HasDerivOnD (DB wZc 11) (fun z _ => peval PLc (z + -wZc))
    (fun z _ => peval (pder PLc) (z + -wZc)) (fun k => R.bound (Dc PLc (R.ofQ 1)) * (k + 1)) := by
  intro k z h hz hzh hh
  have hρ : R.Le (R.ofQ 0) (R.ofQ 1) := R.ofQ_le (by decide)
  have e := zsh_alg z h wZc
  have hzh1 : R.Le (norm ((z + -wZc) + h)) (R.ofQ 1) := R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (db_le1 hzh)
  have hD := peval_D hρ PLc (z + -wZc) h (db_le1 hz) hzh1
  have hn := norm_nonneg h
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (peval_respects_arg PLc e) (eqv_refl _))
    (eqv_refl _))) ?_
  refine R.le_trans hD (R.le_trans (R.mul_le_mul_nonneg (le_bound_mq _) (R.mul_nonneg hn hn)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm h] (e1 := .mul (.const (mq (R.bound (Dc PLc (R.ofQ 1)))))
    (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.const (mq (R.bound (Dc PLc (R.ofQ 1))))) (.var 0)) (.var 0))
      fun v => by qringc)) (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hh) ?_) hn)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (R.bound (Dc PLc (R.ofQ 1)))))
    (.const (invSucc (R.bound (Dc PLc (R.ofQ 1)) * (k + 1)))))
    (e2 := .const (ofInt ((R.bound (Dc PLc (R.ofQ 1)) : Nat) : Int) *
      invSucc (R.bound (Dc PLc (R.ofQ 1)) * (k + 1)))) fun _ => Q.eqv_refl _))
    (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))

theorem xiz_hasDeriv : HasDerivOnD (DB wZc 11) (fun z _ => Xi z) (fun z _ => Xid z) (Xi_hasDeriv (8 + 1)).1 :=
  fun n a h ha hah hh => (Xi_hasDeriv (8 + 1)).2 n a h (ball_of_near zC_ball (db_lem1 ha))
    (ball_of_near zC_ball (db_lem1 hah)) hh

theorem cm1_bd : R.Le (norm cm1) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_neg _) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by decide))))))
    (R.ofQ_le (by decide))

theorem K_bd : R.Le (norm (ofR (R.ofQ (mq KF)))) (R.ofQ (mq KF)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))

/-- **`K·E` has a uniform derivative on `DB`.** -/
def FE_der : {ω : Nat → Nat // HasDerivOnD (DB wZc 11) (fun z _ => FE z) (fun z _ => FE' z) ω} :=
  ⟨_, cmulD (addD xiz_hasDeriv (cmulD polyz_hasDeriv cm1 cm1_bd)) _ K_bd⟩

theorem FE_resp {a b : Cx} (e : Eqv a b) : Eqv (FE a) (FE b) :=
  mul_respects (eqv_refl _) (add_respects (Xi_respects e) (mul_respects (eqv_refl _)
    (peval_respects_arg _ (add_respects e (eqv_refl _)))))

theorem FE'_resp {a b : Cx} (e : Eqv a b) : Eqv (FE' a) (FE' b) :=
  mul_respects (eqv_refl _) (add_respects (Xid_respects e) (mul_respects (eqv_refl _)
    (peval_respects_arg _ (add_respects e (eqv_refl _)))))

/-- Crude bounds on `DB` (any integers do). -/
abbrev BFn : Nat := R.bound (R.ofQ (mq KF) * (R.ofQ (mq (XB (8 + 1))) +
  R.ofQ (mq 1) * (pS PLc * R.pw (R.ofQ 1 + R.ofQ 1) PLc.length)))
abbrev BFn' : Nat := R.bound (R.ofQ (mq KF) * (R.ofQ (mq (XB' (8 + 1))) +
  R.ofQ (mq 1) * (pS (pder PLc) * R.pw (R.ofQ 1 + R.ofQ 1) (pder PLc).length)))

theorem FE_bd (z : Cx) (hz : DB wZc 11 z) : R.Le (norm (FE z)) (R.ofQ (mq BFn)) :=
  R.le_trans (R.le_trans (norm_mul_le _ _) (rmul_le2 K_bd (R.le_trans (norm_add_le _ _) (R.add_le_add
    (Xi_bd (ball_of_near zC_ball (db_lem1 hz))) (R.le_trans (norm_mul_le _ _) (rmul_le2 cm1_bd
      (peval_bound (R.ofQ_le (by decide)) PLc _ (db_le1 hz)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))))
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (le_bound_mq _)

theorem FE'_bd (z : Cx) (hz : DB wZc 11 z) : R.Le (norm (FE' z)) (R.ofQ (mq BFn')) :=
  R.le_trans (R.le_trans (norm_mul_le _ _) (rmul_le2 K_bd (R.le_trans (norm_add_le _ _) (R.add_le_add
    (Xid_bd (ball_of_near zC_ball (db_lem1 hz))) (R.le_trans (norm_mul_le _ _) (rmul_le2 cm1_bd
      (peval_bound (R.ofQ_le (by decide)) (pder PLc) _ (db_le1 hz)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))))
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (le_bound_mq _)

theorem ds_resp {a b : Cx} (e : Eqv a b) (h : DS wZc 11 a) : DS wZc 11 b :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm e) (eqv_refl _))) h

theorem FE_uc : ∀ k z w, DS wZc 11 z → DS wZc 11 w → R.Le (norm (z + -w)) (R.ofQ (invSucc (FE_der.1 0 + (BFn' + 1) * (k + 1)))) →
    R.Le (norm (FE z + -FE w)) (R.ofQ (invSucc k)) :=
  deriv_ucF (D := DS wZc 11) ds_resp (fun k z h hz hzh hh => FE_der.2 k z h (ds_db hz) (ds_db hzh) hh)
  (fun z hz => FE'_bd z (ds_db hz)) FE_resp

theorem cm1_alg (X P : Cx) : Eqv (X + cm1 * P) (X + -P) :=
  ⟨RE.eqv [(X).re, (X).im, (P).re, (P).im]
      (e1 := (.add (.var 0) (.add (.mul (.neg (.const 1)) (.var 2)) (.neg (.mul (.neg (.const 0)) (.var 3))))))
      (e2 := (.add (.var 0) (.neg (.var 2))))
      fun v => by qrc,
    RE.eqv [(X).re, (X).im, (P).re, (P).im]
      (e1 := (.add (.var 1) (.add (.mul (.neg (.const 1)) (.var 3)) (.mul (.neg (.const 0)) (.var 2)))))
      (e2 := (.add (.var 1) (.neg (.var 3))))
      fun v => by qrc⟩

theorem ush_alg (U w V : Cx) : Eqv (U + (w + -(V + U))) (w + -V) :=
  ⟨RE.eqv [(U).re, (U).im, (w).re, (w).im, (V).re, (V).im]
      (e1 := (.add (.var 0) (.add (.var 2) (.neg (.add (.var 4) (.var 0))))))
      (e2 := (.add (.var 2) (.neg (.var 4))))
      fun v => by qrc,
    RE.eqv [(U).re, (U).im, (w).re, (w).im, (V).re, (V).im]
      (e1 := (.add (.var 1) (.add (.var 3) (.neg (.add (.var 5) (.var 1))))))
      (e2 := (.add (.var 3) (.neg (.var 5))))
      fun v => by qrc⟩

theorem udecC_alg (w V U : Cx) : Eqv (w + -V) ((w + -(V + U)) + U) :=
  ⟨RE.eqv [(w).re, (w).im, (V).re, (V).im, (U).re, (U).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.add (.add (.var 0) (.neg (.add (.var 2) (.var 4)))) (.var 4)))
      fun v => by qrc,
    RE.eqv [(w).re, (w).im, (V).re, (V).im, (U).re, (U).im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.add (.add (.var 1) (.neg (.add (.var 3) (.var 5)))) (.var 5)))
      fun v => by qrc⟩

theorem KF_small : Q.Le (mq KF * tileErr bC1 uzC1 (invSucc 3) EbC) (mq 1) := by decide +kernel

/-- **`‖K·E‖ ≤ 1` on `DS`** (radius `1/4`), from the model bound. -/
theorem FE_small (w : Cx) (hw : DS wZc 11 w) : R.Le (norm (FE w)) (R.ofQ (mq 1)) := by
  have hw4 : R.Le (norm (w + -wZc)) (R.ofQ (invSucc 3)) :=
    R.le_trans hw (R.ofQ_le (by unfold Q.Le mq ofInt rho invSucc; decide))
  have hu : R.Le (norm ((w + -vB bC1) + -cqc uzC1)) (R.ofQ (invSucc 3)) :=
    R.le_of_eqv_of_le (norm_respects (vsub_alg w _ _)) hw4
  have hρ1 : R.Le (norm (w + -vB bC1)) (R.ofQ rhoM) :=
    R.le_of_eqv_of_le (norm_respects (udecC_alg w _ (cqc uzC1))) (R.le_trans (normAddB hw4 (norm_cq _ _))
      (R.ofQ_le (by decide)))
  have hre : R.Le (R.abs (w + -vB bC1).re) (R.ofQ (invSucc 3)) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects ?_)) (R.le_trans (abs_re_le (w + -wZc)) hw4)
    show R.Eqv (w.re + -R.ofQ (invSucc 3)) (w.re + -(R.ofQ (invSucc 3) + R.ofQ 0))
    exact RE.eqv [w.re] (e1 := .add (.var 0) (.neg (.const (invSucc 3))))
      (e2 := .add (.var 0) (.neg (.add (.const (invSucc 3)) (.const 0)))) fun v => by qrc
  have he := xi_err datP1_ok datP1_len tabC1_ok eRm_ok EbC1_ok ctrC1_ok hu hρ1 hre
  have eP : Eqv (peval PLc (w + -wZc)) (evalP (Qhat bC1 tabC1) (w + -vB bC1)) :=
    eqv_trans (eqv_symm (evalP_peval _ _)) (eqv_trans (evalP_shift uzC1 _ _) (evalP_respects _ (ush_alg _ _ _)))
  have eF : Eqv (Xi w + cm1 * peval PLc (w + -wZc)) (Xi (vB bC1 + (w + -vB bC1)) + -evalP (Qhat bC1 tabC1) (w + -vB bC1)) :=
    eqv_trans (cm1_alg _ _) (add_respects (Xi_respects (eqv_symm (vshift_alg w _))) (neg_respects eP))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 K_bd (R.le_of_eqv_of_le (norm_respects eF) he)
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq KF)) (.const (tileErr bC1 uzC1 (invSucc 3) EbC)))
      (e2 := .const (mq KF * tileErr bC1 uzC1 (invSucc 3) EbC)) fun _ => Q.eqv_refl _)) (R.ofQ_le KF_small)))

/-! ## `K·E` is Lipschitz on the hole -/

theorem rH_le : Q.Le rH (invSucc (4 * 11 + 3)) := by decide

theorem subxy_alg (a b c : Cx) : Eqv ((a + -c) + -(b + -c)) (a + -b) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im]
      (e1 := (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.var 2) (.neg (.var 4))))))
      (e2 := (.add (.var 0) (.neg (.var 2))))
      fun v => by qrc,
    RE.eqv [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im]
      (e1 := (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.var 3) (.neg (.var 5))))))
      (e2 := (.add (.var 1) (.neg (.var 3))))
      fun v => by qrc⟩

theorem sdiff_alg (Sx Sy Px Py : Cx) : Eqv (Sx + -Sy) ((-(Px + -Sx) + (Px + -Py)) + (Py + -Sy)) :=
  ⟨RE.eqv [(Sx).re, (Sx).im, (Sy).re, (Sy).im, (Px).re, (Px).im, (Py).re, (Py).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.add (.add (.neg (.add (.var 4) (.neg (.var 0)))) (.add (.var 4) (.neg (.var 6)))) (.add (.var 6) (.neg (.var 2)))))
      fun v => by qrc,
    RE.eqv [(Sx).re, (Sx).im, (Sy).re, (Sy).im, (Px).re, (Px).im, (Py).re, (Py).im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.add (.add (.neg (.add (.var 5) (.neg (.var 1)))) (.add (.var 5) (.neg (.var 7)))) (.add (.var 7) (.neg (.var 3)))))
      fun v => by qrc⟩

theorem lipc1 : Q.Le ((1 + invSucc 4) * (mq (11 + 1) * rH) + -invSucc 4) 0 := by decide
theorem lipc2 : Q.Le ((1 + invSucc 4) * mq (11 + 1) + (mq 17 * (mq (11 + 1) * rH) + -mq 17)) 0 := by decide

/-- **`‖K E(a) − K E(b)‖ ≤ 68 ‖a − b‖`** on the hole. -/
theorem FE_lip {a b : Cx} (ha : R.Le (norm (a + -wZc)) (R.ofQ rH)) (hb : R.Le (norm (b + -wZc)) (R.ofQ rH)) :
    R.Le (norm (FE a + -FE b)) (R.ofQ (mq (2 * (1 * 2)) * mq 17) * norm (a + -b)) := by
  have ha4 := R.le_trans ha (R.ofQ_le rH_le)
  have hb4 := R.le_trans hb (R.ofQ_le rH_le)
  have eA := F_eq_S FE_der.2 FE_resp FE'_resp FE_bd FE'_bd FE_uc FE_small ha4
  have eB := F_eq_S FE_der.2 FE_resp FE'_resp FE_bd FE'_bd FE_uc FE_small hb4
  have hM : Q.Le 0 (mq (11 + 1)) := ofInt_nonneg _
  have hC : Q.Le 0 (mq (2 * (1 * 2))) := ofInt_nonneg _
  have hr : Q.Le 0 rH := by decide
  refine R.le_of_le_add_small (c := 4) fun k => ?_
  have pA := psumRho_spec (invSucc_nonneg 11) (tcoef_rho FE_uc FE_small) (hu4 ha4) k _ (Nat.le_refl _)
  have pB := psumRho_spec (invSucc_nonneg 11) (tcoef_rho FE_uc FE_small) (hu4 hb4) k _ (Nat.le_refl _)
  have l := psumN_lip hM hC hr (tcoef_bound FE_uc FE_small) ha hb (radμ (2 * (1 * 2)) 1 k)
  have hS := tS_le hM hr (by decide) (by decide) lipc1 lipc2 (radμ (2 * (1 * 2)) 1 k)
  have l' : R.Le (norm (psumN (tcoef FE_uc FE_small) (a + -wZc) (radμ (2 * (1 * 2)) 1 k) +
      -psumN (tcoef FE_uc FE_small) (b + -wZc) (radμ (2 * (1 * 2)) 1 k))) (R.ofQ (mq (2 * (1 * 2)) * mq 17) * norm (a + -b)) :=
    R.le_trans l (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (Q.mul_le_mul_left' hC hS)) (norm_nonneg _))
      (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg hC (by decide))) (R.le_of_eqv (norm_respects (subxy_alg _ _ _)))))
  refine R.le_of_eqv_of_le (norm_respects (add_respects eA (neg_respects eB))) (R.le_of_eqv_of_le
    (norm_respects (sdiff_alg _ _ _ _)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans
      (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) pA) l')) pB) (R.le_of_eqv ?_))))
  exact RE.eqv [norm (a + -b)] (e1 := .add (.add (.const (invSucc k + invSucc k))
      (.mul (.const (mq (2 * (1 * 2)) * mq 17)) (.var 0))) (.const (invSucc k + invSucc k)))
    (e2 := .add (.mul (.const (mq (2 * (1 * 2)) * mq 17)) (.var 0)) (.const (ofInt ((4 : Nat) : Int) * invSucc k)))
    fun v => by qrc

/-! ## The polynomial moves -/

/-- The lower constant of `p = c₀ :: c₁ :: P₂` on the ball of radius `r`. -/
def lowL (r : Q) : List CQ → Q
  | _ :: c1 :: P2 => (qcNrm c1 + -(r * bndP r P2)) + -(r * lipP r (c1 :: P2))
  | _ => 0

theorem lipq2_alg (C x y P P' : Cx) : Eqv ((C + x * P) + -(C + y * P')) ((x + -y) * P' + x * (P + -P')) :=
  ⟨RE.eqv [(C).re, (C).im, (x).re, (x).im, (y).re, (y).im, (P).re, (P).im, (P').re, (P').im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.add (.var 0) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))))))
      (e2 := (.add (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 8)) (.neg (.mul (.add (.var 3) (.neg (.var 5))) (.var 9)))) (.add (.mul (.var 2) (.add (.var 6) (.neg (.var 8)))) (.neg (.mul (.var 3) (.add (.var 7) (.neg (.var 9))))))))
      fun v => by qrc,
    RE.eqv [(C).re, (C).im, (x).re, (x).im, (y).re, (y).im, (P).re, (P).im, (P').re, (P').im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.neg (.add (.var 1) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))))))
      (e2 := (.add (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 9)) (.mul (.add (.var 3) (.neg (.var 5))) (.var 8))) (.add (.mul (.var 2) (.add (.var 7) (.neg (.var 9)))) (.mul (.var 3) (.add (.var 6) (.neg (.var 8)))))))
      fun v => by qrc⟩

/-- **`‖p(x) − p(y)‖ ≥ L ‖x − y‖`** when multiplication by `x − y` scales the norm. -/
theorem lowdiff {r : Q} (hr : Q.Le 0 r) {x y : Cx} (hx : R.Le (norm x) (R.ofQ r)) (hy : R.Le (norm y) (R.ofQ r))
    (hd : ∀ z, R.Eqv (norm ((x + -y) * z)) (norm (x + -y) * norm z)) :
    ∀ p : List CQ, R.Le (R.ofQ (lowL r p) * norm (x + -y)) (norm (evalP p x + -evalP p y))
  | [] => R.le_trans (R.le_of_eqv (RE.eqv [norm (x + -y)] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0)
      fun v => by qrc)) (norm_nonneg _)
  | [_] => R.le_trans (R.le_of_eqv (RE.eqv [norm (x + -y)] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0)
      fun v => by qrc)) (norm_nonneg _)
  | c :: c1 :: P2 => by
    have hl := evalP_lip hr hx hy (c1 :: P2)
    have hlo := evalP_lower hy c1 P2
    have hB : R.Le (norm (x * (evalP (c1 :: P2) x + -evalP (c1 :: P2) y)))
        (R.ofQ (r * lipP r (c1 :: P2)) * norm (x + -y)) :=
      R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hx hl (R.ofQ_le hr) (norm_nonneg _)) (R.le_of_eqv (RE.eqv
        [norm (x + -y)] (e1 := .mul (.const r) (.mul (.const (lipP r (c1 :: P2))) (.var 0)))
        (e2 := .mul (.const (r * lipP r (c1 :: P2))) (.var 0)) fun v => by qrc)))
    have hA : R.Le (R.ofQ (qcNrm c1 + -(r * bndP r P2)) * norm (x + -y))
        (norm ((x + -y) * evalP (c1 :: P2) y)) :=
      R.le_of_le_of_eqv (R.le_trans (R.mul_le_mul_nonneg hlo (norm_nonneg _)) (R.le_of_eqv (R.mul_comm _ _)))
        (R.eqv_symm (hd _))
    have tri := R.le_of_eqv_of_le (norm_respects (lower_alg ((x + -y) * evalP (c1 :: P2) y)
      (x * (evalP (c1 :: P2) x + -evalP (c1 :: P2) y)))) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _)
        (R.le_of_eqv (norm_neg _))))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_trans hA tri) (R.neg_le_neg hB))
      (R.le_of_eqv ?_))
    · exact RE.eqv [norm (x + -y)] (e1 := .mul (.const ((qcNrm c1 + -(r * bndP r P2)) + -(r * lipP r (c1 :: P2)))) (.var 0))
        (e2 := .add (.mul (.const (qcNrm c1 + -(r * bndP r P2))) (.var 0))
          (.neg (.mul (.const (r * lipP r (c1 :: P2))) (.var 0)))) fun v => by qrc
    · refine R.eqv_trans (RE.eqv [norm ((x + -y) * evalP (c1 :: P2) y + x * (evalP (c1 :: P2) x + -evalP (c1 :: P2) y)),
          norm (x * (evalP (c1 :: P2) x + -evalP (c1 :: P2) y))]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qrc) ?_
      exact norm_respects (eqv_symm (lipq2_alg _ _ _ _ _))

/-! ## Injectivity on the hole -/

theorem fediff_alg (K Xa Xb Ga Gb : Cx) :
    Eqv (K * (Xa + cm1 * Ga) + -(K * (Xb + cm1 * Gb))) (K * ((Xa + -Xb) + -(Ga + -Gb))) :=
  ⟨RE.eqv [(K).re, (K).im, (Xa).re, (Xa).im, (Xb).re, (Xb).im, (Ga).re, (Ga).im, (Gb).re, (Gb).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 2) (.add (.mul (.neg (.const 1)) (.var 6)) (.neg (.mul (.neg (.const 0)) (.var 7)))))) (.neg (.mul (.var 1) (.add (.var 3) (.add (.mul (.neg (.const 1)) (.var 7)) (.mul (.neg (.const 0)) (.var 6))))))) (.neg (.add (.mul (.var 0) (.add (.var 4) (.add (.mul (.neg (.const 1)) (.var 8)) (.neg (.mul (.neg (.const 0)) (.var 9)))))) (.neg (.mul (.var 1) (.add (.var 5) (.add (.mul (.neg (.const 1)) (.var 9)) (.mul (.neg (.const 0)) (.var 8))))))))))
      (e2 := (.add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.var 6) (.neg (.var 8)))))) (.neg (.mul (.var 1) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.var 7) (.neg (.var 9)))))))))
      fun v => by qrc,
    RE.eqv [(K).re, (K).im, (Xa).re, (Xa).im, (Xb).re, (Xb).im, (Ga).re, (Ga).im, (Gb).re, (Gb).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 3) (.add (.mul (.neg (.const 1)) (.var 7)) (.mul (.neg (.const 0)) (.var 6))))) (.mul (.var 1) (.add (.var 2) (.add (.mul (.neg (.const 1)) (.var 6)) (.neg (.mul (.neg (.const 0)) (.var 7))))))) (.neg (.add (.mul (.var 0) (.add (.var 5) (.add (.mul (.neg (.const 1)) (.var 9)) (.mul (.neg (.const 0)) (.var 8))))) (.mul (.var 1) (.add (.var 4) (.add (.mul (.neg (.const 1)) (.var 8)) (.neg (.mul (.neg (.const 0)) (.var 9))))))))))
      (e2 := (.add (.mul (.var 0) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.var 7) (.neg (.var 9)))))) (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.var 6) (.neg (.var 8))))))))
      fun v => by qrc⟩

theorem kg_alg (K Xa Xb Ga Gb : Cx) :
    Eqv (K * (Ga + -Gb)) (K * (Xa + -Xb) + -(K * ((Xa + -Xb) + -(Ga + -Gb)))) :=
  ⟨RE.eqv [(K).re, (K).im, (Xa).re, (Xa).im, (Xb).re, (Xb).im, (Ga).re, (Ga).im, (Gb).re, (Gb).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 6) (.neg (.var 8)))) (.neg (.mul (.var 1) (.add (.var 7) (.neg (.var 9)))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))) (.neg (.add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.var 6) (.neg (.var 8)))))) (.neg (.mul (.var 1) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.var 7) (.neg (.var 9)))))))))))
      fun v => by qrc,
    RE.eqv [(K).re, (K).im, (Xa).re, (Xa).im, (Xb).re, (Xb).im, (Ga).re, (Ga).im, (Gb).re, (Gb).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 7) (.neg (.var 9)))) (.mul (.var 1) (.add (.var 6) (.neg (.var 8))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))) (.neg (.add (.mul (.var 0) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.var 7) (.neg (.var 9)))))) (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.var 6) (.neg (.var 8))))))))))
      fun v => by qrc⟩

theorem normK (z : Cx) : R.Eqv (norm (ofR (R.ofQ (mq KF)) * z)) (R.ofQ (mq KF) * norm z) :=
  R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _))

/-- The injectivity constant `K·L − 68 ≥ 1`. -/
theorem cInj_ok : Q.Le 1 (mq KF * lowL rH QsC + -(mq (2 * (1 * 2)) * mq 17)) := by decide +kernel

/-- **`‖a − b‖ ≤ K ‖ξ(2a) − ξ(2b)‖`** on the hole, for real or imaginary `a − b`. -/
theorem hole_inj {a b : Cx} (ha : R.Le (norm (a + -wZc)) (R.ofQ rH)) (hb : R.Le (norm (b + -wZc)) (R.ofQ rH))
    (hd : ∀ z, R.Eqv (norm ((a + -b) * z)) (norm (a + -b) * norm z)) :
    R.Le (norm (a + -b)) (R.ofQ (mq KF) * norm (Xi a + -Xi b)) := by
  have hr : Q.Le 0 rH := by decide
  have exy := subxy_alg a b wZc
  have hd' : ∀ z, R.Eqv (norm (((a + -wZc) + -(b + -wZc)) * z)) (norm ((a + -wZc) + -(b + -wZc)) * norm z) := fun z =>
    R.eqv_trans (norm_respects (mul_respects exy (eqv_refl z))) (R.eqv_trans (hd z)
      (R.mul_respects (norm_respects (eqv_symm exy)) (R.eqv_refl _)))
  have lo := R.le_of_le_of_eqv (lowdiff hr ha hb hd' QsC) (norm_respects (add_respects (evalP_peval _ _)
    (neg_respects (evalP_peval _ _))))
  have lo' : R.Le (R.ofQ (lowL rH QsC) * norm (a + -b)) (norm (peval PLc (a + -wZc) + -peval PLc (b + -wZc))) :=
    R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (norm_respects (eqv_symm exy))) lo
  have up : R.Le (norm (ofR (R.ofQ (mq KF)) * (peval PLc (a + -wZc) + -peval PLc (b + -wZc))))
      (R.ofQ (mq KF) * norm (Xi a + -Xi b) + R.ofQ (mq (2 * (1 * 2)) * mq 17) * norm (a + -b)) :=
    R.le_of_eqv_of_le (norm_respects (kg_alg _ (Xi a) (Xi b) _ _)) (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_of_eqv (normK _)) (R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (norm_respects (eqv_symm
        (fediff_alg _ _ _ _ _)))) (FE_lip ha hb))))
  have k1 : R.Le (R.ofQ (mq KF) * (R.ofQ (lowL rH QsC) * norm (a + -b)))
      (R.ofQ (mq KF) * norm (Xi a + -Xi b) + R.ofQ (mq (2 * (1 * 2)) * mq 17) * norm (a + -b)) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) lo') (R.le_of_eqv_of_le (R.eqv_symm (normK _)) up)
  have k2 : R.Le (R.ofQ 1 * norm (a + -b)) (R.ofQ (mq KF * lowL rH QsC + -(mq (2 * (1 * 2)) * mq 17)) * norm (a + -b)) :=
    R.mul_le_mul_nonneg (R.ofQ_le cInj_ok) (norm_nonneg _)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (a + -b)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
    fun v => by qrc)) (R.le_trans k2 (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add k1
      (R.le_refl (-(R.ofQ (mq (2 * (1 * 2)) * mq 17) * norm (a + -b))))) (R.le_of_eqv ?_))))
  · exact RE.eqv [norm (a + -b)] (e1 := .mul (.const (mq KF * lowL rH QsC + -(mq (2 * (1 * 2)) * mq 17))) (.var 0))
      (e2 := .add (.mul (.const (mq KF)) (.mul (.const (lowL rH QsC)) (.var 0)))
        (.neg (.mul (.const (mq (2 * (1 * 2)) * mq 17)) (.var 0)))) fun v => by qrc
  · exact RE.eqv [norm (a + -b), norm (Xi a + -Xi b)]
      (e1 := .add (.add (.mul (.const (mq KF)) (.var 1)) (.mul (.const (mq (2 * (1 * 2)) * mq 17)) (.var 0)))
        (.neg (.mul (.const (mq (2 * (1 * 2)) * mq 17)) (.var 0))))
      (e2 := .mul (.const (mq KF)) (.var 1)) fun v => by qrc

/-- **Two zeros of `ξ` in the hole, a real or imaginary distance apart, coincide.** -/
theorem hole_eq {a b : Cx} (ha : R.Le (norm (a + -wZc)) (R.ofQ rH)) (hb : R.Le (norm (b + -wZc)) (R.ofQ rH))
    (hd : ∀ z, R.Eqv (norm ((a + -b) * z)) (norm (a + -b) * norm z))
    (hza : Eqv (Xi a) (ofR (R.ofQ 0))) (hzb : Eqv (Xi b) (ofR (R.ofQ 0))) : Eqv a b :=
  eqv_of_norm_sub (R.le_trans (hole_inj ha hb hd) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (norm_zero_eqv (eqv_trans (add_respects hza (neg_respects hzb)) (sub_self_zero _)))) (RE.eqv []
      (e1 := .mul (.const (mq KF)) (.const 0)) (e2 := .const 0) fun v => by qrc; simp))))

/-! ## Real and imaginary differences -/

theorem norm_imag_mul (y : R) (c : Cx) : R.Eqv (norm (⟨R.ofQ 0, y⟩ * c)) (R.abs y * norm c) := by
  change R.Eqv (R.abs (R.ofQ 0 * c.re + -(y * c.im)) + R.abs (R.ofQ 0 * c.im + y * c.re))
    (R.abs y * (R.abs c.re + R.abs c.im))
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects (RE.eqv [y, c.re, c.im]
    (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qringc)) (R.eqv_trans (R.abs_neg_eqv _) (R.abs_mul_eqv _ _)))
    (R.eqv_trans (R.abs_respects (RE.eqv [y, c.im, c.re]
      (e1 := .add (.mul (.const 0) (.var 1)) (.mul (.var 0) (.var 2)))
      (e2 := .mul (.var 0) (.var 2)) fun v => by qringc)) (R.abs_mul_eqv _ _))) ?_
  exact RE.eqv [R.abs y, R.abs c.re, R.abs c.im]
    (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by qring

/-- A difference with zero imaginary part scales norms. -/
theorem hd_of_im0 {d : Cx} (h : R.Eqv d.im (R.ofQ 0)) (z : Cx) : R.Eqv (norm (d * z)) (norm d * norm z) :=
  have e : Eqv d (ofR d.re) := ⟨R.eqv_refl _, h⟩
  R.eqv_trans (norm_respects (mul_respects e (eqv_refl z))) (R.eqv_trans (norm_ofR_mul _ _)
    (R.mul_respects (R.eqv_symm (R.eqv_trans (norm_respects e) (norm_ofR _))) (R.eqv_refl _)))

/-- A difference with zero real part scales norms. -/
theorem hd_of_re0 {d : Cx} (h : R.Eqv d.re (R.ofQ 0)) (z : Cx) : R.Eqv (norm (d * z)) (norm d * norm z) :=
  have e : Eqv d ⟨R.ofQ 0, d.im⟩ := ⟨h, R.eqv_refl _⟩
  have n : R.Eqv (norm (⟨R.ofQ 0, d.im⟩ : Cx)) (R.abs d.im) :=
    R.eqv_trans (R.add_respects (R.abs_of_nonneg (R.le_refl _)) (R.eqv_refl _)) (RE.eqv [R.abs d.im]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qrc)
  R.eqv_trans (norm_respects (mul_respects e (eqv_refl z))) (R.eqv_trans (norm_imag_mul _ _)
    (R.mul_respects (R.eqv_symm (R.eqv_trans (norm_respects e) n)) (R.eqv_refl _)))

/-! ## Zeros in the hole -/

theorem refl_alg (w : Cx) : Eqv ((hf + -conj w) + -wZc) (-conj (w + -wZc)) :=
  ⟨RE.eqv [(w).re, (w).im]
      (e1 := (.add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.add (.const (invSucc 3)) (.const 0)))))
      (e2 := (.neg (.add (.var 0) (.neg (.add (.const (invSucc 3)) (.const 0))))))
      fun v => by qrc,
    RE.eqv [(w).re, (w).im]
      (e1 := (.add (.add (.const 0) (.neg (.neg (.var 1)))) (.neg (.add (.const bC1) (.const uzC1.2)))))
      (e2 := (.neg (.neg (.add (.var 1) (.neg (.add (.const bC1) (.const uzC1.2)))))))
      fun v => by qrc⟩

theorem rdiff_alg (w : Cx) : Eqv (w + -(hf + -conj w)) (ofR (w.re + w.re + -R.ofQ (invSucc 1))) :=
  ⟨RE.eqv [(w).re, (w).im]
      (e1 := (.add (.var 0) (.neg (.add (.const (invSucc 1)) (.neg (.var 0))))))
      (e2 := (.add (.add (.var 0) (.var 0)) (.neg (.const (invSucc 1)))))
      fun v => by qrc,
    RE.eqv [(w).re, (w).im]
      (e1 := (.add (.var 1) (.neg (.add (.const 0) (.neg (.neg (.var 1)))))))
      (e2 := (.const 0))
      fun v => by qrc⟩

/-- The mirror image `1/2 − w̄` of a zero is a zero. -/
theorem xi_mirror_zero {w : Cx} (hz : Eqv (Xi w) (ofR (R.ofQ 0))) : Eqv (Xi (hf + -conj w)) (ofR (R.ofQ 0)) :=
  eqv_trans (Xi_symm (conj w)) (eqv_trans (eqv_symm (cj_Xi w)) (eqv_trans (conj_resp hz)
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrc; simp⟩))

/-- **A zero of `ξ` in the hole lies on the critical line**: `Re w = 1/4`, i.e. `Re s = 1/2`. -/
theorem hole_line {w : Cx} (hw : R.Le (norm (w + -wZc)) (R.ofQ rH)) (hz : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) := by
  have hw' : R.Le (norm ((hf + -conj w) + -wZc)) (R.ofQ rH) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (refl_alg w)) (R.eqv_trans (norm_neg _) (norm_conj _))) hw
  have ed := rdiff_alg w
  have hd : ∀ z, R.Eqv (norm ((w + -(hf + -conj w)) * z)) (norm (w + -(hf + -conj w)) * norm z) :=
    hd_of_im0 ed.2
  have e := hole_eq hw hw' hd hz (xi_mirror_zero hz)
  have hD : R.Eqv (w.re + w.re + -R.ofQ (invSucc 1)) (R.ofQ 0) :=
    R.eqv_trans (R.eqv_symm ed.1) (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _)).1
  refine R.eqv_trans (RE.eqv [w.re] (e1 := .var 0)
    (e2 := .add (.mul (.const (invSucc 1)) (.add (.add (.var 0) (.var 0)) (.neg (.const (invSucc 1)))))
      (.const (invSucc 3))) fun v => by qrc) (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) hD)
        (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.mul (.const (invSucc 1)) (.const 0)) (.const (invSucc 3)))
          (e2 := .const (invSucc 3)) fun v => by qrc; simp))

/-- **Two zeros of `ξ` in the hole coincide.** -/
theorem hole_unique {a b : Cx} (ha : R.Le (norm (a + -wZc)) (R.ofQ rH)) (hb : R.Le (norm (b + -wZc)) (R.ofQ rH))
    (hza : Eqv (Xi a) (ofR (R.ofQ 0))) (hzb : Eqv (Xi b) (ofR (R.ofQ 0))) : Eqv a b := by
  have h1 := hole_line ha hza
  have h2 := hole_line hb hzb
  have hre : R.Eqv (a + -b).re (R.ofQ 0) :=
    R.eqv_trans (R.add_respects h1 (R.neg_respects h2)) (RE.eqv [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) fun v => by qrc; simp)
  exact hole_eq ha hb (hd_of_re0 hre) hza hzb

end Cx

end TDLean.Constructive
