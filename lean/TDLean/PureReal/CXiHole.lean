/-
  TDLean.PureReal.CXiHole -- **H139: a zero of `ξ` on the critical line from a certificate, in general, with no axioms
  at all** (the parts of `TDLean.Constructive.CxXiHole` the RH chain uses): a `C.HoleCert` bundles one certified disc
  (a centre `w₀ = 1/4 + ib` with its checked theta run, a coefficient table, a hole centre `u_z` on the line, a scale
  `K` with `K·(model error) ≤ 1` on the disc of radius `1/4`, a radius `r ≤ 1/48` and Lipschitz constants `α, β`,
  every numeric condition a `Bool` the kernel checks). From it `K(ξ − Q̂)` is `4β`-Lipschitz on `‖w − c‖ ≤ r` by
  Cauchy's estimate (`C.HoleCert.FE_lip`) and **`ξ` is injective there** for real or imaginary differences
  (`C.HoleCert.inj`); any such disc centred on the line holds at most one zero, and it is on the line
  (**`C.inj_line`**, **`C.inj_unique`**), and the zero is simple, `K‖ξ′‖ ≥ 1/2` (**`C.inj_simple`**). Norms are
  `n1 = |re| + |im|`; the crude bounds `C.HoleCert.BFn`, `BFn'` are `R.bound` of closed reals, which the kernel
  never needs to evaluate here (the instance at height 15 in `CXiLine` checks without unfolding them).

  Guards: `TDLean/Audit/PureRealWave179.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLipQ
import TDLean.PureReal.CXiIVT
import TDLean.PureReal.CPoly
import TDLean.PureReal.CHoloDeriv
import TDLean.PureReal.CCauchyPrep
import TDLean.PureReal.CXiData

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)


namespace C

theorem vsubG_alg (w V Z : C) : Eqv ((w + -V) + -Z) (w + -(V + Z)) :=
  ⟨RE.eqvQ [(w).re, (w).im, (V).re, (V).im, (Z).re, (Z).im]
      (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.var 4))))
      (e2 := (.add (.var 0) (.neg (.add (.var 2) (.var 4)))))
      (by decide +kernel),
    RE.eqvQ [(w).re, (w).im, (V).re, (V).im, (Z).re, (Z).im]
      (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.var 5))))
      (e2 := (.add (.var 1) (.neg (.add (.var 3) (.var 5)))))
      (by decide +kernel)⟩

theorem vshiftG_alg (w V : C) : Eqv (V + (w + -V)) w :=
  ⟨RE.eqvQ [(w).re, (w).im, (V).re, (V).im]
      (e1 := (.add (.var 2) (.add (.var 0) (.neg (.var 2)))))
      (e2 := (.var 0))
      (by decide +kernel),
    RE.eqvQ [(w).re, (w).im, (V).re, (V).im]
      (e1 := (.add (.var 3) (.add (.var 1) (.neg (.var 3)))))
      (e2 := (.var 1))
      (by decide +kernel)⟩

/-! ## The model error at a point -/

/-- **`‖ξ(2(w₀ + u)) − Q̂(u)‖ ≤ tileErr`** on `‖u − u₀‖ ≤ r` inside the model region. -/
theorem xi_err {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) (hEb : Q.Le (E1m ps + tol) Eb)
    (hc : ctrOK b = true) {u0 : CQ} {r : Q} {u : C} (hu : R.Le (n1 (u + -cqc u0)) (R.ofQ r))
    (hρ1 : R.Le (n1 u) (R.ofQ rhoM)) (hre4 : R.Le (R.abs u.re) (R.ofQ (invSucc 3))) :
    R.Le (n1 (Xi (vB b + u) + -evalP (Qhat b tab) u)) (R.ofQ (tileErr b u0 r Eb)) := by
  have h4 : Q.Le (Q.abs (invSucc 3) + Q.abs b + rhoM) wN := by exact of_decide_eq_true hc
  have eu := udec_alg u u0
  have hρ2 : R.Le (n1 (-conj u)) (R.ofQ rhoM) := R.le_of_eqv_of_le (R.eqv_trans (n1_neg _) (norm_conj _)) hρ1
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
  have hVb : R.Le (n1 (vB b)) (R.ofQ (Q.abs (invSucc 3) + Q.abs b)) := norm_cq _ _
  have hN1 : R.Le (n1 (vB b + u)) (R.ofQ wN) := R.le_trans (normAddB hVb hρ1) (R.ofQ_le h4)
  have hN2 : R.Le (n1 (vB b + -conj u)) (R.ofQ wN) := R.le_trans (normAddB hVb hρ2) (R.ofQ_le h4)
  have hm := xi_model hr hl ht heR hρ1 hv1 hN1 hρ2 hv2 hN2
  have t1 := I_tab hr hl ht heR hρ1 hv1 hN1
  have hE0 : Q.Le 0 (E1m ps + tol) := R.le_of_ofQ_le (R.le_trans (n1_nonneg _) t1)
  have hEb0 : Q.Le 0 (Eb + Eb) := Q.add_nonneg (Q.le_trans hE0 hEb) (Q.le_trans hE0 hEb)
  have hA : R.Le (n1 (evalP (Apoly b) u)) (R.ofQ (bndP r (shiftP u0 (Apoly b)))) :=
    R.le_of_eqv_of_le (n1_respects (eqv_trans (evalP_respects _ eu) (eqv_symm (evalP_shift u0 _ _))))
      (evalP_bound hu _)
  have hEb' : R.Le (R.ofQ ((E1m ps + tol) + (E1m ps + tol))) (R.ofQ (Eb + Eb)) := R.ofQ_le (Q.add_le_add hEb hEb)
  exact R.le_trans hm (R.le_trans (R.mul_le_mul_left (n1_nonneg _) hEb') (R.le_trans
      (R.mul_le_mul_right_r hA (R.ofQ_le hEb0)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (bndP r (shiftP u0 (Apoly b)))) (.const (Eb + Eb))) (e2 := .const (tileErr b u0 r Eb))
        fun _ => Q.eqv_refl' _))))

/-! ## The polynomial moves -/

/-- The lower constant of `p = c₀ :: c₁ :: P₂` on the ball of radius `r`. -/
def lowL (r : Q) : List CQ → Q
  | [] => 0
  | [_] => 0
  | _ :: c1 :: P2 => (qcNrm c1 + -(r * bndP r P2)) + -(r * lipP r (c1 :: P2))

theorem xh_re0 (v0 r L : Q) : Q.Eqv (r * (L * v0)) ((r * L) * v0) := by pring

theorem lipq2_alg (Cc x y P P' : C) : Eqv ((Cc + x * P) + -(Cc + y * P')) ((x + -y) * P' + x * (P + -P')) :=
  ⟨RE.eqvQ [(Cc).re, (Cc).im, (x).re, (x).im, (y).re, (y).im, (P).re, (P).im, (P').re, (P').im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.add (.var 0) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))))))
      (e2 := (.add (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 8)) (.neg (.mul (.add (.var 3) (.neg (.var 5))) (.var 9)))) (.add (.mul (.var 2) (.add (.var 6) (.neg (.var 8)))) (.neg (.mul (.var 3) (.add (.var 7) (.neg (.var 9))))))))
      (by decide +kernel),
    RE.eqvQ [(Cc).re, (Cc).im, (x).re, (x).im, (y).re, (y).im, (P).re, (P).im, (P').re, (P').im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.neg (.add (.var 1) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))))))
      (e2 := (.add (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 9)) (.mul (.add (.var 3) (.neg (.var 5))) (.var 8))) (.add (.mul (.var 2) (.add (.var 7) (.neg (.var 9)))) (.mul (.var 3) (.add (.var 6) (.neg (.var 8)))))))
      (by decide +kernel)⟩

/-- **`‖p(x) − p(y)‖ ≥ L ‖x − y‖`** when multiplication by `x − y` scales the n1. -/
theorem lowdiff {r : Q} (hr : Q.Le 0 r) {x y : C} (hx : R.Le (n1 x) (R.ofQ r)) (hy : R.Le (n1 y) (R.ofQ r))
    (hd : ∀ z, R.Eqv (n1 ((x + -y) * z)) (n1 (x + -y) * n1 z)) :
    ∀ p : List CQ, R.Le (R.ofQ (lowL r p) * n1 (x + -y)) (n1 (evalP p x + -evalP p y))
  | [] => R.le_trans (R.le_of_eqv (RE.eqvQ [n1 (x + -y)] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0)
      (by decide +kernel))) (n1_nonneg _)
  | [_] => R.le_trans (R.le_of_eqv (RE.eqvQ [n1 (x + -y)] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0)
      (by decide +kernel))) (n1_nonneg _)
  | c :: c1 :: P2 => by
    have hl := evalP_lip hr hx hy (c1 :: P2)
    have hlo := evalP_lower hy c1 P2
    have hB : R.Le (n1 (x * (evalP (c1 :: P2) x + -evalP (c1 :: P2) y)))
        (R.ofQ (r * lipP r (c1 :: P2)) * n1 (x + -y)) :=
      R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hx hl (R.ofQ_le hr) (n1_nonneg _)) (R.le_of_eqv (RE.eqv
        [n1 (x + -y)] (e1 := .mul (.const r) (.mul (.const (lipP r (c1 :: P2))) (.var 0)))
        (e2 := .mul (.const (r * lipP r (c1 :: P2))) (.var 0)) fun v => xh_re0 (v 0) r (lipP r (c1 :: P2)))))
    have hA : R.Le (R.ofQ (qcNrm c1 + -(r * bndP r P2)) * n1 (x + -y))
        (n1 ((x + -y) * evalP (c1 :: P2) y)) :=
      R.le_of_le_of_eqv (R.le_trans (R.mul_le_mul_right_r hlo (n1_nonneg _)) (R.le_of_eqv (R.mul_comm _ _)))
        (R.eqv_symm (hd _))
    have tri := R.le_of_eqv_of_le (n1_respects (lower_alg ((x + -y) * evalP (c1 :: P2) y)
      (x * (evalP (c1 :: P2) x + -evalP (c1 :: P2) y)))) (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _)
        (R.le_of_eqv (n1_neg _))))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_trans hA tri) (R.neg_le_neg hB))
      (R.le_of_eqv ?_))
    · exact RE.eqv [n1 (x + -y)] (e1 := .mul (.const ((qcNrm c1 + -(r * bndP r P2)) + -(r * lipP r (c1 :: P2)))) (.var 0))
        (e2 := .add (.mul (.const (qcNrm c1 + -(r * bndP r P2))) (.var 0))
          (.neg (.mul (.const (r * lipP r (c1 :: P2))) (.var 0)))) fun v => by show Q.Eqv (((qcNrm c1 + -(r * bndP r P2)) + -(r * lipP r (c1 :: P2))) * (v 0)) (((qcNrm c1 + -(r * bndP r P2)) * (v 0)) + (-((r * lipP r (c1 :: P2)) * (v 0)))); generalize v 0 = v0; pring
    · refine R.eqv_trans (RE.eqvQ [n1 ((x + -y) * evalP (c1 :: P2) y + x * (evalP (c1 :: P2) x + -evalP (c1 :: P2) y)),
          n1 (x * (evalP (c1 :: P2) x + -evalP (c1 :: P2) y))]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) (by decide +kernel)) ?_
      exact n1_respects (eqv_symm (lipq2_alg _ _ _ _ _))

/-! ## Real and imaginary differences -/


theorem norm_imag_mul (y : R) (c : C) : R.Eqv (n1 (⟨R.ofQ 0, y⟩ * c)) (R.abs y * n1 c) := by
  change R.Eqv (R.abs (R.ofQ 0 * c.re + -(y * c.im)) + R.abs (R.ofQ 0 * c.im + y * c.re))
    (R.abs y * (R.abs c.re + R.abs c.im))
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects (RE.eqvQ [y, c.re, c.im]
    (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .neg (.mul (.var 0) (.var 2))) (by decide +kernel))) (R.eqv_trans (R.abs_neg_eqv _) (R.abs_mul_eqv _ _)))
    (R.eqv_trans (R.abs_respects (RE.eqvQ [y, c.im, c.re]
      (e1 := .add (.mul (.const 0) (.var 1)) (.mul (.var 0) (.var 2)))
      (e2 := .mul (.var 0) (.var 2)) (by decide +kernel))) (R.abs_mul_eqv _ _))) ?_
  exact RE.eqvQ [R.abs y, R.abs c.re, R.abs c.im]
    (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (by decide +kernel)

/-- A difference with zero imaginary part scales norms. -/
theorem hd_of_im0 {d : C} (h : R.Eqv d.im (R.ofQ 0)) (z : C) : R.Eqv (n1 (d * z)) (n1 d * n1 z) :=
  have e : Eqv d (ofR d.re) := ⟨R.eqv_refl _, h⟩
  R.eqv_trans (n1_respects (mul_respects e (eqv_refl z))) (R.eqv_trans (n1_ofR_mul_eqv _ _)
    (R.mul_respects (R.eqv_symm (R.eqv_trans (n1_respects e) (n1_ofR _))) (R.eqv_refl _)))

/-- A difference with zero real part scales norms. -/
theorem hd_of_re0 {d : C} (h : R.Eqv d.re (R.ofQ 0)) (z : C) : R.Eqv (n1 (d * z)) (n1 d * n1 z) :=
  have e : Eqv d ⟨R.ofQ 0, d.im⟩ := ⟨h, R.eqv_refl _⟩
  have n : R.Eqv (n1 (⟨R.ofQ 0, d.im⟩ : C)) (R.abs d.im) :=
    R.eqv_trans (R.add_respects (R.abs_of_nonneg' (R.le_refl _)) (R.eqv_refl _)) (RE.eqvQ [R.abs d.im]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (by decide +kernel))
  R.eqv_trans (n1_respects (mul_respects e (eqv_refl z))) (R.eqv_trans (norm_imag_mul _ _)
    (R.mul_respects (R.eqv_symm (R.eqv_trans (n1_respects e) n)) (R.eqv_refl _)))

/-! ## A certified disc -/

/-- **One certified hole**: the data and the kernel-checked conditions. -/
structure HoleCert where
  b : Q
  ps : List PD
  tab : List CQ
  tol : Q
  Eb : Q
  uz : CQ
  T0 : Nat
  K : Nat
  r : Q
  α : Q
  β : Q
  hrun : runP b ps 0 = true
  hl : ps.length = 2000
  ht : tabOK ps tab tol = true
  heR : expOK (rhoM * 3) 30 = true
  hEb : Q.Le (E1m ps + tol) Eb
  hc : ctrOK b = true
  huz : Q.Eqv uz.1 0
  hball : Q.Le (Q.abs (invSucc 3) + Q.abs b + (Q.abs uz.1 + Q.abs uz.2)) (qn T0)
  hρ : Q.Le (invSucc 3 + (Q.abs uz.1 + Q.abs uz.2)) rhoM
  hK : Q.Le (qn K * tileErr b uz (invSucc 3) Eb) (qn 1)
  hr48 : Q.Le r (invSucc (4 * 11 + 3))
  hr0 : Q.Le 0 r
  hα : Q.Le 0 α
  hβ : Q.Le 0 β
  hc1 : Q.Le ((1 + α) * (qn (11 + 1) * r) + -α) 0
  hc2 : Q.Le ((1 + α) * qn (11 + 1) + (β * (qn (11 + 1) * r) + -β)) 0
  hcI : Q.Le 1 (qn K * lowL r (shiftP uz (Qhat b tab)) + -(qn (2 * (1 * 2)) * β))

/-- The hole centre `w₀ + u_z`. -/
abbrev HoleCert.c (H : HoleCert) : C := vB H.b + cqc H.uz
/-- `Q̂` re-centred at `u_z`. -/
abbrev HoleCert.Qs (H : HoleCert) : List CQ := shiftP H.uz (Qhat H.b H.tab)
abbrev HoleCert.PL (H : HoleCert) : List C := H.Qs.map cqc

/-- The centre is on the line: `Re c = 1/4`. -/
theorem HoleCert.c_re (H : HoleCert) : R.Eqv H.c.re (R.ofQ (invSucc 3)) :=
  R.eqv_trans (R.add_respects (R.eqv_refl _) (R.ofQ_eqv H.huz)) (RE.eqvQ []
    (e1 := .add (.const (invSucc 3)) (.const 0)) (e2 := .const (invSucc 3)) (by decide +kernel))

/-! ## The scaled model error near the zero -/

abbrev cm1 : C := -ofR (R.ofQ 1)

/-- **`K·(ξ(2z) − Q̂(z − w₀))`**, written with the re-centred polynomial. -/
abbrev HoleCert.FE (H : HoleCert) (z : C) : C := ofR (R.ofQ (qn H.K)) * (Xi z + cm1 * peval H.PL (z + -H.c))
abbrev HoleCert.FE' (H : HoleCert) (z : C) : C := ofR (R.ofQ (qn H.K)) * (Xid z + cm1 * peval (pder H.PL) (z + -H.c))

theorem evalP_peval : ∀ (p : List CQ) (v : C), Eqv (evalP p v) (peval (p.map cqc) v)
  | [], _ => eqv_refl _
  | _ :: cs, v => add_respects (eqv_refl _) (mul_respects (eqv_refl _) (evalP_peval cs v))

theorem zsh_alg (z h c : C) : Eqv ((z + h) + -c) ((z + -c) + h) :=
  ⟨RE.eqvQ [(z).re, (z).im, (h).re, (h).im, (c).re, (c).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 4))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.var 2)))
      (by decide +kernel),
    RE.eqvQ [(z).re, (z).im, (h).re, (h).im, (c).re, (c).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 5))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.var 3)))
      (by decide +kernel)⟩

theorem HoleCert.db_le1 (H : HoleCert) {z : C} (h : DB H.c 11 z) : R.Le (n1 (z + -H.c)) (R.ofQ 1) :=
  R.le_trans h (R.ofQ_le (by decide))

theorem HoleCert.db_lem1 (H : HoleCert) {z : C} (h : DB H.c 11 z) : R.Le (n1 (z + -H.c)) (R.ofQ (qn 1)) :=
  R.le_trans h (R.ofQ_le (by decide))

theorem HoleCert.ds_db (H : HoleCert) {z : C} (h : DS H.c 11 z) : DB H.c 11 z :=
  R.le_trans h (R.ofQ_le (by decide))

theorem HoleCert.zC_ball (H : HoleCert) : Ball H.T0 H.c :=
  R.le_trans (normAddB (norm_cq _ _) (norm_cq _ _)) (R.ofQ_le H.hball)

/-- The re-centred polynomial has a uniform derivative on `DB`. -/
theorem xh_re1 (v0 B : Q) :
    Q.Eqv ((B) * ((v0) * (v0))) (((B) * (v0)) * (v0)) := by pring

theorem HoleCert.polyz_hasDeriv (H : HoleCert) : HasDerivOnD (DB H.c 11) (fun z _ => peval H.PL (z + -H.c))
    (fun z _ => peval (pder H.PL) (z + -H.c)) (fun k => R.bound (Dc H.PL (R.ofQ 1)) * (k + 1)) := by
  intro k z h hz hzh hh
  have hρ : R.Le (R.ofQ 0) (R.ofQ 1) := R.ofQ_le (by decide)
  have e := zsh_alg z h H.c
  have hzh1 : R.Le (n1 ((z + -H.c) + h)) (R.ofQ 1) := R.le_of_eqv_of_le (n1_respects (eqv_symm e)) (H.db_le1 hzh)
  have hD := peval_D hρ H.PL (z + -H.c) h (H.db_le1 hz) hzh1
  have hn := n1_nonneg h
  refine R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (peval_respects_arg H.PL e) (eqv_refl _))
    (eqv_refl _))) ?_
  refine R.le_trans hD (R.le_trans (R.mul_le_mul_right_r (le_bound_mq _) (R.mul_nonneg hn hn)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [n1 h] (e1 := .mul (.const (qn (R.bound (Dc H.PL (R.ofQ 1)))))
    (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.const (qn (R.bound (Dc H.PL (R.ofQ 1))))) (.var 0)) (.var 0))
      fun v => xh_re1 (v 0) (qn (R.bound (Dc H.PL (R.ofQ 1)))))) (R.mul_le_mul_right_r (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hh) ?_) hn)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn (R.bound (Dc H.PL (R.ofQ 1)))))
    (.const (invSucc (R.bound (Dc H.PL (R.ofQ 1)) * (k + 1)))))
    (e2 := .const (qn (R.bound (Dc H.PL (R.ofQ 1))) *
      invSucc (R.bound (Dc H.PL (R.ofQ 1)) * (k + 1)))) fun _ => Q.eqv_refl' _))
    (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))

theorem HoleCert.xiz_hasDeriv (H : HoleCert) : HasDerivOnD (DB H.c 11) (fun z _ => Xi z) (fun z _ => Xid z) (Xi_hasDeriv (H.T0 + 1)).1 :=
  fun n a h ha hah hh => (Xi_hasDeriv (H.T0 + 1)).2 n a h (ball_of_near H.zC_ball (H.db_lem1 ha))
    (ball_of_near H.zC_ball (H.db_lem1 hah)) hh

theorem cm1_bd : R.Le (n1 cm1) (R.ofQ (qn 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (n1_neg _) (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (by decide))))))
    (R.ofQ_le (by decide))

theorem HoleCert.K_bd (H : HoleCert) : R.Le (n1 (ofR (R.ofQ (qn H.K)))) (R.ofQ (qn H.K)) :=
  R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _))))

/-- **`K·E` has a uniform derivative on `DB`.** -/
def HoleCert.FE_der (H : HoleCert) : {ω : Nat → Nat // HasDerivOnD (DB H.c 11) (fun z _ => H.FE z) (fun z _ => H.FE' z) ω} :=
  ⟨_, cmulD (addD H.xiz_hasDeriv (cmulD H.polyz_hasDeriv cm1 cm1_bd)) _ H.K_bd⟩

theorem HoleCert.FE_resp (H : HoleCert) {a b : C} (e : Eqv a b) : Eqv (H.FE a) (H.FE b) :=
  mul_respects (eqv_refl _) (add_respects (Xi_respects e) (mul_respects (eqv_refl _)
    (peval_respects_arg _ (add_respects e (eqv_refl _)))))

theorem HoleCert.FE'_resp (H : HoleCert) {a b : C} (e : Eqv a b) : Eqv (H.FE' a) (H.FE' b) :=
  mul_respects (eqv_refl _) (add_respects (Xid_respects e) (mul_respects (eqv_refl _)
    (peval_respects_arg _ (add_respects e (eqv_refl _)))))

/-- Crude bounds on `DB` (any integers do). -/
abbrev HoleCert.BFn (H : HoleCert) : Nat := R.bound (R.ofQ (qn H.K) * (R.ofQ (qn (XB (H.T0 + 1))) +
  R.ofQ (qn 1) * (pS H.PL * R.pw (R.ofQ 1 + R.ofQ 1) H.PL.length)))
abbrev HoleCert.BFn' (H : HoleCert) : Nat := R.bound (R.ofQ (qn H.K) * (R.ofQ (qn (XB' (H.T0 + 1))) +
  R.ofQ (qn 1) * (pS (pder H.PL) * R.pw (R.ofQ 1 + R.ofQ 1) (pder H.PL).length)))

theorem HoleCert.FE_bd (H : HoleCert) (z : C) (hz : DB H.c 11 z) : R.Le (n1 (H.FE z)) (R.ofQ (qn H.BFn)) :=
  R.le_trans (R.le_trans (n1_mul_le _ _) (rmul_le2 H.K_bd (R.le_trans (n1_add_le _ _) (R.add_le_add
    (Xi_bd (ball_of_near H.zC_ball (H.db_lem1 hz))) (R.le_trans (n1_mul_le _ _) (rmul_le2 cm1_bd
      (peval_bound (R.ofQ_le (by decide)) H.PL _ (H.db_le1 hz)) (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)))))
    (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))) (le_bound_mq _)

theorem HoleCert.FE'_bd (H : HoleCert) (z : C) (hz : DB H.c 11 z) : R.Le (n1 (H.FE' z)) (R.ofQ (qn H.BFn')) :=
  R.le_trans (R.le_trans (n1_mul_le _ _) (rmul_le2 H.K_bd (R.le_trans (n1_add_le _ _) (R.add_le_add
    (Xid_bd (ball_of_near H.zC_ball (H.db_lem1 hz))) (R.le_trans (n1_mul_le _ _) (rmul_le2 cm1_bd
      (peval_bound (R.ofQ_le (by decide)) (pder H.PL) _ (H.db_le1 hz)) (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)))))
    (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))) (le_bound_mq _)

theorem HoleCert.ds_resp (H : HoleCert) {a b : C} (e : Eqv a b) (h : DS H.c 11 a) : DS H.c 11 b :=
  R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm e) (eqv_refl _))) h

theorem HoleCert.FE_uc (H : HoleCert) : ∀ k z w, DS H.c 11 z → DS H.c 11 w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (H.FE_der.1 0 + (H.BFn' + 1) * (k + 1)))) →
    R.Le (n1 (H.FE z + -H.FE w)) (R.ofQ (invSucc k)) :=
  deriv_ucF (D := DS H.c 11) H.ds_resp (fun k z h hz hzh hh => H.FE_der.2 k z h (H.ds_db hz) (H.ds_db hzh) hh)
  (fun z hz => H.FE'_bd z (H.ds_db hz)) H.FE_resp

theorem cm1_alg (X P : C) : Eqv (X + cm1 * P) (X + -P) :=
  ⟨RE.eqvQ [(X).re, (X).im, (P).re, (P).im]
      (e1 := (.add (.var 0) (.add (.mul (.neg (.const 1)) (.var 2)) (.neg (.mul (.neg (.const 0)) (.var 3))))))
      (e2 := (.add (.var 0) (.neg (.var 2))))
      (by decide +kernel),
    RE.eqvQ [(X).re, (X).im, (P).re, (P).im]
      (e1 := (.add (.var 1) (.add (.mul (.neg (.const 1)) (.var 3)) (.mul (.neg (.const 0)) (.var 2)))))
      (e2 := (.add (.var 1) (.neg (.var 3))))
      (by decide +kernel)⟩

theorem ush_alg (U w V : C) : Eqv (U + (w + -(V + U))) (w + -V) :=
  ⟨RE.eqvQ [(U).re, (U).im, (w).re, (w).im, (V).re, (V).im]
      (e1 := (.add (.var 0) (.add (.var 2) (.neg (.add (.var 4) (.var 0))))))
      (e2 := (.add (.var 2) (.neg (.var 4))))
      (by decide +kernel),
    RE.eqvQ [(U).re, (U).im, (w).re, (w).im, (V).re, (V).im]
      (e1 := (.add (.var 1) (.add (.var 3) (.neg (.add (.var 5) (.var 1))))))
      (e2 := (.add (.var 3) (.neg (.var 5))))
      (by decide +kernel)⟩

theorem udecC_alg (w V U : C) : Eqv (w + -V) ((w + -(V + U)) + U) :=
  ⟨RE.eqvQ [(w).re, (w).im, (V).re, (V).im, (U).re, (U).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.add (.add (.var 0) (.neg (.add (.var 2) (.var 4)))) (.var 4)))
      (by decide +kernel),
    RE.eqvQ [(w).re, (w).im, (V).re, (V).im, (U).re, (U).im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.add (.add (.var 1) (.neg (.add (.var 3) (.var 5)))) (.var 5)))
      (by decide +kernel)⟩


/-- **`‖K·E‖ ≤ 1` on `DS`** (radius `1/4`), from the model bound. -/
theorem HoleCert.FE_small (H : HoleCert) (w : C) (hw : DS H.c 11 w) : R.Le (n1 (H.FE w)) (R.ofQ (qn 1)) := by
  have hw4 : R.Le (n1 (w + -H.c)) (R.ofQ (invSucc 3)) :=
    R.le_trans hw (R.ofQ_le (by decide))
  have hu : R.Le (n1 ((w + -vB H.b) + -cqc H.uz)) (R.ofQ (invSucc 3)) :=
    R.le_of_eqv_of_le (n1_respects (vsubG_alg w _ _)) hw4
  have hρ1 : R.Le (n1 (w + -vB H.b)) (R.ofQ rhoM) :=
    R.le_of_eqv_of_le (n1_respects (udecC_alg w _ (cqc H.uz))) (R.le_trans (normAddB hw4 (norm_cq _ _))
      (R.ofQ_le H.hρ))
  have hre : R.Le (R.abs (w + -vB H.b).re) (R.ofQ (invSucc 3)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_refl w.re) (R.neg_respects (R.eqv_symm H.c_re)))))
      (R.le_trans (abs_re_le (w + -H.c)) hw4)
  have he := xi_err H.hrun H.hl H.ht H.heR H.hEb H.hc hu hρ1 hre
  have eP : Eqv (peval H.PL (w + -H.c)) (evalP (Qhat H.b H.tab) (w + -vB H.b)) :=
    eqv_trans (eqv_symm (evalP_peval _ _)) (eqv_trans (evalP_shift H.uz _ _) (evalP_respects _ (ush_alg _ _ _)))
  have eF : Eqv (Xi w + cm1 * peval H.PL (w + -H.c)) (Xi (vB H.b + (w + -vB H.b)) + -evalP (Qhat H.b H.tab) (w + -vB H.b)) :=
    eqv_trans (cm1_alg _ _) (add_respects (Xi_respects (eqv_symm (vshiftG_alg w _))) (neg_respects eP))
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 H.K_bd (R.le_of_eqv_of_le (n1_respects eF) he)
    (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qn H.K)) (.const (tileErr H.b H.uz (invSucc 3) H.Eb)))
      (e2 := .const (qn H.K * tileErr H.b H.uz (invSucc 3) H.Eb)) fun _ => Q.eqv_refl' _)) (R.ofQ_le H.hK)))

/-! ## `K·E` is Lipschitz on the hole -/


theorem subxy_alg (a b c : C) : Eqv ((a + -c) + -(b + -c)) (a + -b) :=
  ⟨RE.eqvQ [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im]
      (e1 := (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.var 2) (.neg (.var 4))))))
      (e2 := (.add (.var 0) (.neg (.var 2))))
      (by decide +kernel),
    RE.eqvQ [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im]
      (e1 := (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.var 3) (.neg (.var 5))))))
      (e2 := (.add (.var 1) (.neg (.var 3))))
      (by decide +kernel)⟩

theorem sdiff_alg (Sx Sy Px Py : C) : Eqv (Sx + -Sy) ((-(Px + -Sx) + (Px + -Py)) + (Py + -Sy)) :=
  ⟨RE.eqvQ [(Sx).re, (Sx).im, (Sy).re, (Sy).im, (Px).re, (Px).im, (Py).re, (Py).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.add (.add (.neg (.add (.var 4) (.neg (.var 0)))) (.add (.var 4) (.neg (.var 6)))) (.add (.var 6) (.neg (.var 2)))))
      (by decide +kernel),
    RE.eqvQ [(Sx).re, (Sx).im, (Sy).re, (Sy).im, (Px).re, (Px).im, (Py).re, (Py).im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.add (.add (.neg (.add (.var 5) (.neg (.var 1)))) (.add (.var 5) (.neg (.var 7)))) (.add (.var 7) (.neg (.var 3)))))
      (by decide +kernel)⟩


/-- **`‖K E(a) − K E(b)‖ ≤ 68 ‖a − b‖`** on the hole. -/
theorem HoleCert.FE_lip (H : HoleCert) {a b : C} (ha : R.Le (n1 (a + -H.c)) (R.ofQ H.r)) (hb : R.Le (n1 (b + -H.c)) (R.ofQ H.r)) :
    R.Le (n1 (H.FE a + -H.FE b)) (R.ofQ (qn (2 * (1 * 2)) * H.β) * n1 (a + -b)) := by
  have ha4 := R.le_trans ha (R.ofQ_le H.hr48)
  have hb4 := R.le_trans hb (R.ofQ_le H.hr48)
  have eA := F_eq_S H.FE_der.2 H.FE_resp H.FE'_resp H.FE_bd H.FE'_bd H.FE_uc H.FE_small ha4
  have eB := F_eq_S H.FE_der.2 H.FE_resp H.FE'_resp H.FE_bd H.FE'_bd H.FE_uc H.FE_small hb4
  have hM : Q.Le 0 (qn (11 + 1)) := Q.ofNat_nonneg _
  have hC : Q.Le 0 (qn (2 * (1 * 2))) := Q.ofNat_nonneg _
  have hr : Q.Le 0 H.r := H.hr0
  refine R.le_of_le_add_small (c := 4) fun k => ?_
  have pA := psumRho_spec (Q.invSucc_nonneg 11) (tcoef_rho H.FE_uc H.FE_small) (hu4 ha4) k _ (Nat.le_refl _)
  have pB := psumRho_spec (Q.invSucc_nonneg 11) (tcoef_rho H.FE_uc H.FE_small) (hu4 hb4) k _ (Nat.le_refl _)
  have l := psumN_lip hM hC hr (tcoef_bound H.FE_uc H.FE_small) ha hb (radμ (2 * (1 * 2)) 1 k)
  have hS := tS_le hM hr H.hα H.hβ H.hc1 H.hc2 (radμ (2 * (1 * 2)) 1 k)
  have l' : R.Le (n1 (psumN (tcoef H.FE_uc H.FE_small) (a + -H.c) (radμ (2 * (1 * 2)) 1 k) +
      -psumN (tcoef H.FE_uc H.FE_small) (b + -H.c) (radμ (2 * (1 * 2)) 1 k))) (R.ofQ (qn (2 * (1 * 2)) * H.β) * n1 (a + -b)) :=
    R.le_trans l (R.le_trans (R.mul_le_mul_right_r (R.ofQ_le (Q.mul_le_mul_left' hC hS)) (n1_nonneg _))
      (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg hC H.hβ)) (R.le_of_eqv (n1_respects (subxy_alg _ _ _)))))
  refine R.le_of_eqv_of_le (n1_respects (add_respects eA (neg_respects eB))) (R.le_of_eqv_of_le
    (n1_respects (sdiff_alg _ _ _ _)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans
      (n1_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) pA) l')) pB) (R.le_of_eqv ?_))))
  exact RE.eqv [n1 (a + -b)] (e1 := .add (.add (.const (invSucc k + invSucc k))
      (.mul (.const (qn (2 * (1 * 2)) * H.β)) (.var 0))) (.const (invSucc k + invSucc k)))
    (e2 := .add (.mul (.const (qn (2 * (1 * 2)) * H.β)) (.var 0)) (.const (qn 4 * invSucc k)))
    fun v => by show Q.Eqv (((invSucc k + invSucc k) + ((qn (2 * (1 * 2)) * H.β) * (v 0))) + (invSucc k + invSucc k)) (((qn (2 * (1 * 2)) * H.β) * (v 0)) + (qn 4 * invSucc k)); generalize v 0 = v0; pring

/-! ## Injectivity on the hole -/

theorem fediff_alg (K Xa Xb Ga Gb : C) :
    Eqv (K * (Xa + cm1 * Ga) + -(K * (Xb + cm1 * Gb))) (K * ((Xa + -Xb) + -(Ga + -Gb))) :=
  ⟨RE.eqvQ [(K).re, (K).im, (Xa).re, (Xa).im, (Xb).re, (Xb).im, (Ga).re, (Ga).im, (Gb).re, (Gb).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 2) (.add (.mul (.neg (.const 1)) (.var 6)) (.neg (.mul (.neg (.const 0)) (.var 7)))))) (.neg (.mul (.var 1) (.add (.var 3) (.add (.mul (.neg (.const 1)) (.var 7)) (.mul (.neg (.const 0)) (.var 6))))))) (.neg (.add (.mul (.var 0) (.add (.var 4) (.add (.mul (.neg (.const 1)) (.var 8)) (.neg (.mul (.neg (.const 0)) (.var 9)))))) (.neg (.mul (.var 1) (.add (.var 5) (.add (.mul (.neg (.const 1)) (.var 9)) (.mul (.neg (.const 0)) (.var 8))))))))))
      (e2 := (.add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.var 6) (.neg (.var 8)))))) (.neg (.mul (.var 1) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.var 7) (.neg (.var 9)))))))))
      (by decide +kernel),
    RE.eqvQ [(K).re, (K).im, (Xa).re, (Xa).im, (Xb).re, (Xb).im, (Ga).re, (Ga).im, (Gb).re, (Gb).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 3) (.add (.mul (.neg (.const 1)) (.var 7)) (.mul (.neg (.const 0)) (.var 6))))) (.mul (.var 1) (.add (.var 2) (.add (.mul (.neg (.const 1)) (.var 6)) (.neg (.mul (.neg (.const 0)) (.var 7))))))) (.neg (.add (.mul (.var 0) (.add (.var 5) (.add (.mul (.neg (.const 1)) (.var 9)) (.mul (.neg (.const 0)) (.var 8))))) (.mul (.var 1) (.add (.var 4) (.add (.mul (.neg (.const 1)) (.var 8)) (.neg (.mul (.neg (.const 0)) (.var 9))))))))))
      (e2 := (.add (.mul (.var 0) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.var 7) (.neg (.var 9)))))) (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.var 6) (.neg (.var 8))))))))
      (by decide +kernel)⟩

theorem kg_alg (K Xa Xb Ga Gb : C) :
    Eqv (K * (Ga + -Gb)) (K * (Xa + -Xb) + -(K * ((Xa + -Xb) + -(Ga + -Gb)))) :=
  ⟨RE.eqvQ [(K).re, (K).im, (Xa).re, (Xa).im, (Xb).re, (Xb).im, (Ga).re, (Ga).im, (Gb).re, (Gb).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 6) (.neg (.var 8)))) (.neg (.mul (.var 1) (.add (.var 7) (.neg (.var 9)))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))) (.neg (.add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.var 6) (.neg (.var 8)))))) (.neg (.mul (.var 1) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.var 7) (.neg (.var 9)))))))))))
      (by decide +kernel),
    RE.eqvQ [(K).re, (K).im, (Xa).re, (Xa).im, (Xb).re, (Xb).im, (Ga).re, (Ga).im, (Gb).re, (Gb).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 7) (.neg (.var 9)))) (.mul (.var 1) (.add (.var 6) (.neg (.var 8))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))) (.neg (.add (.mul (.var 0) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.var 7) (.neg (.var 9)))))) (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.var 6) (.neg (.var 8))))))))))
      (by decide +kernel)⟩

theorem HoleCert.normK (H : HoleCert) (z : C) : R.Eqv (n1 (ofR (R.ofQ (qn H.K)) * z)) (R.ofQ (qn H.K) * n1 z) :=
  R.eqv_trans (n1_ofR_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _))) (R.eqv_refl _))


/-- **`‖a − b‖ ≤ K ‖ξ(2a) − ξ(2b)‖`** on the hole, for real or imaginary `a − b`. -/
theorem xh_re2 (v0 k l m : Q) :
    Q.Eqv ((k * l + -(m)) * (v0)) (((k) * ((l) * (v0))) + (-((m) * (v0)))) := by pring

theorem xh_re3 (v0 v1 k m : Q) :
    Q.Eqv ((((k) * (v1)) + ((m) * (v0))) + (-((m) * (v0)))) ((k) * (v1)) := by pring

theorem HoleCert.hole_inj (H : HoleCert) {a b : C} (ha : R.Le (n1 (a + -H.c)) (R.ofQ H.r)) (hb : R.Le (n1 (b + -H.c)) (R.ofQ H.r))
    (hd : ∀ z, R.Eqv (n1 ((a + -b) * z)) (n1 (a + -b) * n1 z)) :
    R.Le (n1 (a + -b)) (R.ofQ (qn H.K) * n1 (Xi a + -Xi b)) := by
  have hr : Q.Le 0 H.r := H.hr0
  have exy := subxy_alg a b H.c
  have hd' : ∀ z, R.Eqv (n1 (((a + -H.c) + -(b + -H.c)) * z)) (n1 ((a + -H.c) + -(b + -H.c)) * n1 z) := fun z =>
    R.eqv_trans (n1_respects (mul_respects exy (eqv_refl z))) (R.eqv_trans (hd z)
      (R.mul_respects (n1_respects (eqv_symm exy)) (R.eqv_refl _)))
  have lo := R.le_of_le_of_eqv (lowdiff hr ha hb hd' H.Qs) (n1_respects (add_respects (evalP_peval _ _)
    (neg_respects (evalP_peval _ _))))
  have lo' : R.Le (R.ofQ (lowL H.r H.Qs) * n1 (a + -b)) (n1 (peval H.PL (a + -H.c) + -peval H.PL (b + -H.c))) :=
    R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (n1_respects (eqv_symm exy))) lo
  have up : R.Le (n1 (ofR (R.ofQ (qn H.K)) * (peval H.PL (a + -H.c) + -peval H.PL (b + -H.c))))
      (R.ofQ (qn H.K) * n1 (Xi a + -Xi b) + R.ofQ (qn (2 * (1 * 2)) * H.β) * n1 (a + -b)) :=
    R.le_of_eqv_of_le (n1_respects (kg_alg _ (Xi a) (Xi b) _ _)) (R.le_trans (n1_add_le _ _) (R.add_le_add
      (R.le_of_eqv (H.normK _)) (R.le_of_eqv_of_le (R.eqv_trans (n1_neg _) (n1_respects (eqv_symm
        (fediff_alg _ _ _ _ _)))) (H.FE_lip ha hb))))
  have k1 : R.Le (R.ofQ (qn H.K) * (R.ofQ (lowL H.r H.Qs) * n1 (a + -b)))
      (R.ofQ (qn H.K) * n1 (Xi a + -Xi b) + R.ofQ (qn (2 * (1 * 2)) * H.β) * n1 (a + -b)) :=
    R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) lo') (R.le_of_eqv_of_le (R.eqv_symm (H.normK _)) up)
  have k2 : R.Le (R.ofQ 1 * n1 (a + -b)) (R.ofQ (qn H.K * lowL H.r H.Qs + -(qn (2 * (1 * 2)) * H.β)) * n1 (a + -b)) :=
    R.mul_le_mul_right_r (R.ofQ_le H.hcI) (n1_nonneg _)
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [n1 (a + -b)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
    (by decide +kernel))) (R.le_trans k2 (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add k1
      (R.le_refl (-(R.ofQ (qn (2 * (1 * 2)) * H.β) * n1 (a + -b))))) (R.le_of_eqv ?_))))
  · exact RE.eqv [n1 (a + -b)] (e1 := .mul (.const (qn H.K * lowL H.r H.Qs + -(qn (2 * (1 * 2)) * H.β))) (.var 0))
      (e2 := .add (.mul (.const (qn H.K)) (.mul (.const (lowL H.r H.Qs)) (.var 0)))
        (.neg (.mul (.const (qn (2 * (1 * 2)) * H.β)) (.var 0)))) fun v => xh_re2 (v 0) (qn H.K) (lowL H.r H.Qs) (qn (2 * (1 * 2)) * H.β)
  · exact RE.eqv [n1 (a + -b), n1 (Xi a + -Xi b)]
      (e1 := .add (.add (.mul (.const (qn H.K)) (.var 1)) (.mul (.const (qn (2 * (1 * 2)) * H.β)) (.var 0)))
        (.neg (.mul (.const (qn (2 * (1 * 2)) * H.β)) (.var 0))))
      (e2 := .mul (.const (qn H.K)) (.var 1)) fun v => xh_re3 (v 0) (v 1) (qn H.K) (qn (2 * (1 * 2)) * H.β)

/-! ## Injectivity gives zeros on the line -/

/-- **`ξ` is injective on `‖w − c‖ ≤ r`** for real or imaginary differences, with constant `K`. -/
def XiInj (c : C) (r : Q) (K : Nat) : Prop :=
  ∀ a b : C, R.Le (n1 (a + -c)) (R.ofQ r) → R.Le (n1 (b + -c)) (R.ofQ r) →
    (∀ z, R.Eqv (n1 ((a + -b) * z)) (n1 (a + -b) * n1 z)) →
    R.Le (n1 (a + -b)) (R.ofQ (qn K) * n1 (Xi a + -Xi b))

/-- **A certificate gives injectivity.** -/
theorem HoleCert.inj (H : HoleCert) : XiInj H.c H.r H.K := fun _ _ ha hb hd => H.hole_inj ha hb hd

theorem XiInj.mono {c : C} {r r' : Q} {K : Nat} (h : XiInj c r K) (hr : Q.Le r' r) : XiInj c r' K :=
  fun a b ha hb hd => h a b (R.le_trans ha (R.ofQ_le hr)) (R.le_trans hb (R.ofQ_le hr)) hd

/-- Two zeros in an injectivity disc, a real or imaginary distance apart, coincide. -/
theorem xh_re4  (K : Nat) :
    Q.Eqv ((qn K) * (0)) (0) := by pring

theorem inj_eq {c : C} {r : Q} {K : Nat} (hI : XiInj c r K) {a b : C} (ha : R.Le (n1 (a + -c)) (R.ofQ r))
    (hb : R.Le (n1 (b + -c)) (R.ofQ r)) (hd : ∀ z, R.Eqv (n1 ((a + -b) * z)) (n1 (a + -b) * n1 z))
    (hza : Eqv (Xi a) (ofR (R.ofQ 0))) (hzb : Eqv (Xi b) (ofR (R.ofQ 0))) : Eqv a b :=
  eqv_of_n1_sub (R.le_trans (hI a b ha hb hd) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (n1_zero_eqv (eqv_trans (add_respects hza (neg_respects hzb)) (sub_self_zero _)))) (RE.eqv []
      (e1 := .mul (.const (qn K)) (.const 0)) (e2 := .const 0) fun v => xh_re4 K))))

theorem refl_gen (w c : C) (hc : R.Eqv c.re (R.ofQ (invSucc 3))) : Eqv ((hf + -conj w) + -c) (-conj (w + -c)) :=
  ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hc)) (R.eqv_trans (RE.eqvQ [w.re]
      (e1 := .add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.const (invSucc 3))))
      (e2 := .neg (.add (.var 0) (.neg (.const (invSucc 3))))) (by decide +kernel))
      (R.neg_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hc))))),
   RE.eqvQ [w.im, c.im] (e1 := .add (.add (.const 0) (.neg (.neg (.var 0)))) (.neg (.var 1)))
      (e2 := .neg (.neg (.add (.var 0) (.neg (.var 1))))) (by decide +kernel)⟩

theorem rdiff_alg (w : C) : Eqv (w + -(hf + -conj w)) (ofR (w.re + w.re + -R.ofQ (invSucc 1))) :=
  ⟨RE.eqvQ [(w).re, (w).im]
      (e1 := (.add (.var 0) (.neg (.add (.const (invSucc 1)) (.neg (.var 0))))))
      (e2 := (.add (.add (.var 0) (.var 0)) (.neg (.const (invSucc 1)))))
      (by decide +kernel),
    RE.eqvQ [(w).re, (w).im]
      (e1 := (.add (.var 1) (.neg (.add (.const 0) (.neg (.neg (.var 1)))))))
      (e2 := (.const 0))
      (by decide +kernel)⟩

/-- The mirror image `1/2 − w̄` of a zero is a zero. -/
theorem xi_mirror_zero {w : C} (hz : Eqv (Xi w) (ofR (R.ofQ 0))) : Eqv (Xi (hf + -conj w)) (ofR (R.ofQ 0)) :=
  eqv_trans (Xi_symm (conj w)) (eqv_trans (eqv_symm (cj_Xi w)) (eqv_trans (conj_resp hz)
    ⟨R.eqv_refl _, RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel)⟩))

/-- **A zero in an injectivity disc centred on the line is on the line**: `Re w = 1/4` (`Re s = 1/2`). -/
theorem inj_line {c : C} {r : Q} {K : Nat} (hI : XiInj c r K) (hc : R.Eqv c.re (R.ofQ (invSucc 3))) {w : C}
    (hw : R.Le (n1 (w + -c)) (R.ofQ r)) (hz : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) := by
  have hw' : R.Le (n1 ((hf + -conj w) + -c)) (R.ofQ r) :=
    R.le_of_eqv_of_le (R.eqv_trans (n1_respects (refl_gen w c hc)) (R.eqv_trans (n1_neg _) (norm_conj _))) hw
  have ed := rdiff_alg w
  have e := inj_eq hI hw hw' (hd_of_im0 ed.2) hz (xi_mirror_zero hz)
  have hD : R.Eqv (w.re + w.re + -R.ofQ (invSucc 1)) (R.ofQ 0) :=
    R.eqv_trans (R.eqv_symm ed.1) (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _)).1
  refine R.eqv_trans (RE.eqvQ [w.re] (e1 := .var 0)
    (e2 := .add (.mul (.const (invSucc 1)) (.add (.add (.var 0) (.var 0)) (.neg (.const (invSucc 1)))))
      (.const (invSucc 3))) (by decide +kernel)) (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) hD)
        (R.eqv_refl _)) (RE.eqvQ [] (e1 := .add (.mul (.const (invSucc 1)) (.const 0)) (.const (invSucc 3)))
          (e2 := .const (invSucc 3)) (by decide +kernel)))

/-- **Two zeros in an injectivity disc centred on the line coincide.** -/
theorem inj_unique {c : C} {r : Q} {K : Nat} (hI : XiInj c r K) (hc : R.Eqv c.re (R.ofQ (invSucc 3))) {a b : C}
    (ha : R.Le (n1 (a + -c)) (R.ofQ r)) (hb : R.Le (n1 (b + -c)) (R.ofQ r))
    (hza : Eqv (Xi a) (ofR (R.ofQ 0))) (hzb : Eqv (Xi b) (ofR (R.ofQ 0))) : Eqv a b := by
  have h1 := inj_line hI hc ha hza
  have h2 := inj_line hI hc hb hzb
  have hre : R.Eqv (a + -b).re (R.ofQ 0) :=
    R.eqv_trans (R.add_respects h1 (R.neg_respects h2)) (RE.eqvQ [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) (by decide +kernel))
  exact inj_eq hI ha hb (hd_of_re0 hre) hza hzb

/-! ## The zero is simple -/

theorem splG_alg (A B : C) : Eqv A (B + (A + -B)) :=
  ⟨RE.eqvQ [(A).re, (A).im, (B).re, (B).im]
      (e1 := (.var 0))
      (e2 := (.add (.var 2) (.add (.var 0) (.neg (.var 2)))))
      (by decide +kernel),
    RE.eqvQ [(A).re, (A).im, (B).re, (B).im]
      (e1 := (.var 1))
      (e2 := (.add (.var 3) (.add (.var 1) (.neg (.var 3)))))
      (by decide +kernel)⟩

theorem mqK_half (K : Nat) : Q.Le (qn K * invSucc (2 * K)) (invSucc 1) := by
  exact Q.le_trans (Q.ofNat_mul_invSucc_le (S := K) (p := 2 * K) (m := 1) (Nat.le_succ_of_le (Nat.le_of_eq (by nring)))) (Q.le_refl _)

/-- **The zero is simple**: if `ρ` is a zero with `‖ρ − c‖ + 1/(j+1) ≤ r` in an injectivity disc, then
`K‖ξ′(ρ)‖ ≥ 1/2` (with `ξ′` the derivative in `w = s/2`). -/
theorem inj_simple {c : C} {r : Q} {K : Nat} (hI : XiInj c r K) {ρ : C} {r1 : Q}
    (hρ : R.Le (n1 (ρ + -c)) (R.ofQ r1)) (hz : Eqv (Xi ρ) (ofR (R.ofQ 0))) {S : Nat} (hB : Ball S ρ) {j : Nat}
    (hj : Q.Le (r1 + invSucc j) r) : R.Le (R.ofQ (invSucc 1)) (R.ofQ (qn K) * n1 (Xid ρ)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = (Xi_hasDeriv (S + 1)).1 (2 * K) + j := ⟨_, rfl⟩
  have ht1 : Q.Le (invSucc n) (invSucc ((Xi_hasDeriv (S + 1)).1 (2 * K))) := Q.invSucc_anti (hn ▸ Nat.le_add_right _ _)
  have htj : Q.Le (invSucc n) (invSucc j) := Q.invSucc_anti (hn ▸ Nat.le_add_left _ _)
  have hh : R.Eqv (n1 (ofR (R.ofQ (invSucc n)))) (R.ofQ (invSucc n)) :=
    R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg n)))
  have hh1 : R.Le (n1 (ofR (R.ofQ (invSucc n)))) (R.ofQ (qn 1)) :=
    R.le_trans (R.le_of_eqv hh) (R.ofQ_le (Q.le_trans (Q.invSucc_anti (Nat.zero_le n)) (by decide)))
  have hB0 : Ball (S + 1) ρ :=
    ball_of_near hB (R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero ρ))) (R.ofQ_le (by decide)))
  have hB1 : Ball (S + 1) (ρ + ofR (R.ofQ (invSucc n))) :=
    ball_of_near hB (R.le_of_eqv_of_le (n1_respects (zh_sub ρ _)) hh1)
  have hder := (Xi_hasDeriv (S + 1)).2 (2 * K) ρ (ofR (R.ofQ (invSucc n))) hB0 hB1
    (R.le_trans (R.le_of_eqv hh) (R.ofQ_le ht1))
  have ha : R.Le (n1 ((ρ + ofR (R.ofQ (invSucc n))) + -c)) (R.ofQ r) :=
    R.le_of_eqv_of_le (n1_respects (zsh_alg ρ _ c)) (R.le_trans (normAddB hρ (R.le_trans (R.le_of_eqv hh)
      (R.ofQ_le htj))) (R.ofQ_le hj))
  have hb : R.Le (n1 (ρ + -c)) (R.ofQ r) :=
    R.le_trans hρ (R.ofQ_le (Q.le_trans (Q.le_trans (Q.le_of_eqv (show Q.Eqv r1 (r1 + 0) by pring))
      (Q.add_le_add (Q.le_refl _) (Q.invSucc_nonneg j))) hj))
  have hd := hd_of_im0 (d := (ρ + ofR (R.ofQ (invSucc n))) + -ρ) (RE.eqvQ [ρ.im]
    (e1 := .add (.add (.var 0) (.const 0)) (.neg (.var 0))) (e2 := .const 0) (by decide +kernel))
  have inj := hI _ _ ha hb hd
  have e1 : R.Eqv (n1 ((ρ + ofR (R.ofQ (invSucc n))) + -ρ)) (R.ofQ (invSucc n)) :=
    R.eqv_trans (n1_respects (zh_sub ρ _)) hh
  have up : R.Le (n1 (Xi (ρ + ofR (R.ofQ (invSucc n))) + -Xi ρ))
      (n1 (Xid ρ) * R.ofQ (invSucc n) + R.ofQ (invSucc (2 * K)) * R.ofQ (invSucc n)) :=
    R.le_of_eqv_of_le (n1_respects (splG_alg _ (Xid ρ * ofR (R.ofQ (invSucc n))))) (R.le_trans (n1_add_le _ _)
      (R.add_le_add (R.le_of_eqv (R.eqv_trans (n1_respects (mul_comm _ _)) (R.eqv_trans (n1_ofR_mul_eqv _ _)
        (R.eqv_trans (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg n))) (R.eqv_refl _)) (R.mul_comm _ _)))))
        (R.le_trans hder (R.le_of_eqv (R.mul_respects (R.eqv_refl _) hh)))))
  have main := R.le_trans (R.le_of_eqv (R.eqv_symm e1)) (R.le_trans inj (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) up))
  have m2 : R.Le (R.ofQ (invSucc n)) (R.ofQ (qn K) * n1 (Xid ρ) * R.ofQ (invSucc n) +
      R.ofQ (invSucc 1) * R.ofQ (invSucc n)) :=
    R.le_trans main (R.le_trans (R.le_of_eqv (RE.eqv [n1 (Xid ρ)]
      (e1 := .mul (.const (qn K)) (.add (.mul (.var 0) (.const (invSucc n))) (.mul (.const (invSucc (2 * K))) (.const (invSucc n)))))
      (e2 := .add (.mul (.mul (.const (qn K)) (.var 0)) (.const (invSucc n))) (.mul (.const (qn K * invSucc (2 * K))) (.const (invSucc n))))
      fun v => by show Q.Eqv ((qn K) * (((v 0) * (invSucc n)) + ((invSucc (2 * K)) * (invSucc n)))) ((((qn K) * (v 0)) * (invSucc n)) + ((qn K * invSucc (2 * K)) * (invSucc n))); generalize v 0 = v0; pring)) (R.add_le_add (R.le_refl _) (R.mul_le_mul_right_r (R.ofQ_le (mqK_half K))
        (R.ofQ_le (Q.invSucc_nonneg n)))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1))
    (e2 := .mul (.const (qn (n + 1))) (.add (.const (invSucc n)) (.neg (.mul (.const (invSucc 1)) (.const (invSucc n))))))
      fun v => by show Q.Eqv (invSucc 1) ((qn (n + 1)) * ((invSucc n) + (-((invSucc 1) * (invSucc n))))); pring)) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.add_le_add m2 (R.le_refl _)))
        (R.le_of_eqv (RE.eqv [n1 (Xid ρ)]
          (e1 := .mul (.const (qn (n + 1))) (.add (.add (.mul (.mul (.const (qn K)) (.var 0)) (.const (invSucc n)))
            (.mul (.const (invSucc 1)) (.const (invSucc n)))) (.neg (.mul (.const (invSucc 1)) (.const (invSucc n))))))
          (e2 := .mul (.const (qn K)) (.var 0)) fun v => by show Q.Eqv ((qn (n + 1)) * (((((qn K) * (v 0)) * (invSucc n)) + ((invSucc 1) * (invSucc n))) + (-((invSucc 1) * (invSucc n))))) ((qn K) * (v 0)); generalize v 0 = v0; pring)))

end C

end TDLean.PureReal
