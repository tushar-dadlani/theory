/-
  TDLean.Constructive.CxGWLin -- **W923: the explicit formula is linear in the weight**
  (move 10, family certificates).

  For admissible weights `A`, `B` (`Cx.AdmW`, W909) and complex coefficients `a`, `b`:

  * **`Cx.AdmW.lin2 a b A B`**: the admissible weight `a·A.H + b·B.H` (entire, even, strip decay with
    `CH = cxM a·A.CH + cxM b·B.CH`); `Cx.adW_lin2`: its weight in `w` is `a·adW A + b·adW B` (definitionally);
  * `Cx.lint_lin`, `Cx.lint_linX`: line integrals are linear (any data, via `Cx.LInt_congr`);
  * `Cx.gwPole_lin`, `Cx.gwInt0_lin`, `Cx.gwLogPi_lin`, `Cx.gwPsi_lin`, `Cx.gwLam_lin` and
    **`Cx.gWArith_lin`**: `gWArith (lin2 a b A B) ≈ a·gWArith A + b·gWArith B`; the real form
    **`Cx.gWArith_lin_re`** (`gWArith A ≈ x`, `gWArith B ≈ y` ⇒ `gWArith (lin2 a b A B) ≈ a x + b y` for real `a, b`);
  * **`Cx.sumW_lin2`**: the zero side is linear too (`Σ adW (lin2 a b A B)(zᵢ) = a Σ adW A (zᵢ) + b Σ adW B (zᵢ)`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGWLim
import TDLean.Constructive.CxPsiLink
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Linear combinations of admissible weights -/

theorem lin2_bd (a b : Cx) {u v : Cx} {Y : R} (hY : R.Le (R.ofQ 0) Y) {CA CB : Nat}
    (hu : R.Le (norm u * Y) (R.ofQ (mq CA))) (hv : R.Le (norm v * Y) (R.ofQ (mq CB))) :
    R.Le (norm (a * u + b * v) * Y) (R.ofQ (mq (cxM a * CA + cxM b * CB))) := by
  have h1 : R.Le (norm (a * u + b * v)) (R.ofQ (mq (cxM a)) * norm u + R.ofQ (mq (cxM b)) * norm v) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add (norm_mul_le_of (norm_le_cxM a)) (norm_mul_le_of (norm_le_cxM b)))
  have ha : R.Le (R.ofQ 0) (R.ofQ (mq (cxM a))) := R.ofQ_le (ofInt_nonneg _)
  have hb : R.Le (R.ofQ 0) (R.ofQ (mq (cxM b))) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (R.mul_le_mul_nonneg h1 hY) ?_
  generalize norm u = U at hu
  generalize norm v = V at hv
  generalize cxM a = p at ha
  generalize cxM b = q at hb
  refine R.le_trans (R.le_of_eqv (RE.eqv [U, V, Y, R.ofQ (mq p), R.ofQ (mq q)]
    (e1 := .mul (.add (.mul (.var 3) (.var 0)) (.mul (.var 4) (.var 1))) (.var 2))
    (e2 := .add (.mul (.var 3) (.mul (.var 0) (.var 2))) (.mul (.var 4) (.mul (.var 1) (.var 2)))) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.mul_le_mul_left' ha hu) (R.mul_le_mul_left' hb hv)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq p)) (.const (mq CA))) (.mul (.const (mq q)) (.const (mq CB))))
    (e2 := .const (mq (p * CA + q * CB))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem lin2_Y (z : Cx) : R.Le (R.ofQ 0) ((R.ofQ 1 + z.re * z.re) * (R.ofQ 1 + z.re * z.re)) :=
  R.mul_nonneg (sp_x2_nn z) (sp_x2_nn z)

/-- **The admissible weight `a·A.H + b·B.H`.** -/
def AdmW.lin2 (a b : Cx) (A B : AdmW) : AdmW where
  H z := a * A.H z + b * B.H z
  H' z := (ofR (R.ofQ 0) * A.H z + a * A.H' z) + (ofR (R.ofQ 0) * B.H z + b * B.H' z)
  ent := ((Ent.cst a (norm_le_cxM a)).mul A.ent).add ((Ent.cst b (norm_le_cxM b)).mul B.ent)
  even z := add_respects (mul_respects (eqv_refl _) (A.even z)) (mul_respects (eqv_refl _) (B.even z))
  CH := cxM a * A.CH + cxM b * B.CH
  dec z hz := lin2_bd a b (lin2_Y z) (A.dec z hz) (B.dec z hz)

theorem adW_lin2 (a b : Cx) (A B : AdmW) (w : Cx) :
    Eqv (adW (AdmW.lin2 a b A B) w) (a * adW A w + b * adW B w) := eqv_refl _

/-! ## Linearity of line integrals -/

theorem lint_lin (a b : Cx) {f g : R → Cx} {ω1 ω2 ω3 : Nat → Nat → Nat} {K1 K2 K3 : Nat}
    (hU1 : LocUC f ω1) (hD1 : TDecay f K1) (hU2 : LocUC g ω2) (hD2 : TDecay g K2)
    (hU3 : LocUC (fun u => a * f u + b * g u) ω3) (hD3 : TDecay (fun u => a * f u + b * g u) K3) :
    Eqv (LInt (fun u => a * f u + b * g u) hU3 hD3) (a * LInt f hU1 hD1 + b * LInt g hU2 hD2) :=
  eqv_trans (LInt_add' (locuc_cmul a hU1) (tdecay_cmul' a hD1) (locuc_cmul b hU2) (tdecay_cmul' b hD2) hU3 hD3)
    (add_respects (LInt_cmul a hU1 hD1 _ _) (LInt_cmul b hU2 hD2 _ _))

theorem linX_alg (a b f g x : Cx) : Eqv ((a * f + b * g) * x) (a * (f * x) + b * (g * x)) :=
  CE.eqv [a, b, f, g, x] (e1 := .mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 4))
    (e2 := .add (.mul (.var 0) (.mul (.var 2) (.var 4))) (.mul (.var 1) (.mul (.var 3) (.var 4))))
    (fun v => by cering) (fun v => by cering)

theorem lint_linX (a b : Cx) {f g X : R → Cx} {ω1 ω2 ω3 : Nat → Nat → Nat} {K1 K2 K3 : Nat}
    (hU1 : LocUC (fun u => f u * X u) ω1) (hD1 : TDecay (fun u => f u * X u) K1)
    (hU2 : LocUC (fun u => g u * X u) ω2) (hD2 : TDecay (fun u => g u * X u) K2)
    (hU3 : LocUC (fun u => (a * f u + b * g u) * X u) ω3) (hD3 : TDecay (fun u => (a * f u + b * g u) * X u) K3) :
    Eqv (LInt (fun u => (a * f u + b * g u) * X u) hU3 hD3)
      (a * LInt (fun u => f u * X u) hU1 hD1 + b * LInt (fun u => g u * X u) hU2 hD2) :=
  eqv_trans (LInt_congr hU3 hD3 (locuc_add (locuc_cmul a hU1) (locuc_cmul b hU2))
      (tdecay_add' (tdecay_cmul' a hD1) (tdecay_cmul' b hD2)) fun u => linX_alg a b (f u) (g u) (X u))
    (lint_lin a b hU1 hD1 hU2 hD2 _ _)

/-! ## Linearity of the arithmetic side -/

theorem gwPole_lin (a b : Cx) (A B : AdmW) :
    Eqv (gwPole (AdmW.lin2 a b A B)) (a * gwPole A + b * gwPole B) :=
  lint_linX a b (f := fun t => adW A (rE t)) (g := fun t => adW B (rE t)) (X := polE)
    (gpol_loc A).2 (gpol_dec A) (gpol_loc B).2 (gpol_dec B) (gpol_loc (AdmW.lin2 a b A B)).2 (gpol_dec (AdmW.lin2 a b A B))

theorem gwPsi_lin (a b : Cx) (A B : AdmW) :
    Eqv (gwPsi (AdmW.lin2 a b A B)) (a * gwPsi A + b * gwPsi B) :=
  lint_linX a b (f := fun t => adW A (rE t)) (g := fun t => adW B (rE t)) (X := psiRE)
    (gpsiW_loc A).2 (gpsiW_dec A).2 (gpsiW_loc B).2 (gpsiW_dec B).2 (gpsiW_loc (AdmW.lin2 a b A B)).2
    (gpsiW_dec (AdmW.lin2 a b A B)).2

theorem gwLam_lin (a b : Cx) (A B : AdmW) :
    Eqv (gwLam (AdmW.lin2 a b A B)) (a * gwLam A + b * gwLam B) :=
  lint_linX a b (f := fun t => adW A (rE t)) (g := fun t => adW B (rE t)) (X := lamE)
    (glam_loc A).2 (glam_dec A) (glam_loc B).2 (glam_dec B) (glam_loc (AdmW.lin2 a b A B)).2 (glam_dec (AdmW.lin2 a b A B))

theorem gwInt0_lin (a b : Cx) (A B : AdmW) :
    Eqv (gwInt0 (AdmW.lin2 a b A B)) (a * gwInt0 A + b * gwInt0 B) :=
  lint_lin a b (f := fun t => adW A (rE t)) (g := fun t => adW B (rE t))
    (gw0_loc A).2 (gw0_dec A) (gw0_loc B).2 (gw0_dec B) (gw0_loc (AdmW.lin2 a b A B)).2 (gw0_dec (AdmW.lin2 a b A B))

theorem lin_cmul_alg (c a b P Q : Cx) : Eqv (c * (a * P + b * Q)) (a * (c * P) + b * (c * Q)) :=
  CE.eqv [c, a, b, P, Q] (e1 := .mul (.var 0) (.add (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 4))))
    (e2 := .add (.mul (.var 1) (.mul (.var 0) (.var 3))) (.mul (.var 2) (.mul (.var 0) (.var 4))))
    (fun v => by cering) (fun v => by cering)

theorem lin_neg_alg (a b P Q : Cx) : Eqv (-(a * P + b * Q)) (a * (-P) + b * (-Q)) :=
  CE.eqv [a, b, P, Q] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
    (e2 := .add (.mul (.var 0) (.neg (.var 2))) (.mul (.var 1) (.neg (.var 3))))
    (fun v => by cering) (fun v => by cering)

theorem lin_add_alg (a b P Q P' Q' : Cx) : Eqv ((a * P + b * Q) + (a * P' + b * Q')) (a * (P + P') + b * (Q + Q')) :=
  CE.eqv [a, b, P, Q, P', Q'] (e1 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
      (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))))
    (e2 := .add (.mul (.var 0) (.add (.var 2) (.var 4))) (.mul (.var 1) (.add (.var 3) (.var 5))))
    (fun v => by cering) (fun v => by cering)

theorem gwLogPi_lin (a b : Cx) (A B : AdmW) :
    Eqv (gwLogPi (AdmW.lin2 a b A B)) (a * gwLogPi A + b * gwLogPi B) :=
  eqv_trans (neg_respects (eqv_trans (mul_respects (eqv_refl _) (gwInt0_lin a b A B)) (lin_cmul_alg _ _ _ _ _)))
    (lin_neg_alg _ _ _ _)

/-- **The arithmetic side is linear in the weight.** -/
theorem gWArith_lin (a b : Cx) (A B : AdmW) :
    Eqv (gWArith (AdmW.lin2 a b A B)) (a * gWArith A + b * gWArith B) := by
  show Eqv (gwPole (AdmW.lin2 a b A B) + gwLogPi (AdmW.lin2 a b A B) + gwPsi (AdmW.lin2 a b A B) +
    -(ofR (R.ofQ 2) * gwLam (AdmW.lin2 a b A B)))
    (a * (gwPole A + gwLogPi A + gwPsi A + -(ofR (R.ofQ 2) * gwLam A)) +
      b * (gwPole B + gwLogPi B + gwPsi B + -(ofR (R.ofQ 2) * gwLam B)))
  have hL : Eqv (-(ofR (R.ofQ 2) * gwLam (AdmW.lin2 a b A B)))
      (a * (-(ofR (R.ofQ 2) * gwLam A)) + b * (-(ofR (R.ofQ 2) * gwLam B))) :=
    eqv_trans (neg_respects (eqv_trans (mul_respects (eqv_refl _) (gwLam_lin a b A B)) (lin_cmul_alg _ _ _ _ _)))
      (lin_neg_alg _ _ _ _)
  exact eqv_trans (add_respects (add_respects (eqv_trans (add_respects (gwPole_lin a b A B) (gwLogPi_lin a b A B))
    (lin_add_alg _ _ _ _ _ _)) (gwPsi_lin a b A B)) hL)
    (eqv_trans (add_respects (lin_add_alg _ _ _ _ _ _) (eqv_refl _)) (lin_add_alg _ _ _ _ _ _))

theorem lin_re_alg (a b x y : R) : Eqv (ofR a * ofR x + ofR b * ofR y) (ofR (a * x + b * y)) :=
  ⟨RE.eqv [a, b, x, y] (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.const 0) (.const 0))))
      (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.const 0) (.const 0)))))
      (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) fun v => by qrc,
   RE.eqv [a, b, x, y] (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 2)))
      (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 3))))
      (e2 := .const 0) fun v => by qrc⟩

/-- **The real form**: if `gWArith A ≈ x` and `gWArith B ≈ y` (real), then `gWArith (lin2 a b A B) ≈ a x + b y`. -/
theorem gWArith_lin_re (a b x y : R) (A B : AdmW) (hA : Eqv (gWArith A) (ofR x)) (hB : Eqv (gWArith B) (ofR y)) :
    Eqv (gWArith (AdmW.lin2 (ofR a) (ofR b) A B)) (ofR (a * x + b * y)) :=
  eqv_trans (gWArith_lin _ _ A B) (eqv_trans (add_respects (mul_respects (eqv_refl _) hA) (mul_respects (eqv_refl _) hB))
    (lin_re_alg a b x y))

/-! ## Linearity of the zero side -/

theorem lin_z_alg (a b u v U V : Cx) : Eqv ((a * u + b * v) + (a * U + b * V)) (a * (u + U) + b * (v + V)) :=
  lin_add_alg a b u v U V

theorem lin_zero_alg (a b : Cx) : Eqv (ofR (R.ofQ 0)) (a * ofR (R.ofQ 0) + b * ofR (R.ofQ 0)) :=
  CE.eqv [a, b] (e1 := .const 0) (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0)))
    (fun v => by cering) (fun v => by cering)

/-- **The zero side is linear in the weight.** -/
theorem sumW_lin2 (a b : Cx) (A B : AdmW) {r : Rct} {M : Nat} :
    ∀ (n : Nat) (zs : Nat → ZPt r M),
      Eqv (sumW (adW (AdmW.lin2 a b A B)) zs n) (a * sumW (adW A) zs n + b * sumW (adW B) zs n)
  | 0, _ => lin_zero_alg a b
  | n + 1, zs => eqv_trans (add_respects (eqv_refl _) (sumW_lin2 a b A B n (fun i => zs (i + 1))))
      (lin_z_alg _ _ _ _ _ _)

end Cx

end TDLean.Constructive
