/-
  TDLean.PureReal.CThetaCFE308 -- **H254: the theta functional equation as a holomorphic function, with no axioms at all** (the parts of `TDLean.Constructive.CxThetaCFE` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave301.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CIdentThm308
import TDLean.PureReal.CRSRot308



set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## The box and the clamp -/

/-- The box `|Re u| ≤ 1`, `|Im u| ≤ b`. -/
abbrev BoxS (b : Q) (u : C) : Prop := R.Le (R.abs u.re) (R.ofQ 1) ∧ R.Le (R.abs u.im) (R.ofQ b)

theorem BoxS_respects {b : Q} {u v : C} (h : Eqv u v) (hu : BoxS b u) : BoxS b v :=
  ⟨R.le_of_eqv_of_le (R.eqv_symm (R.abs_respects h.1)) hu.1, R.le_of_eqv_of_le (R.eqv_symm (R.abs_respects h.2)) hu.2⟩

theorem BoxS_neg {b : Q} {u : C} (hu : BoxS b u) : BoxS b (-u) :=
  ⟨R.le_of_eqv_of_le (R.abs_neg_eqv _) hu.1, R.le_of_eqv_of_le (R.abs_neg_eqv _) hu.2⟩

/-- `Re e^u ≥ 1/(Kk+1)` on the box (the certificate supplies it: `e^{−1} cos b ≥ 1/(Kk+1)`). -/
def BoxLow (b : Q) (Kk : Nat) : Prop := ∀ u : C, BoxS b u → R.Le (R.ofQ (invSucc Kk)) (cexp u).re

/-- The clamp into the box. -/
def clTh (b : Q) (z : C) : C := ⟨R.clampQ (-1) 1 z.re, R.clampQ (-b) b z.im⟩

theorem clTh_respects (b : Q) {z w : C} (h : Eqv z w) : Eqv (clTh b z) (clTh b w) :=
  ⟨R.clampQ_respects _ _ h.1, R.clampQ_respects _ _ h.2⟩

theorem negq' (q : Q) : R.Eqv (-(R.ofQ q)) (R.ofQ (-q)) :=
  RE.eqv [] (e1 := .neg (.const q)) (e2 := .const (-q)) fun v => Q.eqv_refl' _

theorem abs_clampS_le {c : Q} (hc : Q.Le 0 c) (x : R) : R.Le (R.abs (R.clampQ (-c) c x)) (R.ofQ c) := by
  have hcc : Q.Le (-c) c := Q.le_trans (Q.neg_le_neg' hc) (Q.le_of_eqv_of_le (show Q.Eqv 0 (-0) by pring) hc)
  exact R.abs_le_of_two (R.clampQ_lo (-c) c x) (R.clampQ_hi hcc x)

theorem clTh_box {b : Q} (hb : Q.Le 0 b) (z : C) : BoxS b (clTh b z) :=
  ⟨abs_clampS_le (by decide) _, abs_clampS_le hb _⟩

/-- On the box the clamp is the identity. -/
theorem clTh_on {b : Q} {z : C} (hz : BoxS b z) : Eqv (clTh b z) z := by
  have h1 : R.Le (R.ofQ (-1)) z.re :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (negq' 1))) (R.le_trans (R.neg_le_neg hz.1) (R.neg_abs_le_self' _))
  have h2 : R.Le (R.ofQ (-b)) z.im :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (negq' b))) (R.le_trans (R.neg_le_neg hz.2) (R.neg_abs_le_self' _))
  exact ⟨R.clampQ_eqv h1 (R.le_trans (R.le_abs_self' _) hz.1), R.clampQ_eqv h2 (R.le_trans (R.le_abs_self' _) hz.2)⟩

theorem clTh_DK {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) (z : C) : DK Kk (clTh b z) := hB _ (clTh_box hb z)
theorem negclTh_DK {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) (z : C) : DK Kk (-clTh b z) :=
  hB _ (BoxS_neg (clTh_box hb z))

/-- `‖e^u‖ ≤ 2 E1` on the box. -/
theorem box_expX {b : Q} {u : C} (hu : BoxS b u) : R.Le (n1 (cexp u)) (R.ofQ (qn (2 * E1))) :=
  R.le_trans (norm_exp_le2 u) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (exp_le_E1_of (R.le_trans (R.le_abs_self' _) hu.1))) (R.le_of_eqv (qn_mul_eqv _ _)))

/-! ## `Θ` and its derivative -/

/-- **`Θ(z) = Ψ(−u) − e^{u/2} Ψ(u) − (e^{u/2} − 1)/2`**, `u = clTh z`. -/
def ThF (b : Q) {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) (z : C) : C :=
  Psi Kk (-clTh b z) (negclTh_DK hB hb z) + -(cexp (hf * clTh b z) * Psi Kk (clTh b z) (clTh_DK hB hb z)) +
    -(hf * (cexp (hf * clTh b z) + -ofR (R.ofQ 1)))

/-- The derivative: `−Ψ'(−u) − (e^{u/2}/2 Ψ(u) + e^{u/2} Ψ'(u)) − e^{u/2}/4`, in the shape the rules produce. -/
def ThF' (b : Q) {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) (z : C) : C :=
  PsiD Kk (-clTh b z) (negclTh_DK hB hb z) * (-ofR (R.ofQ 1)) +
    -((cexp (hf * clTh b z) * hf) * Psi Kk (clTh b z) (clTh_DK hB hb z) + cexp (hf * clTh b z) * PsiD Kk (clTh b z) (clTh_DK hB hb z)) +
    -(hf * (cexp (hf * clTh b z) * hf + -ofR (R.ofQ 0)))

theorem ThF_respects (b : Q) {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) {z w : C} (h : Eqv z w) :
    Eqv (ThF b hB hb z) (ThF b hB hb w) := by
  have e := clTh_respects b h
  exact add_respects (add_respects (Psi_respects (neg_respects e) _ _) (neg_respects (mul_respects
    (cexp_respects (mul_respects (eqv_refl _) e)) (Psi_respects e _ _))))
    (neg_respects (mul_respects (eqv_refl _) (add_respects (cexp_respects (mul_respects (eqv_refl _) e)) (eqv_refl _))))

theorem PsiD_respects {Kk : Nat} {u v : C} (h : Eqv u v) (hu : DK Kk u) (hv : DK Kk v) :
    Eqv (PsiD Kk u hu) (PsiD Kk v hv) :=
  dLim_congr _ _ fun n => mul_respects (mul_respects (eqv_refl _) (cexp_respects h))
    (cexp_respects (mul_respects (eqv_refl _) (cexp_respects h)))

theorem ThF'_respects (b : Q) {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) {z w : C} (h : Eqv z w) :
    Eqv (ThF' b hB hb z) (ThF' b hB hb w) := by
  have e := clTh_respects b h
  have ee : Eqv (cexp (hf * clTh b z)) (cexp (hf * clTh b w)) := cexp_respects (mul_respects (eqv_refl _) e)
  exact add_respects (add_respects (mul_respects (PsiD_respects (neg_respects e) _ _) (eqv_refl _)) (neg_respects (add_respects
    (mul_respects (mul_respects ee (eqv_refl _)) (Psi_respects e _ _)) (mul_respects ee (PsiD_respects e _ _)))))
    (neg_respects (mul_respects (eqv_refl _) (add_respects (mul_respects ee (eqv_refl _)) (eqv_refl _))))

/-! ## The discs `DB (i y0) m` inside the box -/

/-- The centre `i y0`. -/
abbrev ctrI (y0 : Q) : C := ⟨R.ofQ 0, R.ofQ y0⟩

/-- Points of `DB (i y0) m` lie in the box when `|y0| + 4/(m+1) ≤ b` and `4/(m+1) ≤ 1`. -/
theorem DBi_box {b y0 : Q} {m : Nat} (hm : Q.Le (qn 4 * rho m) 1) (hy : Q.Le (Q.abs y0 + qn 4 * rho m) b) {w : C}
    (hw : DB (ctrI y0) m w) : BoxS b w := by
  have e0 : R.Eqv ((w + -ctrI y0).re) (w.re + -R.ofQ 0) := R.eqv_refl _
  have e0' : R.Eqv ((w + -ctrI y0).im) (w.im + -R.ofQ y0) := R.eqv_refl _
  have hre : R.Le (R.abs (w + -ctrI y0).re) (R.ofQ (qn 4 * rho m)) := R.le_trans (abs_re_le (w + -ctrI y0)) hw
  have him : R.Le (R.abs (w + -ctrI y0).im) (R.ofQ (qn 4 * rho m)) := R.le_trans (abs_im_le (w + -ctrI y0)) hw
  have hre' : R.Le (R.abs (w.re + -R.ofQ 0)) (R.ofQ (qn 4 * rho m)) := R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm e0)) hre
  have him' : R.Le (R.abs (w.im + -R.ofQ y0)) (R.ofQ (qn 4 * rho m)) := R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm e0')) him
  constructor
  · have e1 : R.Eqv w.re (w.re + -R.ofQ 0) :=
      RE.eqvQ [w.re] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) (by decide +kernel)
    exact R.le_trans (R.le_of_eqv (R.abs_respects e1)) (R.le_trans hre' (R.ofQ_le hm))
  · have e1 : R.Eqv w.im ((w.im + -R.ofQ y0) + R.ofQ y0) :=
      RE.eqvQ [w.im, R.ofQ y0] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (by decide +kernel)
    have h1 : R.Le (R.abs w.im) (R.ofQ (qn 4 * rho m) + R.ofQ (Q.abs y0)) :=
      R.le_trans (R.le_of_eqv (R.abs_respects e1)) (R.le_trans (R.abs_add_le _ _) (R.add_le_add him' (R.le_of_eqv (R.abs_ofQ_eqv _))))
    have eq : Q.Eqv (qn 4 * rho m + Q.abs y0) (Q.abs y0 + qn 4 * rho m) := by
      generalize Q.abs y0 = A; generalize qn 4 * rho m = B; pring
    have e2 : R.Eqv (R.ofQ (qn 4 * rho m) + R.ofQ (Q.abs y0)) (R.ofQ (Q.abs y0 + qn 4 * rho m)) :=
      R.eqv_trans R.ofQ_add (R.ofQ_eqv eq)
    exact R.le_trans h1 (R.le_of_eqv_of_le e2 (R.ofQ_le hy))

/-- The domain of the theta series for the derivative rules: the box. -/
theorem BoxS_DKX {b : Q} {Kk : Nat} (hB : BoxLow b Kk) : ∀ u, BoxS b u → DKX Kk (2 * E1) u := fun u hu => ⟨hB u hu, box_expX hu⟩

/-- `Ψ` on the box, with the box as domain. -/
abbrev PsiBox {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (u : C) (hu : BoxS b u) : C :=
  psiC (D := BoxS b) (Kk := Kk) (fun u hu => hB u hu) u hu
abbrev PsiBox' {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (u : C) (hu : BoxS b u) : C :=
  psiC' (D := BoxS b) (Kk := Kk) (X := 2 * E1) (fun u hu => hB u hu) (fun u hu => box_expX hu) u hu

/-- The bound of `Ψ'` on the box. -/
abbrev BPsiB (Kk : Nat) : Nat := 4 * (2 * E1) * ((Kk + 1) * (Kk + 1)) * (0 + 2) + 2

theorem PsiBox_bd {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (u : C) (hu : BoxS b u) :
    R.Le (n1 (PsiBox hB u hu)) (R.ofQ (qn (BPsi Kk))) := dLim_bd _
theorem PsiBox'_bd {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (u : C) (hu : BoxS b u) :
    R.Le (n1 (PsiBox' hB u hu)) (R.ofQ (qn (BPsiB Kk))) := dLim_bd _

/-- The total `Ψ(clTh ·)` and `Ψ'(clTh ·)` agree with the box versions on the box. -/
theorem PsiT_on {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) {u : C} (hu : BoxS b u) :
    Eqv (Psi Kk (clTh b u) (clTh_DK hB hb u)) (PsiBox hB u hu) :=
  dLim_congr _ _ fun n => cexp_respects (mul_respects (eqv_refl _) (cexp_respects (clTh_on hu)))
theorem PsiDT_on {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) {u : C} (hu : BoxS b u) :
    Eqv (PsiD Kk (clTh b u) (clTh_DK hB hb u)) (PsiBox' hB u hu) :=
  dLim_congr _ _ fun n => mul_respects (mul_respects (eqv_refl _) (cexp_respects (clTh_on hu)))
    (cexp_respects (mul_respects (eqv_refl _) (cexp_respects (clTh_on hu))))

/-- **`Ψ(clTh ·)` has derivative `Ψ'(clTh ·)` on the box.** -/
theorem PsiT_deriv {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) :
    HasDerivOnD (BoxS b) (fun u _ => Psi Kk (clTh b u) (clTh_DK hB hb u)) (fun u _ => PsiD Kk (clTh b u) (clTh_DK hB hb u))
      (fun k => tK2 Kk (2 * E1) * (0 + 2) * (k + 1) + 0) :=
  hasDerivOnD_congrG (hasDerivOnD_congr (psiC_hasDeriv (D := BoxS b) (Kk := Kk) (X := 2 * E1) (fun u hu => hB u hu)
    (fun u hu => box_expX hu)) fun u hu => eqv_symm (PsiT_on hB hb hu)) fun u hu => eqv_symm (PsiDT_on hB hb hu)

theorem PsiT_bd {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) {u : C} (hu : BoxS b u) :
    R.Le (n1 (Psi Kk (clTh b u) (clTh_DK hB hb u))) (R.ofQ (qn (BPsi Kk))) :=
  R.le_of_eqv_of_le (n1_respects (PsiT_on hB hb hu)) (PsiBox_bd hB u hu)
theorem PsiDT_bd {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) {u : C} (hu : BoxS b u) :
    R.Le (n1 (PsiD Kk (clTh b u) (clTh_DK hB hb u))) (R.ofQ (qn (BPsiB Kk))) :=
  R.le_of_eqv_of_le (n1_respects (PsiDT_on hB hb hu)) (PsiBox'_bd hB u hu)

/-- The constant `1` has derivative `0`. -/
theorem constD {D : C → Prop} (c : C) : HasDerivOnD D (fun _ _ => c) (fun _ _ => ofR (R.ofQ 0)) (fun _ => 0) := by
  intro k z h _ _ _
  have e : Eqv (c + -c + -(ofR (R.ofQ 0) * h)) (ofR (R.ofQ 0)) :=
    ⟨RE.eqvQ [c.re, c.im, h.re, h.im] (e1 := .add (.add (.var 0) (.neg (.var 0))) (.neg (.add (.mul (.const 0) (.var 2))
      (.neg (.mul (.const 0) (.var 3)))))) (e2 := .const 0) (by decide +kernel),
     RE.eqvQ [c.re, c.im, h.re, h.im] (e1 := .add (.add (.var 1) (.neg (.var 1))) (.neg (.add (.mul (.const 0) (.var 3))
      (.mul (.const 0) (.var 2))))) (e2 := .const 0) (by decide +kernel)⟩
  exact R.le_of_eqv_of_le (n1_zero_eqv e) (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg _)) (n1_nonneg _))

/-- `‖e^{z/2}‖ ≤ 2 E1` on the box. -/
theorem exp_hf_bd {b : Q} {z : C} (hz : BoxS b z) : R.Le (n1 (cexp (hf * z))) (R.ofQ (qn (2 * E1))) := by
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (exp_le_E1_of ?_))
    (R.le_of_eqv (qn_mul_eqv _ _)))
  show R.Le (R.ofQ (invSucc 1) * z.re + -(R.ofQ 0 * z.im)) (R.ofQ 1)
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [z.re, z.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .mul (.const (invSucc 1)) (.var 0)) (by decide +kernel))) ?_
  refine R.le_trans (R.mul_le_mul_ofQ (Q.invSucc_nonneg _) (R.le_trans (R.le_abs_self' _) hz.1)) ?_
  exact R.le_of_eqv_of_le (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_le (by decide))

theorem hf_norm_le : R.Le (n1 hf) (R.ofQ (qn 1)) := norm_hf_le

/-- `‖z‖ ≤ 1 + Bb` on the box when `b ≤ Bb`. -/
theorem boxS_norm {b : Q} {Bb : Nat} (hbB : Q.Le b (qn Bb)) {z : C} (hz : BoxS b z) : R.Le (n1 z) (R.ofQ (qn (1 + Bb))) := by
  have h : R.Le (R.abs z.re + R.abs z.im) (R.ofQ 1 + R.ofQ (qn Bb)) := R.add_le_add hz.1 (R.le_trans hz.2 (R.ofQ_le hbB))
  have eq : Q.Eqv (1 + qn Bb) (qn (1 + Bb)) := by
    pring
  have e : R.Eqv (R.ofQ 1 + R.ofQ (qn Bb)) (R.ofQ (qn (1 + Bb))) := R.eqv_trans R.ofQ_add (R.ofQ_eqv eq)
  exact R.le_of_le_of_eqv h e

theorem cfe_le_two_mul (n : Nat) : n ≤ 2 * n :=
  have e : n + n = 2 * n := by nring
  e ▸ Nat.le_add_right n n

theorem one_le_twoE1 : 1 ≤ 2 * E1 := Nat.le_trans one_le_E1 (cfe_le_two_mul E1)

/-- `z ↦ e^{z/2}` has derivative `e^{z/2}/2` on the box. -/
theorem expHf_deriv {b : Q} {Bb : Nat} (hbB : Q.Le b (qn Bb)) :
    ∃ ω : Nat → Nat, HasDerivOnD (BoxS b) (fun z _ => cexp (hf * z)) (fun z _ => cexp (hf * z) * hf) ω :=
  ⟨_, compD (B := 2 * E1) (E := fun y => R.Le (n1 y) (R.ofQ (qn (1 + Bb)))) (fun h hy => R.le_of_eqv_of_le (R.eqv_symm (n1_respects h)) hy)
    (exp_hasDerivOnD (1 + Bb)) (fun h => cexp_respects h) (linD hf)
    (fun z hz => R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r hf_norm_le (n1_nonneg _))
      (R.le_trans (R.le_of_eqv (one_mulR _)) (boxS_norm hbB hz))))
    (fun z hz => exp_hf_bd hz) (fun _ _ => R.le_trans hf_norm_le (R.ofQ_le (mq_le_of
      one_le_twoE1)))⟩

theorem norm_negone : R.Le (n1 (-ofR (R.ofQ 1))) (R.ofQ (qn 1)) := by
  show R.Le (R.abs (-R.ofQ 1) + R.abs (-R.ofQ 0)) _
  have e1 : R.Eqv (R.abs (-R.ofQ 1)) (R.ofQ 1) :=
    R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide)))
  have e2 : R.Eqv (R.abs (-R.ofQ 0)) (R.ofQ 0) := R.eqv_trans (R.abs_neg_eqv _) R.abs_zero_eqv
  exact R.le_of_eqv (R.eqv_trans (R.add_respects e1 e2) (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))

/-- `(−1)·z = −z`. -/
theorem negone_mul (z : C) : Eqv (-ofR (R.ofQ 1) * z) (-z) :=
  ⟨RE.eqvQ [z.re, z.im] (e1 := .add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.neg (.const 0)) (.var 1)))) (e2 := .neg (.var 0))
      (by decide +kernel),
   RE.eqvQ [z.re, z.im] (e1 := .add (.mul (.neg (.const 1)) (.var 1)) (.mul (.neg (.const 0)) (.var 0))) (e2 := .neg (.var 1))
      (by decide +kernel)⟩

/-- **`z ↦ Ψ(clTh(−z))` has derivative `Ψ'(clTh(−z)) · (−1)` on the box.** -/
theorem PsiNeg_deriv {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) :
    ∃ ω : Nat → Nat, HasDerivOnD (BoxS b) (fun z _ => Psi Kk (clTh b (-ofR (R.ofQ 1) * z)) (clTh_DK hB hb _))
      (fun z _ => PsiD Kk (clTh b (-ofR (R.ofQ 1) * z)) (clTh_DK hB hb _) * (-ofR (R.ofQ 1))) ω :=
  ⟨_, compD (E := BoxS b) (fun h hy => BoxS_respects h hy) (PsiT_deriv hB hb) (fun h => Psi_respects (clTh_respects b h) _ _)
    (linD (-ofR (R.ofQ 1))) (fun z hz => BoxS_respects (eqv_symm (negone_mul z)) (BoxS_neg hz))
    (fun z hz => R.le_trans (PsiDT_bd hB hb (BoxS_respects (eqv_symm (negone_mul z)) (BoxS_neg hz)))
      (R.ofQ_le (mq_le_of (Nat.le_succ _))))
    (fun _ _ => R.le_trans norm_negone (R.ofQ_le (mq_le_of (Nat.le_add_left 1 _))))⟩

/-- On the box, `clTh(−z) = −clTh z`. -/
theorem clTh_neg_on {b : Q} {z : C} (hz : BoxS b z) : Eqv (clTh b (-ofR (R.ofQ 1) * z)) (-clTh b z) :=
  eqv_trans (clTh_on (BoxS_respects (eqv_symm (negone_mul z)) (BoxS_neg hz))) (eqv_trans (negone_mul z) (neg_respects (eqv_symm (clTh_on hz))))

/-- **`Θ` has the derivative `Θ'` on the box.** -/
theorem ThF_deriv {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) {Bb : Nat} (hbB : Q.Le b (qn Bb)) :
    ∃ ω : Nat → Nat, HasDerivOnD (BoxS b) (fun z _ => ThF b hB hb z) (fun z _ => ThF' b hB hb z) ω := by
  obtain ⟨ωA, hA⟩ := PsiNeg_deriv hB hb
  obtain ⟨ωE, hE⟩ := expHf_deriv (b := b) hbB
  have hP := PsiT_deriv hB hb
  have hBF' : ∀ z (hz : BoxS b z), R.Le (n1 (cexp (hf * z) * hf)) (R.ofQ (qn (2 * E1 * 1))) := fun z hz =>
    R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (exp_hf_bd hz) hf_norm_le (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))
      (R.le_of_eqv (qn_mul_eqv _ _)))
  have hM := mulD hE hP (fun z hz => exp_hf_bd hz) hBF' (fun z hz => PsiT_bd hB hb hz) (fun z hz => PsiDT_bd hB hb hz)
  have hC := cmulD (addD hE (negD (constD (D := BoxS b) (ofR (R.ofQ 1))))) hf hf_norm_le
  have hS := addD (addD hA (negD hM)) (negD hC)
  refine ⟨_, hasDerivOnD_congrG (hasDerivOnD_congr hS fun z hz => ?_) fun z hz => ?_⟩
  · -- the functions agree: `clTh(−z) = −clTh z`, `exp(hf z) = exp(hf clTh z)`
    have ec := clTh_on hz
    exact add_respects (add_respects (Psi_respects (clTh_neg_on hz) _ _) (neg_respects (mul_respects
      (cexp_respects (mul_respects (eqv_refl _) (eqv_symm ec))) (eqv_refl _))))
      (neg_respects (mul_respects (eqv_refl _) (add_respects (cexp_respects (mul_respects (eqv_refl _) (eqv_symm ec))) (eqv_refl _))))
  · have ec := clTh_on hz
    have ee : Eqv (cexp (hf * z)) (cexp (hf * clTh b z)) := cexp_respects (mul_respects (eqv_refl _) (eqv_symm ec))
    exact add_respects (add_respects (mul_respects (PsiD_respects (clTh_neg_on hz) _ _) (eqv_refl _))
      (neg_respects (add_respects (mul_respects (mul_respects ee (eqv_refl _)) (eqv_refl _)) (mul_respects ee (eqv_refl _)))))
      (neg_respects (mul_respects (eqv_refl _) (add_respects (mul_respects ee (eqv_refl _)) (eqv_refl _))))

/-! ## Bounds and uniform continuity on the box -/

/-- The bounds of `Θ` and `Θ'`. -/
abbrev BTh (Kk : Nat) : Nat := BPsi Kk + 2 * E1 * BPsi Kk + 1 * (2 * E1 + 1)
abbrev BTh' (Kk : Nat) : Nat := BPsiB Kk * 1 + (2 * E1 * 1 * BPsi Kk + 2 * E1 * BPsiB Kk) + 1 * (2 * E1 * 1 + 0)

theorem mq_mul_le_R {a c : Nat} {x y : C} (hx : R.Le (n1 x) (R.ofQ (qn a))) (hy : R.Le (n1 y) (R.ofQ (qn c))) :
    R.Le (n1 (x * y)) (R.ofQ (qn (a * c))) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hx hy (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))
    (R.le_of_eqv (qn_mul_eqv _ _)))

theorem norm_ofR_one' : R.Le (n1 (ofR (R.ofQ 1))) (R.ofQ (qn 1)) :=
  R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))))

theorem norm_ofR_zero : R.Le (n1 (ofR (R.ofQ 0))) (R.ofQ (qn 0)) :=
  R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.eqv_trans R.abs_zero_eqv (R.ofQ_eqv (by decide))))

theorem ThF_bd {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) {z : C} (hz : BoxS b z) :
    R.Le (n1 (ThF b hB hb z)) (R.ofQ (qn (BTh Kk))) := by
  have h1 : R.Le (n1 (Psi Kk (-clTh b z) (negclTh_DK hB hb z))) (R.ofQ (qn (BPsi Kk))) := dLim_bd _
  have h2 : R.Le (n1 (cexp (hf * clTh b z) * Psi Kk (clTh b z) (clTh_DK hB hb z))) (R.ofQ (qn (2 * E1 * BPsi Kk))) :=
    mq_mul_le_R (exp_hf_bd (clTh_box hb z)) (dLim_bd _)
  have h3i : R.Le (n1 (cexp (hf * clTh b z) + -ofR (R.ofQ 1))) (R.ofQ (qn (2 * E1 + 1))) :=
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (exp_hf_bd (clTh_box hb z)) (R.le_of_eqv_of_le (n1_neg _) norm_ofR_one'))
      (R.le_of_eqv (mq_add _ _)))
  have h3 : R.Le (n1 (hf * (cexp (hf * clTh b z) + -ofR (R.ofQ 1)))) (R.ofQ (qn (1 * (2 * E1 + 1)))) := mq_mul_le_R hf_norm_le h3i
  refine R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add h1
    (R.le_of_eqv_of_le (n1_neg _) h2))) (R.le_of_eqv_of_le (n1_neg _) h3)) ?_)
  exact R.le_of_eqv (R.eqv_trans (R.add_respects (mq_add _ _) (R.eqv_refl _)) (mq_add _ _))

theorem ThF'_bd {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) {z : C} (hz : BoxS b z) :
    R.Le (n1 (ThF' b hB hb z)) (R.ofQ (qn (BTh' Kk))) := by
  have hx : BoxS b (-clTh b z) := BoxS_neg (clTh_box hb z)
  have hP1 : R.Le (n1 (PsiD Kk (-clTh b z) (negclTh_DK hB hb z))) (R.ofQ (qn (BPsiB Kk))) :=
    R.le_of_eqv_of_le (n1_respects (eqv_trans (PsiD_respects (eqv_symm (clTh_on hx)) _ _) (PsiDT_on hB hb hx))) (PsiBox'_bd hB _ hx)
  have h1 : R.Le (n1 (PsiD Kk (-clTh b z) (negclTh_DK hB hb z) * (-ofR (R.ofQ 1)))) (R.ofQ (qn (BPsiB Kk * 1))) :=
    mq_mul_le_R hP1 norm_negone
  have h2a : R.Le (n1 ((cexp (hf * clTh b z) * hf) * Psi Kk (clTh b z) (clTh_DK hB hb z))) (R.ofQ (qn (2 * E1 * 1 * BPsi Kk))) :=
    mq_mul_le_R (mq_mul_le_R (exp_hf_bd (clTh_box hb z)) hf_norm_le) (dLim_bd _)
  have h2b : R.Le (n1 (cexp (hf * clTh b z) * PsiD Kk (clTh b z) (clTh_DK hB hb z))) (R.ofQ (qn (2 * E1 * BPsiB Kk))) :=
    mq_mul_le_R (exp_hf_bd (clTh_box hb z)) (PsiDT_bd hB hb hz)
  have h3i : R.Le (n1 (cexp (hf * clTh b z) * hf + -ofR (R.ofQ 0))) (R.ofQ (qn (2 * E1 * 1 + 0))) :=
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (mq_mul_le_R (exp_hf_bd (clTh_box hb z)) hf_norm_le)
      (R.le_of_eqv_of_le (n1_neg _) norm_ofR_zero)) (R.le_of_eqv (mq_add _ _)))
  have h3 : R.Le (n1 (hf * (cexp (hf * clTh b z) * hf + -ofR (R.ofQ 0)))) (R.ofQ (qn (1 * (2 * E1 * 1 + 0)))) :=
    mq_mul_le_R hf_norm_le h3i
  refine R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add h1
    (R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add h2a h2b) (R.le_of_eqv (mq_add _ _)))))))
    (R.le_of_eqv_of_le (n1_neg _) h3)) ?_)
  exact R.le_of_eqv (R.eqv_trans (R.add_respects (mq_add _ _) (R.eqv_refl _)) (mq_add _ _))

/-- **`Θ` is uniformly continuous on the box.** -/
theorem ThF_ucs {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) {Bb : Nat} (hbB : Q.Le b (qn Bb)) :
    ∃ ω : Nat → Nat, UCS (BoxS b) (ThF b hB hb) ω := by
  obtain ⟨ωD, hD⟩ := ThF_deriv hB hb hbB
  exact ⟨_, ucs_of_deriv (fun h ha => BoxS_respects h ha) (fun h => ThF_respects b hB hb h) hD (fun z hz => ThF'_bd hB hb hz)⟩

/-! ## `Θ = 0` on the real axis -/

theorem neg_ofR_eqv (x : R) : Eqv (-ofR x) (ofR (-x)) :=
  ⟨R.eqv_refl _, RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel)⟩

/-- The complex theta term at a real point is the real term `qt`. -/
theorem tmC_realpt (x : R) (m : Nat) : Eqv (tmC m (ofR x)) (qt x m) := by
  show Eqv (cexp (-(ofR (lamN m)) * cexp (ofR x))) (ofR (R.exp (-(R.exp (R.Lm m) * R.exp x))))
  refine eqv_trans (cexp_respects (eqv_trans (mul_respects (eqv_refl _) (cexp_ofR x)) (negR_mul_ofR _ _))) ?_
  exact eqv_trans (cexp_respects (neg_ofR_eqv _)) (cexp_ofR _)

/-- `Ψ` at a real point is the real series. -/
theorem Psi_real {Kk : Nat} (x : R) {hu : DK Kk (ofR x)} {K j : Nat} (hq : DBound (qt x) K j) :
    Eqv (Psi Kk (ofR x) hu) (dLim (qt x) hq) :=
  dLim_congr _ _ fun m => tmC_realpt x m

/-- `−clTh ⟨x, 0⟩ = ofR (−x)` and `clTh ⟨x, 0⟩ = ofR x` for `|x| ≤ 1`. -/
theorem clTh_real {b : Q} (hb : Q.Le 0 b) {x : R} (hx : R.Le (R.abs x) (R.ofQ 1)) : Eqv (clTh b ⟨x, R.ofQ 0⟩) (ofR x) :=
  clTh_on ⟨hx, R.le_of_eqv_of_le R.abs_zero_eqv (R.ofQ_le hb)⟩

/-- **`Θ(x) = 0` for real `|x| ≤ 1`**: the real theta functional equation. -/
theorem ThF_real {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) {x : R} (hx : R.Le (R.abs x) (R.ofQ 1)) :
    Eqv (ThF b hB hb ⟨x, R.ofQ 0⟩) (ofR (R.ofQ 0)) := by
  have hx1 : R.Le (R.abs x) (R.ofQ (qn 1)) := hx
  have hxn : R.Le (R.abs (-x)) (R.ofQ (qn 1)) := R.le_of_eqv_of_le (R.abs_neg_eqv x) hx
  have h1 := qt_dbound hx1
  have h2 := qt_dbound hxn
  have ts := theta_solve (theta_u hx1 h1 h2)
  have ec := clTh_real hb hx
  -- the pieces
  have eA : Eqv (Psi Kk (clTh b ⟨x, R.ofQ 0⟩) (clTh_DK hB hb _)) (dLim (qt x) h1) :=
    eqv_trans (Psi_respects ec _ (DK_respects ec (clTh_DK hB hb _))) (Psi_real x h1)
  have eB : Eqv (Psi Kk (-clTh b ⟨x, R.ofQ 0⟩) (negclTh_DK hB hb _)) (dLim (qt (-x)) h2) :=
    eqv_trans (Psi_respects (eqv_trans (neg_respects ec) (neg_ofR_eqv x)) _
      (DK_respects (eqv_trans (neg_respects ec) (neg_ofR_eqv x)) (negclTh_DK hB hb _))) (Psi_real (-x) h2)
  have eY : Eqv (cexp (hf * clTh b ⟨x, R.ofQ 0⟩)) (ofR (R.exp (R.ofQ (invSucc 1) * x))) := by
    refine eqv_trans (cexp_respects (mul_respects (eqv_refl _) ec)) (eqv_trans (cexp_respects ?_) (cexp_ofR _))
    exact ⟨RE.eqvQ [x] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
        (e2 := .mul (.const (invSucc 1)) (.var 0)) (by decide +kernel),
      RE.eqvQ [x] (e1 := .add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.var 0))) (e2 := .const 0)
        (by decide +kernel)⟩
  -- `Θ = B − (Y A + hf (Y − 1)) = 0`
  refine eqv_trans (add_respects (add_respects eB (neg_respects (mul_respects eY eA))) (neg_respects (mul_respects (eqv_refl _)
    (add_respects eY (eqv_refl _))))) ?_
  generalize dLim (qt x) h1 = A at ts
  generalize dLim (qt (-x)) h2 = B at ts
  generalize ofR (R.exp (R.ofQ (invSucc 1) * x)) = Y at ts
  refine eqv_trans (add_respects (add_respects ts (eqv_refl _)) (eqv_refl _)) ?_
  exact ⟨RE.eqvQ [(Y * A).re, (hf * (Y + -ofR (R.ofQ 1))).re]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.var 1))) (e2 := .const 0) (by decide +kernel),
    RE.eqvQ [(Y * A).im, (hf * (Y + -ofR (R.ofQ 1))).im]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.var 1))) (e2 := .const 0) (by decide +kernel)⟩

end C

end TDLean.PureReal
