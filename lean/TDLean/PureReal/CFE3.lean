/-
  TDLean.PureReal.CFE3 -- **H76: the functional equation, folded, with no axioms at all** (the parts of
  `TDLean.Constructive.CxFE3` the RH chain uses): splitting the Mellin integral `∫_ℝ e^{wu} ψ(e^u) du = π^{−w}Γ(w)ζ(2w)` at
  `0` and folding the left half with the `θ` transformation (`C.fold_pt`) gives, for `Re w > 1/2`,
  `π^{−w}Γ(w)ζ(2w) = ∫_0^∞ (e^{wu} + e^{(1/2−w)u}) ψ(e^u) du + (1/2)(1/(w−1/2) − 1/w)` (**`C.fe_mellin`**), where the right
  side `C.LamC` is defined for every `w` apart from `0`, `1/2` (**`C.LamC_eq`**).

  Guards: `TDLean/Audit/PureRealWave116.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFE2

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem R.abs_le_bound1P (x : R) : R.Le (R.abs x) (R.ofQ (qn (R.bound x + 1))) :=
  R.le_trans (R.abs_le_bound x) (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_succ _))))

namespace C

/-- `1/2`. -/
abbrev hf : C := ofR (R.ofQ (invSucc 1))

def fe_s1_algL : CE := (.var 0)
def fe_s1_algR : CE := (.mul (.ofQ (invSucc 1)) (.add (.add (.ofQ 1) (.add (.var 0) (.var 0))) (.neg (.ofQ 1))))

theorem fe_s1_alg (B : C) : Eqv B ((ofR (R.ofQ (invSucc 1))) * (((ofR (R.ofQ 1)) + (B + B)) + (-(ofR (R.ofQ 1))))) := by
  have e : Eqv (fe_s1_algL.toC [B]) (fe_s1_algR.toC [B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fes2_bL : CE := (.mul (.ofQ (invSucc 1)) (.add (.mul (.var 0) (.add (.ofQ 1) (.add (.var 1) (.var 1)))) (.neg (.ofQ 1))))
def fes2_bR : CE := (.add (.mul (.var 0) (.var 1)) (.mul (.ofQ (invSucc 1)) (.add (.var 0) (.neg (.ofQ 1)))))

theorem fes2_b (Yc A : C) : Eqv ((ofR (R.ofQ (invSucc 1))) * ((Yc * ((ofR (R.ofQ 1)) + (A + A))) + (-(ofR (R.ofQ 1))))) ((Yc * A) + ((ofR (R.ofQ (invSucc 1))) * (Yc + (-(ofR (R.ofQ 1)))))) := by
  have e : Eqv (fes2_bL.toC [Yc, A]) (fes2_bR.toC [Yc, A]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fefin3_bL : CE := (.mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.ofQ (invSucc 1)) (.add (.var 1) (.neg (.ofQ 1))))))
def fefin3_bR : CE := (.add (.mul (.mul (.var 1) (.var 0)) (.var 2)) (.mul (.ofQ (invSucc 1)) (.add (.mul (.var 1) (.var 0)) (.neg (.var 0)))))

theorem fefin3_b (E Yc A : C) : Eqv (E * ((Yc * A) + ((ofR (R.ofQ (invSucc 1))) * (Yc + (-(ofR (R.ofQ 1))))))) (((Yc * E) * A) + ((ofR (R.ofQ (invSucc 1))) * ((Yc * E) + (-E)))) := by
  have e : Eqv (fefin3_bL.toC [E, Yc, A]) (fefin3_bR.toC [E, Yc, A]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fenegu_bL : CE := (.mul (.var 0) (.neg (.var 1)))
def fenegu_bR : CE := (.neg (.mul (.var 0) (.var 1)))

theorem fenegu_b (w U : C) : Eqv (w * (-U)) (-((w * U))) := by
  have e : Eqv (fenegu_bL.toC [w, U]) (fenegu_bR.toC [w, U]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fehalf_bL : CE := (.mul (.add (.ofQ (invSucc 1)) (.neg (.var 0))) (.var 1))
def fehalf_bR : CE := (.add (.mul (.ofQ (invSucc 1)) (.var 1)) (.neg (.mul (.var 0) (.var 1))))

theorem fehalf_b (w U : C) : Eqv (((ofR (R.ofQ (invSucc 1))) + (-w)) * U) (((ofR (R.ofQ (invSucc 1))) * U) + (-((w * U)))) := by
  have e : Eqv (fehalf_bL.toC [w, U]) (fehalf_bR.toC [w, U]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fehalf2_bL : CE := (.neg (.mul (.add (.var 0) (.neg (.ofQ (invSucc 1)))) (.var 1)))
def fehalf2_bR : CE := (.add (.mul (.ofQ (invSucc 1)) (.var 1)) (.neg (.mul (.var 0) (.var 1))))

theorem fehalf2_b (w U : C) : Eqv (-(((w + (-(ofR (R.ofQ (invSucc 1))))) * U))) (((ofR (R.ofQ (invSucc 1))) * U) + (-((w * U)))) := by
  have e : Eqv (fehalf2_bL.toC [w, U]) (fehalf2_bR.toC [w, U]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fe_inv_algL : CE := (.add (.ofQ (invSucc 1)) (.neg (.add (.ofQ (invSucc 1)) (.neg (.var 0)))))
def fe_inv_algR : CE := (.var 0)

theorem fe_inv_alg (w : C) : Eqv ((ofR (R.ofQ (invSucc 1))) + (-(((ofR (R.ofQ (invSucc 1))) + (-w))))) w := by
  have e : Eqv (fe_inv_algL.toC [w]) (fe_inv_algR.toC [w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem fe_s2_alg (Y : R) (A : C) : Eqv (hf * ((ofR Y * (ofR (R.ofQ 1) + (A + A))) + -ofR (R.ofQ 1))) (ofR Y * A + hf * (ofR Y + -ofR (R.ofQ 1))) := fes2_b _ _

theorem fe_fin_alg3 (E : C) (Y : R) (A : C) : Eqv (E * (ofR Y * A + hf * (ofR Y + -ofR (R.ofQ 1)))) ((ofR Y * E) * A + hf * ((ofR Y * E) + -E)) := fefin3_b _ _ _

theorem fe_negu_alg (w : C) (u : R) : Eqv (w * ofR (-u)) (-(w * ofR u)) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ofR_negL u))) (fenegu_b _ _)

theorem fe_half_alg (w : C) (u : R) : Eqv ((hf + -w) * ofR u) (ofR (R.ofQ (invSucc 1) * u) + -(w * ofR u)) :=
  eqv_trans (fehalf_b _ _) (add_respects (ofR_mul _ _) (eqv_refl _))

theorem fe_half2_alg (w : C) (u : R) : Eqv (-((w + -hf) * ofR u)) (ofR (R.ofQ (invSucc 1) * u) + -(w * ofR u)) :=
  eqv_trans (fehalf2_b _ _) (add_respects (ofR_mul _ _) (eqv_refl _))

/-- **Solving the `θ` identity for `Ψ(−u)`**: `y(1 + 2A) = 1 + 2B` gives `B = yA + (y − 1)/2`. -/
theorem theta_solve {Y : R} {A B : C} (h : Eqv (ofR Y * Th A) (Th B)) : Eqv B (ofR Y * A + hf * (ofR Y + -ofR (R.ofQ 1))) :=
  eqv_trans (fe_s1_alg B) (eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_symm h) (eqv_refl _))) (fe_s2_alg Y A))

theorem thT_respects_u (w : C) (m : Nat) {u u' : R} (h : R.Eqv u u') : Eqv (thT w m u) (thT w m u') :=
  cexp_respects (add_respects (mul_respects (eqv_refl _) (ofR_respects' h)) (neg_respects (ofR_respects' (R.mul_respects (R.eqv_refl _) (R.exp_respects h)))))

theorem thT_respects_w {w w' : C} (h : Eqv w w') (m : Nat) (u : R) : Eqv (thT w m u) (thT w' m u) :=
  cexp_respects (add_respects (mul_respects h (eqv_refl _)) (eqv_refl _))

/-- `e^{wu − π(m+1)²e^u} = e^{wu} · e^{−π(m+1)²e^u}`. -/
theorem thT_split (w : C) (m : Nat) (u : R) : Eqv (thT w m u) (cexp (w * ofR u) * qt u m) :=
  eqv_trans (cexp_add _ _) (mul_respects (eqv_refl _) (eqv_trans (cexp_respects (ofR_negL _)) (cexp_ofR _)))

theorem Fneg_eqv {j S : Nat} {w : C} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) (hS : R.Le (n1 w) (R.ofQ (qn S))) (u : R) {K j' : Nat}
    (hq : DBound (qt (-u)) K j') : Eqv (tsumF (thT w) (thT_tpb hσ hS) (-u)) (eL w u * dLim _ hq) := by
  unfold tsumF
  exact eqv_trans (dLim_congr _ (DBound_cmul (cexp (w * ofR (-u))) hq) fun m => thT_split w m (-u))
    (eqv_trans (dLim_cmul _ hq _) (mul_respects (cexp_respects (fe_negu_alg w u)) (eqv_refl _)))

theorem Gv_eqv (v : C) {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {u : R} (hu : R.Le (R.ofQ 0) u) {K j' : Nat} (hq : DBound (qt u) K j') :
    Eqv (Gv v hS u) (cexp (v * ofR u) * dLim _ hq) := by
  unfold Gv tsumR
  exact eqv_trans (dLim_congr _ (DBound_cmul (cexp (v * ofR u)) hq) fun m => eqv_trans (thT_respects_u v m (R.rpos_of_nonneg hu)) (thT_split v m u)) (dLim_cmul _ hq _)

theorem expY_eqv (w : C) (u : R) : Eqv (cexp (ofR (R.ofQ (invSucc 1) * u) + -(w * ofR u))) (ofR (R.exp (R.ofQ (invSucc 1) * u)) * eL w u) :=
  eqv_trans (cexp_add _ _) (mul_respects (cexp_ofR _) (eqv_refl _))

/-- **The fold** (for `u ≥ 0`): `e^{−wu}ψ(e^{−u}) = e^{(1/2−w)u}ψ(e^u) + (e^{(1/2−w)u} − e^{−wu})/2`. -/
theorem fold_pt {j S S' : Nat} {w : C} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (hS' : R.Le (n1 (hf + -w)) (R.ofQ (qn S'))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (tsumF (thT w) (thT_tpb hσ hS) (-u)) (Gv (hf + -w) hS' u + hf * (eL (w + -hf) u + -eL w u)) := by
  have b1 := R.abs_le_bound1P u
  have b2 : R.Le (R.abs (-u)) (R.ofQ (qn (R.bound u + 1))) := R.le_of_eqv_of_le (R.abs_neg_eqv u) b1
  have h1 := qt_dbound b1
  have h2 := qt_dbound b2
  have ts := theta_solve (theta_u b1 h1 h2)
  have eF := Fneg_eqv hσ hS u h2
  have eG := Gv_eqv (hf + -w) hS' hu h1
  generalize dLim _ h1 = A at ts eG
  generalize dLim _ h2 = B at ts eF
  exact eqv_trans eF (eqv_trans (mul_respects (eqv_refl _) ts) (eqv_trans (fe_fin_alg3 _ _ _)
    (eqv_symm (add_respects (eqv_trans eG (mul_respects (eqv_trans (cexp_respects (fe_half_alg w u)) (expY_eqv w u)) (eqv_refl _)))
      (mul_respects (eqv_refl _) (add_respects (eqv_trans (cexp_respects (fe_half2_alg w u)) (expY_eqv w u)) (eqv_refl _)))))))

theorem Fpos_eqv {j S : Nat} {w : C} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) (hS : R.Le (n1 w) (R.ofQ (qn S))) (u : R) {K j' : Nat}
    (hq : DBound (qt u) K j') : Eqv (tsumF (thT w) (thT_tpb hσ hS) u) (cexp (w * ofR u) * dLim _ hq) := by
  unfold tsumF
  exact eqv_trans (dLim_congr _ (DBound_cmul (cexp (w * ofR u)) hq) fun m => thT_split w m u) (dLim_cmul _ hq _)

/-! ### Decay and continuity data -/

theorem rdecay_cmul' (c : C) {f : R → C} {K : Nat} (hD : RDecay f K) : RDecay (fun u => c * f u) (cxM c * K) := fun n u hu =>
  R.le_trans (n1_mul_le_ofQ (n1_le_cxM c)) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (hD n u hu)) (R.le_of_eqv (qmul_c _ _ _)))

theorem rdecay_negf {f : R → C} {K : Nat} (hD : RDecay f K) : RDecay (fun u => -f u) K := fun n u hu => R.le_of_eqv_of_le (n1_neg _) (hD n u hu)

theorem neg_m1 (x : C) : Eqv (-ofR (R.ofQ 1) * x) (-x) := m1_alg x

theorem locuc_negf {f : R → C} {ω : Nat → Nat → Nat} (hU : LocUC f ω) : LocUC (fun u => -f u) (fun A k => ω A (cxM (-ofR (R.ofQ 1)) * (k + 1))) :=
  locuc_congr (fun u => neg_m1 (f u)) (locuc_cmul _ hU)

theorem HInt_neg {f : R → C} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : RDecay f K) (hU' : LocUC (fun u => -f u) ω')
    (hD' : RDecay (fun u => -f u) K') : Eqv (HInt (fun u => -f u) hU' hD') (-HInt f hU hD) :=
  eqv_trans (HInt_congr hU' hD' (locuc_cmul _ hU) (rdecay_cmul' _ hD) fun u => eqv_symm (neg_m1 _)) (eqv_trans (HInt_cmul _ hU hD _ _) (neg_m1 _))

/-! ### The bounds on `w` -/

theorem norm_hf_le : R.Le (n1 hf) (R.ofQ (qn 1)) :=
  R.le_of_eqv_of_le (n1_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 1))) (R.ofQ_le (Q.le_trans (Q.invSucc_le_one 1) (by decide))))

theorem norm_hfw {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) : R.Le (n1 (hf + -w)) (R.ofQ (qn (1 + S))) := bd_add norm_hf_le (bd_neg hS)

theorem norm_whf {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) : R.Le (n1 (w + -hf)) (R.ofQ (qn (S + 1))) := bd_add hS (bd_neg norm_hf_le)

theorem re_w_ge {j : Nat} {w : C} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re :=
  R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_left (sigP_facts j).1)) hσ

theorem re_whf_ge {j : Nat} {w : C} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) : R.Le (R.ofQ (invSucc (2 * j + 1))) (w + -hf).re := by
  have q : Q.Eqv (sigP j + invSucc (2 * j + 1) + -invSucc 1) (invSucc (2 * j + 1) + invSucc (2 * j + 1)) := by
    unfold sigP; pring
  show R.Le _ (w.re + -R.ofQ (invSucc 1))
  exact R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right (Q.invSucc_nonneg (2 * j + 1)))) (R.le_trans (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm' q)))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (sigP j + invSucc (2 * j + 1) + -invSucc 1)) (e2 := .add (.const (sigP j + invSucc (2 * j + 1))) (.neg (.const (invSucc 1))))
      fun _ => Q.eqv_refl' _)) (R.add_le_add hσ (R.le_refl _))))

/-! ### The functional equation -/

/-- **`Λ₀(w) = ∫_0^∞ (e^{wu} + e^{(1/2−w)u}) ψ(e^u) du`**, defined for every `w`. -/
def Lam0 (w : C) {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) : C :=
  HInt (Gv w hS) (Gv_locuc w hS) (Gv_rdecay w hS) + HInt (Gv (hf + -w) (norm_hfw hS)) (Gv_locuc _ (norm_hfw hS)) (Gv_rdecay _ (norm_hfw hS))

/-- **The completed zeta function, folded**: for `Re w > 1/2`, `π^{−w}Γ(w)ζ(2w) = Λ₀(w) + (1/2)(1/(w − 1/2) − 1/w)`. -/
theorem fe_mellin {j S : Nat} {w : C} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) (hS : R.Le (n1 w) (R.ofQ (qn S))) :
    Eqv ((cexp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) * zeta j (w + w) (zhalf_of hσ))
      (Lam0 w hS + hf * (invA (w + -hf) (apart_of_re (re_whf_ge hσ)) + -invA w (apart_of_re (re_w_ge hσ)))) := by
  have M := mellin_psi hσ hS
  refine eqv_trans (eqv_symm M) ?_
  unfold LInt Lam0
  have hS' := norm_hfw hS
  have hda := re_whf_ge hσ
  have hdw := re_w_ge hσ
  have hSa := norm_whf hS
  have A1 := HInt_congr_nonneg (locuc_tsum (fun m => thT_locuc w m) (thT_tpb hσ hS)) (rdecay_of (tdecay_tsum (thT_tpb hσ hS))) (Gv_locuc w hS) (Gv_rdecay w hS)
    fun u hu => eqv_trans (Fpos_eqv hσ hS u (qt_dbound (R.abs_le_bound1P u))) (eqv_symm (Gv_eqv w hS hu (qt_dbound (R.abs_le_bound1P u))))
  have Ua := eL_locuc (w + -hf)
  have Da := eL_rdecay hda hSa
  have Uw := locuc_negf (eL_locuc w)
  have Dw := rdecay_negf (eL_rdecay hdw hS)
  have U2 := locuc_add Ua Uw
  have D2 := rdecay_add Da Dw
  have U3 := locuc_cmul hf U2
  have D3 := rdecay_cmul' hf D2
  have U4 := locuc_add (Gv_locuc _ hS') U3
  have D4 := rdecay_add (Gv_rdecay _ hS') D3
  have A2 := HInt_congr_nonneg (locuc_neg (locuc_tsum (fun m => thT_locuc w m) (thT_tpb hσ hS))) (rdecay_neg (tdecay_tsum (thT_tpb hσ hS))) U4 D4
    fun u hu => fold_pt hσ hS hS' hu
  have A3 := HInt_add (Gv_locuc _ hS') (Gv_rdecay _ hS') U3 D3 U4 D4
  have A4 := HInt_cmul hf U2 D2 U3 D3
  have A5 := HInt_add Ua Da Uw Dw U2 D2
  have A6 := HInt_neg (eL_locuc w) (eL_rdecay hdw hS) Uw Dw
  have I1 := HInt_eL hda hSa
  have I2 := HInt_eL hdw hS
  exact eqv_trans (add_respects A1 (eqv_trans A2 (eqv_trans A3 (add_respects (eqv_refl _) (eqv_trans A4 (mul_respects (eqv_refl _)
    (eqv_trans A5 (add_respects I1 (eqv_trans A6 (neg_respects I2)))))))))) (eqv_symm (add_assoc' _ _ _))

/-- The polar part `P(w) = (1/2)(1/(w − 1/2) − 1/w)`. -/
def Pol (w : C) (a0 : Apart0 w) (a1 : Apart0 (w + -hf)) : C := hf * (invA (w + -hf) a1 + -invA w a0)

/-- **The completed zeta function** `Λ(w) = Λ₀(w) + P(w)` (with `s = 2w`), defined for every `w` apart from `0` and `1/2`. -/
def LamC (w : C) {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) (a0 : Apart0 w) (a1 : Apart0 (w + -hf)) : C := Lam0 w hS + Pol w a0 a1

/-- **`Λ` continues `π^{−w}Γ(w)ζ(2w)`** from `Re w > 1/2`. -/
theorem LamC_eq {j S : Nat} {w : C} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) (hS : R.Le (n1 w) (R.ofQ (qn S))) (a0 : Apart0 w)
    (a1 : Apart0 (w + -hf)) : Eqv ((cexp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) * zeta j (w + w) (zhalf_of hσ)) (LamC w hS a0 a1) := by
  refine eqv_trans (fe_mellin hσ hS) (add_respects (eqv_refl _) ?_)
  unfold Pol
  exact mul_respects (eqv_refl _) (add_respects (inv_resp (eqv_refl _) _ _) (neg_respects (inv_resp (eqv_refl _) _ _)))

end C

end TDLean.PureReal
