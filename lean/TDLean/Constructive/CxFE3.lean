/-
  TDLean.Constructive.CxFE3 -- **the functional equation**: splitting the Mellin integral
  `∫_ℝ e^{wu} ψ(e^u) du = π^{−w}Γ(w)ζ(2w)` at `0` and folding the left half with the `θ`
  transformation gives, for `Re w > 1/2`,
  `π^{−w}Γ(w)ζ(2w) = ∫_0^∞ (e^{wu} + e^{(1/2−w)u}) ψ(e^u) du + (1/2)(1/(w−1/2) − 1/w)`,
  where the right side is defined for every `w` (apart from `0`, `1/2`) and is visibly
  symmetric under `w ↦ 1/2 − w`, i.e. `s ↦ 1 − s` for `s = 2w`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFE2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

macro "qrh" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try unfold invSucc); simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

namespace Cx

/-- `1/2`. -/
abbrev hf : Cx := ofR (R.ofQ (invSucc 1))

theorem fe_s1_alg (B : Cx) : Eqv B (hf * ((ofR (R.ofQ 1) + (B + B)) + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [B.re, B.im]
      (e1 := (.var 0))
      (e2 := (.add (.mul (.const (invSucc 1)) (.add (.add (.const 1) (.add (.var 0) (.var 0))) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.add (.const 0) (.add (.var 1) (.var 1))) (.neg (.const 0))))))) fun v => by qrh,
    RE.eqv [B.re, B.im]
      (e1 := (.var 1))
      (e2 := (.add (.mul (.const (invSucc 1)) (.add (.add (.const 0) (.add (.var 1) (.var 1))) (.neg (.const 0)))) (.mul (.const 0) (.add (.add (.const 1) (.add (.var 0) (.var 0))) (.neg (.const 1)))))) fun v => by qrh⟩

theorem fe_s2_alg (Y : R) (A : Cx) :
    Eqv (hf * ((ofR Y * (ofR (R.ofQ 1) + (A + A))) + -ofR (R.ofQ 1)))
      (ofR Y * A + hf * (ofR Y + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [Y, A.re, A.im]
      (e1 := (.add (.mul (.const (invSucc 1)) (.add (.add (.mul (.var 0) (.add (.const 1) (.add (.var 1) (.var 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.add (.var 2) (.var 2)))))) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.add (.mul (.var 0) (.add (.const 0) (.add (.var 2) (.var 2)))) (.mul (.const 0) (.add (.const 1) (.add (.var 1) (.var 1))))) (.neg (.const 0)))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) fun v => by qrh,
    RE.eqv [Y, A.re, A.im]
      (e1 := (.add (.mul (.const (invSucc 1)) (.add (.add (.mul (.var 0) (.add (.const 0) (.add (.var 2) (.var 2)))) (.mul (.const 0) (.add (.const 1) (.add (.var 1) (.var 1))))) (.neg (.const 0)))) (.mul (.const 0) (.add (.add (.mul (.var 0) (.add (.const 1) (.add (.var 1) (.var 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.add (.var 2) (.var 2)))))) (.neg (.const 1))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))) (.add (.mul (.const (invSucc 1)) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 0) (.neg (.const 1))))))) fun v => by qrh⟩

theorem fe_fin_alg3 (E : Cx) (Y : R) (A : Cx) :
    Eqv (E * (ofR Y * A + hf * (ofR Y + -ofR (R.ofQ 1))))
      ((ofR Y * E) * A + hf * ((ofR Y * E) + -E)) :=
  ⟨RE.eqv [E.re, E.im, Y, A.re, A.im]
      (e1 := (.add (.mul (.var 0) (.add (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.var 4)))) (.add (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.neg (.mul (.var 1) (.add (.add (.mul (.var 2) (.var 4)) (.mul (.const 0) (.var 3))) (.add (.mul (.const (invSucc 1)) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 2) (.neg (.const 1))))))))))
      (e2 := (.add (.add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 3)) (.neg (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.const 0) (.var 0))) (.var 4)))) (.add (.mul (.const (invSucc 1)) (.add (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.var 0)))) (.neg (.mul (.const 0) (.add (.add (.mul (.var 2) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.var 1)))))))) fun v => by qrh,
    RE.eqv [E.re, E.im, Y, A.re, A.im]
      (e1 := (.add (.mul (.var 0) (.add (.add (.mul (.var 2) (.var 4)) (.mul (.const 0) (.var 3))) (.add (.mul (.const (invSucc 1)) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 2) (.neg (.const 1))))))) (.mul (.var 1) (.add (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.var 4)))) (.add (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0))))))))))
      (e2 := (.add (.add (.mul (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 4)) (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.const 0) (.var 0))) (.var 3))) (.add (.mul (.const (invSucc 1)) (.add (.add (.mul (.var 2) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.var 1)))) (.mul (.const 0) (.add (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.var 0))))))) fun v => by qrh⟩

theorem fe_negu_alg (w : Cx) (u : R) : Eqv (w * ofR (-u)) (-(w * ofR u)) :=
  ⟨RE.eqv [w.re, w.im, u]
      (e1 := (.add (.mul (.var 0) (.neg (.var 2))) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))) fun v => by qringc,
    RE.eqv [w.re, w.im, u]
      (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.neg (.var 2)))))
      (e2 := (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))) fun v => by qringc⟩

theorem fe_half_alg (w : Cx) (u : R) :
    Eqv ((hf + -w) * ofR u) (ofR (R.ofQ (invSucc 1) * u) + -(w * ofR u)) :=
  ⟨RE.eqv [w.re, w.im, u]
      (e1 := (.add (.mul (.add (.const (invSucc 1)) (.neg (.var 0))) (.var 2)) (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.const 0)))))
      (e2 := (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))))) fun v => by qrh,
    RE.eqv [w.re, w.im, u]
      (e1 := (.add (.mul (.add (.const (invSucc 1)) (.neg (.var 0))) (.const 0)) (.mul (.add (.const 0) (.neg (.var 1))) (.var 2))))
      (e2 := (.add (.const 0) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))))) fun v => by qrh⟩

theorem fe_half2_alg (w : Cx) (u : R) :
    Eqv (-((w + -hf) * ofR u)) (ofR (R.ofQ (invSucc 1) * u) + -(w * ofR u)) :=
  ⟨RE.eqv [w.re, w.im, u]
      (e1 := (.neg (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.var 2)) (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.const 0))))))
      (e2 := (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))))) fun v => by qrh,
    RE.eqv [w.re, w.im, u]
      (e1 := (.neg (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.const 0)) (.mul (.add (.var 1) (.neg (.const 0))) (.var 2)))))
      (e2 := (.add (.const 0) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))))) fun v => by qrh⟩

theorem fe_inv_alg (w : Cx) : Eqv (hf + -(hf + -w)) w :=
  ⟨RE.eqv [w.re, w.im]
      (e1 := (.add (.const (invSucc 1)) (.neg (.add (.const (invSucc 1)) (.neg (.var 0))))))
      (e2 := (.var 0)) fun v => by qrh,
    RE.eqv [w.re, w.im]
      (e1 := (.add (.const 0) (.neg (.add (.const 0) (.neg (.var 1))))))
      (e2 := (.var 1)) fun v => by qrh⟩

/-- **Solving the `θ` identity for `Ψ(−u)`**: `y(1 + 2A) = 1 + 2B` gives `B = yA + (y − 1)/2`. -/
theorem theta_solve {Y : R} {A B : Cx} (h : Eqv (ofR Y * Th A) (Th B)) :
    Eqv B (ofR Y * A + hf * (ofR Y + -ofR (R.ofQ 1))) :=
  eqv_trans (fe_s1_alg B) (eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_symm h)
    (eqv_refl _))) (fe_s2_alg Y A))

theorem thT_respects_u (w : Cx) (m : Nat) {u u' : R} (h : R.Eqv u u') : Eqv (thT w m u) (thT w m u') :=
  exp_respects (add_respects (mul_respects (eqv_refl _) (ofR_respects' h))
    (neg_respects (ofR_respects' (R.mul_respects (R.eqv_refl _) (R.exp_respects h)))))

theorem thT_respects_w {w w' : Cx} (h : Eqv w w') (m : Nat) (u : R) : Eqv (thT w m u) (thT w' m u) :=
  exp_respects (add_respects (mul_respects h (eqv_refl _)) (eqv_refl _))

/-- `e^{wu − π(m+1)²e^u} = e^{wu} · e^{−π(m+1)²e^u}`. -/
theorem thT_split (w : Cx) (m : Nat) (u : R) : Eqv (thT w m u) (exp (w * ofR u) * qt u m) :=
  eqv_trans (exp_add _ _) (mul_respects (eqv_refl _) (eqv_trans (exp_respects
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2⟩) (exp_ofR _)))

theorem Fneg_eqv {j S : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (u : R) {K j' : Nat} (hq : DBound (qt (-u)) K j') :
    Eqv (tsumF (thT w) (thT_tpb hσ hS) (-u)) (eL w u * dLim _ hq) := by
  unfold tsumF
  refine eqv_trans (dLim_congr _ (DBound_cmul (exp (w * ofR (-u))) hq) fun m => thT_split w m (-u))
    (eqv_trans (dLim_cmul _ hq _) (mul_respects (exp_respects (fe_negu_alg w u)) (eqv_refl _)))

theorem Gv_eqv (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {u : R} (hu : R.Le (R.ofQ 0) u)
    {K j' : Nat} (hq : DBound (qt u) K j') :
    Eqv (Gv v hS u) (exp (v * ofR u) * dLim _ hq) := by
  unfold Gv tsumR
  refine eqv_trans (dLim_congr _ (DBound_cmul (exp (v * ofR u)) hq) fun m =>
    eqv_trans (thT_respects_u v m (R.rpos_of_nonneg hu)) (thT_split v m u)) (dLim_cmul _ hq _)

theorem expY_eqv (w : Cx) (u : R) :
    Eqv (exp (ofR (R.ofQ (invSucc 1) * u) + -(w * ofR u))) (ofR (R.exp (R.ofQ (invSucc 1) * u)) * eL w u) :=
  eqv_trans (exp_add _ _) (mul_respects (exp_ofR _) (eqv_refl _))

/-- **The fold** (for `u ≥ 0`): `e^{−wu}ψ(e^{−u}) = e^{(1/2−w)u}ψ(e^u) + (e^{(1/2−w)u} − e^{−wu})/2`. -/
theorem fold_pt {j S S' : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : R.Le (norm (hf + -w)) (R.ofQ (mq S'))) {u : R}
    (hu : R.Le (R.ofQ 0) u) :
    Eqv (tsumF (thT w) (thT_tpb hσ hS) (-u))
      (Gv (hf + -w) hS' u + hf * (eL (w + -hf) u + -eL w u)) := by
  have b1 := R.abs_le_bound1 u
  have b2 : R.Le (R.abs (-u)) (R.ofQ (mq (R.bound u + 1))) := R.le_of_eqv_of_le (R.abs_neg_eqv u) b1
  have h1 := qt_dbound b1
  have h2 := qt_dbound b2
  have ts := theta_solve (theta_u b1 h1 h2)
  have eF := Fneg_eqv hσ hS u h2
  have eG := Gv_eqv (hf + -w) hS' hu h1
  generalize dLim _ h1 = A at ts eG
  generalize dLim _ h2 = B at ts eF
  refine eqv_trans eF (eqv_trans (mul_respects (eqv_refl _) ts) (eqv_trans (fe_fin_alg3 _ _ _)
    (eqv_symm (add_respects (eqv_trans eG (mul_respects (eqv_trans (exp_respects (fe_half_alg w u))
      (expY_eqv w u)) (eqv_refl _))) (mul_respects (eqv_refl _) (add_respects (eqv_trans
        (exp_respects (fe_half2_alg w u)) (expY_eqv w u)) (eqv_refl _)))))))

theorem Fpos_eqv {j S : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (u : R) {K j' : Nat} (hq : DBound (qt u) K j') :
    Eqv (tsumF (thT w) (thT_tpb hσ hS) u) (exp (w * ofR u) * dLim _ hq) := by
  unfold tsumF
  exact eqv_trans (dLim_congr _ (DBound_cmul (exp (w * ofR u)) hq) fun m => thT_split w m u)
    (dLim_cmul _ hq _)

/-! ## Decay and continuity data -/

theorem rdecay_cmul' (c : Cx) {f : R → Cx} {K : Nat} (hD : RDecay f K) :
    RDecay (fun u => c * f u) (cxM c * K) := fun n u hu =>
  R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (hD n u hu)) (R.le_of_eqv (RE.eqv [r2 n] (e1 := .mul (.const (mq (cxM c)))
      (.mul (.const (mq K)) (.var 0))) (e2 := .mul (.const (mq (cxM c * K))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = z; generalize cxM c = C
        unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))))

theorem rdecay_negf {f : R → Cx} {K : Nat} (hD : RDecay f K) : RDecay (fun u => -f u) K :=
  fun n u hu => R.le_of_eqv_of_le (norm_neg _) (hD n u hu)

theorem neg_m1 (x : Cx) : Eqv (-ofR (R.ofQ 1) * x) (-x) :=
  ⟨RE.eqv [x.re, x.im] (e1 := .add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.neg (.const 0)) (.var 1))))
      (e2 := .neg (.var 0)) fun v => by qringc,
   RE.eqv [x.re, x.im] (e1 := .add (.mul (.neg (.const 1)) (.var 1)) (.mul (.neg (.const 0)) (.var 0)))
      (e2 := .neg (.var 1)) fun v => by qringc⟩

theorem locuc_negf {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) :
    LocUC (fun u => -f u) (fun A k => ω A (cxM (-ofR (R.ofQ 1)) * (k + 1))) :=
  locuc_congr (fun u => neg_m1 (f u)) (locuc_cmul _ hU)

theorem HInt_neg {f : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω)
    (hD : RDecay f K) (hU' : LocUC (fun u => -f u) ω') (hD' : RDecay (fun u => -f u) K') :
    Eqv (HInt (fun u => -f u) hU' hD') (-HInt f hU hD) :=
  eqv_trans (HInt_congr hU' hD' (locuc_cmul _ hU) (rdecay_cmul' _ hD) fun u => eqv_symm (neg_m1 _))
    (eqv_trans (HInt_cmul _ hU hD _ _) (neg_m1 _))

/-! ## The bounds on `w` -/

theorem norm_hf_le : R.Le (norm hf) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))
    (R.ofQ_le (Q.le_trans (invSucc_le_one 1) (by unfold Q.Le mq ofInt; decide))))

theorem norm_hfw {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) :
    R.Le (norm (hf + -w)) (R.ofQ (mq (1 + S))) :=
  bd_add norm_hf_le (bd_neg hS)

theorem norm_whf {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) :
    R.Le (norm (w + -hf)) (R.ofQ (mq (S + 1))) :=
  bd_add hS (bd_neg norm_hf_le)

theorem re_w_ge {j : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) :
    R.Le (R.ofQ (invSucc (2 * j + 1))) w.re :=
  R.le_trans (R.ofQ_le (le_add_of_nonneg_left (sigP_facts j).1)) hσ

theorem re_whf_ge {j : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) :
    R.Le (R.ofQ (invSucc (2 * j + 1))) (w + -hf).re := by
  have q : Q.Eqv (sigP j + invSucc (2 * j + 1) + -invSucc 1) (invSucc (2 * j + 1) + invSucc (2 * j + 1)) := by
    unfold sigP Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  show R.Le _ (w.re + -R.ofQ (invSucc 1))
  refine R.le_trans (R.ofQ_le (le_add_of_nonneg_right (invSucc_nonneg (2 * j + 1)))) (R.le_trans
    (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm q))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (sigP j + invSucc (2 * j + 1) + -invSucc 1))
      (e2 := .add (.const (sigP j + invSucc (2 * j + 1))) (.neg (.const (invSucc 1))))
        fun _ => Q.eqv_refl _)) (R.add_le_add hσ (R.le_refl _))))

/-! ## The functional equation -/

/-- **`Λ₀(w) = ∫_0^∞ (e^{wu} + e^{(1/2−w)u}) ψ(e^u) du`**, defined for every `w`. -/
def Lam0 (w : Cx) {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) : Cx :=
  HInt (Gv w hS) (Gv_locuc w hS) (Gv_rdecay w hS) +
    HInt (Gv (hf + -w) (norm_hfw hS)) (Gv_locuc _ (norm_hfw hS)) (Gv_rdecay _ (norm_hfw hS))

/-- **The completed zeta function, folded**: for `Re w > 1/2`,
`π^{−w}Γ(w)ζ(2w) = Λ₀(w) + (1/2)(1/(w − 1/2) − 1/w)`. -/
theorem fe_mellin {j S : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv ((exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) * zeta j (w + w) (zhalf_of hσ))
      (Lam0 w hS + hf * (inv (w + -hf) (apart_of_re (re_whf_ge hσ)) +
        -inv w (apart_of_re (re_w_ge hσ)))) := by
  have M := mellin_psi hσ hS
  refine eqv_trans (eqv_symm M) ?_
  unfold LInt Lam0
  have hS' := norm_hfw hS
  have hda := re_whf_ge hσ
  have hdw := re_w_ge hσ
  have hSa := norm_whf hS
  -- the right half
  have A1 := HInt_congr_nonneg (locuc_tsum (fun m => thT_locuc w m) (thT_tpb hσ hS))
    (rdecay_of (tdecay_tsum (thT_tpb hσ hS))) (Gv_locuc w hS) (Gv_rdecay w hS) fun u hu =>
      eqv_trans (Fpos_eqv hσ hS u (qt_dbound (R.abs_le_bound1 u)))
        (eqv_symm (Gv_eqv w hS hu (qt_dbound (R.abs_le_bound1 u))))
  -- the left half, folded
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
  have A2 := HInt_congr_nonneg (locuc_neg (locuc_tsum (fun m => thT_locuc w m) (thT_tpb hσ hS)))
    (rdecay_neg (tdecay_tsum (thT_tpb hσ hS))) U4 D4 fun u hu => fold_pt hσ hS hS' hu
  have A3 := HInt_add (Gv_locuc _ hS') (Gv_rdecay _ hS') U3 D3 U4 D4
  have A4 := HInt_cmul hf U2 D2 U3 D3
  have A5 := HInt_add Ua Da Uw Dw U2 D2
  have A6 := HInt_neg (eL_locuc w) (eL_rdecay hdw hS) Uw Dw
  have I1 := HInt_eL hda hSa
  have I2 := HInt_eL hdw hS
  refine eqv_trans (add_respects A1 (eqv_trans A2 (eqv_trans A3 (add_respects (eqv_refl _)
    (eqv_trans A4 (mul_respects (eqv_refl _) (eqv_trans A5 (add_respects I1 (eqv_trans A6
      (neg_respects I2)))))))))) (eqv_symm (add_assoc' _ _ _))

/-- **The symmetry `w ↦ 1/2 − w`** (that is, `s ↦ 1 − s`) of `Λ₀`. -/
theorem Lam0_symm (w : Cx) {S S' : Nat} (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm (hf + -w)) (R.ofQ (mq S'))) : Eqv (Lam0 (hf + -w) hS') (Lam0 w hS) := by
  unfold Lam0
  have e1 : Eqv (HInt (Gv (hf + -w) hS') (Gv_locuc _ hS') (Gv_rdecay _ hS'))
      (HInt (Gv (hf + -w) (norm_hfw hS)) (Gv_locuc _ (norm_hfw hS)) (Gv_rdecay _ (norm_hfw hS))) :=
    HInt_congr _ _ _ _ fun u => dLim_congr _ _ fun m => eqv_refl _
  have e2 : Eqv (HInt (Gv (hf + -(hf + -w)) (norm_hfw hS')) (Gv_locuc _ (norm_hfw hS'))
      (Gv_rdecay _ (norm_hfw hS'))) (HInt (Gv w hS) (Gv_locuc w hS) (Gv_rdecay w hS)) :=
    HInt_congr _ _ _ _ fun u => dLim_congr _ _ fun m => thT_respects_w (fe_inv_alg w) m _
  exact eqv_trans (add_respects e1 e2) (add_comm' _ _)

theorem nn_mul_alg (z x : Cx) : Eqv ((-z) * (-x)) (z * x) :=
  ⟨RE.eqv [z.re, z.im, x.re, x.im]
      (e1 := .add (.mul (.neg (.var 0)) (.neg (.var 2))) (.neg (.mul (.neg (.var 1)) (.neg (.var 3)))))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) fun v => by qring,
   RE.eqv [z.re, z.im, x.re, x.im]
      (e1 := .add (.mul (.neg (.var 0)) (.neg (.var 3))) (.mul (.neg (.var 1)) (.neg (.var 2))))
      (e2 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) fun v => by qring⟩

theorem inv_neg' {z : Cx} (a : Apart0 z) (b : Apart0 (-z)) : Eqv (inv (-z) b) (-inv z a) :=
  inv_unique (mul_inv _ b) (eqv_trans (nn_mul_alg _ _) (mul_inv z a))

theorem fe_hw_alg (w : Cx) : Eqv ((hf + -w) + -hf) (-w) :=
  ⟨RE.eqv [w.re] (e1 := .add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.const (invSucc 1))))
      (e2 := .neg (.var 0)) fun v => by qrh,
   RE.eqv [w.im] (e1 := .add (.add (.const 0) (.neg (.var 0))) (.neg (.const 0)))
      (e2 := .neg (.var 0)) fun v => by qrh⟩

theorem fe_hw2_alg (w : Cx) : Eqv (hf + -w) (-(w + -hf)) :=
  ⟨RE.eqv [w.re] (e1 := .add (.const (invSucc 1)) (.neg (.var 0)))
      (e2 := .neg (.add (.var 0) (.neg (.const (invSucc 1))))) fun v => by qrh,
   RE.eqv [w.im] (e1 := .add (.const 0) (.neg (.var 0)))
      (e2 := .neg (.add (.var 0) (.neg (.const 0)))) fun v => by qrh⟩

theorem fe_pole_alg (A B : Cx) : Eqv (-A + -(-B)) (B + -A) :=
  ⟨RE.eqv [A.re, B.re] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qring,
   RE.eqv [A.im, B.im] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qring⟩

/-- The polar part `P(w) = (1/2)(1/(w − 1/2) − 1/w)`. -/
def Pol (w : Cx) (a0 : Apart0 w) (a1 : Apart0 (w + -hf)) : Cx := hf * (inv (w + -hf) a1 + -inv w a0)

/-- **`P(1/2 − w) = P(w)`.** -/
theorem Pol_symm (w : Cx) (a0 : Apart0 w) (a1 : Apart0 (w + -hf)) (b0 : Apart0 (hf + -w))
    (b1 : Apart0 ((hf + -w) + -hf)) : Eqv (Pol (hf + -w) b0 b1) (Pol w a0 a1) := by
  unfold Pol
  have n0 : Apart0 (-w) := b1.congr (fe_hw_alg w)
  have n1 : Apart0 (-(w + -hf)) := b0.congr (fe_hw2_alg w)
  have e1 : Eqv (inv ((hf + -w) + -hf) b1) (-inv w a0) :=
    eqv_trans (inv_respects (fe_hw_alg w) b1 n0) (inv_neg' a0 n0)
  have e2 : Eqv (inv (hf + -w) b0) (-inv (w + -hf) a1) :=
    eqv_trans (inv_respects (fe_hw2_alg w) b0 n1) (inv_neg' a1 n1)
  exact mul_respects (eqv_refl _) (eqv_trans (add_respects e1 (neg_respects e2)) (fe_pole_alg _ _))

/-- **The completed zeta function** `Λ(w) = Λ₀(w) + P(w)` (with `s = 2w`), defined for every `w`
apart from `0` and `1/2`. -/
def LamC (w : Cx) {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) (a0 : Apart0 w)
    (a1 : Apart0 (w + -hf)) : Cx := Lam0 w hS + Pol w a0 a1

/-- **The functional equation `Λ(1/2 − w) = Λ(w)`**, i.e. `Λ(1 − s) = Λ(s)`. -/
theorem LamC_symm (w : Cx) {S S' : Nat} (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm (hf + -w)) (R.ofQ (mq S'))) (a0 : Apart0 w) (a1 : Apart0 (w + -hf))
    (b0 : Apart0 (hf + -w)) (b1 : Apart0 ((hf + -w) + -hf)) :
    Eqv (LamC (hf + -w) hS' b0 b1) (LamC w hS a0 a1) :=
  add_respects (Lam0_symm w hS hS') (Pol_symm w a0 a1 b0 b1)

/-- **`Λ` continues `π^{−w}Γ(w)ζ(2w)`** from `Re w > 1/2`. -/
theorem LamC_eq {j S : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (a0 : Apart0 w) (a1 : Apart0 (w + -hf)) :
    Eqv ((exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) * zeta j (w + w) (zhalf_of hσ))
      (LamC w hS a0 a1) := by
  refine eqv_trans (fe_mellin hσ hS) (add_respects (eqv_refl _) ?_)
  unfold Pol
  exact mul_respects (eqv_refl _) (add_respects (inv_respects (eqv_refl _) _ _)
    (neg_respects (inv_respects (eqv_refl _) _ _)))

end Cx

end TDLean.Constructive
