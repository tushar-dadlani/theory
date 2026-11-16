/-
  TDLean.PureReal.CRSVert308 -- **H258: the vertical piece converted, with no axioms at all** (the parts of `TDLean.Constructive.CxRSVert` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave305.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEEmod308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## Conjugation of `Ψ` -/

theorem DK_conj {Kk : Nat} {u : C} (hu : DK Kk u) : DK Kk (conj u) :=
  R.le_of_le_of_eqv hu (conj_exp u).1

theorem tmC_conj (n : Nat) (u : C) : Eqv (conj (tmC n u)) (tmC n (conj u)) :=
  eqv_trans (conj_exp _) (cexp_respects (eqv_trans (conj_mul' _ _)
    (mul_respects (eqv_trans (conj_neg' _) (neg_respects (conj_ofR' _))) (conj_exp u))))

/-- **`conj Ψ(u) = Ψ(conj u)`.** -/
theorem Psi_conj {Kk : Nat} {u : C} (hu : DK Kk u) :
    Eqv (conj (Psi Kk u hu)) (Psi Kk (conj u) (DK_conj hu)) :=
  eqv_trans (eqv_symm (dLim_conj (tmC_dbound (D := DK Kk) (Kk := Kk) (fun _ h => h) hu)
    (dbound_conj (tmC_dbound (D := DK Kk) (Kk := Kk) (fun _ h => h) hu))))
    (dLim_congr _ _ fun n => tmC_conj n u)

/-! ## Ring identities -/

/-- `0` as a complex number. -/
abbrev cZ : C := ofR (R.ofQ 0)

theorem hfw_alg (w u : C) : Eqv ((hf + -w) * -u) ((w + -hf) * u) :=
  CE.eqvQ [w, u] (e1 := .mul (.add (.ofQ (invSucc 1)) (.neg (.var 0))) (.neg (.var 1)))
    (e2 := .mul (.add (.var 0) (.neg (.ofQ (invSucc 1)))) (.var 1)) (by decide +kernel) (by decide +kernel)

theorem wsplit_alg (w u : C) : Eqv (w * u) ((w + -hf) * u + hf * u) :=
  CE.eqvQ [w, u] (e1 := .mul (.var 0) (.var 1))
    (e2 := .add (.mul (.add (.var 0) (.neg (.ofQ (invSucc 1)))) (.var 1)) (.mul (.ofQ (invSucc 1)) (.var 1)))
    (by decide +kernel) (by decide +kernel)

theorem negconj_ci_alg (X : C) : Eqv (-conj (X * I)) (conj X * I) :=
  CE.eqvQ [X] (e1 := .neg (.conj (.mul (.var 0) .I))) (e2 := .mul (.conj (.var 0)) .I)
    (by decide +kernel) (by decide +kernel)

/-- The algebra of the segment identity: `A(BP + ½(B − 1))·i + ½ i (A − AB) = ABP·i`. -/
theorem seg_alg (A B P : C) :
    Eqv ((A * (B * P + hf * (B + -ofR (R.ofQ 1)))) * I + hf * I * (A + -(A * B))) (((A * B) * P) * I) :=
  CE.eqvQ [A, B, P]
    (e1 := .add (.mul (.mul (.var 0) (.add (.mul (.var 1) (.var 2))
        (.mul (.ofQ (invSucc 1)) (.add (.var 1) (.neg (.ofQ 1)))))) .I)
      (.mul (.mul (.ofQ (invSucc 1)) .I) (.add (.var 0) (.neg (.mul (.var 0) (.var 1))))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) .I) (by decide +kernel) (by decide +kernel)

theorem eEpt_alg (c V X : C) : Eqv ((c * I) * V + cZ * X) (c * (I * V)) :=
  CE.eqvQ [c, V, X] (e1 := .add (.mul (.mul (.var 0) .I) (.var 1)) (.mul (.ofQ 0) (.var 2)))
    (e2 := .mul (.var 0) (.mul .I (.var 1))) (by decide +kernel) (by decide +kernel)

theorem eEpt0_alg (c X : C) : Eqv (c * ofR (R.ofQ 0) + cZ * X) (ofR (R.ofQ 0)) :=
  CE.eqvQ [c, X] (e1 := .add (.mul (.var 0) (.ofQ 0)) (.mul (.ofQ 0) (.var 1)))
    (e2 := .ofQ 0) (by decide +kernel) (by decide +kernel)

/-- The derivative identity: `w E₁ (w−½)i − (w−½) E₂ w i = 2w(w−½)·½ i (E₁ − E₂)`. -/
theorem gf_alg (w E1 E2 X : C) :
    Eqv (w * (E1 * ((w + -hf) * I * ofR (R.ofQ 1) + cZ * X)) +
        (-(w + -hf)) * (E2 * (w * I * ofR (R.ofQ 1) + cZ * X)))
      ((ofR (R.ofQ 2) * (w * (w + -hf))) * (hf * I * (E1 + -E2))) :=
  CE.eqvQ [w, E1, E2, X]
    (e1 := .add (.mul (.var 0) (.mul (.var 1) (.add (.mul (.mul (.add (.var 0) (.neg (.ofQ (invSucc 1)))) .I)
        (.ofQ 1)) (.mul (.ofQ 0) (.var 3)))))
      (.mul (.neg (.add (.var 0) (.neg (.ofQ (invSucc 1))))) (.mul (.var 2) (.add (.mul (.mul (.var 0) .I)
        (.ofQ 1)) (.mul (.ofQ 0) (.var 3))))))
    (e2 := .mul (.mul (.ofQ 2) (.mul (.var 0) (.add (.var 0) (.neg (.ofQ (invSucc 1))))))
      (.mul (.mul (.ofQ (invSucc 1)) .I) (.add (.var 1) (.neg (.var 2)))))
    (by decide +kernel) (by decide +kernel)

theorem gf0_alg (w : C) : Eqv (w * ofR (R.ofQ 1) + (-(w + -hf)) * ofR (R.ofQ 1)) hf :=
  CE.eqvQ [w] (e1 := .add (.mul (.var 0) (.ofQ 1)) (.mul (.neg (.add (.var 0) (.neg (.ofQ (invSucc 1))))) (.ofQ 1)))
    (e2 := .ofQ (invSucc 1)) (by decide +kernel) (by decide +kernel)

theorem gfphi_alg (w A E : C) : Eqv (w * A + (-(w + -hf)) * E) (w * A + -((w + -hf) * E)) :=
  CE.eqvQ [w, A, E]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.neg (.add (.var 0) (.neg (.ofQ (invSucc 1))))) (.var 2)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.add (.var 0) (.neg (.ofQ (invSucc 1)))) (.var 2))))
    (by decide +kernel) (by decide +kernel)

theorem lz_alg (C0 E J D : C) : Eqv (-C0 + E + J + (C0 + D)) (J + D + E) :=
  CE.eqvQ [C0, E, J, D] (e1 := .add (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.add (.var 0) (.var 3)))
    (e2 := .add (.add (.var 2) (.var 3)) (.var 1)) (by decide +kernel) (by decide +kernel)

theorem xi_alg (w J D E : C) :
    Eqv ((ofR (R.ofQ 2) * (w * (w + -hf))) * (J + D + E) + hf)
      ((ofR (R.ofQ 2) * (w * (w + -hf))) * (J + D) + ((ofR (R.ofQ 2) * (w * (w + -hf))) * E + hf)) :=
  CE.eqvQ [w, J, D, E]
    (e1 := .add (.mul (.mul (.ofQ 2) (.mul (.var 0) (.add (.var 0) (.neg (.ofQ (invSucc 1))))))
        (.add (.add (.var 1) (.var 2)) (.var 3))) (.ofQ (invSucc 1)))
    (e2 := .add (.mul (.mul (.ofQ 2) (.mul (.var 0) (.add (.var 0) (.neg (.ofQ (invSucc 1))))))
        (.add (.var 1) (.var 2)))
      (.add (.mul (.mul (.ofQ 2) (.mul (.var 0) (.add (.var 0) (.neg (.ofQ (invSucc 1)))))) (.var 3))
        (.ofQ (invSucc 1))))
    (by decide +kernel) (by decide +kernel)

theorem hfcancel_alg (G : C) : Eqv ((G + -hf) + hf) G :=
  CE.eqvQ [G] (e1 := .add (.add (.var 0) (.neg (.ofQ (invSucc 1)))) (.ofQ (invSucc 1))) (e2 := .var 0)
    (by decide +kernel) (by decide +kernel)

/-! ## The segment -/

/-- `i·y = (0, y)`. -/
theorem ci_pt (y : R) : Eqv (I * ofR y) (⟨R.ofQ 0, y⟩ : C) :=
  ⟨RE.eqvQ [y] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (e2 := .const 0)
      (by decide +kernel),
   RE.eqvQ [y] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (e2 := .var 0)
      (by decide +kernel)⟩

/-- `conj (0, y) = −(0, y)`. -/
theorem conj_pt (y : R) : Eqv (conj (⟨R.ofQ 0, y⟩ : C)) (-(⟨R.ofQ 0, y⟩ : C)) :=
  ⟨RE.eqvQ [] (e1 := .const 0) (e2 := .neg (.const 0)) (by decide +kernel), R.eqv_refl _⟩

/-- The clamp of the strip is the identity on the segment. -/
theorem clS_pt {φ : Q} {y : R} (hy0 : R.Le (R.ofQ 0) y) (hy1 : R.Le y (R.ofQ φ)) :
    Eqv (clS φ (⟨R.ofQ 0, y⟩ : C)) (⟨R.ofQ 0, y⟩ : C) :=
  ⟨R.rpos_of_nonneg (R.le_refl _), R.clampQ_eqv hy0 hy1⟩

section Vert

variable {φ b : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (hB : BoxLow b Kk) (hb : Q.Le 0 b)
  {Bb : Nat} (hbB : Q.Le b (qn Bb)) {m : Nat} (hm : Q.Le (qn 4 * rho m) 1) {K : Nat}
  (hK : Q.Le (yK m (K + 1) + qn 4 * rho m) b) (hφK : Q.Le φ (yK m (K + 1))) (hφb : Q.Le φ b)

include hB hb hbB hm hK hφK hφb in
/-- **The segment integrand of `w` is minus the conjugate of that of `w' = conj(½ − w)`, up to the
elementary term `½ i (e^{i(w−½)y} − e^{iwy})`.** -/
theorem seg_pt (w : C) {y : R} (hy0 : R.Le (R.ofQ 0) y) (hy1 : R.Le y (R.ofQ φ)) :
    Eqv (Hth w φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : C) * I)
      (-conj (Hth (conj (hf + -w)) φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : C) * I) +
        hf * I * (cexp ((w + -hf) * (⟨R.ofQ 0, y⟩ : C)) + -cexp (w * (⟨R.ofQ 0, y⟩ : C)))) := by
  have hz : BoxS b (⟨R.ofQ 0, y⟩ : C) := box_vert hφb hy0 hy1
  have hDK : DK Kk (⟨R.ofQ 0, y⟩ : C) := hB _ hz
  have ecl : Eqv (clS φ (⟨R.ofQ 0, y⟩ : C)) (⟨R.ofQ 0, y⟩ : C) := clS_pt hy0 hy1
  have hH : Eqv (Hth w φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : C))
      (cexp (w * (⟨R.ofQ 0, y⟩ : C)) * Psi Kk (⟨R.ofQ 0, y⟩ : C) hDK) :=
    mul_respects (cexp_respects (mul_respects (eqv_refl _) ecl)) (Psi_respects ecl _ _)
  have hH' : Eqv (Hth (conj (hf + -w)) φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : C))
      (cexp (conj (hf + -w) * (⟨R.ofQ 0, y⟩ : C)) * Psi Kk (⟨R.ofQ 0, y⟩ : C) hDK) :=
    mul_respects (cexp_respects (mul_respects (eqv_refl _) ecl)) (Psi_respects ecl _ _)
  have hFE : Eqv (Psi Kk (-(⟨R.ofQ 0, y⟩ : C)) (hB _ (BoxS_neg hz)))
      (cexp (hf * (⟨R.ofQ 0, y⟩ : C)) * Psi Kk (⟨R.ofQ 0, y⟩ : C) hDK + hf * (cexp (hf * (⟨R.ofQ 0, y⟩ : C)) + -ofR (R.ofQ 1))) :=
    theta_fe_arc hB hb hbB hm hK hφK hy0 hy1 hz
  have hcP : Eqv (conj (Psi Kk (⟨R.ofQ 0, y⟩ : C) hDK)) (Psi Kk (-(⟨R.ofQ 0, y⟩ : C)) (hB _ (BoxS_neg hz))) :=
    eqv_trans (Psi_conj hDK) (Psi_respects (conj_pt y) _ _)
  have hw : Eqv (conj (conj (hf + -w)) * conj (⟨R.ofQ 0, y⟩ : C)) ((w + -hf) * (⟨R.ofQ 0, y⟩ : C)) :=
    eqv_trans (mul_respects (conj_conj' _) (conj_pt y)) (hfw_alg w _)
  have hcH : Eqv (conj (Hth (conj (hf + -w)) φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : C)))
      (cexp ((w + -hf) * (⟨R.ofQ 0, y⟩ : C)) * Psi Kk (-(⟨R.ofQ 0, y⟩ : C)) (hB _ (BoxS_neg hz))) :=
    eqv_trans (conj_resp2 hH') (eqv_trans (conj_mul' _ _) (mul_respects
      (eqv_trans (conj_exp _) (cexp_respects (eqv_trans (conj_mul' _ _) hw))) hcP))
  have hE : Eqv (cexp (w * (⟨R.ofQ 0, y⟩ : C))) (cexp ((w + -hf) * (⟨R.ofQ 0, y⟩ : C)) * cexp (hf * (⟨R.ofQ 0, y⟩ : C))) :=
    eqv_trans (cexp_respects (wsplit_alg w _)) (cexp_add _ _)
  have hR : Eqv (-conj (Hth (conj (hf + -w)) φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : C) * I) +
        hf * I * (cexp ((w + -hf) * (⟨R.ofQ 0, y⟩ : C)) + -cexp (w * (⟨R.ofQ 0, y⟩ : C))))
      ((cexp ((w + -hf) * (⟨R.ofQ 0, y⟩ : C)) * (cexp (hf * (⟨R.ofQ 0, y⟩ : C)) * Psi Kk (⟨R.ofQ 0, y⟩ : C) hDK +
          hf * (cexp (hf * (⟨R.ofQ 0, y⟩ : C)) + -ofR (R.ofQ 1)))) * I +
        hf * I * (cexp ((w + -hf) * (⟨R.ofQ 0, y⟩ : C)) +
          -(cexp ((w + -hf) * (⟨R.ofQ 0, y⟩ : C)) * cexp (hf * (⟨R.ofQ 0, y⟩ : C))))) :=
    add_respects (eqv_trans (negconj_ci_alg _) (mul_respects (eqv_trans hcH (mul_respects (eqv_refl _) hFE))
      (eqv_refl _))) (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects hE)))
  have hL : Eqv (Hth w φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : C) * I)
      (((cexp ((w + -hf) * (⟨R.ofQ 0, y⟩ : C)) * cexp (hf * (⟨R.ofQ 0, y⟩ : C))) * Psi Kk (⟨R.ofQ 0, y⟩ : C) hDK) * I) :=
    eqv_trans (mul_respects hH (eqv_refl _)) (mul_respects (mul_respects hE (eqv_refl _)) (eqv_refl _))
  exact eqv_trans hL (eqv_symm (eqv_trans hR (seg_alg _ _ _)))

/-! ## The elementary integrand -/

/-- The elementary integrand `½ i (e^{i(w−½)t} − e^{iwt})` along the reals. -/
def elI (w : C) (t : R) : C := hf * I * (eE ((w + -hf) * I) cZ t + -eE (w * I) cZ t)

/-- Its modulus of uniform continuity on `[−M, M]`. -/
abbrev ωEl (w : C) (M : Nat) : Nat → Nat := fun k =>
  ωEU ((w + -hf) * I) cZ M (2 * (cxM (hf * I) * (k + 1)) + 1) + ωEU (w * I) cZ M (2 * (cxM (hf * I) * (k + 1)) + 1)

theorem elI_uci (w : C) {M : Nat} (hM : 1 ≤ M) : UCI (elI w) M (ωEl w M) := by
  have h := uci_cmul (hf * I) (uci_sub (eE_uci' ((w + -hf) * I) cZ hM) (eE_uci' (w * I) cZ hM))
  exact h

theorem uci_negc {g : R → C} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) : UCI (fun t => -conj (g t)) M ω :=
  uci_neg (uci_conj hg)

/-- **`E₁(w) = ∫₀^φ ½ i (e^{i(w−½)t} − e^{iwt}) dt`.** -/
def Ev1 (w : C) {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) : C :=
  intI (elI w) (elI_uci w (M := 0 + 1 + Bb) (Nat.le_add_right 1 Bb)) (rHS_bd 0 hφ hbB).y1 (rHS_bd 0 hφ hbB).y2

/-- `e^{c i y + 0·e^y} = e^{c (0, y)}`. -/
theorem eE_pt (c : C) (y : R) : Eqv (eE (c * I) cZ y) (cexp (c * (⟨R.ofQ 0, y⟩ : C))) :=
  cexp_respects (eqv_trans (eEpt_alg c _ _) (mul_respects (eqv_refl _) (ci_pt y)))

/-- `e^{c·0 + 0·e^0} = 1`. -/
theorem eE_pt0 (c : C) : Eqv (eE c cZ (R.ofQ 0)) (ofR (R.ofQ 1)) :=
  eqv_trans (cexp_respects (eEpt0_alg c _)) cexp_zero

include hB hb hbB hm hK hφK hφb in
/-- **`V(w) = −conj V(conj(½ − w)) + E₁(w)`**: the vertical piece converted. -/
theorem vpiece_fe (w : C) {S S' : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (hS' : R.Le (n1 (conj (hf + -w))) (R.ofQ (qn S'))) (hφB : Q.Le φ (qn Bb)) :
    Eqv (vpiece (Hth w φ hc (Q.le_of_lt hφ)) hφ hφB (Hth_ucs hS hc hφ hφB 0))
      (-conj (vpiece (Hth (conj (hf + -w)) φ hc (Q.le_of_lt hφ)) hφ hφB (Hth_ucs hS' hc hφ hφB 0)) +
        Ev1 w hφ hφB) := by
  unfold vpiece Ev1
  have hN := uci_negc (vp_uci (Hth_ucs hS' hc hφ hφB 0) (Q.le_refl _) (Q.le_of_lt (rHS 0 hφ).hx) (0 + 1 + Bb))
  have hU2 := uci_add hN (elI_uci w (M := 0 + 1 + Bb) (Nat.le_add_right 1 Bb))
  refine eqv_trans (intI_congr_on _ hU2 (rHS_bd 0 hφ hφB).y1 (rHS_bd 0 hφ hφB).y2 (rHS_bd 0 hφ hφB).y1
    (rHS_bd 0 hφ hφB).y2 (Q.le_of_lt hφ) ?_) ?_
  · intro q h0 h1
    have hy0 : R.Le (R.ofQ 0) (R.ofQ q) := R.ofQ_le h0
    have hy1 : R.Le (R.ofQ q) (R.ofQ φ) := R.ofQ_le h1
    have ev : Eqv (vp (rHS 0 hφ).x1 (rHS 0 hφ).y1 (rHS 0 hφ).y2 (R.ofQ q)) (⟨R.ofQ 0, R.ofQ q⟩ : C) :=
      ⟨R.eqv_refl _, R.clampQ_eqv hy0 hy1⟩
    have hel : Eqv (elI w (R.ofQ q))
        (hf * I * (cexp ((w + -hf) * (⟨R.ofQ 0, R.ofQ q⟩ : C)) + -cexp (w * (⟨R.ofQ 0, R.ofQ q⟩ : C)))) :=
      mul_respects (eqv_refl _) (add_respects (eE_pt _ _) (neg_respects (eE_pt _ _)))
    refine eqv_trans (mul_respects (Hth_respects _ _ hc _ ev) (eqv_refl _))
      (eqv_trans (seg_pt hc hφ hB hb hbB hm hK hφK hφb w hy0 hy1) ?_)
    exact add_respects (neg_respects (conj_resp2 (mul_respects (Hth_respects _ _ hc _ (eqv_symm ev))
      (eqv_refl _)))) (eqv_symm hel)
  · exact eqv_trans (intI_add hN (elI_uci w (M := 0 + 1 + Bb) (Nat.le_add_right 1 Bb)) hU2 _ _)
      (add_respects (intI_negc _ hN _ _) (eqv_refl _))

/-! ## The elementary integral -/

theorem hasDerivRM_add {G1 G2 g1 g2 : R → C} {M : Nat} {ω1 ω2 : Nat → Nat} (h1 : HasDerivRM G1 g1 M ω1)
    (h2 : HasDerivRM G2 g2 M ω2) :
    HasDerivRM (fun t => G1 t + G2 t) (fun t => g1 t + g2 t) M
      (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) := by
  intro k x h hx hh hs
  have e1 := h1 (2 * k + 1) x h hx hh (R.le_trans hs (R.ofQ_le (Q.invSucc_anti
    (Nat.le_add_right _ _))))
  have e2 := h2 (2 * k + 1) x h hx hh (R.le_trans hs (R.ofQ_le (Q.invSucc_anti
    (Nat.le_add_left _ _))))
  refine R.le_of_eqv_of_le (n1_respects (addr_alg _ _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add e1 e2) (R.le_of_eqv ?_)))
  exact RE.eqv [R.abs h] (e1 := .add (.mul (.const (invSucc (2 * k + 1))) (.var 0))
    (.mul (.const (invSucc (2 * k + 1))) (.var 0))) (e2 := .mul (.const (invSucc k)) (.var 0))
    fun vv => by show Q.Eqv (((invSucc (2 * k + 1)) * (vv 0)) + ((invSucc (2 * k + 1)) * (vv 0))) ((invSucc k) * (vv 0)); generalize vv 0 = v0; pring

theorem hasDerivRM_cmul (c : C) {G g : R → C} {M : Nat} {ω : Nat → Nat} (h : HasDerivRM G g M ω) :
    HasDerivRM (fun t => c * G t) (fun t => c * g t) M (fun k => ω (cxM c * (k + 1))) := by
  intro k x hx' hx hh hs
  have e := h (cxM c * (k + 1)) x hx' hx hh hs
  refine R.le_of_eqv_of_le (n1_respects (cmulr_alg _ _ _ _ _)) (R.le_trans (n1_mul_le_ofQ
    (n1_le_cxM c)) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) e) ?_))
  have ha := R.abs_nonneg hx'
  generalize R.abs hx' = n at ha ⊢
  exact R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .mul (.const (qn (cxM c))) (.mul (.const (invSucc (cxM c * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (qn (cxM c) * invSucc (cxM c * (k + 1)))) (.var 0))
    fun vv => by show Q.Eqv ((qn (cxM c)) * ((invSucc (cxM c * (k + 1))) * (vv 0))) ((qn (cxM c) * invSucc (cxM c * (k + 1))) * (vv 0)); generalize vv 0 = v0; generalize cxM c = A; pring))
    (R.mul_le_mul_right_r (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _))) ha)

theorem hasDerivRM_congr {G g g' : R → C} {M : Nat} {ω : Nat → Nat} (h : HasDerivRM G g M ω)
    (e : ∀ t, Eqv (g t) (g' t)) : HasDerivRM G g' M ω :=
  fun k x hx' hx hh hs => R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _)
    (neg_respects (mul_respects (eqv_symm (e x)) (eqv_refl _))))) (h k x hx' hx hh hs)

/-- The antiderivative `G(t) = w e^{i(w−½)t} − (w − ½) e^{iwt}`. -/
def Gf (w : C) (t : R) : C := w * eE ((w + -hf) * I) cZ t + (-(w + -hf)) * eE (w * I) cZ t

theorem Gf_resp (w : C) {x y : R} (e : R.Eqv x y) : Eqv (Gf w x) (Gf w y) :=
  add_respects (mul_respects (eqv_refl _) (eE_resp _ _ _ _ e)) (mul_respects (eqv_refl _) (eE_resp _ _ _ _ e))

/-- **`G′ = 2w(w − ½)·½ i (e^{i(w−½)t} − e^{iwt})`.** -/
theorem Gf_deriv (w : C) (M : Nat) :
    ∃ ω, HasDerivRM (Gf w) (fun t => (ofR (R.ofQ 2) * (w * (w + -hf))) * elI w t) M ω :=
  ⟨_, hasDerivRM_congr (hasDerivRM_add (hasDerivRM_cmul w (eE_hasDerivRM' ((w + -hf) * I) cZ M))
    (hasDerivRM_cmul (-(w + -hf)) (eE_hasDerivRM' (w * I) cZ M))) fun t => gf_alg w _ _ (cexp (ofR t))⟩

/-- **`2w(w − ½) E₁(w) = G(φ) − G(0)`.** -/
theorem Ev1_eval (w : C) {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) :
    Eqv ((ofR (R.ofQ 2) * (w * (w + -hf))) * Ev1 w hφ hbB) (Gf w (R.ofQ φ) + -Gf w (R.ofQ 0)) := by
  obtain ⟨ω, hD⟩ := Gf_deriv w (0 + 1 + Bb)
  have hU := uci_cmul (ofR (R.ofQ 2) * (w * (w + -hf))) (elI_uci w (M := 0 + 1 + Bb) (Nat.le_add_right 1 Bb))
  exact eqv_trans (eqv_symm (intI_cmul _ _ hU (rHS_bd 0 hφ hbB).y1 (rHS_bd 0 hφ hbB).y2))
    (intI_ftc hU hD (fun e => Gf_resp w e) (Nat.le_add_right 1 Bb) (rHS_bd 0 hφ hbB).y1 (rHS_bd 0 hφ hbB).y2)

/-- `G(0) = ½`. -/
theorem Gf_zero (w : C) : Eqv (Gf w (R.ofQ 0)) hf :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) (eE_pt0 _)) (mul_respects (eqv_refl _) (eE_pt0 _)))
    (gf0_alg w)

/-- `G(φ) = w e^{(w−½)(0, φ)} − (w − ½) e^{w(0, φ)}`. -/
theorem Gf_phi (w : C) (φ : Q) :
    Eqv (Gf w (R.ofQ φ))
      (w * cexp ((w + -hf) * (⟨R.ofQ 0, R.ofQ φ⟩ : C)) + -((w + -hf) * cexp (w * (⟨R.ofQ 0, R.ofQ φ⟩ : C)))) :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) (eE_pt _ _)) (mul_respects (eqv_refl _) (eE_pt _ _)))
    (gfphi_alg w _ _)

/-! ## The representation -/

/-- The ray integral `J(v) = ∫₀^∞ e^{v(x+iφ)} ψ(e^{x+iφ}) dx`. -/
def Jrot (v : C) {S : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) : C :=
  HInt (gth v φ hc (Q.le_of_lt hφ)) (gth_locuc hS hc hφ hbB) (gth_rdecay hS hc hφ hbB)

theorem Jrot_resp {v v' : C} (e : Eqv v v') {S S' : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S)))
    (hS' : R.Le (n1 v') (R.ofQ (qn S'))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat}
    (hbB : Q.Le φ (qn Bb)) : Eqv (Jrot v hS hc hφ hbB) (Jrot v' hS' hc hφ hbB) :=
  HInt_congr _ _ _ _ fun _ => Hth_resp_v e φ hc _ _

include hB hb hbB hm hK hφK hφb in
/-- **`Λ₀(w) = J(w) + conj J(conj(½ − w)) + E₁(w)`.** -/
theorem Lz_rot2 (w : C) (hφB : Q.Le φ (qn Bb)) :
    Eqv (Lz w) (Jrot w (n1_le_cxM w) hc hφ hφB + conj (Jrot (conj (hf + -w)) (n1_le_cxM _) hc hφ hφB) +
      Ev1 w hφ hφB) := by
  have hV := vpiece_fe hc hφ hB hb hbB hm hK hφK hφb w (n1_le_cxM w) (n1_le_cxM _) hφB
  have h1 : Eqv (Lz w)
      (-conj (vpiece (Hth (conj (hf + -w)) φ hc (Q.le_of_lt hφ)) hφ hφB (Hth_ucs (n1_le_cxM _) hc hφ hφB 0)) +
          Ev1 w hφ hφB + Jrot w (n1_le_cxM w) hc hφ hφB +
        (conj (vpiece (Hth (conj (hf + -w)) φ hc (Q.le_of_lt hφ)) hφ hφB (Hth_ucs (n1_le_cxM _) hc hφ hφB 0)) +
          conj (Jrot (conj (hf + -w)) (n1_le_cxM _) hc hφ hφB))) :=
    eqv_trans (Lz_rot w hc hφ hφB) (add_respects (add_respects hV (eqv_refl _)) (conj_add' _ _))
  exact eqv_trans h1 (lz_alg _ _ _ _)

include hB hb hbB hm hK hφK hφb in
/-- **`Ξ(t) = 2w(w − ½)(J + conj J) + w e^{i(w−½)φ} − (w − ½) e^{iwφ}`**, `w = ¼ + it/2`: the
Riemann–Siegel form of `Ξ` before the termwise evaluation of `J`. -/
theorem Xi_line_rot2 (t : R) (hφB : Q.Le φ (qn Bb)) :
    Eqv (Xi (wLine t))
      ((ofR (R.ofQ 2) * (wLine t * (wLine t + -hf))) *
        (Jrot (wLine t) (n1_le_cxM _) hc hφ hφB + conj (Jrot (wLine t) (n1_le_cxM _) hc hφ hφB)) +
       (wLine t * cexp ((wLine t + -hf) * (⟨R.ofQ 0, R.ofQ φ⟩ : C)) +
        -((wLine t + -hf) * cexp (wLine t * (⟨R.ofQ 0, R.ofQ φ⟩ : C))))) := by
  have hJ : Eqv (conj (Jrot (conj (hf + -wLine t)) (n1_le_cxM _) hc hφ hφB))
      (conj (Jrot (wLine t) (n1_le_cxM _) hc hφ hφB)) :=
    conj_resp2 (Jrot_resp (conj_hfw_line t) _ _ hc hφ hφB)
  have hL : Eqv (Lz (wLine t)) (Jrot (wLine t) (n1_le_cxM _) hc hφ hφB +
      conj (Jrot (wLine t) (n1_le_cxM _) hc hφ hφB) + Ev1 (wLine t) hφ hφB) :=
    eqv_trans (Lz_rot2 hc hφ hB hb hbB hm hK hφK hφb (wLine t) hφB)
      (add_respects (add_respects (eqv_refl _) hJ) (eqv_refl _))
  have hE : Eqv ((ofR (R.ofQ 2) * (wLine t * (wLine t + -hf))) * Ev1 (wLine t) hφ hφB)
      ((wLine t * cexp ((wLine t + -hf) * (⟨R.ofQ 0, R.ofQ φ⟩ : C)) +
        -((wLine t + -hf) * cexp (wLine t * (⟨R.ofQ 0, R.ofQ φ⟩ : C)))) + -hf) :=
    eqv_trans (Ev1_eval (wLine t) hφ hφB) (add_respects (Gf_phi _ _) (neg_respects (Gf_zero _)))
  exact eqv_trans (add_respects (mul_respects (eqv_refl _) hL) (eqv_refl _)) (eqv_trans (xi_alg _ _ _ _)
    (add_respects (eqv_refl _) (eqv_trans (add_respects hE (eqv_refl _)) (hfcancel_alg _))))

end Vert

end C

end TDLean.PureReal
