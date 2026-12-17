/-
  TDLean.Constructive.CxRSVert -- **the vertical piece converted** (W587, Riemann–Siegel RS3c):
  `Λ₀(w) = J(w) + conj J(conj(½ − w)) + E₁(w)` and, on the critical line,
  `Ξ(t) = 2w(w − ½)(J + conj J) + w e^{i(w−½)φ} − (w − ½) e^{iwφ}`.

  The rotated representation of W585 is `Λ₀(w) = X(w) + conj X(conj(½ − w))` with `X = V + J`, `V` the
  integral over the segment `[0, iφ]` and `J` the integral along the ray `Im u = φ`. The theta functional
  equation on the arc (W586, `theta_fe_arc`) turns the segment integrand of `w` into the conjugate of the
  segment integrand of `w' = conj(½ − w)`, up to an elementary term:

  * `Ψ(conj u) = conj Ψ(u)` (`Psi_conj`: termwise `tmC_conj`, then `dLim_conj`), and `conj(0, y) = −(0, y)`;
  * on the segment `Hth w (iy) = e^{iwy} Ψ(iy)` (the clamp is the identity there, `clS_pt`), and with
    `e^{iwy} = e^{i(w−½)y} e^{iy/2}` and the functional equation `Ψ(−iy) = e^{iy/2} Ψ(iy) + ½(e^{iy/2} − 1)`:
    **`Hth w (iy)·i = −conj(Hth w' (iy)·i) + ½ i (e^{i(w−½)y} − e^{iwy})`** (`seg_pt`);
  * integrated over `[0, φ]` (`intI_congr_on` at the rational points, `intI_add`, `intI_negc`):
    **`V(w) = −conj V(w') + E₁(w)`** (`vpiece_fe`), `E₁(w) = ∫₀^φ ½ i (e^{i(w−½)t} − e^{iwt}) dt` (`Ev1`);
  * the elementary integral by the fundamental theorem (`intI_ftc`) with the antiderivative
    `G(t) = w e^{i(w−½)t} − (w − ½) e^{iwt}` of `2w(w − ½)·½ i (e^{i(w−½)t} − e^{iwt})` (`Gf`, `Gf_deriv`:
    `eE_hasDerivRM'` for `e^{ct}`, the new `hasDerivRM_add`/`hasDerivRM_cmul`/`hasDerivRM_congr`),
    `G(0) = ½` (`Gf_zero`): **`2w(w − ½) E₁(w) = G(φ) − ½`** (`Ev1_eval`, `Gf_phi`);
  * so **`Λ₀(w) = J(w) + conj J(w') + E₁(w)`** (`Lz_rot2`) and on the line, where `w' = w`,
    **`Ξ(t) = 2w(w − ½)(J + conj J) + w e^{i(w−½)φ} − (w − ½) e^{iwφ}`** (`Xi_line_rot2`).

  The ring identities in `Cx` are the `_alg` lemmas, proved by `CE.eqv` (`CxCE`) over variables and
  instantiated by first-order matching (the unifier must never be asked to compare `exp …` with a `CE`
  denotation). The hypotheses are those of `theta_fe_arc` (`BoxLow b Kk` on the box `|Re u| ≤ 1, |Im u| ≤ b`,
  the disc parameters `m, K`) together with `CosLow φ Kk` of the strip and `φ ≤ b`; all are to be supplied by
  the certificate.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRSRot
import TDLean.Constructive.CxThetaArc
import TDLean.Constructive.CxEEmod
import TDLean.Constructive.CxGaussReal
import TDLean.Constructive.CxGammaRec
import TDLean.Constructive.CxRealPow
import TDLean.Constructive.CxCE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Conjugation of `Ψ` -/

theorem DK_conj {Kk : Nat} {u : Cx} (hu : DK Kk u) : DK Kk (conj u) :=
  R.le_of_le_of_eqv hu (conj_exp u).1

theorem tmC_conj (n : Nat) (u : Cx) : Eqv (conj (tmC n u)) (tmC n (conj u)) :=
  eqv_trans (conj_exp _) (exp_respects (eqv_trans (conj_mul' _ _)
    (mul_respects (eqv_trans (conj_neg' _) (neg_respects (conj_ofR' _))) (conj_exp u))))

/-- **`conj Ψ(u) = Ψ(conj u)`.** -/
theorem Psi_conj {Kk : Nat} {u : Cx} (hu : DK Kk u) :
    Eqv (conj (Psi Kk u hu)) (Psi Kk (conj u) (DK_conj hu)) :=
  eqv_trans (eqv_symm (dLim_conj (tmC_dbound (D := DK Kk) (Kk := Kk) (fun _ h => h) hu)
    (dbound_conj (tmC_dbound (D := DK Kk) (Kk := Kk) (fun _ h => h) hu))))
    (dLim_congr _ _ fun n => tmC_conj n u)

/-! ## Ring identities -/

/-- `0` as a complex number. -/
abbrev cZ : Cx := ofR (R.ofQ 0)

theorem hfw_alg (w u : Cx) : Eqv ((hf + -w) * -u) ((w + -hf) * u) :=
  CE.eqv [w, u] (e1 := .mul (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.var 1)))
    (e2 := .mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.var 1)) (fun v => by cering) (fun v => by cering)

theorem wsplit_alg (w u : Cx) : Eqv (w * u) ((w + -hf) * u + hf * u) :=
  CE.eqv [w, u] (e1 := .mul (.var 0) (.var 1))
    (e2 := .add (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.var 1)) (.mul (.const (invSucc 1)) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem negconj_ci_alg (X : Cx) : Eqv (-conj (X * cI)) (conj X * cI) :=
  CE.eqv [X] (e1 := .neg (.conj (.mul (.var 0) .ci))) (e2 := .mul (.conj (.var 0)) .ci)
    (fun v => by cering) (fun v => by cering)

/-- The algebra of the segment identity: `A(BP + ½(B − 1))·i + ½ i (A − AB) = ABP·i`. -/
theorem seg_alg (A B P : Cx) :
    Eqv ((A * (B * P + hf * (B + -ofR (R.ofQ 1)))) * cI + hf * cI * (A + -(A * B))) (((A * B) * P) * cI) :=
  CE.eqv [A, B, P]
    (e1 := .add (.mul (.mul (.var 0) (.add (.mul (.var 1) (.var 2))
        (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.const 1)))))) .ci)
      (.mul (.mul (.const (invSucc 1)) .ci) (.add (.var 0) (.neg (.mul (.var 0) (.var 1))))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) .ci) (fun v => by cering) (fun v => by cering)

theorem eEpt_alg (c V X : Cx) : Eqv ((c * cI) * V + cZ * X) (c * (cI * V)) :=
  CE.eqv [c, V, X] (e1 := .add (.mul (.mul (.var 0) .ci) (.var 1)) (.mul (.const 0) (.var 2)))
    (e2 := .mul (.var 0) (.mul .ci (.var 1))) (fun v => by cering) (fun v => by cering)

theorem eEpt0_alg (c X : Cx) : Eqv (c * ofR (R.ofQ 0) + cZ * X) (ofR (R.ofQ 0)) :=
  CE.eqv [c, X] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1)))
    (e2 := .const 0) (fun v => by cering) (fun v => by cering)

/-- The derivative identity: `w E₁ (w−½)i − (w−½) E₂ w i = 2w(w−½)·½ i (E₁ − E₂)`. -/
theorem gf_alg (w E1 E2 X : Cx) :
    Eqv (w * (E1 * ((w + -hf) * cI * ofR (R.ofQ 1) + cZ * X)) +
        (-(w + -hf)) * (E2 * (w * cI * ofR (R.ofQ 1) + cZ * X)))
      ((ofR (R.ofQ 2) * (w * (w + -hf))) * (hf * cI * (E1 + -E2))) :=
  CE.eqv [w, E1, E2, X]
    (e1 := .add (.mul (.var 0) (.mul (.var 1) (.add (.mul (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) .ci)
        (.const 1)) (.mul (.const 0) (.var 3)))))
      (.mul (.neg (.add (.var 0) (.neg (.const (invSucc 1))))) (.mul (.var 2) (.add (.mul (.mul (.var 0) .ci)
        (.const 1)) (.mul (.const 0) (.var 3))))))
    (e2 := .mul (.mul (.const 2) (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))))
      (.mul (.mul (.const (invSucc 1)) .ci) (.add (.var 1) (.neg (.var 2)))))
    (fun v => by cering) (fun v => by cering)

theorem gf0_alg (w : Cx) : Eqv (w * ofR (R.ofQ 1) + (-(w + -hf)) * ofR (R.ofQ 1)) hf :=
  CE.eqv [w] (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.neg (.add (.var 0) (.neg (.const (invSucc 1))))) (.const 1)))
    (e2 := .const (invSucc 1)) (fun v => by cering) (fun v => by cering)

theorem gfphi_alg (w A E : Cx) : Eqv (w * A + (-(w + -hf)) * E) (w * A + -((w + -hf) * E)) :=
  CE.eqv [w, A, E]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.neg (.add (.var 0) (.neg (.const (invSucc 1))))) (.var 2)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.var 2))))
    (fun v => by cering) (fun v => by cering)

theorem lz_alg (C E J D : Cx) : Eqv (-C + E + J + (C + D)) (J + D + E) :=
  CE.eqv [C, E, J, D] (e1 := .add (.add (.add (.neg (.var 0)) (.var 1)) (.var 2)) (.add (.var 0) (.var 3)))
    (e2 := .add (.add (.var 2) (.var 3)) (.var 1)) (fun v => by cering) (fun v => by cering)

theorem xi_alg (w J D E : Cx) :
    Eqv ((ofR (R.ofQ 2) * (w * (w + -hf))) * (J + D + E) + hf)
      ((ofR (R.ofQ 2) * (w * (w + -hf))) * (J + D) + ((ofR (R.ofQ 2) * (w * (w + -hf))) * E + hf)) :=
  CE.eqv [w, J, D, E]
    (e1 := .add (.mul (.mul (.const 2) (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))))
        (.add (.add (.var 1) (.var 2)) (.var 3))) (.const (invSucc 1)))
    (e2 := .add (.mul (.mul (.const 2) (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))))
        (.add (.var 1) (.var 2)))
      (.add (.mul (.mul (.const 2) (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1)))))) (.var 3))
        (.const (invSucc 1))))
    (fun v => by cering) (fun v => by cering)

theorem hfcancel_alg (G : Cx) : Eqv ((G + -hf) + hf) G :=
  CE.eqv [G] (e1 := .add (.add (.var 0) (.neg (.const (invSucc 1)))) (.const (invSucc 1))) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering)

/-! ## The segment -/

/-- `i·y = (0, y)`. -/
theorem ci_pt (y : R) : Eqv (cI * ofR y) (⟨R.ofQ 0, y⟩ : Cx) :=
  ⟨RE.eqv [y] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (e2 := .const 0)
      fun v => by qringc,
   RE.eqv [y] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (e2 := .var 0)
      fun v => by qringc⟩

/-- `conj (0, y) = −(0, y)`. -/
theorem conj_pt (y : R) : Eqv (conj (⟨R.ofQ 0, y⟩ : Cx)) (-(⟨R.ofQ 0, y⟩ : Cx)) :=
  ⟨RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide, R.eqv_refl _⟩

/-- The clamp of the strip is the identity on the segment. -/
theorem clS_pt {φ : Q} {y : R} (hy0 : R.Le (R.ofQ 0) y) (hy1 : R.Le y (R.ofQ φ)) :
    Eqv (clS φ (⟨R.ofQ 0, y⟩ : Cx)) (⟨R.ofQ 0, y⟩ : Cx) :=
  ⟨R.rpos_of_nonneg (R.le_refl _), R.clampQ_eqv hy0 hy1⟩

section Vert

variable {φ b : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (hB : BoxLow b Kk) (hb : Q.Le 0 b)
  {Bb : Nat} (hbB : Q.Le b (mq Bb)) {m : Nat} (hm : Q.Le (mq 4 * rho m) 1) {K : Nat}
  (hK : Q.Le (yK m (K + 1) + mq 4 * rho m) b) (hφK : Q.Le φ (yK m (K + 1))) (hφb : Q.Le φ b)

include hB hb hbB hm hK hφK hφb in
/-- **The segment integrand of `w` is minus the conjugate of that of `w' = conj(½ − w)`, up to the
elementary term `½ i (e^{i(w−½)y} − e^{iwy})`.** -/
theorem seg_pt (w : Cx) {y : R} (hy0 : R.Le (R.ofQ 0) y) (hy1 : R.Le y (R.ofQ φ)) :
    Eqv (Hth w φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : Cx) * cI)
      (-conj (Hth (conj (hf + -w)) φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : Cx) * cI) +
        hf * cI * (exp ((w + -hf) * (⟨R.ofQ 0, y⟩ : Cx)) + -exp (w * (⟨R.ofQ 0, y⟩ : Cx)))) := by
  have hz : BoxS b (⟨R.ofQ 0, y⟩ : Cx) := box_vert hφb hy0 hy1
  have hDK : DK Kk (⟨R.ofQ 0, y⟩ : Cx) := hB _ hz
  have ecl : Eqv (clS φ (⟨R.ofQ 0, y⟩ : Cx)) (⟨R.ofQ 0, y⟩ : Cx) := clS_pt hy0 hy1
  have hH : Eqv (Hth w φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : Cx))
      (exp (w * (⟨R.ofQ 0, y⟩ : Cx)) * Psi Kk (⟨R.ofQ 0, y⟩ : Cx) hDK) :=
    mul_respects (exp_respects (mul_respects (eqv_refl _) ecl)) (Psi_respects ecl _ _)
  have hH' : Eqv (Hth (conj (hf + -w)) φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : Cx))
      (exp (conj (hf + -w) * (⟨R.ofQ 0, y⟩ : Cx)) * Psi Kk (⟨R.ofQ 0, y⟩ : Cx) hDK) :=
    mul_respects (exp_respects (mul_respects (eqv_refl _) ecl)) (Psi_respects ecl _ _)
  have hFE : Eqv (Psi Kk (-(⟨R.ofQ 0, y⟩ : Cx)) (hB _ (BoxS_neg hz)))
      (exp (hf * (⟨R.ofQ 0, y⟩ : Cx)) * Psi Kk (⟨R.ofQ 0, y⟩ : Cx) hDK + hf * (exp (hf * (⟨R.ofQ 0, y⟩ : Cx)) + -ofR (R.ofQ 1))) :=
    theta_fe_arc hB hb hbB hm hK hφK hy0 hy1 hz
  have hcP : Eqv (conj (Psi Kk (⟨R.ofQ 0, y⟩ : Cx) hDK)) (Psi Kk (-(⟨R.ofQ 0, y⟩ : Cx)) (hB _ (BoxS_neg hz))) :=
    eqv_trans (Psi_conj hDK) (Psi_respects (conj_pt y) _ _)
  have hw : Eqv (conj (conj (hf + -w)) * conj (⟨R.ofQ 0, y⟩ : Cx)) ((w + -hf) * (⟨R.ofQ 0, y⟩ : Cx)) :=
    eqv_trans (mul_respects (conj_conj' _) (conj_pt y)) (hfw_alg w _)
  have hcH : Eqv (conj (Hth (conj (hf + -w)) φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : Cx)))
      (exp ((w + -hf) * (⟨R.ofQ 0, y⟩ : Cx)) * Psi Kk (-(⟨R.ofQ 0, y⟩ : Cx)) (hB _ (BoxS_neg hz))) :=
    eqv_trans (conj_resp2 hH') (eqv_trans (conj_mul' _ _) (mul_respects
      (eqv_trans (conj_exp _) (exp_respects (eqv_trans (conj_mul' _ _) hw))) hcP))
  have hE : Eqv (exp (w * (⟨R.ofQ 0, y⟩ : Cx))) (exp ((w + -hf) * (⟨R.ofQ 0, y⟩ : Cx)) * exp (hf * (⟨R.ofQ 0, y⟩ : Cx))) :=
    eqv_trans (exp_respects (wsplit_alg w _)) (exp_add _ _)
  have hR : Eqv (-conj (Hth (conj (hf + -w)) φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : Cx) * cI) +
        hf * cI * (exp ((w + -hf) * (⟨R.ofQ 0, y⟩ : Cx)) + -exp (w * (⟨R.ofQ 0, y⟩ : Cx))))
      ((exp ((w + -hf) * (⟨R.ofQ 0, y⟩ : Cx)) * (exp (hf * (⟨R.ofQ 0, y⟩ : Cx)) * Psi Kk (⟨R.ofQ 0, y⟩ : Cx) hDK +
          hf * (exp (hf * (⟨R.ofQ 0, y⟩ : Cx)) + -ofR (R.ofQ 1)))) * cI +
        hf * cI * (exp ((w + -hf) * (⟨R.ofQ 0, y⟩ : Cx)) +
          -(exp ((w + -hf) * (⟨R.ofQ 0, y⟩ : Cx)) * exp (hf * (⟨R.ofQ 0, y⟩ : Cx))))) :=
    add_respects (eqv_trans (negconj_ci_alg _) (mul_respects (eqv_trans hcH (mul_respects (eqv_refl _) hFE))
      (eqv_refl _))) (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects hE)))
  have hL : Eqv (Hth w φ hc (Q.le_of_lt hφ) (⟨R.ofQ 0, y⟩ : Cx) * cI)
      (((exp ((w + -hf) * (⟨R.ofQ 0, y⟩ : Cx)) * exp (hf * (⟨R.ofQ 0, y⟩ : Cx))) * Psi Kk (⟨R.ofQ 0, y⟩ : Cx) hDK) * cI) :=
    eqv_trans (mul_respects hH (eqv_refl _)) (mul_respects (mul_respects hE (eqv_refl _)) (eqv_refl _))
  exact eqv_trans hL (eqv_symm (eqv_trans hR (seg_alg _ _ _)))

/-! ## The elementary integrand -/

/-- The elementary integrand `½ i (e^{i(w−½)t} − e^{iwt})` along the reals. -/
def elI (w : Cx) (t : R) : Cx := hf * cI * (eE ((w + -hf) * cI) cZ t + -eE (w * cI) cZ t)

/-- Its modulus of uniform continuity on `[−M, M]`. -/
abbrev ωEl (w : Cx) (M : Nat) : Nat → Nat := fun k =>
  ωEU ((w + -hf) * cI) cZ M (2 * (cxM (hf * cI) * (k + 1)) + 1) + ωEU (w * cI) cZ M (2 * (cxM (hf * cI) * (k + 1)) + 1)

theorem elI_uci (w : Cx) {M : Nat} (hM : 1 ≤ M) : UCI (elI w) M (ωEl w M) := by
  have h := uci_cmul (hf * cI) (uci_sub (eE_uci' ((w + -hf) * cI) cZ hM) (eE_uci' (w * cI) cZ hM))
  exact h

/-- **`E₁(w) = ∫₀^φ ½ i (e^{i(w−½)t} − e^{iwt}) dt`.** -/
def Ev1 (w : Cx) {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) : Cx :=
  intI (elI w) (elI_uci w (M := 0 + 1 + Bb) (Nat.le_add_right 1 Bb)) (rHS_bd 0 hφ hbB).y1 (rHS_bd 0 hφ hbB).y2

/-- `e^{c i y + 0·e^y} = e^{c (0, y)}`. -/
theorem eE_pt (c : Cx) (y : R) : Eqv (eE (c * cI) cZ y) (exp (c * (⟨R.ofQ 0, y⟩ : Cx))) :=
  exp_respects (eqv_trans (eEpt_alg c _ _) (mul_respects (eqv_refl _) (ci_pt y)))

/-- `e^{c·0 + 0·e^0} = 1`. -/
theorem eE_pt0 (c : Cx) : Eqv (eE c cZ (R.ofQ 0)) (ofR (R.ofQ 1)) :=
  eqv_trans (exp_respects (eEpt0_alg c _)) exp_zero

include hB hb hbB hm hK hφK hφb in
/-- **`V(w) = −conj V(conj(½ − w)) + E₁(w)`**: the vertical piece converted. -/
theorem vpiece_fe (w : Cx) {S S' : Nat} (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm (conj (hf + -w))) (R.ofQ (mq S'))) (hφB : Q.Le φ (mq Bb)) :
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
    have ev : Eqv (vp (rHS 0 hφ).x1 (rHS 0 hφ).y1 (rHS 0 hφ).y2 (R.ofQ q)) (⟨R.ofQ 0, R.ofQ q⟩ : Cx) :=
      ⟨R.eqv_refl _, R.clampQ_eqv hy0 hy1⟩
    have hel : Eqv (elI w (R.ofQ q))
        (hf * cI * (exp ((w + -hf) * (⟨R.ofQ 0, R.ofQ q⟩ : Cx)) + -exp (w * (⟨R.ofQ 0, R.ofQ q⟩ : Cx)))) :=
      mul_respects (eqv_refl _) (add_respects (eE_pt _ _) (neg_respects (eE_pt _ _)))
    refine eqv_trans (mul_respects (Hth_respects _ _ hc _ ev) (eqv_refl _))
      (eqv_trans (seg_pt hc hφ hB hb hbB hm hK hφK hφb w hy0 hy1) ?_)
    exact add_respects (neg_respects (conj_resp2 (mul_respects (Hth_respects _ _ hc _ (eqv_symm ev))
      (eqv_refl _)))) (eqv_symm hel)
  · exact eqv_trans (intI_add hN (elI_uci w (M := 0 + 1 + Bb) (Nat.le_add_right 1 Bb)) hU2 _ _)
      (add_respects (intI_negc _ hN _ _) (eqv_refl _))

/-! ## The elementary integral -/

theorem hasDerivRM_add {G1 G2 g1 g2 : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} (h1 : HasDerivRM G1 g1 M ω1)
    (h2 : HasDerivRM G2 g2 M ω2) :
    HasDerivRM (fun t => G1 t + G2 t) (fun t => g1 t + g2 t) M
      (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) := by
  intro k x h hx hh hs
  have e1 := h1 (2 * k + 1) x h hx hh (R.le_trans hs (R.ofQ_le (invSucc_anti
    (Nat.le_add_right _ _))))
  have e2 := h2 (2 * k + 1) x h hx hh (R.le_trans hs (R.ofQ_le (invSucc_anti
    (Nat.le_add_left _ _))))
  refine R.le_of_eqv_of_le (norm_respects (addr_alg _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add e1 e2) (R.le_of_eqv ?_)))
  exact RE.eqv [R.abs h] (e1 := .add (.mul (.const (invSucc (2 * k + 1))) (.var 0))
    (.mul (.const (invSucc (2 * k + 1))) (.var 0))) (e2 := .mul (.const (invSucc k)) (.var 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc,
        Int.natCast_mul]; push_cast; iring

theorem hasDerivRM_cmul (c : Cx) {G g : R → Cx} {M : Nat} {ω : Nat → Nat} (h : HasDerivRM G g M ω) :
    HasDerivRM (fun t => c * G t) (fun t => c * g t) M (fun k => ω (cxM c * (k + 1))) := by
  intro k x hx' hx hh hs
  have e := h (cxM c * (k + 1)) x hx' hx hh hs
  refine R.le_of_eqv_of_le (norm_respects (cmulr_alg _ _ _ _ _)) (R.le_trans (norm_mul_le_of
    (norm_le_cxM c)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) e) ?_))
  have ha := R.abs_nonneg hx'
  generalize R.abs hx' = n at ha ⊢
  exact R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .mul (.const (mq (cxM c))) (.mul (.const (invSucc (cxM c * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (ofInt ((cxM c : Nat) : Int) * invSucc (cxM c * (k + 1)))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; push_cast; iring))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) ha)

theorem hasDerivRM_congr {G g g' : R → Cx} {M : Nat} {ω : Nat → Nat} (h : HasDerivRM G g M ω)
    (e : ∀ t, Eqv (g t) (g' t)) : HasDerivRM G g' M ω :=
  fun k x hx' hx hh hs => R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _)
    (neg_respects (mul_respects (eqv_symm (e x)) (eqv_refl _))))) (h k x hx' hx hh hs)

/-- The antiderivative `G(t) = w e^{i(w−½)t} − (w − ½) e^{iwt}`. -/
def Gf (w : Cx) (t : R) : Cx := w * eE ((w + -hf) * cI) cZ t + (-(w + -hf)) * eE (w * cI) cZ t

theorem Gf_resp (w : Cx) {x y : R} (e : R.Eqv x y) : Eqv (Gf w x) (Gf w y) :=
  add_respects (mul_respects (eqv_refl _) (eE_resp _ _ _ _ e)) (mul_respects (eqv_refl _) (eE_resp _ _ _ _ e))

/-- **`G′ = 2w(w − ½)·½ i (e^{i(w−½)t} − e^{iwt})`.** -/
theorem Gf_deriv (w : Cx) (M : Nat) :
    ∃ ω, HasDerivRM (Gf w) (fun t => (ofR (R.ofQ 2) * (w * (w + -hf))) * elI w t) M ω :=
  ⟨_, hasDerivRM_congr (hasDerivRM_add (hasDerivRM_cmul w (eE_hasDerivRM' ((w + -hf) * cI) cZ M))
    (hasDerivRM_cmul (-(w + -hf)) (eE_hasDerivRM' (w * cI) cZ M))) fun t => gf_alg w _ _ (exp (ofR t))⟩

/-- **`2w(w − ½) E₁(w) = G(φ) − G(0)`.** -/
theorem Ev1_eval (w : Cx) {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) :
    Eqv ((ofR (R.ofQ 2) * (w * (w + -hf))) * Ev1 w hφ hbB) (Gf w (R.ofQ φ) + -Gf w (R.ofQ 0)) := by
  obtain ⟨ω, hD⟩ := Gf_deriv w (0 + 1 + Bb)
  have hU := uci_cmul (ofR (R.ofQ 2) * (w * (w + -hf))) (elI_uci w (M := 0 + 1 + Bb) (Nat.le_add_right 1 Bb))
  exact eqv_trans (eqv_symm (intI_cmul _ _ hU (rHS_bd 0 hφ hbB).y1 (rHS_bd 0 hφ hbB).y2))
    (intI_ftc hU hD (fun _ _ e => Gf_resp w e) (Nat.le_add_right 1 Bb) (rHS_bd 0 hφ hbB).y1 (rHS_bd 0 hφ hbB).y2)

/-- `G(0) = ½`. -/
theorem Gf_zero (w : Cx) : Eqv (Gf w (R.ofQ 0)) hf :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) (eE_pt0 _)) (mul_respects (eqv_refl _) (eE_pt0 _)))
    (gf0_alg w)

/-- `G(φ) = w e^{(w−½)(0, φ)} − (w − ½) e^{w(0, φ)}`. -/
theorem Gf_phi (w : Cx) (φ : Q) :
    Eqv (Gf w (R.ofQ φ))
      (w * exp ((w + -hf) * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx)) + -((w + -hf) * exp (w * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx)))) :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) (eE_pt _ _)) (mul_respects (eqv_refl _) (eE_pt _ _)))
    (gfphi_alg w _ _)

/-! ## The representation -/

/-- The ray integral `J(v) = ∫₀^∞ e^{v(x+iφ)} ψ(e^{x+iφ}) dx`. -/
def Jrot (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) : Cx :=
  HInt (gth v φ hc (Q.le_of_lt hφ)) (gth_locuc hS hc hφ hbB) (gth_rdecay hS hc hφ hbB)

theorem Jrot_resp {v v' : Cx} (e : Eqv v v') {S S' : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hS' : R.Le (norm v') (R.ofQ (mq S'))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat}
    (hbB : Q.Le φ (mq Bb)) : Eqv (Jrot v hS hc hφ hbB) (Jrot v' hS' hc hφ hbB) :=
  HInt_congr _ _ _ _ fun _ => Hth_resp_v e φ hc _ _

include hB hb hbB hm hK hφK hφb in
/-- **`Λ₀(w) = J(w) + conj J(conj(½ − w)) + E₁(w)`.** -/
theorem Lz_rot2 (w : Cx) (hφB : Q.Le φ (mq Bb)) :
    Eqv (Lz w) (Jrot w (norm_le_cxM w) hc hφ hφB + conj (Jrot (conj (hf + -w)) (norm_le_cxM _) hc hφ hφB) +
      Ev1 w hφ hφB) := by
  have hV := vpiece_fe hc hφ hB hb hbB hm hK hφK hφb w (norm_le_cxM w) (norm_le_cxM _) hφB
  have h1 : Eqv (Lz w)
      (-conj (vpiece (Hth (conj (hf + -w)) φ hc (Q.le_of_lt hφ)) hφ hφB (Hth_ucs (norm_le_cxM _) hc hφ hφB 0)) +
          Ev1 w hφ hφB + Jrot w (norm_le_cxM w) hc hφ hφB +
        (conj (vpiece (Hth (conj (hf + -w)) φ hc (Q.le_of_lt hφ)) hφ hφB (Hth_ucs (norm_le_cxM _) hc hφ hφB 0)) +
          conj (Jrot (conj (hf + -w)) (norm_le_cxM _) hc hφ hφB))) :=
    eqv_trans (Lz_rot w hc hφ hφB) (add_respects (add_respects hV (eqv_refl _)) (conj_add' _ _))
  exact eqv_trans h1 (lz_alg _ _ _ _)

include hB hb hbB hm hK hφK hφb in
/-- **`Ξ(t) = 2w(w − ½)(J + conj J) + w e^{i(w−½)φ} − (w − ½) e^{iwφ}`**, `w = ¼ + it/2`: the
Riemann–Siegel form of `Ξ` before the termwise evaluation of `J`. -/
theorem Xi_line_rot2 (t : R) (hφB : Q.Le φ (mq Bb)) :
    Eqv (Xi (wLine t))
      ((ofR (R.ofQ 2) * (wLine t * (wLine t + -hf))) *
        (Jrot (wLine t) (norm_le_cxM _) hc hφ hφB + conj (Jrot (wLine t) (norm_le_cxM _) hc hφ hφB)) +
       (wLine t * exp ((wLine t + -hf) * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx)) +
        -((wLine t + -hf) * exp (wLine t * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx))))) := by
  have hJ : Eqv (conj (Jrot (conj (hf + -wLine t)) (norm_le_cxM _) hc hφ hφB))
      (conj (Jrot (wLine t) (norm_le_cxM _) hc hφ hφB)) :=
    conj_resp2 (Jrot_resp (conj_hfw_line t) _ _ hc hφ hφB)
  have hL : Eqv (Lz (wLine t)) (Jrot (wLine t) (norm_le_cxM _) hc hφ hφB +
      conj (Jrot (wLine t) (norm_le_cxM _) hc hφ hφB) + Ev1 (wLine t) hφ hφB) :=
    eqv_trans (Lz_rot2 hc hφ hB hb hbB hm hK hφK hφb (wLine t) hφB)
      (add_respects (add_respects (eqv_refl _) hJ) (eqv_refl _))
  have hE : Eqv ((ofR (R.ofQ 2) * (wLine t * (wLine t + -hf))) * Ev1 (wLine t) hφ hφB)
      ((wLine t * exp ((wLine t + -hf) * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx)) +
        -((wLine t + -hf) * exp (wLine t * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx)))) + -hf) :=
    eqv_trans (Ev1_eval (wLine t) hφ hφB) (add_respects (Gf_phi _ _) (neg_respects (Gf_zero _)))
  exact eqv_trans (add_respects (mul_respects (eqv_refl _) hL) (eqv_refl _)) (eqv_trans (xi_alg _ _ _ _)
    (add_respects (eqv_refl _) (eqv_trans (add_respects hE (eqv_refl _)) (hfcancel_alg _))))

end Vert

end Cx

end TDLean.Constructive
