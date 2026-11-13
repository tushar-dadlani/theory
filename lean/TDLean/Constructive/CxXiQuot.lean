/-
  TDLean.Constructive.CxXiQuot -- **W776: the logarithmic derivative of `ξ` off the critical line.**

  On the domain `FD` (a strip `Re w ≥ 1/(j+1)`, `|w| ≤ S`, `|w − 1/2| ≥ 1/(k+1)`), where
  `ξ(w) = 2w(w − 1/2)·Ξ_P(w)` with `Ξ_P(w) = π^{−w} Γ(w) ζ(2w)`:

  * `Cx.XiP_bds`: `Ξ_P` and `Ξ_P′` are bounded on `FD`;
  * **`Cx.Xid_strip`**: `ξ′(w) = 2((w − 1/2) + w)·Ξ_P(w) + 2w(w − 1/2)·Ξ_P′(w)` (two derivatives of the same
    function, `Cx.deriv_agree`, and the product rule);
  * `Cx.xi_inv_strip`: `1/ξ(w) = (1/2)·(1/w)·(1/(w − 1/2))·(1/Ξ_P(w))`;
  * **`Cx.xi_logd`**: `ξ′/ξ(w) = 1/w + 1/(w − 1/2) + (−log π + ψ(w) + 2·ζ′/ζ(2w))`, wherever `ξ(w)` and `ζ(2w)`
    are apart from `0`.

  Scope: an identity between functions that are already defined; it evaluates nothing. The conditions `RQ515`
  and `TQ515` of W775 are not proved here: with this identity they become statements about `ψ` and `ζ′/ζ`,
  which still need certified numerical values. Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpeiserLine
import TDLean.Constructive.CxCE

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `Ξ_P` and `Ξ_P′` are bounded on `FD`. -/
theorem XiP_bds (j S k : Nat) : ∃ B B' : Nat,
    (∀ z (hz : FD j S k z), R.Le (norm (XiP j S k z hz)) (R.ofQ (mq B))) ∧
    (∀ z (hz : FD j S k z), R.Le (norm (XiPD j S k z hz)) (R.ofQ (mq B'))) := by
  have hKE : ∀ z (hz : FD j S k z), R.Le (norm (-((z + ofR (R.ofQ 0)) * ofR R.lpi)))
      (R.ofQ (mq ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)))) := fun z hz =>
    bd_neg (bd_mul (bd_add hz.2.1 (norm_le_cxM _)) (norm_le_cxM _))
  have hEb : ∀ z (hz : FD j S k z), R.Le (norm (exp (-(z * ofR R.lpi))))
      (R.ofQ (mq (2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi))))) := fun z hz =>
    R.le_of_eqv_of_le (norm_respects (exp_respects (eqv_symm (sh_ex_alg z _)))) (norm_exp_ball (hKE z hz))
  exact ⟨_, _, fun z hz => bd_mul (bd_mul (hEb z hz) (Gam_le _ _)) (zetaC_norm_le (FD_cdom hz)),
    fun z hz => bd_add (bd_mul (bd_add (bd_mul (bd_mul (hEb z hz) (norm_le_cxM _)) (Gam_le _ _))
      (bd_mul (hEb z hz) (GamD_le _ _))) (zetaC_norm_le (FD_cdom hz)))
      (bd_mul (bd_mul (hEb z hz) (Gam_le _ _)) (bd_mul (zetaCD_norm_le (FD_cdom hz)) norm_two_le))⟩

/-- **`ξ′ = (2w(w − 1/2))′·Ξ_P + 2w(w − 1/2)·Ξ_P′`** on `FD`, at points where small real shifts stay in `FD`. -/
theorem Xid_strip {j S k : Nat} {w : Cx} (hw : FD j S k w) {M0 : Nat}
    (hsh : ∀ M, M0 ≤ M → FD j S k (w + ofR (R.ofQ (invSucc M)))) :
    Eqv (Xid w) (Pwd w * XiP j S k w hw + Pw w * XiPD j S k w hw) := by
  obtain ⟨ω, H⟩ := XiP_hasDeriv j S k
  obtain ⟨B, B', hB, hB'⟩ := XiP_bds j S k
  have hXi := hasDerivOnD_mono (D := Ball S) (D' := FD j S k) (fun _ h => h.2.1) (Xi_hasDeriv S).2
  have hP := hasDerivOnD_mono (D := Ball S) (D' := FD j S k) (fun _ h => h.2.1) (Pw_hasDeriv S)
  have hG := mulD hP H (fun _ hz => Pw_bd hz.2.1) (fun _ hz => Pwd_bd hz.2.1) hB hB'
  exact deriv_agree hXi hG (fun z hz => Xi_strip hz) hw hsh

theorem xg1_alg (w v P I0 I1 Y : Cx) :
    Eqv ((ofR (R.ofQ 2) * (w * v)) * P * (ofR (R.ofQ (invSucc 1)) * (I0 * I1) * Y)) ((w * I0) * ((v * I1) * (P * Y))) :=
  CE.eqv [w, v, P, I0, I1, Y]
    (e1 := .mul (.mul (.mul (.const 2) (.mul (.var 0) (.var 1))) (.var 2))
      (.mul (.mul (.const (invSucc 1)) (.mul (.var 3) (.var 4))) (.var 5)))
    (e2 := .mul (.mul (.var 0) (.var 3)) (.mul (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5))))
    (fun v => by cering) (fun v => by cering)

theorem xg2_alg (w v P PD I0 I1 Y : Cx) :
    Eqv ((ofR (R.ofQ 2) * (v + w) * P + ofR (R.ofQ 2) * (w * v) * PD) * (ofR (R.ofQ (invSucc 1)) * (I0 * I1) * Y))
      ((v * I1) * I0 * (P * Y) + (w * I0) * I1 * (P * Y) + (w * I0) * (v * I1) * (PD * Y)) :=
  CE.eqv [w, v, P, PD, I0, I1, Y]
    (e1 := .mul (.add (.mul (.mul (.const 2) (.add (.var 1) (.var 0))) (.var 2))
      (.mul (.mul (.const 2) (.mul (.var 0) (.var 1))) (.var 3)))
      (.mul (.mul (.const (invSucc 1)) (.mul (.var 4) (.var 5))) (.var 6)))
    (e2 := .add (.add (.mul (.mul (.mul (.var 1) (.var 5)) (.var 4)) (.mul (.var 2) (.var 6)))
      (.mul (.mul (.mul (.var 0) (.var 4)) (.var 5)) (.mul (.var 2) (.var 6))))
      (.mul (.mul (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 3) (.var 6))))
    (fun v => by cering) (fun v => by cering)

theorem xg3_alg (I0 I1 L : Cx) :
    Eqv (ofR (R.ofQ 1) * I0 * ofR (R.ofQ 1) + ofR (R.ofQ 1) * I1 * ofR (R.ofQ 1) +
      ofR (R.ofQ 1) * ofR (R.ofQ 1) * L) (I0 + I1 + L) :=
  CE.eqv [I0, I1, L]
    (e1 := .add (.add (.mul (.mul (.const 1) (.var 0)) (.const 1)) (.mul (.mul (.const 1) (.var 1)) (.const 1)))
      (.mul (.mul (.const 1) (.const 1)) (.var 2)))
    (e2 := .add (.add (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)

theorem xg4_alg : Eqv (ofR (R.ofQ 1) * (ofR (R.ofQ 1) * ofR (R.ofQ 1))) (ofR (R.ofQ 1)) :=
  eqv_trans (one_mul_eqv' _) (one_mul_eqv' _)

/-- **`1/ξ = (1/2)·(1/w)·(1/(w − 1/2))·(1/Ξ_P)`** on `FD`. -/
theorem xi_inv_strip {j S k : Nat} {w : Cx} (hw : FD j S k w) (aX : Apart0 (Xi w)) (a0 : Apart0 w)
    (a1 : Apart0 (w + -hf)) (aE : Apart0 (exp (-(w * ofR R.lpi))))
    (aG : Apart0 (Gam j S w (FD_gd hw).1 (FD_gd hw).2))
    (aZ : Apart0 (zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) :
    Eqv (inv (Xi w) aX)
      (ofR (R.ofQ (invSucc 1)) * (inv w a0 * inv (w + -hf) a1) * (inv _ aE * (inv _ aG * inv _ aZ))) :=
  inv_unique (mul_inv (Xi w) aX) (eqv_trans (mul_respects (Xi_strip hw) (eqv_refl _))
    (eqv_trans (xg1_alg _ _ _ _ _ _) (eqv_trans (mul_respects (mul_inv w a0) (mul_respects (mul_inv _ a1)
      (XiP_inv hw aE aG aZ))) xg4_alg)))

/-- **The logarithmic derivative of `ξ`**: `ξ′/ξ(w) = 1/w + 1/(w − 1/2) + (−log π + ψ(w) + 2ζ′/ζ(2w))` on `FD`,
  wherever `ξ(w)` and `ζ(2w)` are apart from `0`. -/
theorem xi_logd {j S k : Nat} {w : Cx} (hw : FD j S k w) {M0 : Nat}
    (hsh : ∀ M, M0 ≤ M → FD j S k (w + ofR (R.ofQ (invSucc M)))) (aX : Apart0 (Xi w)) (a0 : Apart0 w)
    (a1 : Apart0 (w + -hf)) (aE : Apart0 (exp (-(w * ofR R.lpi))))
    (aG : Apart0 (Gam j S w (FD_gd hw).1 (FD_gd hw).2))
    (aZ : Apart0 (zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) :
    Eqv (Xid w * inv (Xi w) aX)
      (inv w a0 + inv (w + -hf) a1 +
        (-(ofR (R.ofQ 1) * ofR R.lpi) + GamD j S w (FD_gd hw).1 (FD_gd hw).2 * inv _ aG +
          zetaCD j (S + S) k (w + w) (FD_cdom hw) * inv _ aZ * ofR (R.ofQ 2))) :=
  eqv_trans (mul_respects (Xid_strip hw hsh) (xi_inv_strip hw aX a0 a1 aE aG aZ))
    (eqv_trans (xg2_alg _ _ _ _ _ _ _) (eqv_trans (add_respects (add_respects
      (mul_respects (mul_respects (mul_inv _ a1) (eqv_refl _)) (XiP_inv hw aE aG aZ))
      (mul_respects (mul_respects (mul_inv w a0) (eqv_refl _)) (XiP_inv hw aE aG aZ)))
      (mul_respects (mul_respects (mul_inv w a0) (mul_inv _ a1)) (XiPD_div hw aE aG aZ)))
      (xg3_alg _ _ _)))

end Cx

end TDLean.Constructive
