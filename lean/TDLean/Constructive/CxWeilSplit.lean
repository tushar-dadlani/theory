/-
  TDLean.Constructive.CxWeilSplit -- **W863: the pointwise split of `ξ′/ξ` on the right edge of the Weil contour**
  (move 7, stage 3, item 1).

  On the right edge `w = rE t = 3/4 + it` (`Re s = 3/2` with `s = 2w`):

      ξ′/ξ(w) = (1/w + 1/(w − 1/2)) + (−log π + ψ(w) − 2·L(2w)),     L = Σ Λ(n) n^{−s} = −ζ′/ζ

  * `Cx.ws_xi_logd`: a local copy of `Cx.xi_logd` (W776, `CxXiQuot`), which cannot be imported together with
    `CxWeilPrimeSum` (`CxXiQuot` imports `CxPsiODE`, whose `Cx.wpF` clashes with the `Cx.wpF` of W862);
  * **`Cx.zlogd_lam`**: `ζ′/ζ = −L` on `Re s > 1` in the continued form `ζ_C′·(1/ζ_C)` (from `Lam_zeta`,
    `zeta_eqv_zetaC`, `zetaD_eq_zetaCD`);
  * `Cx.SE t`, `Cx.rE_fd`: the right edge lies in the domain `FD 3 (SE t) 3`, small real shifts too;
  * the named pieces **`Cx.polE t`** (`1/w + 1/(w − 1/2)`) and **`Cx.psiRE t`** (`ψ(w) = Γ′/Γ(w)`, a total function of
    `t`; `Cx.psiRE_eqv`: any other witnesses give the same value);
  * **`Cx.xi_split`**: `ξ′/ξ(rE t) = polE t + (−log π + psiRE t − 2·L(2 rE t))`, wherever `ξ(rE t)` is apart from `0`;
  * **`Cx.wFh_split`**: the kernel form used by `windh`: `tfW·ξ′·kern(ξ)` at `rE t` is `tfW(rE t)` times the split,
    once `|ξ(rE t)| ≥ 1/(c+1)` and the kernel index is at least `2(2c+1)+2`.

  Scope: an identity between functions that are already defined. Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilPrimeSum
import TDLean.Constructive.CxXiLogd
import TDLean.Constructive.CxCE
import TDLean.Constructive.CxZetaDerivAgree
import TDLean.Constructive.CxEFLeftEdge
import TDLean.Constructive.CxLogRatio

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## A local copy of `Cx.xi_logd` (W776) -/

theorem ws_XiP_bds (j S k : Nat) : ∃ B B' : Nat,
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

theorem ws_Xid_strip {j S k : Nat} {w : Cx} (hw : FD j S k w) {M0 : Nat}
    (hsh : ∀ M, M0 ≤ M → FD j S k (w + ofR (R.ofQ (invSucc M)))) :
    Eqv (Xid w) (Pwd w * XiP j S k w hw + Pw w * XiPD j S k w hw) := by
  obtain ⟨ω, H⟩ := XiP_hasDeriv j S k
  obtain ⟨B, B', hB, hB'⟩ := ws_XiP_bds j S k
  have hXi := hasDerivOnD_mono (D := Ball S) (D' := FD j S k) (fun _ h => h.2.1) (Xi_hasDeriv S).2
  have hP := hasDerivOnD_mono (D := Ball S) (D' := FD j S k) (fun _ h => h.2.1) (Pw_hasDeriv S)
  have hG := mulD hP H (fun _ hz => Pw_bd hz.2.1) (fun _ hz => Pwd_bd hz.2.1) hB hB'
  exact deriv_agree hXi hG (fun z hz => Xi_strip hz) hw hsh

theorem ws1_alg (w v P I0 I1 Y : Cx) :
    Eqv ((ofR (R.ofQ 2) * (w * v)) * P * (ofR (R.ofQ (invSucc 1)) * (I0 * I1) * Y)) ((w * I0) * ((v * I1) * (P * Y))) :=
  CE.eqv [w, v, P, I0, I1, Y]
    (e1 := .mul (.mul (.mul (.const 2) (.mul (.var 0) (.var 1))) (.var 2))
      (.mul (.mul (.const (invSucc 1)) (.mul (.var 3) (.var 4))) (.var 5)))
    (e2 := .mul (.mul (.var 0) (.var 3)) (.mul (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5))))
    (fun v => by cering) (fun v => by cering)

theorem ws2_alg (w v P PD I0 I1 Y : Cx) :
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

theorem ws3_alg (I0 I1 L : Cx) :
    Eqv (ofR (R.ofQ 1) * I0 * ofR (R.ofQ 1) + ofR (R.ofQ 1) * I1 * ofR (R.ofQ 1) +
      ofR (R.ofQ 1) * ofR (R.ofQ 1) * L) (I0 + I1 + L) :=
  CE.eqv [I0, I1, L]
    (e1 := .add (.add (.mul (.mul (.const 1) (.var 0)) (.const 1)) (.mul (.mul (.const 1) (.var 1)) (.const 1)))
      (.mul (.mul (.const 1) (.const 1)) (.var 2)))
    (e2 := .add (.add (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)

theorem ws4_alg : Eqv (ofR (R.ofQ 1) * (ofR (R.ofQ 1) * ofR (R.ofQ 1))) (ofR (R.ofQ 1)) :=
  eqv_trans (one_mul_eqv' _) (one_mul_eqv' _)

theorem ws_xi_inv_strip {j S k : Nat} {w : Cx} (hw : FD j S k w) (aX : Apart0 (Xi w)) (a0 : Apart0 w)
    (a1 : Apart0 (w + -hf)) (aE : Apart0 (exp (-(w * ofR R.lpi))))
    (aG : Apart0 (Gam j S w (FD_gd hw).1 (FD_gd hw).2))
    (aZ : Apart0 (zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) :
    Eqv (inv (Xi w) aX)
      (ofR (R.ofQ (invSucc 1)) * (inv w a0 * inv (w + -hf) a1) * (inv _ aE * (inv _ aG * inv _ aZ))) :=
  inv_unique (mul_inv (Xi w) aX) (eqv_trans (mul_respects (Xi_strip hw) (eqv_refl _))
    (eqv_trans (ws1_alg _ _ _ _ _ _) (eqv_trans (mul_respects (mul_inv w a0) (mul_respects (mul_inv _ a1)
      (XiP_inv hw aE aG aZ))) ws4_alg)))

/-- `Cx.xi_logd` (W776): `ξ′/ξ(w) = 1/w + 1/(w − 1/2) + (−log π + ψ(w) + 2·ζ′/ζ(2w))` on `FD`. -/
theorem ws_xi_logd {j S k : Nat} {w : Cx} (hw : FD j S k w) {M0 : Nat}
    (hsh : ∀ M, M0 ≤ M → FD j S k (w + ofR (R.ofQ (invSucc M)))) (aX : Apart0 (Xi w)) (a0 : Apart0 w)
    (a1 : Apart0 (w + -hf)) (aE : Apart0 (exp (-(w * ofR R.lpi))))
    (aG : Apart0 (Gam j S w (FD_gd hw).1 (FD_gd hw).2))
    (aZ : Apart0 (zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) :
    Eqv (Xid w * inv (Xi w) aX)
      (inv w a0 + inv (w + -hf) a1 +
        (-(ofR (R.ofQ 1) * ofR R.lpi) + GamD j S w (FD_gd hw).1 (FD_gd hw).2 * inv _ aG +
          zetaCD j (S + S) k (w + w) (FD_cdom hw) * inv _ aZ * ofR (R.ofQ 2))) :=
  eqv_trans (mul_respects (ws_Xid_strip hw hsh) (ws_xi_inv_strip hw aX a0 a1 aE aG aZ))
    (eqv_trans (ws2_alg _ _ _ _ _ _ _) (eqv_trans (add_respects (add_respects
      (mul_respects (mul_respects (mul_inv _ a1) (eqv_refl _)) (XiP_inv hw aE aG aZ))
      (mul_respects (mul_respects (mul_inv w a0) (eqv_refl _)) (XiP_inv hw aE aG aZ)))
      (mul_respects (mul_respects (mul_inv w a0) (mul_inv _ a1)) (XiPD_div hw aE aG aZ)))
      (ws3_alg _ _ _)))

/-- `ζ(2w)` is apart from `0` where `ξ(w)` is (a copy of `Cx.aZ_of_xi`, W781). -/
def ws_aZ {j S k : Nat} {w : Cx} (hw : FD j S k w) (aX : Apart0 (Xi w)) :
    Apart0 (zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩) :=
  apart_div (norm_le_cxM _) (apart_div (norm_le_cxM _) (aX.congr (Xi_strip hw)))

/-! ## `ζ′/ζ = −L` -/

theorem wsz1_alg (D L Z I : Cx) : Eqv (D * I) ((L * Z + D) * I + -(L * (Z * I))) :=
  CE.eqv [D, L, Z, I] (e1 := .mul (.var 0) (.var 3))
    (e2 := .add (.mul (.add (.mul (.var 1) (.var 2)) (.var 0)) (.var 3)) (.neg (.mul (.var 1) (.mul (.var 2) (.var 3)))))
    (fun v => by cering) (fun v => by cering)

theorem wsz2_alg (L I : Cx) : Eqv (ofR (R.ofQ 0) * I + -(L * ofR (R.ofQ 1))) (-L) :=
  CE.eqv [L, I] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.var 0) (.const 1)))) (e2 := .neg (.var 0))
    (fun v => by cering) (fun v => by cering)

theorem wsz3_alg (D : Cx) : Eqv (-D + D) (ofR (R.ofQ 0)) :=
  CE.eqv [D] (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) (fun v => by cering) (fun v => by cering)

/-- `L·Z = −D` and `Z·I = 1` give `D·I = −L`. -/
theorem ws_div {D L Z I : Cx} (h1 : Eqv (L * Z) (-D)) (h2 : Eqv (Z * I) (ofR (R.ofQ 1))) : Eqv (D * I) (-L) :=
  eqv_trans (wsz1_alg D L Z I) (eqv_trans (add_respects
    (mul_respects (eqv_trans (add_respects h1 (eqv_refl _)) (wsz3_alg D)) (eqv_refl _))
    (neg_respects (mul_respects (eqv_refl _) h2))) (wsz2_alg L I))

/-- **`ζ′/ζ = −L`** on `Re s > 1`, with `ζ` and `ζ′` in their continued forms `ζ_C`, `ζ_C′`. -/
theorem zlogd_lam {j0 j S k : Nat} {s : Cx} (hs : ZHalf j0 s) (hC : CDom j S k s)
    (aZ : Apart0 (zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩)) :
    Eqv (zetaCD j S k s hC * inv _ aZ) (-(Lam j0 s hs)) :=
  ws_div (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (zeta_eqv_zetaC hs hC.1.1 hC.1.2 ⟨k, hC.2⟩)))
    (eqv_trans (Lam_zeta hs) (neg_respects (zetaD_eq_zetaCD hs hC)))) (mul_inv _ aZ)

/-! ## The right edge in the domain `FD` -/

/-- The radius bound used on the right edge. -/
abbrev SE (t : R) : Nat := cxM (rE t) + 1

theorem ws_le_add (x : R) {q : Q} (hq : Q.Le 0 q) : R.Le x (x + R.ofQ q) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
    (R.add_le_add (R.le_refl x) (R.ofQ_le hq))

theorem norm_ofQ_le1 {q : Q} (hq0 : Q.Le 0 q) (hq1 : Q.Le q 1) : R.Le (norm (ofR (R.ofQ q))) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le hq0))))
    (R.ofQ_le (Q.le_trans hq1 (by decide)))

/-- The shifted right-edge point `3/4 + q + it`, `0 ≤ q ≤ 1`, lies in `FD 3 (SE t) 3`. -/
theorem rE_fdq (t : R) {q : Q} (hq0 : Q.Le 0 q) (hq1 : Q.Le q 1) : FD 3 (SE t) 3 (rE t + ofR (R.ofQ q)) := by
  have hre : R.Le (R.ofQ (invSucc 3)) (rE t + ofR (R.ofQ q)).re :=
    R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 3) (invSucc 3 + invSucc 1))) (ws_le_add _ hq0)
  refine ⟨hre, bd_add (norm_le_cxM _) (norm_ofQ_le1 hq0 hq1), ?_⟩
  refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_re_le _))
  show R.Le _ (R.ofQ (invSucc 3 + invSucc 1) + R.ofQ q + -R.ofQ (invSucc 1))
  refine R.le_trans (ws_le_add (R.ofQ (invSucc 3)) hq0) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ q] (e1 := .add (.const (invSucc 3)) (.var 0))
    (e2 := .add (.add (.const (invSucc 3 + invSucc 1)) (.var 0)) (.neg (.const (invSucc 1)))) fun v => by qrc

theorem rE_eq0 (t : R) : Eqv (rE t + ofR (R.ofQ 0)) (rE t) := eqv_symm (cz_eqv _)

/-- **The right edge lies in `FD 3 (SE t) 3`.** -/
theorem rE_fd (t : R) : FD 3 (SE t) 3 (rE t) := FD_respects (rE_eq0 t) (rE_fdq t (by decide) (by decide))

theorem rE_sh (t : R) : ∀ M, 0 ≤ M → FD 3 (SE t) 3 (rE t + ofR (R.ofQ (invSucc M))) :=
  fun M _ => rE_fdq t (invSucc_nonneg M) (invSucc_le_one M)

/-! ## The named pieces -/

/-- **The pole terms** `1/w + 1/(w − 1/2)` at `w = rE t`. -/
def polE (t : R) : Cx := inv (rE t) ⟨3, FD_apart0 (rE_fd t)⟩ + inv (rE t + -hf) ⟨3, (rE_fd t).2.2⟩

/-- **The digamma term** `ψ(w) = Γ′(w)/Γ(w)` at `w = rE t`, a total function of `t`. -/
def psiRE (t : R) : Cx :=
  GamD 3 (SE t) (rE t) (rE_fd t).1 (rE_fd t).2.1 * inv _ (gaA (rE_fd t).1 (rE_fd t).2.1)

/-- `psiRE t` is `Γ′/Γ` at `rE t` with any other witnesses. -/
theorem psiRE_eqv (t : R) {j S : Nat} (hs : ZStrip j (rE t)) (hS : R.Le (norm (rE t)) (R.ofQ (mq S)))
    (a : Apart0 (Gam j S (rE t) hs hS)) : Eqv (psiRE t) (GamD j S (rE t) hs hS * inv _ a) :=
  mul_respects (GamD_resp (eqv_refl _) _ _ _ _) (inv_resp (Gam_resp (eqv_refl _) _ _ _ _) _ _)

/-- The Λ-series term `L(2w)` at `w = rE t` (as in `Cx.prime_sum`). -/
abbrev lamE (t : R) : Cx := Lam 1 (rE t + rE t) (zh_rE t)

/-- The split of `ξ′/ξ` on the right edge. -/
abbrev splitE (t : R) : Cx := polE t + (-(ofR R.lpi) + psiRE t + -(ofR (R.ofQ 2) * lamE t))

theorem wss_alg (I L G Z : Cx) :
    Eqv (I + (-(ofR (R.ofQ 1) * L) + G + -Z * ofR (R.ofQ 2))) (I + (-L + G + -(ofR (R.ofQ 2) * Z))) :=
  CE.eqv [I, L, G, Z]
    (e1 := .add (.var 0) (.add (.add (.neg (.mul (.const 1) (.var 1))) (.var 2)) (.mul (.neg (.var 3)) (.const 2))))
    (e2 := .add (.var 0) (.add (.add (.neg (.var 1)) (.var 2)) (.neg (.mul (.const 2) (.var 3)))))
    (fun v => by cering) (fun v => by cering)

/-- **The pointwise split on the right edge**: `ξ′/ξ(3/4 + it) = (1/w + 1/(w − 1/2)) + (−log π + ψ(w) − 2L(2w))`,
  wherever `ξ(3/4 + it)` is apart from `0`. -/
theorem xi_split (t : R) (aX : Apart0 (Xi (rE t))) : Eqv (Xid (rE t) * inv (Xi (rE t)) aX) (splitE t) := by
  have hw := rE_fd t
  have e := ws_xi_logd hw (M0 := 0) (rE_sh t) aX ⟨3, FD_apart0 hw⟩ ⟨3, hw.2.2⟩
    (apart_exp (bd_neg (bd_mul hw.2.1 (norm_le_cxM _)))) (gaA (FD_gd hw).1 (FD_gd hw).2) (ws_aZ hw aX)
  have z := zlogd_lam (zh_rE t) (FD_cdom hw) (ws_aZ hw aX)
  exact eqv_trans e (eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _)
    (mul_respects z (eqv_refl _)))) (wss_alg _ _ _ _))

/-- **The kernel form on the right edge**: with `|ξ(rE t)| ≥ 1/(c+1)` and kernel index `m + 1 ≥ 2(2c+1)+2`,
  `wFh tfW ξ ξ′ (m+1) (rE t) = tfW(rE t)·splitE t`. -/
theorem wFh_split {c m : Nat} (hm : 2 * (2 * c + 1) + 1 ≤ m) (t : R)
    (hX : R.Le (R.ofQ (invSucc c)) (norm (Xi (rE t)))) :
    Eqv (wFh tfW Xi Xid (m + 1) (rE t)) (tfW (rE t) * splitE t) :=
  mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) (kern0_inv hm hX)) (xi_split t ⟨c, hX⟩))

end Cx

end TDLean.Constructive
