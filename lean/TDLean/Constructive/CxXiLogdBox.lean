/-
  TDLean.Constructive.CxXiLogdBox -- **W779: a rational box for `ξ′/ξ` on a small rectangle.**

  With `G(s) = (s − 1) ζ(s)` the identity of W776 and the split of W777 give, on `FD 3 S k`,

      ξ′/ξ(w) = 1/w + 2·G′/G(2w) + ψ(w) − log π              (`Cx.xi_logd_G`)

  (the pole terms `1/(w − ½)` and `−2/(2w − 1)` cancel). Each term has a certified enclosure:

  * `1/w` from the box of `w` (`Cx.zbInvX`);
  * `G(2w)` from the Taylor polynomial of a tile and its error (`Cx.xlG_spec`), `G′(2w)` from the derivative of
    the polynomial and Cauchy's estimate (`Cx.xlD_spec`, W777);
  * `Re ψ(w)` or `Im ψ(w)` from a lower bound of W778 (`Cx.PsiRe`, `Cx.PsiIm`);
  * `log π ≤ 1.145`.

  * `Cx.XRoot`: the data of one expansion ("root"): the term and coefficient certificates and the error bound
    `‖G − P‖ ≤ 1/(A+1)` on a rectangle (`Cx.xroot_re`, `Cx.xroot_im`, `Cx.xroot_sym`);
  * **`Cx.xi_leaf_re`**, **`Cx.xi_leaf_im`**: one Boolean check per small box of `w` ("leaf") gives
    `Re ξ′/ξ(w) ≥ 1/(e+1)`, resp. `Im ξ′/ξ(w) ≥ 1/(e+1)`, on the whole box;

  Scope: generic lemmas; no expansion is instantiated here and no value of `ξ′/ξ` is certified in this module.
  The conditions `RQ515` and `TQ515` of W775 are not proved here. Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaTileD
import TDLean.Constructive.CxXiQuot
import TDLean.Constructive.CxDigammaLow
import TDLean.Constructive.CxEFLeftEdge

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The identity `ξ′/ξ(w) = 1/w + 2G′/G(2w) + ψ(w) − log π` -/

theorem half_pole_alg (w I : Cx) :
    Eqv ((w + w + -ofR (R.ofQ 1)) * (ofR (R.ofQ (invSucc 1)) * I)) ((w + -hf) * I) :=
  CE.eqv [w, I]
    (e1 := .mul (.add (.add (.var 0) (.var 0)) (.neg (.const 1))) (.mul (.const (invSucc 1)) (.var 1)))
    (e2 := .mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.var 1))
    (fun v => by cering) (fun v => by cering)

/-- `1/(2w − 1) = ½ · 1/(w − ½)`. -/
theorem pinv_half {k : Nat} {w : Cx} (hp : PDom k (w + w)) (a1 : Apart0 (w + -hf)) :
    Eqv (pinv k (w + w) hp) (ofR (R.ofQ (invSucc 1)) * inv (w + -hf) a1) :=
  inv_unique (mul_inv _ ⟨k, hp⟩) (eqv_trans (half_pole_alg w _) (mul_inv _ a1))

theorem xg5_alg (I0 I1 L P G : Cx) :
    Eqv (I0 + I1 + (-(ofR (R.ofQ 1) * L) + P + (G + -(ofR (R.ofQ (invSucc 1)) * I1)) * ofR (R.ofQ 2)))
      ((I0 + (G + G)) + (P + -L)) :=
  CE.eqv [I0, I1, L, P, G]
    (e1 := .add (.add (.var 0) (.var 1)) (.add (.add (.neg (.mul (.const 1) (.var 2))) (.var 3))
      (.mul (.add (.var 4) (.neg (.mul (.const (invSucc 1)) (.var 1)))) (.const 2))))
    (e2 := .add (.add (.var 0) (.add (.var 4) (.var 4))) (.add (.var 3) (.neg (.var 2))))
    (fun v => by cering) (fun v => by cering)

/-- `ζ(2w)` is apart from `0` where `G(2w)` is. -/
def aZ_of {S k : Nat} {w : Cx} (hw : FD 3 S k w)
    (aG : Apart0 (zeta1 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2)) :
    Apart0 (zetaC 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩) :=
  apart_div (bd_add (FD_cdom hw).1.2 (bd_neg one_bd1))
    (aG.congr (eqv_symm (zeta1_eq (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)))

/-- **`ξ′/ξ(w) = (1/w + 2G′/G(2w)) + (ψ(w) − log π)`** on `FD 3 S k`, where `G(s) = (s − 1) ζ(s)`. -/
theorem xi_logd_G {S k : Nat} {w : Cx} (hw : FD 3 S k w) {M0 : Nat}
    (hsh : ∀ M, M0 ≤ M → FD 3 S k (w + ofR (R.ofQ (invSucc M)))) (aX : Apart0 (Xi w))
    (aG : Apart0 (zeta1 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2)) :
    Eqv (Xid w * inv (Xi w) aX)
      ((inv w ⟨3, FD_apart0 hw⟩ +
          (zeta1D 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 * inv _ aG +
            zeta1D 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 * inv _ aG)) +
        (GamD 3 S w (FD_gd hw).1 (FD_gd hw).2 * inv _ (gaA (FD_gd hw).1 (FD_gd hw).2) + -ofR R.lpi)) :=
  eqv_trans (xi_logd hw hsh aX ⟨3, FD_apart0 hw⟩ ⟨k, hw.2.2⟩
      (apart_exp (bd_neg (bd_mul hw.2.1 (norm_le_cxM _)))) (gaA (FD_gd hw).1 (FD_gd hw).2) (aZ_of hw aG))
    (eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _) (mul_respects
      (eqv_trans (zlogd_split (FD_cdom hw) (aZ_of hw aG) aG)
        (add_respects (eqv_refl _) (neg_respects (pinv_half _ ⟨k, hw.2.2⟩))))
      (eqv_refl _)))) (xg5_alg _ _ _ _ _))

/-! ## The box of `1/w + 2G′/G` -/

/-- The box of `1/w + 2·D/G` from boxes of `w`, `G`, `D`. -/
def xlB (wb Gb Db : ZBox) : ZBox :=
  zbAdd (zbInvX wb) (zbAdd (zbMul Db (zbInvX Gb)) (zbMul Db (zbInvX Gb)))

theorem xl_box {w G D : Cx} {wb Gb Db : ZBox} (a0 : Apart0 w) (aG : Apart0 G) (hw : InZB w wb)
    (hwi : zbInvOKX wb = true) (hG : InZB G Gb) (hGi : zbInvOKX Gb = true) (hD : InZB D Db) :
    InZB (inv w a0 + (D * inv G aG + D * inv G aG)) (xlB wb Gb Db) :=
  inZB_add (inZB_invX a0 hwi hw)
    (inZB_add (inZB_mul hD (inZB_invX aG hGi hG)) (inZB_mul hD (inZB_invX aG hGi hG)))

/-- **`Re ξ′/ξ(w) ≥ Re-low(box) + (pl − 1.145)`** from boxes of `w`, `G(2w)`, `G′(2w)` and `Re ψ(w) ≥ pl`. -/
theorem xi_logd_re {S k : Nat} {w : Cx} (hw : FD 3 S k w) {M0 : Nat}
    (hsh : ∀ M, M0 ≤ M → FD 3 S k (w + ofR (R.ofQ (invSucc M)))) (aX : Apart0 (Xi w)) {wb Gb Db : ZBox}
    {g : Nat} {pl : Q} (hwb : InZB w wb) (hwi : zbInvOKX wb = true)
    (hG : InZB (zeta1 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2) Gb) (hGi : zbInvOKX Gb = true)
    (hg : Q.Le (invSucc g) (boxLow Gb))
    (hD : InZB (zeta1D 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2) Db)
    (hψ : R.Le (R.ofQ pl)
      (GamD 3 S w (FD_gd hw).1 (FD_gd hw).2 * inv _ (gaA (FD_gd hw).1 (FD_gd hw).2)).re) :
    R.Le (R.ofQ ((xlB wb Gb Db).1.1 + (pl + -lpiS))) (Xid w * inv (Xi w) aX).re :=
  have aG : Apart0 (zeta1 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2) :=
    ⟨g, R.le_trans (R.ofQ_le hg) (boxLow_spec hG)⟩
  have H := xi_logd_G hw hsh aX aG
  have B := xl_box ⟨3, FD_apart0 hw⟩ aG hwb hwi hG hGi hD
  R.le_trans (R.le_of_eqv (ofQ_add' _ _)) (R.le_trans (R.add_le_add B.1
    (R.le_trans (R.le_of_eqv (ofQ_add' _ _)) (R.add_le_add hψ
      (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_neg_eqv _))) (R.neg_le_neg lpi_le_S)))))
    (R.le_of_eqv (R.eqv_symm H.1)))

/-- **`Im ξ′/ξ(w) ≥ Im-low(box) + pl`** from boxes of `w`, `G(2w)`, `G′(2w)` and `Im ψ(w) ≥ pl`. -/
theorem xi_logd_im {S k : Nat} {w : Cx} (hw : FD 3 S k w) {M0 : Nat}
    (hsh : ∀ M, M0 ≤ M → FD 3 S k (w + ofR (R.ofQ (invSucc M)))) (aX : Apart0 (Xi w)) {wb Gb Db : ZBox}
    {g : Nat} {pl : Q} (hwb : InZB w wb) (hwi : zbInvOKX wb = true)
    (hG : InZB (zeta1 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2) Gb) (hGi : zbInvOKX Gb = true)
    (hg : Q.Le (invSucc g) (boxLow Gb))
    (hD : InZB (zeta1D 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2) Db)
    (hψ : R.Le (R.ofQ pl)
      (GamD 3 S w (FD_gd hw).1 (FD_gd hw).2 * inv _ (gaA (FD_gd hw).1 (FD_gd hw).2)).im) :
    R.Le (R.ofQ ((xlB wb Gb Db).2.1 + (pl + -0))) (Xid w * inv (Xi w) aX).im :=
  have aG : Apart0 (zeta1 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2) :=
    ⟨g, R.le_trans (R.ofQ_le hg) (boxLow_spec hG)⟩
  have H := xi_logd_G hw hsh aX aG
  have B := xl_box ⟨3, FD_apart0 hw⟩ aG hwb hwi hG hGi hD
  R.le_trans (R.le_of_eqv (ofQ_add' _ _)) (R.le_trans (R.add_le_add B.2.2.1
    (R.le_trans (R.le_of_eqv (ofQ_add' _ _)) (R.add_le_add hψ
      (R.le_of_eqv (R.eqv_symm (ofQ_neg_eqv _))))))
    (R.le_of_eqv (R.eqv_symm H.2)))

/-! ## The domain `FD` from a box of `w` -/

theorem le_add_q (x : R) {q : Q} (hq : Q.Le 0 q) : R.Le x (x + R.ofQ q) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
    (R.add_le_add (R.le_refl _) (R.ofQ_le hq))

theorem fd_re {S k : Nat} {w : Cx} (h1 : R.Le (R.ofQ (invSucc 3)) w.re) (h2 : R.Le (norm w) (R.ofQ (mq S)))
    (h3 : R.Le (R.ofQ (invSucc k)) (w.re + -R.ofQ (invSucc 1))) : FD 3 S k w :=
  ⟨h1, h2, R.le_trans h3 (R.le_trans (R.le_abs_self' _) (abs_re_le (w + -hf)))⟩

theorem fd_im {S k : Nat} {w : Cx} (h1 : R.Le (R.ofQ (invSucc 3)) w.re) (h2 : R.Le (norm w) (R.ofQ (mq S)))
    (h3 : R.Le (R.ofQ (invSucc k)) w.im) : FD 3 S k w :=
  ⟨h1, h2, R.le_trans h3 (R.le_trans (R.le_of_eqv (RE.eqv [w.im] (e1 := .var 0)
    (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qr2))
    (R.le_trans (R.le_abs_self' _) (abs_im_le (w + -hf))))⟩

/-- A point with `Re w ≥ ¼`, `‖w‖ ≤ S`, `Re w − ½ ≥ 1/(k+1)` and its small real shifts lie in `FD 3 (S+1) k`. -/
theorem fd_re_sh {S k : Nat} {w : Cx} (h1 : R.Le (R.ofQ (invSucc 3)) w.re) (h2 : R.Le (norm w) (R.ofQ (mq S)))
    (h3 : R.Le (R.ofQ (invSucc k)) (w.re + -R.ofQ (invSucc 1))) :
    FD 3 (S + 1) k w ∧ ∀ M : Nat, FD 3 (S + 1) k (w + ofR (R.ofQ (invSucc M))) :=
  ⟨fd_re h1 (R.le_mq_up h2 (Nat.le_succ _)) h3, fun M =>
    fd_re (R.le_trans h1 (le_add_q _ (invSucc_nonneg M))) (bd_add h2 (norm_ofR_invSucc_le M))
      (R.le_trans h3 (R.add_le_add (le_add_q _ (invSucc_nonneg M)) (R.le_refl _)))⟩

/-- The same with `Im w ≥ 1/(k+1)` in place of the distance from `½` along the real axis. -/
theorem fd_im_sh {S k : Nat} {w : Cx} (h1 : R.Le (R.ofQ (invSucc 3)) w.re) (h2 : R.Le (norm w) (R.ofQ (mq S)))
    (h3 : R.Le (R.ofQ (invSucc k)) w.im) :
    FD 3 (S + 1) k w ∧ ∀ M : Nat, FD 3 (S + 1) k (w + ofR (R.ofQ (invSucc M))) :=
  ⟨fd_im h1 (R.le_mq_up h2 (Nat.le_succ _)) h3, fun M =>
    fd_im (R.le_trans h1 (le_add_q _ (invSucc_nonneg M))) (bd_add h2 (norm_ofR_invSucc_le M))
      (R.le_trans h3 (le_add_q _ (Q.le_refl 0)))⟩

/-! ## Lower bounds of `ψ` as data -/

/-- `Re ψ(w) ≥ pl` for `x₁ ≤ Re w ≤ x₂`, `|Im w| ≥ y₁`. -/
abbrev PsiRe (x1 x2 y1 pl : Q) : Prop :=
  ∀ (j S : Nat) (w : Cx) (h1 : ZStrip j w) (h2 : R.Le (norm w) (R.ofQ (mq S))) (a : Apart0 (Gam j S w h1 h2)),
    R.Le (R.ofQ x1) w.re → R.Le w.re (R.ofQ x2) → R.Le (R.ofQ y1) (R.abs w.im) →
    R.Le (R.ofQ pl) (GamD j S w h1 h2 * inv _ a).re

/-- `Im ψ(w) ≥ pl` for `x₁ ≤ Re w ≤ x₂`, `y₁ ≤ Im w ≤ y₂`. -/
abbrev PsiIm (x1 x2 y1 y2 pl : Q) : Prop :=
  ∀ (j S : Nat) (w : Cx) (h1 : ZStrip j w) (h2 : R.Le (norm w) (R.ofQ (mq S))) (a : Apart0 (Gam j S w h1 h2)),
    R.Le (R.ofQ x1) w.re → R.Le w.re (R.ofQ x2) → R.Le (R.ofQ y1) w.im → R.Le w.im (R.ofQ y2) →
    R.Le (R.ofQ pl) (GamD j S w h1 h2 * inv _ a).im

theorem psiRe_of {P N Y m A : Nat} {x1 x2 y1 cLog pl : Q} (hOK : psiReOK x1 y1 cLog N Y A = true)
    (hpl : Q.Le pl (psiReLow P x1 x2 y1 cLog N Y m A)) : PsiRe x1 x2 y1 pl :=
  fun _ _ _ h1 h2 a hx1 hx2 hy1 => R.le_trans (R.ofQ_le hpl) (psi_re_low hOK h1 h2 a hx1 hx2 hy1)

theorem psiIm_of {P N Y m A : Nat} {x1 x2 y1 y2 pl : Q} (hOK : psiImOK x1 y1 N Y A = true)
    (hpl : Q.Le pl (psiImLow P x2 y1 y2 N m A)) : PsiIm x1 x2 y1 y2 pl :=
  fun _ _ _ h1 h2 a hx1 hx2 hy1 hy2 => R.le_trans (R.ofQ_le hpl) (psi_im_low hOK h1 h2 a hx1 hx2 hy1 hy2)

/-- The check `psiReOK` depends on `y1` only through `0 ≤ y1`. -/
theorem psiReOK_y {N Y A : Nat} {x1 y1 cLog : Q} (hOK : psiReOK x1 y1 cLog N Y A = true) {y : Q} (hy : Q.Le 0 y) :
    psiReOK x1 y cLog N Y A = true := by
  simp only [psiReOK, Bool.and_eq_true, decide_eq_true_eq] at hOK ⊢
  exact ⟨⟨⟨hOK.1.1.1, hy⟩, hOK.1.2⟩, hOK.2⟩

/-- A lower bound of `Re ψ` above the height `y`, from one check at any height and one sum per height. -/
theorem psiRe_y {P N Y m A : Nat} {x1 x2 y1 cLog : Q} (hOK : psiReOK x1 y1 cLog N Y A = true) {y pl : Q}
    (hy : Q.Le 0 y) (hpl : Q.Le pl (psiReLow P x1 x2 y cLog N Y m A)) : PsiRe x1 x2 y pl :=
  psiRe_of (psiReOK_y hOK hy) hpl

/-! ## Roots: one expansion of `G` with its error on a rectangle -/

/-- **The data of one expansion of `G(s) = (s − 1) ζ(s)`**: the certificates of its terms and coefficients, and
  the bound `‖G − P‖ ≤ 1/(A+1)` on the rectangle `[σ₁, σ₂] × [τ₁, τ₂]`, which lies in the region `Reg σL y₀`. -/
structure XRoot {σL y0 : Q} {j Sy : Nat} (hj : Q.Le (invSucc j) σL) (h0 : Q.Le 0 σL) (h3 : Q.Le σL 3)
    (hy : Q.Le (Q.abs y0) (mq Sy)) (T : ZT) (A : Nat) (σ1 σ2 τ1 τ2 : Q) : Prop where
  hc1 : Q.Le 0 T.c.1
  hc2 : Q.Le 0 T.c.2
  hall : ZTTerms T
  hco : ZTCoef T
  hr1 : Q.Le σL σ1
  hr2 : Q.Le σ2 3
  hr3 : Q.Le (y0 + -τ1) 1
  hr4 : Q.Le (τ2 + -y0) 1
  herr : ∀ z, InZB z ((σ1, σ2), (τ1, τ2)) →
    R.Le (norm (Gz hj h0 h3 hy z + -psumN (g4cf T.c T.D.N0) (z + -cqc T.c) T.K)) (R.ofQ (invSucc A))

/-- The rational conditions of a root in the upper half plane. -/
def xrOK (σL y0 : Q) (T : ZT) (A : Nat) (σ1 σ2 τ1 τ2 : Q) : Bool :=
  decide (Q.Le 0 T.c.1) && decide (Q.Le 0 T.c.2) && decide (Q.Le σL σ1) && decide (Q.Le σ2 3) &&
  decide (Q.Le (y0 + -τ1) 1) && decide (Q.Le (τ2 + -y0) 1) && zgOK4 σ1 σ2 τ1 τ2 T &&
  decide (Q.Le (ztErr4 σ1 σ2 τ1 τ2 T) (invSucc A))

/-- The rational conditions of a real-centred root on a rectangle across the real axis. -/
def xrSymOK (σL y0 : Q) (T : ZT) (A : Nat) (σ1 σ2 τ1 τ2 : Q) : Bool :=
  decide (Q.Le 0 T.c.1) && decide (Q.Le σL σ1) && decide (Q.Le σ2 3) &&
  decide (Q.Le (y0 + -τ1) 1) && decide (Q.Le (τ2 + -y0) 1) && zgOK4 σ1 σ2 0 τ2 T &&
  decide (Q.Le (ztErr4 σ1 σ2 0 τ2 T) (invSucc A)) && decide (Q.Le (-τ1) τ2)

section
variable {σL y0 : Q} {j Sy : Nat} (hj : Q.Le (invSucc j) σL) (h0 : Q.Le 0 σL) (h3 : Q.Le σL 3)
  (hy : Q.Le (Q.abs y0) (mq Sy))

/-- A root to the right of `Re s = 1`. -/
theorem xroot_re (T : ZT) {A : Nat} {σ1 σ2 τ1 τ2 : Q} (hall : ZTTerms T) (hco : ZTCoef T)
    (h : xrOK σL y0 T A σ1 σ2 τ1 τ2 = true) {k : Nat} (ha : Q.Le (invSucc k) (σ1 + -1)) :
    XRoot hj h0 h3 hy T A σ1 σ2 τ1 τ2 := by
  simp only [xrOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hOK⟩, hA⟩ := h
  exact ⟨hc1, hc2, hall, hco, hr1, hr2, hr3, hr4, fun z hz =>
    gz_err_up hj h0 h3 hy T hOK hall hA hr1 hr2 hr3 hr4 hz (apart1_of_re hz.1 ha)⟩

/-- A root above the real axis. -/
theorem xroot_im (T : ZT) {A : Nat} {σ1 σ2 τ1 τ2 : Q} (hall : ZTTerms T) (hco : ZTCoef T)
    (h : xrOK σL y0 T A σ1 σ2 τ1 τ2 = true) {k : Nat} (ha : Q.Le (invSucc k) (τ1 + -0)) :
    XRoot hj h0 h3 hy T A σ1 σ2 τ1 τ2 := by
  simp only [xrOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hOK⟩, hA⟩ := h
  exact ⟨hc1, hc2, hall, hco, hr1, hr2, hr3, hr4, fun z hz =>
    gz_err_up hj h0 h3 hy T hOK hall hA hr1 hr2 hr3 hr4 hz (apart1_of_im hz.2.2.1 ha)⟩

/-- A real-centred root on a rectangle across the real axis, to the right of `Re s = 1`. -/
theorem xroot_sym (T : ZT) {A : Nat} {σ1 σ2 τ1 τ2 : Q} (hall : ZTTerms T) (hco : ZTCoef T)
    (hc2 : T.c.2 = 0) (h : xrSymOK σL y0 T A σ1 σ2 τ1 τ2 = true) {k : Nat} (ha : Q.Le (invSucc k) (σ1 + -1)) :
    XRoot hj h0 h3 hy T A σ1 σ2 τ1 τ2 := by
  simp only [xrSymOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc1, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hOK⟩, hA⟩, hτ⟩ := h
  have hc2' : Q.Le 0 T.c.2 := by rw [hc2]; decide
  exact ⟨hc1, hc2', hall, hco, hr1, hr2, hr3, hr4, fun z hz =>
    gz_err_sym hj h0 h3 hy T hOK hall hc2 hτ hA hr1 hr2 hr3 hr4 hz (apart1_of_re hz.1 ha)
      (apart1_of_re (s := conj z) hz.1 ha)⟩

end

/-! ## Leaves: the boxes of `G` and `G′` on a small rectangle -/

/-- The rectangle widened by `r` on every side. -/
def zbWide (b : ZBox) (r : Q) : ZBox := ((b.1.1 + -r, b.1.2 + r), (b.2.1 + -r, b.2.2 + r))

/-- The box of `G` on the rectangle `sb`. -/
def xlG (T : ZT) (A : Nat) (sb : ZBox) : ZBox :=
  zbAdd (hornB (gsK T) (ztDel sb.1.1 sb.1.2 sb.2.1 sb.2.2 T.c) T.K) (errB (invSucc A))

/-- The box of `G′` on the rectangle `sb`. -/
def xlD (T : ZT) (m A : Nat) (sb : ZBox) : ZBox :=
  zbAdd (hornDB (gsK T) (ztDel sb.1.1 sb.1.2 sb.2.1 sb.2.2 T.c) T.K)
    (errB (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A))

section
variable {σL y0 : Q} {j Sy : Nat} {hj : Q.Le (invSucc j) σL} {h0 : Q.Le 0 σL} {h3 : Q.Le σL 3}
  {hy : Q.Le (Q.abs y0) (mq Sy)} {T : ZT} {A : Nat} {σ1 σ2 τ1 τ2 : Q}

theorem xlG_spec (X : XRoot hj h0 h3 hy T A σ1 σ2 τ1 τ2) {m : Nat} {sb : ZBox}
    (hin : zbSub (zbWide sb (dbR m)) ((σ1, σ2), (τ1, τ2)) = true) {x : Cx} (hx : InZB x sb) {j' S' : Nat}
    (hs : ZStrip j' x) (hS : R.Le (norm x) (R.ofQ (mq S'))) : InZB (zeta1 j' S' x hs hS) (xlG T A sb) :=
  have hx' : InZB x ((sb.1.1, sb.1.2), (sb.2.1, sb.2.2)) := hx
  have hxb : InZB x ((σ1, σ2), (τ1, τ2)) :=
    inZB_sub hin (near_rect (R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero x)))
      (R.ofQ_le (dbR_nonneg m))) hx')
  have hxr := reg_of_rect X.hr1 X.hr2 X.hr3 X.hr4 hxb
  inZB_eqv (eqv_trans (tl_split _ _) (Gz_eq hj h0 h3 hy hxr hs hS))
    (inZB_add (hornB_spec (del_box3 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 T.c) T.K _ _ (g4cf_box T X.hc1 X.hc2 X.hall X.hco))
      (inZB_errB (X.herr x hxb)))

theorem xlD_spec (X : XRoot hj h0 h3 hy T A σ1 σ2 τ1 τ2) {m : Nat} {sb : ZBox}
    (hin : zbSub (zbWide sb (dbR m)) ((σ1, σ2), (τ1, τ2)) = true) {x : Cx} (hx : InZB x sb) {j' S' : Nat}
    (hs : ZStrip j' x) (hS : R.Le (norm x) (R.ofQ (mq S'))) : InZB (zeta1D j' S' x hs hS) (xlD T m A sb) :=
  have hx' : InZB x ((sb.1.1, sb.1.2), (sb.2.1, sb.2.2)) := hx
  ztileD_box hj h0 h3 hy T X.hc1 X.hc2 X.hall X.hco hin X.hr1 X.hr2 X.hr3 X.hr4 X.herr hx' hs hS

/-- The check of a leaf for the real part: the box `wb` of `w`, its double inside the rectangle of the root after
  widening, the domain conditions, and `Re-low + (pl − 1.145) ≥ 1/(e+1)`. -/
def xlReOK (T : ZT) (m A g S k e : Nat) (wb : ZBox) (σ1 σ2 τ1 τ2 x1 x2 y1 pl : Q) : Bool :=
  zbSub (zbWide (zbAdd wb wb) (dbR m)) ((σ1, σ2), (τ1, τ2)) &&
  decide (Q.Le (invSucc 3) wb.1.1) && decide (Q.Le (bxNrm wb) (mq S)) &&
  decide (Q.Le (invSucc k) (wb.1.1 + -invSucc 1)) &&
  decide (Q.Le x1 wb.1.1) && decide (Q.Le wb.1.2 x2) && decide (Q.Le y1 wb.2.1) &&
  zbInvOKX wb && zbInvOKX (xlG T A (zbAdd wb wb)) &&
  decide (Q.Le (invSucc g) (boxLow (xlG T A (zbAdd wb wb)))) &&
  decide (Q.Le (invSucc e)
    ((xlB wb (xlG T A (zbAdd wb wb)) (xlD T m A (zbAdd wb wb))).1.1 + (pl + -lpiS)))

/-- The check of a leaf for the imaginary part. -/
def xlImOK (T : ZT) (m A g S k e : Nat) (wb : ZBox) (σ1 σ2 τ1 τ2 x1 x2 y1 y2 pl : Q) : Bool :=
  zbSub (zbWide (zbAdd wb wb) (dbR m)) ((σ1, σ2), (τ1, τ2)) &&
  decide (Q.Le (invSucc 3) wb.1.1) && decide (Q.Le (bxNrm wb) (mq S)) &&
  decide (Q.Le (invSucc k) wb.2.1) &&
  decide (Q.Le x1 wb.1.1) && decide (Q.Le wb.1.2 x2) && decide (Q.Le y1 wb.2.1) && decide (Q.Le wb.2.2 y2) &&
  zbInvOKX wb && zbInvOKX (xlG T A (zbAdd wb wb)) &&
  decide (Q.Le (invSucc g) (boxLow (xlG T A (zbAdd wb wb)))) &&
  decide (Q.Le (invSucc e)
    ((xlB wb (xlG T A (zbAdd wb wb)) (xlD T m A (zbAdd wb wb))).2.1 + (pl + -0)))

/-- **A leaf for the real part**: `Re ξ′/ξ(w) ≥ 1/(e+1)` for every `w` of the box `wb`. -/
theorem xi_leaf_re (X : XRoot hj h0 h3 hy T A σ1 σ2 τ1 τ2) {x1 x2 y1 pl : Q} (hψ : PsiRe x1 x2 y1 pl)
    {m g S k e : Nat} {wb : ZBox} (h : xlReOK T m A g S k e wb σ1 σ2 τ1 τ2 x1 x2 y1 pl = true) {w : Cx}
    (hw : InZB w wb) (aX : Apart0 (Xi w)) : R.Le (R.ofQ (invSucc e)) (Xid w * inv (Xi w) aX).re := by
  simp only [xlReOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hin, q1⟩, q2⟩, q3⟩, p1⟩, p2⟩, p3⟩, hwi⟩, hGi⟩, hg⟩, hfin⟩ := h
  have hfd := fd_re_sh (S := S) (k := k) (R.le_trans (R.ofQ_le q1) hw.1)
    (R.le_trans (norm_le_of_box hw) (R.ofQ_le q2))
    (R.le_trans (R.ofQ_le q3) (R.le_trans (R.le_of_eqv (ofQ_add' _ _))
      (R.add_le_add hw.1 (R.le_of_eqv (R.eqv_symm (ofQ_neg_eqv _))))))
  have hs := inZB_add hw hw
  exact R.le_trans (R.ofQ_le hfin) (xi_logd_re hfd.1 (M0 := 0) (fun M _ => hfd.2 M) aX hw hwi
    (xlG_spec X hin hs _ _) hGi hg (xlD_spec X hin hs _ _)
    (hψ _ _ _ _ _ _ (R.le_trans (R.ofQ_le p1) hw.1) (R.le_trans hw.2.1 (R.ofQ_le p2))
      (R.le_trans (R.ofQ_le p3) (R.le_trans hw.2.2.1 (R.le_abs_self' _)))))

/-- **A leaf for the imaginary part**: `Im ξ′/ξ(w) ≥ 1/(e+1)` for every `w` of the box `wb`. -/
theorem xi_leaf_im (X : XRoot hj h0 h3 hy T A σ1 σ2 τ1 τ2) {x1 x2 y1 y2 pl : Q} (hψ : PsiIm x1 x2 y1 y2 pl)
    {m g S k e : Nat} {wb : ZBox} (h : xlImOK T m A g S k e wb σ1 σ2 τ1 τ2 x1 x2 y1 y2 pl = true) {w : Cx}
    (hw : InZB w wb) (aX : Apart0 (Xi w)) : R.Le (R.ofQ (invSucc e)) (Xid w * inv (Xi w) aX).im := by
  simp only [xlImOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hin, q1⟩, q2⟩, q3⟩, p1⟩, p2⟩, p3⟩, p4⟩, hwi⟩, hGi⟩, hg⟩, hfin⟩ := h
  have hfd := fd_im_sh (S := S) (k := k) (R.le_trans (R.ofQ_le q1) hw.1)
    (R.le_trans (norm_le_of_box hw) (R.ofQ_le q2)) (R.le_trans (R.ofQ_le q3) hw.2.2.1)
  have hs := inZB_add hw hw
  exact R.le_trans (R.ofQ_le hfin) (xi_logd_im hfd.1 (M0 := 0) (fun M _ => hfd.2 M) aX hw hwi
    (xlG_spec X hin hs _ _) hGi hg (xlD_spec X hin hs _ _)
    (hψ _ _ _ _ _ _ (R.le_trans (R.ofQ_le p1) hw.1) (R.le_trans hw.2.1 (R.ofQ_le p2))
      (R.le_trans (R.ofQ_le p3) hw.2.2.1) (R.le_trans hw.2.2.2 (R.ofQ_le p4))))

/-! ## Segments: the two edge conditions as properties of one real coordinate -/

/-- `Re ξ′/ξ(x + iy) ≥ 1/(e+1)` wherever `ξ(x + iy)` is apart from `0` (a property of `y`). -/
abbrev LdRe (x : Q) (e : Nat) (y : R) : Prop :=
  ∀ aX : Apart0 (Xi ⟨R.ofQ x, y⟩), R.Le (R.ofQ (invSucc e)) (Xid ⟨R.ofQ x, y⟩ * inv (Xi ⟨R.ofQ x, y⟩) aX).re

/-- `Im ξ′/ξ(x + iy) ≥ 1/(e+1)` wherever `ξ(x + iy)` is apart from `0` (a property of `x`). -/
abbrev LdIm (y : Q) (e : Nat) (x : R) : Prop :=
  ∀ aX : Apart0 (Xi ⟨x, R.ofQ y⟩), R.Le (R.ofQ (invSucc e)) (Xid ⟨x, R.ofQ y⟩ * inv (Xi ⟨x, R.ofQ y⟩) aX).im

theorem ldRe_stable {x : Q} {e : Nat} (y : R) (h : (LdRe x e y → False) → False) : LdRe x e y :=
  fun aX => R.le_of_not_lt fun hlt => h fun q => R.not_lt_of_le (q aX) hlt

theorem ldIm_stable {y : Q} {e : Nat} (x : R) (h : (LdIm y e x → False) → False) : LdIm y e x :=
  fun aX => R.le_of_not_lt fun hlt => h fun q => R.not_lt_of_le (q aX) hlt

/-- **Two adjacent segments glue**, for a property that is stable under double negation (no case split on
  the position of the point is needed). -/
theorem seg_merge {P : R → Prop} (st : ∀ y, ((P y → False) → False) → P y) {a b c : Q}
    (h1 : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → P y) (h2 : ∀ y, R.Le (R.ofQ b) y → R.Le y (R.ofQ c) → P y) :
    ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ c) → P y := fun y ha hc =>
  st y fun hn => hn (h2 y (R.le_of_not_lt fun hlt => hn (h1 y ha (R.le_of_lt hlt))) hc)

/-- A leaf of the right kind as a segment of the line `Re w = x`. -/
theorem ldRe_leaf (X : XRoot hj h0 h3 hy T A σ1 σ2 τ1 τ2) {x1 x2 y1 pl : Q} (hψ : PsiRe x1 x2 y1 pl)
    {m g S k e : Nat} {x a b : Q} (h : xlReOK T m A g S k e ((x, x), (a, b)) σ1 σ2 τ1 τ2 x1 x2 y1 pl = true) :
    ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → LdRe x e y := fun _ h1 h2 aX =>
  xi_leaf_re X hψ h ⟨R.le_refl _, R.le_refl _, h1, h2⟩ aX

/-- A leaf of the top kind as a segment of the line `Im w = y`. -/
theorem ldIm_leaf (X : XRoot hj h0 h3 hy T A σ1 σ2 τ1 τ2) {x1 x2 y1 y2 pl : Q} (hψ : PsiIm x1 x2 y1 y2 pl)
    {m g S k e : Nat} {y a b : Q} (h : xlImOK T m A g S k e ((a, b), (y, y)) σ1 σ2 τ1 τ2 x1 x2 y1 y2 pl = true) :
    ∀ x, R.Le (R.ofQ a) x → R.Le x (R.ofQ b) → LdIm y e x := fun _ h1 h2 aX =>
  xi_leaf_im X hψ h ⟨h1, h2, R.le_refl _, R.le_refl _⟩ aX

end

end Cx

end TDLean.Constructive
