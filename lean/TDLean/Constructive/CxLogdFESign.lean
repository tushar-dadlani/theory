/-
  TDLean.Constructive.CxLogdFESign -- **W782: the sign of `Re ζ′/ζ(s) + Re ζ′/ζ(1 − s)` in the critical strip, for
  `|Im s| ≥ 12`.**

  `Cx.logd_fe_strip` (W781) is `(ψ(w) + 2ζ′/ζ(2w)) + (ψ(1/2 − w) + 2ζ′/ζ(1 − 2w)) = 2 log π` (`w = s/2`).

  * `Cx.psi_re_strip`: `Re ψ(w) ≥ pl − 2/(B+1)` for `0 < Re w ≤ 1/2`, `|Im w| ≥ B + 1`, from a lower bound `pl` of
    `Re ψ` on `1 ≤ Re ≤ 3/2` at the same heights (`Cx.PsiRe`, W779) and `ψ(w) = ψ(w + 1) − 1/w`;
  * **`Cx.logd_fe_sign`**: for `1/(j+1) ≤ Re w ≤ 1/2 − 1/(j+1)`, `|Im w| ≥ B + 1`, wherever `ξ(w)` is apart from `0`,
    `Re 2ζ′/ζ(2w) + Re 2ζ′/ζ(1 − 2w) ≤ 2·1.145 − 2(pl − 2/(B+1))`;
  * `Cx.psiRe6`: `Re ψ ≥ 1.64` on `1 ≤ Re ≤ 3/2`, `|Im| ≥ 6` (one rational check);
  * **`Cx.logd_fe_sign12`**: for `|Im w| ≥ 6` (that is `|Im s| ≥ 12`):
    `Re 2ζ′/ζ(2w) + Re 2ζ′/ζ(1 − 2w) ≤ −3/10`, so `Re ζ′/ζ(s) + Re ζ′/ζ(1 − s) ≤ −3/20`.

  `Cx.speiser_sign` (W772) is the case `Re s = 1/2` (there for `t ≥ 100`, with the two terms equal).

  Scope: a tool for the route R6. The threshold `12` is what the crude bound `|1/w| ≤ 2/|Im w|` gives; the sign of
  `log π − ½ Re ψ(s/2) − ½ Re ψ((1 − s)/2)` changes near `|Im s| ≈ 6.29`, which is not proved here. The sum of the
  two terms being negative does not give the sign of `Re ζ′/ζ(s)` alone: that needs the sign of `Re ξ′/ξ(s)` to
  the left of the line, which is where RH enters Speiser's theorem. Speiser's theorem is not proved; nothing here
  is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogdFE
import TDLean.Constructive.CxSpeiserSign

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `Z + Z′ ≤ 2l − 2a` from `(P + Z) + (P′ + Z′) = 2L`, `L ≤ l`, `P, P′ ≥ a`. -/
theorem R.sign_alg {P Z P' Z' L : R} {l a : Q} (h : R.Eqv ((P + Z) + (P' + Z')) (R.ofQ 2 * L))
    (hL : R.Le L (R.ofQ l)) (hP : R.Le (R.ofQ a) P) (hP' : R.Le (R.ofQ a) P') :
    R.Le (Z + Z') (R.ofQ (l + l + -a + -a)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [P, Z, P', Z'] (e1 := .add (.var 1) (.var 3))
      (e2 := .add (.add (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.neg (.var 0))) (.neg (.var 2)))
      fun v => by qr2)
    (R.add_respects (R.add_respects (R.eqv_trans h (RE.eqv [L] (e1 := .mul (.const 2) (.var 0))
      (e2 := .add (.var 0) (.var 0)) fun v => by qr2)) (R.eqv_refl _)) (R.eqv_refl _))))
    (R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add hL hL) (R.neg_le_neg hP)) (R.neg_le_neg hP'))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.add (.const l) (.const l)) (.neg (.const a))) (.neg (.const a)))
        (e2 := .const (l + l + -a + -a)) fun _ => Q.eqv_refl _)))

namespace Cx

/-- **`Re ψ(w) ≥ pl − 2/(B+1)`** for `0 < Re w ≤ 1/2`, `|Im w| ≥ B + 1`, from `Re ψ ≥ pl` on `1 ≤ Re ≤ 3/2`. -/
theorem psi_re_strip {j S B : Nat} {pl : Q} (hψ : PsiRe 1 ⟨3, 2, by decide⟩ (mq (B + 1)) pl) {w : Cx}
    (h1 : ZStrip j w) (h2 : R.Le (norm w) (R.ofQ (mq S))) (a : Apart0 (Gam j S w h1 h2))
    (hx : R.Le w.re (R.ofQ (invSucc 1))) (hy : R.Le (R.ofQ (mq (B + 1))) (R.abs w.im)) :
    R.Le (R.ofQ (pl + -(mq 2 * invSucc B))) (GamD j S w h1 h2 * inv _ a).re := by
  have h2' : R.Le (norm w) (R.ofQ (mq (S + 1))) := R.le_trans h2 (mq_cast_le (Nat.le_succ S))
  have hw : R.Le (R.ofQ (mq (B + 1))) (norm w) := R.le_trans hy (abs_im_le w)
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg j)) h1
  have aw : Apart0 w := ⟨0, R.le_trans (R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 0) (by decide)))
      (mq_cast_le (Nat.succ_le_succ (Nat.zero_le B)))) hw⟩
  have ps := psi_succ h1 h2 (gaJ h1 h2') (gaJ (zs_one h1) (bd_add h2' one_bd1)) aw
  have lo := hψ j (S + 1 + 1) (w + ofR (R.ofQ 1)) (zs_one h1) (bd_add h2' one_bd1)
    (gaJ (zs_one h1) (bd_add h2' one_bd1))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1)) fun v => by qr2))
      (R.add_le_add h0 (R.le_refl _)))
    (R.le_trans (R.add_le_add hx (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc 1)) (.const 1)) (e2 := .const ⟨3, 2, by decide⟩) fun v => by
        simp only [RE.ev]; decide)))
    (R.le_of_le_of_eqv hy (R.abs_respects (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qr2)))
  have hI := R.le_trans (R.le_trans (R.le_abs_self' _) (abs_re_le _)) (inv_small hw aw)
  have e : Eqv (GamD j S w h1 h2 * inv _ a) (GamD j (S + 1) w h1 h2' * inv _ (gaJ h1 h2')) :=
    mul_respects (GamD_resp (eqv_refl _) h1 h2 h1 h2') (inv_respects (Gam_resp (eqv_refl _) h1 h2 h1 h2') _ _)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (pl + -(mq 2 * invSucc B)))
      (e2 := .add (.const pl) (.neg (.const (mq 2 * invSucc B)))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.add_le_add lo (R.neg_le_neg hI)) (R.le_of_eqv (R.eqv_trans
      (R.add_respects ps.1 (R.eqv_refl _))
      (R.eqv_trans (RE.eqv [(GamD j (S + 1) w h1 h2' * inv _ (gaJ h1 h2')).re, (inv w aw).re]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qr2)
        (R.eqv_symm e.1)))))

/-- `x ≤ b` from `0 ≤ a ≤ b − x`. -/
theorem le_of_sub_ge {x b a : R} (ha : R.Le (R.ofQ 0) a) (h : R.Le a (b + -x)) : R.Le x b :=
  R.le_trans (le_add_nn (R.le_trans ha h)) (R.le_of_eqv (RE.eqv [x, b]
    (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qr2))

/-- **The sign in the strip**: for `1/(j+1) ≤ Re w ≤ 1/2 − 1/(j+1)`, `|Im w| ≥ B + 1`, wherever `ξ(w)` is apart
from `0`, `Re 2ζ′/ζ(2w) + Re 2ζ′/ζ(1 − 2w) ≤ 2·1.145 − 2(pl − 2/(B+1))`. -/
theorem logd_fe_sign {j S S' B : Nat} {pl : Q} (hψ : PsiRe 1 ⟨3, 2, by decide⟩ (mq (B + 1)) pl) {w : Cx}
    (h1 : R.Le (R.ofQ (invSucc j)) w.re) (h2 : R.Le (R.ofQ (invSucc j)) (R.ofQ (invSucc 1) + -w.re))
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : S + 2 ≤ S') (hy : R.Le (R.ofQ (mq (B + 1))) (R.abs w.im))
    (h3 : R.Le (R.ofQ (invSucc 0)) (R.abs w.im)) (aX : Apart0 (Xi w)) :
    R.Le ((zetaCD j (S' + S') 0 (w + w) (FD_cdom (fd_strip h1 h2 hS hS' h3).1.1) *
          inv _ (aZ_of_xi (fd_strip h1 h2 hS hS' h3).1.1 aX) * ofR (R.ofQ 2)).re +
        (zetaCD j (S' + S') 0 (hf + -w + (hf + -w)) (FD_cdom (fd_strip h1 h2 hS hS' h3).2.1) *
          inv _ (aZ_of_xi (fd_strip h1 h2 hS hS' h3).2.1 (aX.congr (eqv_symm (Xi_symm w)))) * ofR (R.ofQ 2)).re)
      (R.ofQ (lpiS + lpiS + -(pl + -(mq 2 * invSucc B)) + -(pl + -(mq 2 * invSucc B)))) := by
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg j)) h1
  have hw := (fd_strip h1 h2 hS hS' h3).1.1
  have hv := (fd_strip h1 h2 hS hS' h3).2.1
  have E := re_two_real (logd_fe_strip h1 h2 hS hS' h3 aX)
  have P1 : R.Le (R.ofQ (pl + -(mq 2 * invSucc B)))
      (GamD j S' w (FD_gd hw).1 (FD_gd hw).2 * inv _ (gaJ (FD_gd hw).1 (FD_gd hw).2)).re :=
    psi_re_strip hψ (FD_gd hw).1 (FD_gd hw).2 (gaJ (FD_gd hw).1 (FD_gd hw).2)
      (le_of_sub_ge (R.ofQ_le (invSucc_nonneg j)) h2) hy
  have P2 : R.Le (R.ofQ (pl + -(mq 2 * invSucc B)))
      (GamD j S' (hf + -w) (FD_gd hv).1 (FD_gd hv).2 * inv _ (gaJ (FD_gd hv).1 (FD_gd hv).2)).re :=
    psi_re_strip hψ (FD_gd hv).1 (FD_gd hv).2 (gaJ (FD_gd hv).1 (FD_gd hv).2)
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h0)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 1)) (.neg (.const 0))) (e2 := .const (invSucc 1)) fun v => by qr2)))
      (R.le_of_le_of_eqv hy (R.eqv_trans (R.eqv_symm (R.abs_neg_eqv w.im)) (R.abs_respects (RE.eqv [w.im]
        (e1 := .neg (.var 0)) (e2 := .add (.const 0) (.neg (.var 0))) fun v => by qr2))))
  exact R.sign_alg (P := (GamD j S' w (FD_gd hw).1 (FD_gd hw).2 * inv _ (gaJ (FD_gd hw).1 (FD_gd hw).2)).re)
    (P' := (GamD j S' (hf + -w) (FD_gd hv).1 (FD_gd hv).2 * inv _ (gaJ (FD_gd hv).1 (FD_gd hv).2)).re)
    (L := R.lpi) E lpi_le_S P1 P2

/-- `Re ψ ≥ 1.64` on `1 ≤ Re ≤ 3/2`, `|Im| ≥ 6` (the value of the bound is `≈ 1.648`). -/
theorem psiRe6 : PsiRe 1 ⟨3, 2, by decide⟩ (mq (5 + 1)) ⟨164, 100, by decide⟩ :=
  psiRe_y (P := 40) (m := 0) psiReOK_one (by decide) (by decide +kernel)

/-- **The sign for `|Im s| ≥ 12`** (`|Im w| ≥ 6`): `Re 2ζ′/ζ(2w) + Re 2ζ′/ζ(1 − 2w) ≤ −3/10` in the strip, wherever
`ξ(w)` is apart from `0`. -/
theorem logd_fe_sign12 {j S S' : Nat} {w : Cx}
    (h1 : R.Le (R.ofQ (invSucc j)) w.re) (h2 : R.Le (R.ofQ (invSucc j)) (R.ofQ (invSucc 1) + -w.re))
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : S + 2 ≤ S') (hy : R.Le (R.ofQ (mq (5 + 1))) (R.abs w.im))
    (h3 : R.Le (R.ofQ (invSucc 0)) (R.abs w.im)) (aX : Apart0 (Xi w)) :
    R.Le ((zetaCD j (S' + S') 0 (w + w) (FD_cdom (fd_strip h1 h2 hS hS' h3).1.1) *
          inv _ (aZ_of_xi (fd_strip h1 h2 hS hS' h3).1.1 aX) * ofR (R.ofQ 2)).re +
        (zetaCD j (S' + S') 0 (hf + -w + (hf + -w)) (FD_cdom (fd_strip h1 h2 hS hS' h3).2.1) *
          inv _ (aZ_of_xi (fd_strip h1 h2 hS hS' h3).2.1 (aX.congr (eqv_symm (Xi_symm w)))) * ofR (R.ofQ 2)).re)
      (R.ofQ (-⟨3, 10, by decide⟩)) :=
  R.le_trans (logd_fe_sign psiRe6 h1 h2 hS hS' hy h3 aX) (R.ofQ_le (by decide +kernel))

end Cx

end TDLean.Constructive
