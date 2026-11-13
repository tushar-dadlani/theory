/-
  TDLean.Constructive.CxLogdFE -- **W781: the logarithmic derivative of the functional equation in the critical
  strip.**

  With `w = s/2`: for `w` and `1/2 − w` both in the domain `FD j S k` (so `0 < Re w < 1/2`), wherever `ξ(w)` is
  apart from `0`,

      (ψ(w) + 2·ζ′/ζ(2w)) + (ψ(1/2 − w) + 2·ζ′/ζ(1 − 2w)) = 2·log π            (`Cx.logd_fe`)

  that is `ζ′/ζ(s) + ζ′/ζ(1 − s) = log π − ½ψ(s/2) − ½ψ((1 − s)/2)`. It follows from `Cx.xi_logd` (W776) at `w`
  and at `1/2 − w`, and from `ξ(1/2 − w) = ξ(w)`, `ξ′(1/2 − w) = −ξ′(w)`: the terms `1/w + 1/(w − 1/2)` cancel.

  * `Cx.gaJ`: `Γ(w)` is apart from `0` on every strip `Re w ≥ 1/(j+1)` (from `Γ(w + 1) = w Γ(w)` and the case
    `Re ≥ 1/4`);
  * `Cx.aZ_of_xi`: `ζ(2w)` is apart from `0` where `ξ(w)` is;
  * **`Cx.logd_fe`**: the identity (`Cx.re_two_real` reads off its real part, `= 2 log π`);
  * `Cx.fd_strip`: the points `1/(j+1) ≤ Re w ≤ 1/2 − 1/(j+1)`, `|Im w| ≥ 1/(k+1)`, `‖w‖ ≤ S`, their reflections
    `1/2 − w` and all small real shifts of both lie in one domain `FD j S' k`;
  * **`Cx.logd_fe_strip`**: the identity at such points, with one hypothesis: `ξ(w)` apart from `0`.

  `Cx.speiser_line` (W768) is the real part of this identity on the line `Re w = 1/4`.

  Scope: an identity between functions that are already defined, the first piece of the route R6 (Speiser's
  theorem: RH ⇔ `ζ′ ≠ 0` for `0 < Re s < 1/2`). It is not Speiser's theorem and no part of its proof beyond this
  identity: the sign of `Re ζ′/ζ` on horizontal segments at suitable heights (Levinson–Montgomery), the
  indentation at the zeros on the line, the left edge (`ζ` is not defined here for `Re s ≤ 0`) and the Hadamard
  product for the converse are all missing. Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiLogdBox

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Apartness of `Γ` and of `ζ` -/

/-- **`Γ(w)` is apart from `0` on every strip `Re w ≥ 1/(j+1)`.** -/
def gaJ {j S : Nat} {w : Cx} (hs : ZStrip j w) (hS : R.Le (norm w) (R.ofQ (mq S))) : Apart0 (Gam j S w hs hS) :=
  have h3 : ZStrip 3 (shK w 1) := R.le_trans (R.ofQ_le (by decide))
    (shK_re_mq (R.le_trans (R.ofQ_le (invSucc_nonneg j)) hs) 1)
  apart_div (norm_le_bd (wprodK w 1)) ((gaA h3 (shK_norm hS 1)).congr
    (eqv_trans (Gam_resp (eqv_refl _) h3 (shK_norm hS 1) (R.le_trans hs (shK_re w 1)) (shK_norm hS 1))
      (Gam_shift hs hS 1)))

/-- **`ζ(2w)` is apart from `0` where `ξ(w)` is.** -/
def aZ_of_xi {j S k : Nat} {w : Cx} (hw : FD j S k w) (aX : Apart0 (Xi w)) :
    Apart0 (zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩) :=
  apart_div (norm_le_bd _) (apart_div (norm_le_bd _) (aX.congr (Xi_strip hw)))

/-! ## Algebra -/

theorem lf1_alg (I0 I1 L P Z P' Z' : Cx) :
    Eqv ((P + Z) + (P' + Z'))
      ((I0 + I1 + (-(ofR (R.ofQ 1) * L) + P + Z)) + ((-I1) + (-I0) + (-(ofR (R.ofQ 1) * L) + P' + Z')) +
        ofR (R.ofQ 2) * L) :=
  CE.eqv [I0, I1, L, P, Z, P', Z']
    (e1 := .add (.add (.var 3) (.var 4)) (.add (.var 5) (.var 6)))
    (e2 := .add (.add (.add (.add (.var 0) (.var 1)) (.add (.add (.neg (.mul (.const 1) (.var 2))) (.var 3)) (.var 4)))
      (.add (.add (.neg (.var 1)) (.neg (.var 0))) (.add (.add (.neg (.mul (.const 1) (.var 2))) (.var 5)) (.var 6))))
      (.mul (.const 2) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem lf2_alg (Q X : Cx) : Eqv (Q + -Q + X) X :=
  CE.eqv [Q, X] (e1 := .add (.add (.var 0) (.neg (.var 0))) (.var 1)) (e2 := .var 1)
    (fun v => by cering) (fun v => by cering)

theorem lf3_alg (a b : Cx) : Eqv ((-a) * b) (-(a * b)) :=
  CE.eqv [a, b] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-- Two expansions of quotients that are opposite, with opposite polar terms, add up to `2L`. -/
theorem lf_alg {Q Qv I0 I1 J0 J1 L P Z P' Z' : Cx}
    (h1 : Eqv Q (I0 + I1 + (-(ofR (R.ofQ 1) * L) + P + Z)))
    (h2 : Eqv Qv (J0 + J1 + (-(ofR (R.ofQ 1) * L) + P' + Z')))
    (hQ : Eqv Qv (-Q)) (hJ0 : Eqv J0 (-I1)) (hJ1 : Eqv J1 (-I0)) :
    Eqv ((P + Z) + (P' + Z')) (ofR (R.ofQ 2) * L) :=
  eqv_trans (lf1_alg I0 I1 L P Z P' Z')
    (eqv_trans (add_respects (add_respects (eqv_symm h1)
      (eqv_trans (add_respects (add_respects (eqv_symm hJ0) (eqv_symm hJ1)) (eqv_refl _))
        (eqv_trans (eqv_symm h2) hQ))) (eqv_refl _)) (lf2_alg Q _))

/-! ## The identity -/

/-- **The logarithmic derivative of the functional equation**:
`(ψ(w) + 2ζ′/ζ(2w)) + (ψ(1/2 − w) + 2ζ′/ζ(1 − 2w)) = 2 log π` for `w` and `1/2 − w` in `FD j S k`, wherever
`ξ(w)` is apart from `0`. -/
theorem logd_fe {j S k : Nat} {w : Cx} (hw : FD j S k w) (hv : FD j S k (hf + -w)) {M0 : Nat}
    (hsh : ∀ M, M0 ≤ M → FD j S k (w + ofR (R.ofQ (invSucc M))))
    (hshv : ∀ M, M0 ≤ M → FD j S k (hf + -w + ofR (R.ofQ (invSucc M)))) (aX : Apart0 (Xi w)) :
    Eqv ((GamD j S w (FD_gd hw).1 (FD_gd hw).2 * inv _ (gaJ (FD_gd hw).1 (FD_gd hw).2) +
          zetaCD j (S + S) k (w + w) (FD_cdom hw) * inv _ (aZ_of_xi hw aX) * ofR (R.ofQ 2)) +
        (GamD j S (hf + -w) (FD_gd hv).1 (FD_gd hv).2 * inv _ (gaJ (FD_gd hv).1 (FD_gd hv).2) +
          zetaCD j (S + S) k (hf + -w + (hf + -w)) (FD_cdom hv) *
            inv _ (aZ_of_xi hv (aX.congr (eqv_symm (Xi_symm w)))) * ofR (R.ofQ 2)))
      (ofR (R.ofQ 2) * ofR R.lpi) := by
  have H1 := xi_logd hw hsh aX ⟨j, FD_apart0 hw⟩ ⟨k, hw.2.2⟩ (apart_exp (norm_le_bd _))
    (gaJ (FD_gd hw).1 (FD_gd hw).2) (aZ_of_xi hw aX)
  have H2 := xi_logd hv hshv (aX.congr (eqv_symm (Xi_symm w))) ⟨j, FD_apart0 hv⟩ ⟨k, hv.2.2⟩
    (apart_exp (norm_le_bd _)) (gaJ (FD_gd hv).1 (FD_gd hv).2) (aZ_of_xi hv (aX.congr (eqv_symm (Xi_symm w))))
  have hQ : Eqv (Xid (hf + -w) * inv (Xi (hf + -w)) (aX.congr (eqv_symm (Xi_symm w)))) (-(Xid w * inv (Xi w) aX)) :=
    eqv_trans (mul_respects (Xid_symm w) (inv_respects (Xi_symm w) _ aX)) (lf3_alg _ _)
  have hJ0 : Eqv (inv (hf + -w) ⟨j, FD_apart0 hv⟩) (-inv (w + -hf) ⟨k, hw.2.2⟩) :=
    eqv_trans (inv_respects (subflip_alg hf w) _ (Apart0.congr ⟨j, FD_apart0 hv⟩ (subflip_alg hf w)))
      (inv_neg' ⟨k, hw.2.2⟩ _)
  have hJ1 : Eqv (inv (hf + -w + -hf) ⟨k, hv.2.2⟩) (-inv w ⟨j, FD_apart0 hw⟩) :=
    eqv_trans (inv_respects (fe_hw_alg w) _ (Apart0.congr ⟨k, hv.2.2⟩ (fe_hw_alg w)))
      (inv_neg' ⟨j, FD_apart0 hw⟩ _)
  exact lf_alg H1 H2 hQ hJ0 hJ1

/-! ## The strip away from the real axis -/

theorem fd_far {j S k : Nat} {z : Cx} {y : R} (h1 : ZStrip j z) (h2 : R.Le (norm z) (R.ofQ (mq S)))
    (h3 : R.Le (R.ofQ (invSucc k)) (R.abs y)) (e : R.Eqv (R.abs y) (R.abs (z + -hf).im)) : FD j S k z :=
  ⟨h1, h2, R.le_trans (R.le_of_le_of_eqv h3 e) (abs_im_le _)⟩

/-- **The strip domain**: for `1/(j+1) ≤ Re w ≤ 1/2 − 1/(j+1)`, `|Im w| ≥ 1/(k+1)`, `‖w‖ ≤ S`, the points `w`,
`1/2 − w` and all their real shifts by `1/(M+1)` lie in `FD j S' k` (`S' ≥ S + 2`). -/
theorem fd_strip {j S S' k : Nat} {w : Cx} (h1 : R.Le (R.ofQ (invSucc j)) w.re)
    (h2 : R.Le (R.ofQ (invSucc j)) (R.ofQ (invSucc 1) + -w.re)) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : S + 2 ≤ S') (h3 : R.Le (R.ofQ (invSucc k)) (R.abs w.im)) :
    (FD j S' k w ∧ ∀ M : Nat, FD j S' k (w + ofR (R.ofQ (invSucc M)))) ∧
    (FD j S' k (hf + -w) ∧ ∀ M : Nat, FD j S' k (hf + -w + ofR (R.ofQ (invSucc M)))) :=
  ⟨⟨fd_far h1 (R.le_mq_up hS (Nat.le_trans (Nat.le_add_right S 2) hS')) h3
      (R.abs_respects (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qr2)),
    fun M => fd_far (R.le_trans h1 (le_add_q _ (invSucc_nonneg M)))
      (R.le_mq_up (bd_add hS (norm_ofR_invSucc_le M)) (Nat.le_trans (Nat.le_succ _) hS')) h3
      (R.abs_respects (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.const 0)) (.neg (.const 0)))
        fun v => by qr2))⟩,
   ⟨fd_far h2 (R.le_mq_up (norm_hfw hS) (by omega)) h3
      (R.eqv_trans (R.eqv_symm (R.abs_neg_eqv w.im)) (R.abs_respects (RE.eqv [w.im] (e1 := .neg (.var 0))
        (e2 := .add (.add (.const 0) (.neg (.var 0))) (.neg (.const 0))) fun v => by qr2))),
    fun M => fd_far (R.le_trans h2 (le_add_q _ (invSucc_nonneg M)))
      (R.le_mq_up (bd_add (norm_hfw hS) (norm_ofR_invSucc_le M)) (by omega)) h3
      (R.eqv_trans (R.eqv_symm (R.abs_neg_eqv w.im)) (R.abs_respects (RE.eqv [w.im] (e1 := .neg (.var 0))
        (e2 := .add (.add (.add (.const 0) (.neg (.var 0))) (.const 0)) (.neg (.const 0))) fun v => by qr2)))⟩⟩

/-- **The identity in the strip, away from the real axis**: for `1/(j+1) ≤ Re w ≤ 1/2 − 1/(j+1)`,
`|Im w| ≥ 1/(k+1)`, wherever `ξ(w)` is apart from `0`,
`(ψ(w) + 2ζ′/ζ(2w)) + (ψ(1/2 − w) + 2ζ′/ζ(1 − 2w)) = 2 log π`. -/
theorem logd_fe_strip {j S S' k : Nat} {w : Cx} (h1 : R.Le (R.ofQ (invSucc j)) w.re)
    (h2 : R.Le (R.ofQ (invSucc j)) (R.ofQ (invSucc 1) + -w.re)) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : S + 2 ≤ S') (h3 : R.Le (R.ofQ (invSucc k)) (R.abs w.im)) (aX : Apart0 (Xi w)) :
    Eqv ((GamD j S' w (FD_gd (fd_strip h1 h2 hS hS' h3).1.1).1 (FD_gd (fd_strip h1 h2 hS hS' h3).1.1).2 *
            inv _ (gaJ (FD_gd (fd_strip h1 h2 hS hS' h3).1.1).1 (FD_gd (fd_strip h1 h2 hS hS' h3).1.1).2) +
          zetaCD j (S' + S') k (w + w) (FD_cdom (fd_strip h1 h2 hS hS' h3).1.1) *
            inv _ (aZ_of_xi (fd_strip h1 h2 hS hS' h3).1.1 aX) * ofR (R.ofQ 2)) +
        (GamD j S' (hf + -w) (FD_gd (fd_strip h1 h2 hS hS' h3).2.1).1 (FD_gd (fd_strip h1 h2 hS hS' h3).2.1).2 *
            inv _ (gaJ (FD_gd (fd_strip h1 h2 hS hS' h3).2.1).1 (FD_gd (fd_strip h1 h2 hS hS' h3).2.1).2) +
          zetaCD j (S' + S') k (hf + -w + (hf + -w)) (FD_cdom (fd_strip h1 h2 hS hS' h3).2.1) *
            inv _ (aZ_of_xi (fd_strip h1 h2 hS hS' h3).2.1 (aX.congr (eqv_symm (Xi_symm w)))) * ofR (R.ofQ 2)))
      (ofR (R.ofQ 2) * ofR R.lpi) :=
  logd_fe (fd_strip h1 h2 hS hS' h3).1.1 (fd_strip h1 h2 hS hS' h3).2.1 (M0 := 0)
    (fun M _ => (fd_strip h1 h2 hS hS' h3).1.2 M) (fun M _ => (fd_strip h1 h2 hS hS' h3).2.2 M) aX

/-- The real part of a complex number equal to `2·L`, `L` real. -/
theorem re_two_real {X : Cx} {L : R} (h : Eqv X (ofR (R.ofQ 2) * ofR L)) : R.Eqv X.re (R.ofQ 2 * L) :=
  R.eqv_trans h.1 (RE.eqv [L] (e1 := .add (.mul (.const 2) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
    (e2 := .mul (.const 2) (.var 0)) fun v => by qr2)

end Cx

end TDLean.Constructive
