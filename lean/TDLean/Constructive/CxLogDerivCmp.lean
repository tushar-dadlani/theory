/-
  TDLean.Constructive.CxLogDerivCmp -- **W289: `−ζ′/ζ` from a model, with an explicit error**.

  If `(L − i)G = −G′` (for `ζ`: `Cx.lam_G`, `i = 1/(s−1)`), `‖G − P‖ ≤ ε`, `‖G′ − P′‖ ≤ ε′`, `Q P = P′`,
  `‖Q‖ ≤ q` and `‖G‖ ≥ g > 0`, then **`Re(L − i + Q) ≤ e`** as soon as `2(ε′ + qε)² ≤ e² g²`
  (`Cx.logd_cmp`). So `Re(−ζ′/ζ) ≤ Re 1/(s−1) − Re P′/P + e`: with `P` the polynomial model and `Q`
  its partial-fraction sum `Σ 1/(s − a)` over the roots, this is the log-derivative model for Landau's lemma.

  The comparison goes through `normSq` (`|·|²`, exactly multiplicative): `|X|²|G|² = |XG|² ≤ (ε′ + qε)²`
  with `X G = (P′ − G′) + Q(G − P)`, and `g² ≤ 2|G|²`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogDerivG
import TDLean.Constructive.CxPolyLow
import TDLean.Constructive.CxFTA
import TDLean.Constructive.CxKnDesc
import TDLean.Constructive.CxWindPoly

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem xgc_alg (L i Q G P : Cx) : Eqv ((L + -i + Q) * G) ((L + -i) * G + (Q * P + Q * (G + -P))) :=
  ⟨RE.eqv [(L).re, (L).im, (i).re, (i).im, (Q).re, (Q).im, (G).re, (G).im, (P).re, (P).im]
      (e1 := (.add (.mul (.add (.add (.var 0) (.neg (.var 2))) (.var 4)) (.var 6)) (.neg (.mul (.add (.add (.var 1) (.neg (.var 3))) (.var 5)) (.var 7)))))
      (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 6)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 7)))) (.add (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))) (.add (.mul (.var 4) (.add (.var 6) (.neg (.var 8)))) (.neg (.mul (.var 5) (.add (.var 7) (.neg (.var 9)))))))))
      fun v => by qrc,
    RE.eqv [(L).re, (L).im, (i).re, (i).im, (Q).re, (Q).im, (G).re, (G).im, (P).re, (P).im]
      (e1 := (.add (.mul (.add (.add (.var 0) (.neg (.var 2))) (.var 4)) (.var 7)) (.mul (.add (.add (.var 1) (.neg (.var 3))) (.var 5)) (.var 6))))
      (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 7)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 6))) (.add (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.add (.mul (.var 4) (.add (.var 7) (.neg (.var 9)))) (.mul (.var 5) (.add (.var 6) (.neg (.var 8))))))))
      fun v => by qrc⟩

theorem finc_alg (A B C : Cx) : Eqv (-A + (B + C)) (-(A + -B) + C) :=
  ⟨RE.eqv [(A).re, (A).im, (B).re, (B).im, (C).re, (C).im]
      (e1 := (.add (.neg (.var 0)) (.add (.var 2) (.var 4))))
      (e2 := (.add (.neg (.add (.var 0) (.neg (.var 2)))) (.var 4)))
      fun v => by qrc,
    RE.eqv [(A).re, (A).im, (B).re, (B).im, (C).re, (C).im]
      (e1 := (.add (.neg (.var 1)) (.add (.var 3) (.var 5))))
      (e2 := (.add (.neg (.add (.var 1) (.neg (.var 3)))) (.var 5)))
      fun v => by qrc⟩

/-- **The log-derivative comparison.** -/
theorem logd_cmp {L i G G' P P' Qv : Cx} {ε ε' q g e : Q}
    (hLG : Eqv ((L + -i) * G) (-G')) (hGP : R.Le (norm (G + -P)) (R.ofQ ε))
    (hGP' : R.Le (norm (G' + -P')) (R.ofQ ε')) (hQP : Eqv (Qv * P) P') (hQb : R.Le (norm Qv) (R.ofQ q))
    (hG : R.Le (R.ofQ g) (norm G)) (hg : 0 < g.num) (heg : 0 < (g * e).num)
    (hcond : Q.Le (mq 2 * ((ε' + q * ε) * (ε' + q * ε))) ((g * e) * (g * e))) :
    R.Le (L + -i + Qv).re (R.ofQ e) := by
  have hq0 : R.Le (R.ofQ 0) (R.ofQ q) := R.le_trans (norm_nonneg _) hQb
  have hg0 : Q.Le 0 g := by
    unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  -- `‖X G‖ ≤ ε′ + qε`
  have hXG : R.Le (norm ((L + -i + Qv) * G)) (R.ofQ (ε' + q * ε)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (xgc_alg L i Qv G P) (eqv_trans (add_respects hLG
      (add_respects hQP (eqv_refl _))) (finc_alg _ _ _)))) (R.le_trans (norm_add_le _ _) (R.le_trans
        (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) hGP') (R.le_trans (norm_mul_le _ _)
          (rmul_le2 hQb hGP hq0 (norm_nonneg _)))) (R.le_of_eqv (RE.eqv []
            (e1 := .add (.const ε') (.mul (.const q) (.const ε))) (e2 := .const (ε' + q * ε)) fun _ => Q.eqv_refl _))))
  have hA0 : R.Le (R.ofQ 0) (R.ofQ (ε' + q * ε)) := R.le_trans (norm_nonneg _) hXG
  -- `|X|² |G|² ≤ (ε′ + qε)²`
  have hN : R.Le (normSq (L + -i + Qv) * normSq G) (R.ofQ (ε' + q * ε) * R.ofQ (ε' + q * ε)) :=
    R.le_of_eqv_of_le (R.eqv_symm (normSq_mul _ _)) (R.le_trans (normSq_le_norm_sq _)
      (rmul_le2 hXG hXG hA0 (norm_nonneg _)))
  have hG2 : R.Le (R.ofQ g * R.ofQ g) (R.ofQ (mq 2) * normSq G) :=
    R.le_trans (rmul_le2 hG hG (norm_nonneg _) (R.ofQ_le hg0)) (norm_sq_le_two G)
  -- `(|Re X| g)² ≤ (g e)²`
  have hx0 := R.abs_nonneg (L + -i + Qv).re
  have hxx : R.Le (R.abs (L + -i + Qv).re * R.abs (L + -i + Qv).re) (normSq (L + -i + Qv)) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg (R.mul_self_nonneg _)))
      (re_sq_le _)
  have hsq : R.Le ((R.abs (L + -i + Qv).re * R.ofQ g) * (R.abs (L + -i + Qv).re * R.ofQ g))
      (R.ofQ (g * e) * R.ofQ (g * e)) := by
    have hnX := normSq_nonneg (L + -i + Qv)
    have s1 := R.mul_le_mul_nonneg hxx (R.mul_nonneg (R.ofQ_le hg0) (R.ofQ_le hg0))
    have s2 := R.mul_le_mul_left' hnX hG2
    have s3 := R.mul_le_mul_ofQ (ofInt_nonneg 2) hN
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs (L + -i + Qv).re]
      (e1 := .mul (.mul (.var 0) (.const g)) (.mul (.var 0) (.const g)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.const g) (.const g))) fun v => by qrc)) (R.le_trans s1
        (R.le_trans s2 (R.le_trans (R.le_of_eqv (RE.eqv [normSq (L + -i + Qv), normSq G]
          (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1))) (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1)))
          fun v => by qrc)) (R.le_trans s3 (R.le_trans (R.le_of_eqv (RE.eqv []
            (e1 := .mul (.const (mq 2)) (.mul (.const (ε' + q * ε)) (.const (ε' + q * ε))))
            (e2 := .const (mq 2 * ((ε' + q * ε) * (ε' + q * ε)))) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le hcond)
              (R.le_of_eqv (RE.eqv [] (e1 := .const ((g * e) * (g * e))) (e2 := .mul (.const (g * e)) (.const (g * e)))
                fun _ => Q.eqv_refl _))))))))
  have hle := R.le_of_sq_le_q heg (R.mul_nonneg hx0 (R.ofQ_le hg0)) hsq
  -- divide by `g`
  have hx : R.Le (R.abs (L + -i + Qv).re) (R.ofQ e) := by
    have t := R.mul_le_mul_left' (R.ofQ_le (qinv_nonneg hg)) hle
    refine R.le_of_eqv_of_le (RE.eqv [R.abs (L + -i + Qv).re] (e1 := .var 0)
      (e2 := .mul (.const (Q.inv g hg)) (.mul (.var 0) (.const g))) fun v => ?_) (R.le_of_le_of_eqv t (RE.eqv []
        (e1 := .mul (.const (Q.inv g hg)) (.const (g * e))) (e2 := .const e) fun v => ?_))
    · simp only [RE.ev]; exact Q.eqv_trans (qinv_cancel hg _) (Q.mul_respects (Q.eqv_refl _) (Q.mul_comm _ _))
    · simp only [RE.ev]; exact Q.eqv_symm (qinv_cancel hg e)
  exact R.le_trans (R.le_abs_self' _) hx

theorem wkp_alg (W k Pv : Cx) : Eqv (W * (k * Pv)) (k * (Pv * W)) :=
  ⟨RE.eqv [(W).re, (W).im, (k).re, (k).im, (Pv).re, (Pv).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))))))
      fun v => by qrc,
    RE.eqv [(W).re, (W).im, (k).re, (k).im, (Pv).re, (Pv).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))))
      fun v => by qrc⟩

/-- **The log-derivative model**: for the polynomial model `κ·p` of `G` with roots `zⱼ` (`Cx.pfactor`),
`Re(L − 1/(s−1) + Σ 1/(x − zⱼ)) ≤ e`. -/
theorem logd_model {L i G G' κ x : Cx} {p : List Cx} {n m : Nat} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hd : ∀ z, z ∈ (pfactor n p hlen hlead).1 → R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq 0 0 (x + -z)))
    {ε ε' q g e : Q} (hLG : Eqv ((L + -i) * G) (-G')) (hGP : R.Le (norm (G + -(κ * peval p x))) (R.ofQ ε))
    (hGP' : R.Le (norm (G' + -(κ * peval (pder p) x))) (R.ofQ ε'))
    (hQb : R.Le (norm (wsumL (pfactor n p hlen hlead).1 m x)) (R.ofQ q))
    (hG : R.Le (R.ofQ g) (norm G)) (hg : 0 < g.num) (heg : 0 < (g * e).num)
    (hcond : Q.Le (mq 2 * ((ε' + q * ε) * (ε' + q * ε))) ((g * e) * (g * e))) :
    R.Le (L + -i + wsumL (pfactor n p hlen hlead).1 m x).re (R.ofQ e) :=
  logd_cmp hLG hGP hGP' (eqv_trans (wkp_alg _ _ _) (mul_respects (eqv_refl κ) (eqv_trans (mul_respects
    ((pfactor n p hlen hlead).2.2 x) (eqv_refl _)) (eqv_symm (pfactor_logder m x n p hlen hlead hd))))) hQb hG hg heg hcond

end Cx

end TDLean.Constructive
