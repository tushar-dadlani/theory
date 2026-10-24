/-
  TDLean.Constructive.CxEFConj -- **EF7d-b: the integrand is symmetric under conjugation**.

  `η(s̄) = conj η(s)` and `η′(s̄) = conj η′(s)` term by term (`Cx.eta_conj`, `Cx.etaD_conj`, from `Cx.cj_cterm` and the
  derivative terms `Cx.cj_cD`), the kernel with a real centre (`Cx.kern_conj`), `X^s̄ = conj X^s` (`Cx.ePow_conj`);
  so on a clamp box symmetric about the real axis `G` and `G′` are symmetric at every point whose conjugate is also in
  the box (`Cx.GT_conj`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFJoin1

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`η(s̄) = conj η(s)`.** -/
theorem eta_conj {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs' : ZStrip j (conj s)) (hS' : R.Le (norm (conj s)) (R.ofQ (mq S))) :
    Eqv (conj (eta j S s hs hS)) (eta j S (conj s) hs' hS') :=
  cj_lim (fun k => dμ (2 * Kb S) j k) (fun k => dμ (2 * Kb S) j k) (fun k N h => eta_spec hs hS k N h)
    (fun k N h => eta_spec hs' hS' k N h)
    (fun N => eqv_symm (eqv_trans (cj_dsum _ N) (dsum_respects (fun n => cj_cterm s n) N)))

theorem cj_phiD (w : Cx) : Eqv (conj (phiD w)) (phiD (conj w)) :=
  cj_psum (dCoeffs phiCoef) (dCoeffs_exp phi_exp)
    (fun n => eqv_trans (cj_mul _ _) (mul_respects (cj_ofR _) (cj_ofR _))) w

theorem cj_bD (s : Cx) (n : Nat) : Eqv (conj (bD s n)) (bD (conj s) n) :=
  neg_respects (eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (eqv_trans (cj_mulR _ _)
    (mul_respects (eqv_trans (cj_phiD _) (phiD_respects (cj_wgap s n))) (eqv_refl _)))))

theorem cj_gterm (s : Cx) (n : Nat) : Eqv (conj (gterm s n)) (gterm (conj s) n) :=
  neg_respects (eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (cj_npow s n)))

theorem cj_cD (s : Cx) (n : Nat) : Eqv (conj (cD s n)) (cD (conj s) n) :=
  eqv_trans (cj_add _ _) (add_respects (eqv_trans (cj_mul _ _) (mul_respects (cj_gterm s n) (cj_bracket s n)))
    (eqv_trans (cj_mul _ _) (mul_respects (cj_npow s n) (cj_bD s n))))

/-- **`η′(s̄) = conj η′(s)`.** -/
theorem etaD_conj {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs' : ZStrip j (conj s)) (hS' : R.Le (norm (conj s)) (R.ofQ (mq S))) :
    Eqv (conj (etaD j S s hs hS)) (etaD j S (conj s) hs' hS') :=
  cj_lim (fun k => dμ (eKd j S) (2 * j + 1) k) (fun k => dμ (eKd j S) (2 * j + 1) k)
    (fun k N h => etaD_spec hs hS k N h) (fun k N h => etaD_spec hs' hS' k N h)
    (fun N => eqv_symm (eqv_trans (cj_dsum _ N) (dsum_respects (fun n => cj_cD s n) N)))

/-- **The kernel with a real centre is symmetric.** -/
theorem kern_conj (px : Q) (m : Nat) (z : Cx) : Eqv (kern px 0 m (conj z)) (conj (kern px 0 m z)) := by
  have hd : R.Eqv (dsq px 0 (conj z)) (dsq px 0 z) :=
    RE.eqv [z.re, z.im] (e1 := .add (.mul (.add (.var 0) (.neg (.const px))) (.add (.var 0) (.neg (.const px))))
        (.mul (.add (.neg (.var 1)) (.neg (.const 0))) (.add (.neg (.var 1)) (.neg (.const 0)))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.const px))) (.add (.var 0) (.neg (.const px))))
        (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0))))) fun v => by qrpr
  have hw : R.Eqv (wK px 0 m (conj z)) (wK px 0 m z) :=
    R.mul_respects (R.eqv_refl _) (R.invC0_respects (R.mul_respects (R.eqv_refl _) hd))
  refine ⟨R.mul_respects (R.eqv_refl _) hw, ?_⟩
  show R.Eqv (-((-z.im + -R.ofQ 0) * wK px 0 m (conj z))) (-(-((z.im + -R.ofQ 0) * wK px 0 m z)))
  refine R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) hw)) ?_
  exact RE.eqv [z.im, wK px 0 m z] (e1 := .neg (.mul (.add (.neg (.var 0)) (.neg (.const 0))) (.var 1)))
    (e2 := .neg (.neg (.mul (.add (.var 0) (.neg (.const 0))) (.var 1)))) fun v => by qrpr

/-- **`exp(z̄) = conj exp(z)`.** -/
theorem cj_exp (z : Cx) : Eqv (exp (conj z)) (conj (exp z)) :=
  ⟨R.mul_respects (R.eqv_refl _) (R.cos_neg _),
   R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.sin_neg _))
     (RE.eqv [R.exp z.re, R.sin z.im] (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1)))
       fun v => by qrpr)⟩

theorem ePow_conj (ℓ : R) (s : Cx) : Eqv (ePow ℓ (conj s)) (conj (ePow ℓ s)) :=
  eqv_trans (exp_respects (eqv_symm (cj_mulR s ℓ))) (cj_exp _)

section
variable {j S : Nat} {x0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 (mq 0) w s → EDom j S s)

/-- **`G(s̄) = conj G(s)` and `G′(s̄) = conj G′(s)`** where `s` and `s̄` are in the clamp box. -/
theorem GT_conj {s : Cx} (hs : Box x0 (mq 0) w s) (hs' : Box x0 (mq 0) w (conj s)) :
    Eqv (GT hw hbox (conj s)) (conj (GT hw hbox s)) ∧ Eqv (GTD hw hbox (conj s)) (conj (GTD hw hbox s)) := by
  have e1 : Eqv (eT hw hbox (conj s)) (conj (eT hw hbox s)) :=
    eqv_trans (eta_eqv _ _ (hbox _ hs').1 (hbox _ hs').2 (clampSq_eqv hs'))
      (eqv_trans (eqv_symm (eta_conj (hbox s hs).1 (hbox s hs).2 (hbox _ hs').1 (hbox _ hs').2))
        (conj_resp (eta_eqv _ _ _ _ (eqv_symm (clampSq_eqv hs)))))
  have e2 : Eqv (eTD hw hbox (conj s)) (conj (eTD hw hbox s)) :=
    eqv_trans (etaD_eqv _ _ (hbox _ hs').1 (hbox _ hs').2 (clampSq_eqv hs'))
      (eqv_trans (eqv_symm (etaD_conj (hbox s hs).1 (hbox s hs).2 (hbox _ hs').1 (hbox _ hs').2))
        (conj_resp (etaD_eqv _ _ _ _ (eqv_symm (clampSq_eqv hs)))))
  refine ⟨eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e1)) (eqv_symm (eqv_trans (cj_add _ _)
    (add_respects (cj_ofR _) (eqv_trans (cj_mul _ _) (mul_respects (cj_sub1 s) (eqv_refl _)))))),
    eqv_trans (add_respects e1 (mul_respects (eqv_refl _) e2)) (eqv_symm (eqv_trans (cj_add _ _)
      (add_respects (eqv_refl _) (eqv_trans (cj_mul _ _) (mul_respects (cj_sub1 s) (eqv_refl _))))))⟩

end

end Cx

end TDLean.Constructive
