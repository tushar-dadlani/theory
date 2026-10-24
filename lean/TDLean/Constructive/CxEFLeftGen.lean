/-
  TDLean.Constructive.CxEFLeftGen -- **W353: EF11l, `G′/G` on the strip `1/(X+1) ≤ Re s ≤ ½` from `ζ′/ζ(1 − s)`**.

  * **`Cx.left_gen`**: on the clamp box, for `1/(X+1) ≤ Re s ≤ ½`, `|Im s| ≥ 4`, if `|ζ(1−s)| ≥ 1/(K+1)` and
    `‖ζ′/ζ(1−s)‖ ≤ B_z` (any parameters of the continuation), then
    `2‖G′/G(s)‖ ≤ 4 + 2‖log π‖ + Ψ(S₀+1) + Ψ(S₀+2) + 2B_z`.
  The left edge is the case `Re s = 1/(X+1)` with `B_z` from `Cx.zlogd_near1`; the left part of the top edge is the case
  of the Landau line, with `B_z` from `Cx.logd_lowL` at `1 − s̄` by conjugation.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFLeftEdge

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem hz1s_alg (s : Cx) : Eqv (ofR (R.ofQ 1) + -s) (hf + -(hf * s) + (hf + -(hf * s))) :=
  ⟨RE.eqv [(s).re, (s).im]
      (e1 := (.add (.const 1) (.neg (.var 0))))
      (e2 := (.add (.add (.const (invSucc 1)) (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.add (.const (invSucc 1)) (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))))))
      fun v => by qrpr,
   RE.eqv [(s).re, (s).im]
      (e1 := (.add (.const 0) (.neg (.var 1))))
      (e2 := (.add (.add (.const 0) (.neg (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))))) (.add (.const 0) (.neg (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))))))
      fun v => by qrpr⟩


section
variable {X S0 : Nat} (hX : 3 ≤ X) {s : Cx} (hre1 : R.Le (R.ofQ (invSucc X)) s.re)
  (hre2 : R.Le s.re (R.ofQ (invSucc 1))) (him : R.Le (R.ofQ (mq 4)) (R.abs s.im)) (hsS : R.Le (norm s) (R.ofQ (mq S0)))

include hre1 in
theorem pg_lo : R.Le (R.ofQ (invSucc (2 * X + 1))) (hf * s).re :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (invSucc X)))
    (e2 := .const (invSucc 1 * invSucc X)) fun v => Q.eqv_refl _) (R.ofQ_eqv (half_x_eqv X)))))
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 1) hre1) (R.le_of_eqv (R.eqv_symm (hf_re s))))

include hre2 in
theorem pg_hi : R.Le (hf * s).re (R.ofQ (invSucc 3)) :=
  R.le_trans (R.le_of_eqv (hf_re s)) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 1) hre2) (R.le_of_eqv
    (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (invSucc 1))) (e2 := .const (invSucc 3)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; decide)))

include hre2 in
theorem qg_re {d : Q} (hd0 : Q.Le 0 d) (hd : Q.Le d (invSucc 7)) {e : Nat} (he : Q.Le (invSucc e) (invSucc 1 + -(invSucc 3 + d))) :
    R.Le (R.ofQ (invSucc e)) (hf + -(hf * s + ofR (R.ofQ d))).re := by
  show R.Le _ (R.ofQ (invSucc 1) + -((hf * s).re + R.ofQ d))
  refine R.le_trans (R.ofQ_le he) (R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _)
    (R.neg_le_neg (R.add_le_add (pg_hi hre2) (R.le_refl _)))))
  exact RE.eqv [] (e1 := .const (invSucc 1 + -(invSucc 3 + d))) (e2 := .add (.const (invSucc 1))
    (.neg (.add (.const (invSucc 3)) (.const d)))) fun v => Q.eqv_refl _

include hre1 hre2 him hsS in
theorem pg_FDd {d : Q} (hd0 : Q.Le 0 d) (hd : Q.Le d (invSucc 7)) : FD (2 * X + 1) (S0 + 1) 0 (hf * s + ofR (R.ofQ d)) ∧
    FD 7 (S0 + 2) 0 (hf + -(hf * s + ofR (R.ofQ d))) := by
  have hp := hf_im_ge him
  have hpn : R.Le (norm (hf * s)) (R.ofQ (mq S0)) := R.le_trans (norm_hf_mul s) hsS
  have hδ : R.Le (norm (ofR (R.ofQ d))) (R.ofQ (mq 1)) := R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le
    (R.abs_of_nonneg (R.ofQ_le hd0)) (R.ofQ_le (Q.le_trans hd (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))))
  have hn1 : R.Le (norm (hf * s + ofR (R.ofQ d))) (R.ofQ (mq (S0 + 1))) := bd_add hpn hδ
  have him1 : R.Le (R.ofQ (mq 2)) (R.abs (hf * s + ofR (R.ofQ d)).im) :=
    R.le_trans hp (R.le_of_eqv (R.abs_respects (RE.eqv [(hf * s).im] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrpr)))
  refine ⟨⟨zs_shift (pg_lo hre1) hd0, hn1, one_le_of_two (R.le_trans him1 (norm_sub_real_ge _ _))⟩,
    ⟨qg_re hre2 hd0 hd (by
      unfold Q.Le invSucc at hd ⊢; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den] at hd ⊢
      push_cast at hd ⊢; omega),
      R.le_trans (bd_add norm_hf_le (R.le_of_eqv_of_le (norm_neg _) hn1)) (mq_cast_le (by omega)), ?_⟩⟩
  exact one_le_of_two (R.le_trans him1 (R.le_trans (abs_im_le _) (R.le_of_eqv (R.eqv_symm
    (R.eqv_trans (norm_respects (hq2_alg _)) (norm_neg _))))))

end

section
variable {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → EDom j S s)

/-- **`G′/G` on `1/(X+1) ≤ Re s ≤ ½` from `ζ′/ζ(1 − s)`.** -/
theorem left_gen {X S0 N Kq : Nat} (hN : Z0 + 1 ≤ N) (hX : 3 ≤ X) {s : Cx} (hs : Box x0 y0 w s)
    (hre1 : R.Le (R.ofQ (invSucc X)) s.re) (hre2 : R.Le s.re (R.ofQ (invSucc 1)))
    (him : R.Le (R.ofQ (mq 4)) (R.abs s.im)) (hsS : R.Le (norm s) (R.ofQ (mq S0)))
    (hZlow : ∀ {j' S' k' : Nat} (h : CDom j' S' k' (ofR (R.ofQ 1) + -s)),
      R.Le (R.ofQ (invSucc Kq)) (norm (zetaC j' S' (ofR (R.ofQ 1) + -s) h.1.1 h.1.2 ⟨k', h.2⟩)))
    {Bz : R} (hBz : ∀ {j' S' k' : Nat} (h : CDom j' S' k' (ofR (R.ofQ 1) + -s))
      (a : Apart0 (zetaC j' S' (ofR (R.ofQ 1) + -s) h.1.1 h.1.2 ⟨k', h.2⟩)),
      R.Le (norm (zetaCD j' S' k' (ofR (R.ofQ 1) + -s) h * inv _ a)) Bz)
    (aG : Apart0 (GT hw hbox s)) :
    R.Le (R.ofQ 2 * norm (GTD hw hbox s * inv _ aG))
      (R.ofQ 2 * R.ofQ (mq (2 * (0 + 1))) + (norm (ofR (R.ofQ 1) * ofR R.lpi) + PsiB (S0 + 1) N +
        (norm (ofR (R.ofQ 1) * ofR R.lpi) + PsiB (S0 + 2) N + R.ofQ 2 * Bz))) := by
  have hp0 := pg_FDd hre1 hre2 him hsS (S0 := S0) (d := 0) (Q.le_refl _) (invSucc_nonneg 7)
  have hp : FD (2 * X + 1) (S0 + 1) 0 (hf * s) ∧ FD 7 (S0 + 2) 0 (hf + -(hf * s)) :=
    ⟨FD_respects (eqv_symm (cz_eqv _)) hp0.1, FD_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (cz_eqv _)))) hp0.2⟩
  have hsh : ∀ M, 7 ≤ M → FD (2 * X + 1) (S0 + 1) 0 (hf * s + ofR (R.ofQ (invSucc M))) ∧
      FD 7 (S0 + 2) 0 (hf + -(hf * s + ofR (R.ofQ (invSucc M)))) := fun M hM =>
    pg_FDd hre1 hre2 him hsS (invSucc_nonneg M) (invSucc_anti hM)
  have aP : PDom 0 s := one_le_of_two (R.le_trans (R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) him)
    (norm_sub_real_ge s (R.ofQ 1)))
  have aZ : Apart0 (zetaC j S s (hbox s hs).1 (hbox s hs).2 ⟨0, aP⟩) :=
    apart_div (B := S0 + 1) (bd_add hsS norm_mone_le) (aG.congr (GT_zeta hw hbox hs ⟨0, aP⟩))
  have aZp := aZ.congr (zetaC_eqv2 (eqv_symm (hp2_alg s)) _ _ _ (FD_cdom hp.1).1.1 (FD_cdom hp.1).1.2
    ⟨0, (FD_cdom hp.1).2⟩)
  have aE : Apart0 (exp (-(hf * s * ofR R.lpi))) :=
    ⟨_, exp_neg_low (bd_mul hp.1.2.1 (norm_le_cxM (ofR R.lpi)))⟩
  have aE' : Apart0 (exp (-((hf + -(hf * s)) * ofR R.lpi))) :=
    ⟨_, exp_neg_low (bd_mul hp.2.2.1 (norm_le_cxM (ofR R.lpi)))⟩
  have hp00 : R.Le (R.ofQ 0) (hf * s).re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hp.1.1
  have h31 : ZStrip 3 (hf * s + ofR (R.ofQ 1)) := by
    show R.Le _ ((hf * s).re + R.ofQ 1)
    exact R.le_trans (R.ofQ_le (invSucc_le_one 3)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
      (e2 := .add (.const 0) (.const 1)) fun v => by simp only [RE.ev]; decide)) (R.add_le_add hp00 (R.le_refl _)))
  have hn1 : R.Le (norm (hf * s + ofR (R.ofQ 1))) (R.ofQ (mq (S0 + 1 + 1))) := bd_add hp.1.2.1 one_bd1
  have g1 := (gaA h31 hn1).congr (eqv_trans (Gam_resp (eqv_refl _) h31 hn1 (zs_one (FD_gd hp.1).1) hn1)
    (Gam_succ (FD_gd hp.1).1 (FD_gd hp.1).2 (zs_one (FD_gd hp.1).1) hn1))
  have aGp : Apart0 (Gam (2 * X + 1) (S0 + 1) (hf * s) (FD_gd hp.1).1 (FD_gd hp.1).2) := apart_div hp.1.2.1 g1
  have hq3 : ZStrip 3 (hf + -(hf * s)) := by
    have h := qg_re hre2 (s := s) (d := 0) (Q.le_refl _) (invSucc_nonneg 7) (e := 3) (by unfold Q.Le invSucc; decide)
    exact R.le_trans h (R.le_of_eqv (add_respects (eqv_refl _) (neg_respects (eqv_symm (cz_eqv _)))).1)
  have aGq : Apart0 (Gam 7 (S0 + 2) (hf + -(hf * s)) (FD_gd hp.2).1 (FD_gd hp.2).2) :=
    (gaA hq3 (FD_gd hp.2).2).congr (Gam_resp (eqv_refl _) _ _ _ _)
  -- `ζ(1 − s)`
  have hC : CDom 7 (S0 + 2 + (S0 + 2)) 0 (ofR (R.ofQ 1) + -s) := CDom_respects (hz1_alg s) (FD_cdom hp.2)
  have aZq : Apart0 (zetaC 7 (S0 + 2 + (S0 + 2)) ((hf + -(hf * s)) + (hf + -(hf * s))) (FD_cdom hp.2).1.1
      (FD_cdom hp.2).1.2 ⟨0, (FD_cdom hp.2).2⟩) :=
    ⟨Kq, R.le_trans (hZlow hC) (R.le_of_eqv (norm_respects (zetaC_eqv2 (eqv_symm (hz1_alg s)) _ _ _ _ _ _)))⟩
  have Bz : R.Le (norm (zetaCD 7 (S0 + 2 + (S0 + 2)) 0 ((hf + -(hf * s)) + (hf + -(hf * s))) (FD_cdom hp.2) * inv _ aZq)) Bz :=
    R.le_of_eqv_of_le (norm_respects (mul_respects (zetaCD_gen (hz1_alg s) _ hC)
      (inv_resp (zetaC_eqv2 (hz1_alg s) _ _ _ hC.1.1 hC.1.2 ⟨0, hC.2⟩) aZq (aZq.congr (zetaC_eqv2 (hz1_alg s) _ _ _ hC.1.1
        hC.1.2 ⟨0, hC.2⟩))))) (hBz hC _)
  have hpi := hf_im_ge him
  have hp1 : R.Le (R.ofQ (mq 1)) (norm (hf * s)) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (R.le_trans hpi (abs_im_le _))
  have hq1 : R.Le (R.ofQ (mq 1)) (norm (hf + -(hf * s))) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (R.le_trans hpi (R.le_trans (R.le_of_eqv (R.eqv_symm
      (R.eqv_trans (R.abs_respects (RE.eqv [(hf * s).im] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
        fun v => by qrpr)) (R.abs_neg_eqv _)))) (abs_im_le _)))
  have Bp := psi_all2 (j := 2 * X + 1) (S := S0 + 1) hN (FD_gd hp.1).1 (FD_gd hp.1).2 aGp hp1
  have Bq := psi_all2 (j := 7) (S := S0 + 2) hN (FD_gd hp.2).1 (FD_gd hp.2).2 aGq hq1
  have G := left_logd_glue hw hbox hs aP aZ aG (hp2_alg s) hp (M0 := 7) hsh aE aGp aZp aE' aGq aZq Bp Bq Bz
  exact R.le_trans G (R.add_le_add (R.mul_le_mul_ofQ (by unfold Q.Le; decide) (inv_bdK (K := 0) _ rfl)) (R.le_refl _))

end

end Cx

end TDLean.Constructive
