/-
  TDLean.Constructive.CxSpeiserSign -- **W772: the sign in Speiser's identity, for `t ≥ 100`.**

  `Cx.speiser_line_id` (W771) is `2 Re ζ′/ζ(½+it) = log π − Re ψ(¼+it/2)` wherever `ζ(½+it)` is apart from `0`.
  The sign of the right-hand side needs a *sharp* digamma estimate: `Cx.psi_stir` has an astronomical constant,
  because it bounds `e^{ρ(z) − ρ(w)}` by `e^{2K}` with the crude bound `K` of Stirling's series.

  * **`Cx.psi_stir_sharp`**: with `‖e^{ρ(z) − ρ(w)} − 1‖ ≤ 1/(A+1)` on the box around `w`, Cauchy's estimate
    applied to `F/F(w) − 1` (`Cx.deriv_err_pt` with the constant polynomial `1`) gives
    `‖ψ(w) − φ′(w)‖ ≤ 8(m+1)/(A+1)`, `φ′(w) = log w − 1/(2w)`.
  * **`Cx.rho_ratio_sharp`**: the hypothesis, from the sharp bounds `|Re ρ|, |Im ρ| ≤ (1/12)((Y+2)/Y² + 1/Y)` on
    `Im w ≥ Y + 1` (`Cx.rhoA_re_bd`, `Cx.rhoA_im_bd`) and `‖e^u − 1‖ ≤ ‖u‖e^{‖u‖}`.
  * `Cx.line_boxS`: the box of radius `1/5` around `¼ + it/2`, `t ≥ 2Y + 4`, lies in Stirling's region and above `Y + 1`.
  * `Cx.phDD_re_low`, `Cx.lg_re_low`: `Re φ′(w) ≥ Re log w − 2/‖w‖`, and `Re log w ≥ c` once `e^c ≤ q ≤ Im w`.
  * **`Cx.psi_line_low`**: `Re ψ(¼+it/2) ≥ 3.9 − 2/49 − 160/71 > 1.6` for `t ≥ 100`.
  * **`Cx.speiser_sign`**: for `t ≥ 100` with `ζ(½+it)` apart from `0`, `2 Re ζ′/ζ(½+it) ≤ −1/3`.

  The threshold `100` is what this method gives (Stirling's region starts at `‖w‖ ≥ 48`); the sign is known to hold
  from `t ≈ 6.29` on and to fail below, which is not proved here. This is the line only: Speiser's theorem itself
  (the box version, the equivalence of RH with `ζ′ ≠ 0` on `0 < Re s < ½`) is not proved, and nothing here is
  progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpeiserLine
import TDLean.Constructive.CxStirConst
import TDLean.Constructive.CxThetaQuad
import TDLean.Constructive.CxExpCert
import TDLean.Constructive.CxXiEval
import TDLean.Constructive.CxCE

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `A − d ≤ x` from `|x − y| ≤ d` and `A ≤ y`. -/
theorem R.sub_le_of_near {x y A : R} {d : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ d)) (hy : R.Le A y) :
    R.Le (A + -R.ofQ d) x :=
  R.le_trans (R.add_le_add hy (R.neg_le_neg (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) h)))
    (R.le_of_eqv (RE.eqv [x, y] (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1))))))
      (e2 := .var 0) fun v => by qringc))

/-- `|x − y| ≤ r + e` from `|x − c| ≤ r` and `|y − c| ≤ e`. -/
theorem R.near_tri {x y : R} {c r e : Q} (h1 : R.Le (R.abs (x + -R.ofQ c)) (R.ofQ r))
    (h2 : R.Le (R.abs (y + -R.ofQ c)) (R.ofQ e)) : R.Le (R.abs (x + -y)) (R.ofQ (r + e)) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [x, y] (e1 := .add (.var 0) (.neg (.var 1)))
    (e2 := .add (.add (.var 0) (.neg (.const c))) (.neg (.add (.var 1) (.neg (.const c))))) fun v => by qringc)))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add h1 (R.le_of_eqv_of_le (R.abs_neg_eqv _) h2))
      (R.le_of_eqv R.ofQ_add)))

namespace Cx

/-! ## Algebra -/

theorem ss_alg0 (Y : Cx) : Eqv (ofR (R.ofQ 1) * (ofR (R.ofQ 0) + Y * ofR (R.ofQ 0))) (ofR (R.ofQ 0)) :=
  CE.eqv [Y] (e1 := .mul (.const 1) (.add (.const 0) (.mul (.var 0) (.const 0)))) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)

theorem ss_alg1 (g e E ig ie X : Cx) :
    Eqv (g * e * E * (ig * ie) + -(ofR (R.ofQ 1) * (ofR (R.ofQ 1) + X * ofR (R.ofQ 0))))
      (g * ig * (e * ie) * E + -ofR (R.ofQ 1)) :=
  CE.eqv [g, e, E, ig, ie, X]
    (e1 := .add (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 3) (.var 4)))
      (.neg (.mul (.const 1) (.add (.const 1) (.mul (.var 5) (.const 0))))))
    (e2 := .add (.mul (.mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.var 2)) (.neg (.const 1)))
    (fun v => by cering) (fun v => by cering)

theorem ss_alg2 (E : Cx) : Eqv (ofR (R.ofQ 1) * ofR (R.ofQ 1) * E + -ofR (R.ofQ 1)) (E + -ofR (R.ofQ 1)) :=
  CE.eqv [E] (e1 := .add (.mul (.mul (.const 1) (.const 1)) (.var 0)) (.neg (.const 1)))
    (e2 := .add (.var 0) (.neg (.const 1))) (fun v => by cering) (fun v => by cering)

theorem ss_alg3 (X K F : Cx) : Eqv (X * K + F * ofR (R.ofQ 0) + -ofR (R.ofQ 0)) (X * K) :=
  CE.eqv [X, K, F] (e1 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.const 0))) (.neg (.const 0)))
    (e2 := .mul (.var 0) (.var 1)) (fun v => by cering) (fun v => by cering)

theorem ss_alg4 (Gd e g P ig ie : Cx) :
    Eqv ((Gd * e + g * (e * -P)) * (ig * ie)) (Gd * ig * (e * ie) + -(g * ig * (e * ie) * P)) :=
  CE.eqv [Gd, e, g, P, ig, ie]
    (e1 := .mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 1) (.neg (.var 3))))) (.mul (.var 4) (.var 5)))
    (e2 := .add (.mul (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))
      (.neg (.mul (.mul (.mul (.var 2) (.var 4)) (.mul (.var 1) (.var 5))) (.var 3))))
    (fun v => by cering) (fun v => by cering)

theorem ss_alg5 (L w h I : Cx) :
    Eqv (ofR (R.ofQ 1) * L + (w + -h) * I + -ofR (R.ofQ 1)) (L + -(h * I) + (w * I + -ofR (R.ofQ 1))) :=
  CE.eqv [L, w, h, I]
    (e1 := .add (.add (.mul (.const 1) (.var 0)) (.mul (.add (.var 1) (.neg (.var 2))) (.var 3))) (.neg (.const 1)))
    (e2 := .add (.add (.var 0) (.neg (.mul (.var 2) (.var 3)))) (.add (.mul (.var 1) (.var 3)) (.neg (.const 1))))
    (fun v => by cering) (fun v => by cering)

theorem ss_alg6 (X : Cx) : Eqv (X + (ofR (R.ofQ 1) + -ofR (R.ofQ 1))) X :=
  CE.eqv [X] (e1 := .add (.var 0) (.add (.const 1) (.neg (.const 1)))) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering)

/-- `φ′(w) = log w − 1/(2w)`. -/
theorem ss_ph (L w h I : Cx) (e : Eqv (w * I) (ofR (R.ofQ 1))) :
    Eqv (ofR (R.ofQ 1) * L + (w + -h) * I + -ofR (R.ofQ 1)) (L + -(h * I)) :=
  eqv_trans (ss_alg5 L w h I) (eqv_trans (add_respects (eqv_refl _) (add_respects e (eqv_refl _))) (ss_alg6 _))

/-- `|Re a − Re b| ≤ d` from `‖a − b‖ ≤ d`. -/
theorem re_sub_near {a b : Cx} {d : Q} (h : R.Le (norm (a + -b)) (R.ofQ d)) : R.Le (R.abs (a.re + -b.re)) (R.ofQ d) :=
  R.le_trans (abs_re_le (a + -b)) h

/-! ## The sharp digamma estimate -/

section
variable {j S m A : Nat} {w : Cx} (hw : SD j S w)
  (hbox : ∀ s, Box (rqa (32 * m + 31) w).1 (rqa (32 * m + 31) w).2 (mq 4 * rho m) s → SD j S s)
  (ag : Apart0 (Gam (2 * j + 1) S w hw.1.1 hw.1.2)) (aE : Apart0 (exp (-phD j S w hw)))
  (hρ : ∀ s (hs : SD j S s), Box (rqa (32 * m + 31) w).1 (rqa (32 * m + 31) w).2 (mq 4 * rho m) s →
    R.Le (norm (exp (-rhoS (j := j) w hw.1.1 hw.2) * exp (rhoS (j := j) s hs.1.1 hs.2) + -ofR (R.ofQ 1)))
      (R.ofQ (invSucc A)))

include hbox aE hρ in
/-- **The digamma function, sharply**: `‖Γ′/Γ(w) − φ′(w)‖ ≤ 8(m+1)/(A+1)` once
  `‖e^{ρ(z) − ρ(w)} − 1‖ ≤ 1/(A+1)` on the box of radius `4/(m+1)` around `w`. -/
theorem psi_stir_sharp (hS : 1 ≤ S) :
    R.Le (norm (GamD (2 * j + 1) S w hw.1.1 hw.1.2 * inv _ ag + -phDD j S w hw))
      (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A)) := by
  obtain ⟨ω, hd⟩ := Fs_hasDeriv j S hS
  have hT := tot_hasDeriv (E := SD j S) (fun h ha => SD_respects h ha) hd Fs_resp (hwb4 m) hbox (Q.le_refl _)
  have hG := mulD hT (const_hasDerivOnD _ (inv _ ag * inv _ aE))
    (BF := GamB (2 * j + 1) S * (2 * eB (phB j S))) (BF' := GamDB (2 * j + 1) S * (2 * eB (phB j S)) + GamB (2 * j + 1) S * (2 * eB (phB j S) * phDB j S))
    (BG := 2 * (ag.k + 1) * (2 * (aE.k + 1))) (BG' := 0)
    (fun z _ => Fs_bd hS _ _) (fun z _ => FsD_bd hS _ _)
    (fun _ _ => bd_mul (inv_bdK ag rfl) (inv_bdK aE rfl))
    (fun _ _ => norm_zero_le0)
  have hc := clampSq_eqv (box_self m w)
  have de := deriv_err_pt (x := w) hG
    (fun e => mul_respects (Fs_resp _ _ _ _ (clampSq_respects _ _ _ e)) (eqv_refl _))
    (fun e => add_respects (mul_respects (FsD_resp _ _ _ _ (clampSq_respects _ _ _ e)) (eqv_refl _))
      (mul_respects (Fs_resp _ _ _ _ (clampSq_respects _ _ _ e)) (eqv_refl _)))
    (fun z _ => bd_mul (Fs_bd hS _ _) (bd_mul (inv_bdK ag rfl) (inv_bdK aE rfl)))
    (fun z _ => bd_add (bd_mul (FsD_bd hS _ _) (bd_mul (inv_bdK ag rfl) (inv_bdK aE rfl)))
      (bd_mul (Fs_bd hS _ _) norm_zero_le0))
    (ctr (rqa (32 * m + 31) w).1 (rqa (32 * m + 31) w).2) (Rc := 4)
    (fun z hz => R.le_trans hz (R.ofQ_le (by unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega)))
    (κ := ofR (R.ofQ 1)) (Cκ := 1) one_bd1 [ofR (R.ofQ 1)] (A := A) (fun v _ => by
      have hr := F_ratio (hbox _ (clampSq_box (hwb4 m) v)) hw
      exact R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (mul_respects hr (eqv_refl _)) (eqv_refl _))
        (eqv_trans (ss_alg1 _ _ _ _ _ _) (eqv_trans (add_respects (mul_respects (mul_respects (mul_inv _ ag)
          (mul_inv _ aE)) (eqv_refl _)) (eqv_refl _)) (ss_alg2 _)))))
        (hρ _ (hbox _ (clampSq_box (hwb4 m) v)) (clampSq_box (hwb4 m) v)))
  -- unpack `G′(w)`
  have hH : Eqv (Hp' (ctr (rqa (32 * m + 31) w).1 (rqa (32 * m + 31) w).2) (ofR (R.ofQ 1)) [ofR (R.ofQ 1)] w)
      (ofR (R.ofQ 0)) :=
    eqv_trans (mul_respects (eqv_refl _) (peval_pder_cons _ [] _)) (ss_alg0 _)
  have e1 : Eqv (FsD j S (clampSq (rqa (32 * m + 31) w).1 (rqa (32 * m + 31) w).2 (mq 4 * rho m) w)
      (hbox _ (clampSq_box (hwb4 m) w)) * (inv _ ag * inv _ aE) +
      Fs j S (clampSq (rqa (32 * m + 31) w).1 (rqa (32 * m + 31) w).2 (mq 4 * rho m) w)
        (hbox _ (clampSq_box (hwb4 m) w)) * ofR (R.ofQ 0) +
      -Hp' (ctr (rqa (32 * m + 31) w).1 (rqa (32 * m + 31) w).2) (ofR (R.ofQ 1)) [ofR (R.ofQ 1)] w)
      (GamD (2 * j + 1) S w hw.1.1 hw.1.2 * inv _ ag + -phDD j S w hw) := by
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects hH)) (eqv_trans (ss_alg3 _ _ _)
      (eqv_trans (mul_respects (FsD_resp _ _ _ hw hc) (eqv_refl _)) (eqv_trans (ss_alg4 _ _ _ _ _ _) ?_)))
    exact eqv_trans (add_respects (mul_respects (eqv_refl _) (mul_inv _ aE))
      (neg_respects (mul_respects (mul_respects (mul_inv _ ag) (mul_inv _ aE)) (eqv_refl _)))) (fd3_alg _ _)
  exact R.le_of_eqv_of_le (R.eqv_symm (norm_respects e1)) de

end

/-! ## Stirling's series is small high up -/

/-- The two definitions of Stirling's series agree. -/
theorem rhoS_eqv_A {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) : Eqv (rhoS w hd hZ) (rhoA hd) :=
  dLim_congr _ _ fun _ => eqv_refl _

/-- `‖ρ(w)‖ ≤ 2·(1/12)((Y+2)/Y² + 1/Y)` for `Im w ≥ Y + 1`. -/
theorem rhoS_sharp {j Y : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (hIm : R.Le (R.ofQ (mq (Y + 1))) w.im) :
    R.Le (norm (rhoS w hd hZ)) (R.ofQ (rhoBd Y + rhoBd Y)) :=
  R.le_trans (R.le_of_eqv (norm_respects (rhoS_eqv_A hd hZ)))
    (R.le_trans (R.add_le_add (rhoA_re_bd hd hIm) (rhoA_im_bd hd hIm)) (R.le_of_eqv R.ofQ_add))

/-- `‖e^u − 1‖ ≤ ε·E` for `‖u‖ ≤ ε`, `e^ε ≤ E`. -/
theorem exp_near_one {u : Cx} {ε Eb : Q} (hu : R.Le (norm u) (R.ofQ ε)) (hE : R.Le (R.exp (R.ofQ ε)) (R.ofQ Eb)) :
    R.Le (norm (exp u + -ofR (R.ofQ 1))) (R.ofQ (ε * Eb)) :=
  R.le_trans (exp_rem0 u) (R.le_trans (rmul_le2 hu (R.le_trans (R.exp_mono hu) hE) (R.le_trans (norm_nonneg _) hu)
    (R.exp_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const ε) (.const Eb)) (e2 := .const (ε * Eb))
      fun _ => Q.eqv_refl _)))

/-- **`‖e^{ρ(z) − ρ(w)} − 1‖ ≤ 1/(A+1)`** for `Im z, Im w ≥ Y + 1`, from a rational check. -/
theorem rho_ratio_sharp {j S Y A : Nat} {Eb : Q} {z w : Cx} (hz : SD j S z) (hw : SD j S w)
    (hIz : R.Le (R.ofQ (mq (Y + 1))) z.im) (hIw : R.Le (R.ofQ (mq (Y + 1))) w.im)
    (hE : R.Le (R.exp (R.ofQ (rhoBd Y + rhoBd Y + (rhoBd Y + rhoBd Y)))) (R.ofQ Eb))
    (hA : Q.Le ((rhoBd Y + rhoBd Y + (rhoBd Y + rhoBd Y)) * Eb) (invSucc A)) :
    R.Le (norm (exp (-rhoS (j := j) w hw.1.1 hw.2) * exp (rhoS (j := j) z hz.1.1 hz.2) + -ofR (R.ofQ 1)))
      (R.ofQ (invSucc A)) :=
  R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_symm (exp_add _ _)) (eqv_refl _))))
    (R.le_trans (exp_near_one (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_of_eqv_of_le (norm_neg _) (rhoS_sharp _ _ hIw)) (rhoS_sharp _ _ hIz)) (R.le_of_eqv R.ofQ_add))) hE)
      (R.ofQ_le hA))

/-! ## The box on the line -/

/-- `Im (¼ + it/2) ≥ Y + 2` for `t ≥ 2Y + 4`. -/
theorem line_im {Y : Nat} {t : R} (ht : R.Le (R.ofQ (mq (2 * Y + 4))) t) : R.Le (R.ofQ (mq (Y + 2))) (wLine t).im :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (Y + 2)))
    (e2 := .mul (.const (invSucc 1)) (.const (mq (2 * Y + 4)))) fun v => by qrpr))
    (R.mul_le_mul_ofQ (invSucc_nonneg 1) ht)

/-- **The box of radius `1/5` around `¼ + it/2`**, `t ≥ 2Y + 4`, lies in Stirling's region `Re ≥ 1/22`, `‖·‖ ≥ Z₀`,
  and above `Im ≥ Y + 1`. -/
theorem line_boxS {Y S : Nat} {t : R} (hY : Z0 ≤ Y + 1) (ht : R.Le (R.ofQ (mq (2 * Y + 4))) t)
    (hS : R.Le (norm (wLine t)) (R.ofQ (mq S))) :
    ∀ s, Box (rqa (32 * 19 + 31) (wLine t)).1 (rqa (32 * 19 + 31) (wLine t)).2 (mq 4 * rho 19) s →
      SD 10 (S + 1) s ∧ R.Le (R.ofQ (mq (Y + 1))) s.im := by
  intro s hb
  have hre := R.near_tri hb.1 (abs_seq (wLine t).re (32 * 19 + 31))
  have him := R.near_tri hb.2 (abs_seq (wLine t).im (32 * 19 + 31))
  have hd := R.le_trans (box_near hb) (R.ofQ_le (show Q.Le (mq 4 * rho 19 + mq 4 * rho 19 +
    (invSucc (32 * 19 + 31) + invSucc (32 * 19 + 31))) 1 by unfold Q.Le mq ofInt rho invSucc; decide))
  have h1 : R.Le (R.ofQ (invSucc 21)) s.re :=
    R.le_trans (R.le_trans (R.ofQ_le (show Q.Le (invSucc 21) (invSucc 3 + -(mq 4 * rho 19 + invSucc (32 * 19 + 31))) by
      unfold Q.Le mq ofInt rho invSucc; decide)) (R.le_of_eqv (RE.eqv []
        (e1 := .const (invSucc 3 + -(mq 4 * rho 19 + invSucc (32 * 19 + 31))))
        (e2 := .add (.const (invSucc 3)) (.neg (.const (mq 4 * rho 19 + invSucc (32 * 19 + 31))))) fun _ => Q.eqv_refl _)))
      (R.sub_le_of_near hre (R.le_refl _))
  have h2 : R.Le (R.ofQ (mq (Y + 1))) s.im :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (Y + 1)))
      (e2 := .add (.const (mq (Y + 2))) (.neg (.const 1))) fun v => by qrpr))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (show Q.Le (mq 4 * rho 19 + invSucc (32 * 19 + 31)) 1 by
        unfold Q.Le mq ofInt rho invSucc; decide)))))
      (R.sub_le_of_near him (line_im ht))
  refine ⟨⟨⟨h1, ?_⟩, R.le_trans (mq_cast_le hY) (R.le_trans h2 (R.le_trans (R.le_abs_self' _) (abs_im_le s)))⟩, h2⟩
  exact R.le_trans (R.le_of_eqv_of_le (norm_respects (sz_alg s (wLine t))) (norm_add_le _ _))
    (R.le_trans (R.add_le_add hd hS) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (mq S)))
      (e2 := .const (mq (S + 1))) fun v => by qrpr)))

/-! ## The real part of `φ′` -/

/-- `‖1/w‖ ≤ 2/(B+1)` for `‖w‖ ≥ B + 1`. -/
theorem inv_small {B : Nat} {w : Cx} (hw : R.Le (R.ofQ (mq (B + 1))) (norm w)) (a : Apart0 w) :
    R.Le (norm (inv w a)) (R.ofQ (mq 2 * invSucc B)) := by
  have h := R.le_trans (R.mul_le_mul_nonneg hw (norm_nonneg (inv w a))) (norm_mul_norm_inv w a)
  have h2 := R.mul_le_mul_ofQ (invSucc_nonneg B) h
  exact R.le_trans (R.le_of_eqv (RE.eqv [norm (inv w a)] (e1 := .var 0)
    (e2 := .mul (.const (invSucc B)) (.mul (.const (mq (B + 1))) (.var 0))) fun v => by qrpr))
    (R.le_trans h2 (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc B)) (.const (mq 2)))
      (e2 := .const (mq 2 * invSucc B)) fun v => by qrpr)))

/-- **`Re φ′(w) ≥ Re log w − 2/(B+1)`** for `‖w‖ ≥ B + 1`. -/
theorem phDD_re_low {j S B : Nat} {w : Cx} (hw : SD j S w) (hB : R.Le (R.ofQ (mq (B + 1))) (norm w)) :
    R.Le ((lgD (2 * j + 1) S w hw.1).re + -R.ofQ (mq 2 * invSucc B)) (phDD j S w hw).re := by
  have e := ss_ph (lgD (2 * j + 1) S w hw.1) w (ofR (R.ofQ qhalf)) (inv w (apart_of_re hw.1.1)) (mul_inv _ _)
  have hb : R.Le (R.abs (ofR (R.ofQ qhalf) * inv w (apart_of_re hw.1.1)).re) (R.ofQ (mq 2 * invSucc B)) :=
    R.le_trans (abs_re_le _) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hf_bd (inv_small hB _)
      (R.ofQ_le (ofInt_nonneg 1)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq 1)) (.const (mq 2 * invSucc B))) (e2 := .const (mq 2 * invSucc B)) fun v => by qrpr))))
  have h3 : R.Le ((lgD (2 * j + 1) S w hw.1).re + -R.ofQ (mq 2 * invSucc B))
      ((lgD (2 * j + 1) S w hw.1).re + -(ofR (R.ofQ qhalf) * inv w (apart_of_re hw.1.1)).re) :=
    R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_abs_self' _) hb))
  exact R.le_trans h3 (R.le_of_eqv (R.eqv_symm e.1))

/-- **`Re log z ≥ c`** once `e^c ≤ q` and `q² ≤ (Im z)²`. -/
theorem lg_re_low {e S : Nat} {z : Cx} (hz : LD e S z) {c q : Q} (hc : R.Le (R.exp (R.ofQ c)) (R.ofQ q))
    (hq : Q.Le 0 q) (hq2 : R.Le (R.ofQ q * R.ofQ q) (z.im * z.im)) : R.Le (R.ofQ c) (lgD e S z hz).re := by
  refine R.le_of_exp_le (R.le_of_sq_le_pos (R.expPosBound _) (R.exp_nonneg _) ?_)
  have h2 := R.exp_half_log_sq ((R.posBound_of_ge e hz.1).sumSq z.im)
  have h3 : R.Le (z.im * z.im) (z.re * z.re + z.im * z.im) :=
    R.le_trans (R.le_of_eqv (RE.eqv [z.im * z.im] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc))
      (R.add_le_add (R.mul_self_nonneg _) (R.le_refl _))
  exact R.le_trans (rmul_le2 hc hc (R.ofQ_le hq) (R.exp_nonneg _)) (R.le_trans hq2 (R.le_trans h3
    (R.le_of_eqv (R.eqv_symm h2))))

/-! ## Numbers -/

abbrev lpiS : Q := ⟨1145, 1000, by decide⟩

/-- `log π ≤ 1.145`. -/
theorem lpi_le_S : R.Le R.lpi (R.ofQ lpiS) := lpi_hi (K := kE lpiS) (by decide +kernel) (by decide +kernel)

/-- `e^{3.9} ≤ 50`. -/
theorem exp39_le : R.Le (R.exp (R.ofQ ⟨39, 10, by decide⟩)) (R.ofQ (mq 50)) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))

/-- `e^{1/64} ≤ 1.016`. -/
theorem exp64_le : R.Le (R.exp (R.ofQ (invSucc 63))) (R.ofQ ⟨127, 125, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))

/-- `e^{4·rhoBd 48} ≤ 1.016`. -/
theorem expRho_le : R.Le (R.exp (R.ofQ (rhoBd 48 + rhoBd 48 + (rhoBd 48 + rhoBd 48)))) (R.ofQ ⟨127, 125, by decide⟩) :=
  R.le_trans (R.exp_mono (R.ofQ_le (by decide +kernel))) exp64_le

/-! ## The digamma function on the line, and the sign -/

/-- The lower bound of `Re ψ(¼ + it/2)`, `t ≥ 100`: `3.9 − 2/49 − 160/71 ≈ 1.6`. -/
abbrev psiLow : Q := ⟨39, 10, by decide⟩ + -(mq 2 * invSucc 48) + -(mq (2 * (1 * 2)) * mq (2 * (19 + 1)) * invSucc 70)

/-- **`Re ψ(¼ + it/2) ≥ 1.6`** for `t ≥ 100`. -/
theorem psi_line_low (t : R) (ht : R.Le (R.ofQ (mq 100)) t) :
    R.Le (R.ofQ psiLow) (GamD 3 (R.bound t + 2) (wLine t) (FD_gd (line_FD t)).1 (FD_gd (line_FD t)).2 *
      inv _ (gaA (FD_gd (line_FD t)).1 (FD_gd (line_FD t)).2)).re := by
  have hbx := line_boxS (Y := 48) (S := R.bound t + 2) (t := t) (by decide) ht (FD_gd (line_FD t)).2
  have hw : SD 10 (R.bound t + 2 + 1) (wLine t) := (hbx _ (box_self 19 (wLine t))).1
  have hIw : R.Le (R.ofQ (mq (48 + 2))) (wLine t).im := line_im ht
  have hIw' : R.Le (R.ofQ (mq (48 + 1))) (wLine t).im := (hbx _ (box_self 19 (wLine t))).2
  have ag : Apart0 (Gam (2 * 10 + 1) (R.bound t + 2 + 1) (wLine t) hw.1.1 hw.1.2) :=
    (gaA (FD_gd (line_FD t)).1 (FD_gd (line_FD t)).2).congr (Gam_resp (eqv_refl _) _ _ _ _)
  have aE : Apart0 (exp (-phD 10 (R.bound t + 2 + 1) (wLine t) hw)) := apart_exp (norm_le_bd _)
  have ps := psi_stir_sharp (m := 19) (A := 70) hw (fun s hs => (hbx s hs).1) ag aE
    (fun s hs hb => rho_ratio_sharp (Y := 48) hs hw (hbx s hb).2 hIw' expRho_le (by decide +kernel)) (by omega)
  -- `Re φ′ ≥ 3.9 − 2/49`
  have hI0 : R.Le (R.ofQ 0) (wLine t).im := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hIw
  have hlg : R.Le (R.ofQ ⟨39, 10, by decide⟩) (lgD (2 * 10 + 1) (R.bound t + 2 + 1) (wLine t) hw.1).re :=
    lg_re_low hw.1 exp39_le (ofInt_nonneg 50) (rmul_le2 hIw hIw hI0 (R.ofQ_le (ofInt_nonneg 50)))
  have hB : R.Le (R.ofQ (mq (48 + 1))) (norm (wLine t)) :=
    R.le_trans hIw' (R.le_trans (R.le_abs_self' _) (abs_im_le _))
  have hph := R.le_trans (R.add_le_add hlg (R.le_refl (-R.ofQ (mq 2 * invSucc 48)))) (phDD_re_low hw hB)
  have hψ := R.sub_le_of_near (re_sub_near ps) hph
  have eψ : Eqv (GamD 3 (R.bound t + 2) (wLine t) (FD_gd (line_FD t)).1 (FD_gd (line_FD t)).2 *
      inv _ (gaA (FD_gd (line_FD t)).1 (FD_gd (line_FD t)).2))
      (GamD (2 * 10 + 1) (R.bound t + 2 + 1) (wLine t) hw.1.1 hw.1.2 * inv _ ag) :=
    mul_respects (GamD_resp (eqv_refl _) _ _ _ _) (inv_resp (Gam_resp (eqv_refl _) _ _ _ _) _ _)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const psiLow)
    (e2 := .add (.add (.const ⟨39, 10, by decide⟩) (.neg (.const (mq 2 * invSucc 48))))
      (.neg (.const (mq (2 * (1 * 2)) * mq (2 * (19 + 1)) * invSucc 70)))) fun _ => Q.eqv_refl _))
    (R.le_trans hψ (R.le_of_eqv (R.eqv_symm eψ.1)))

/-- **The sign in Speiser's identity on the critical line**: for `t ≥ 100` with `ζ(½ + it)` apart from `0`,
  `2 Re ζ′/ζ(½ + it) ≤ −1/3`. -/
theorem speiser_sign (t : R) (ht : R.Le (R.ofQ (mq 100)) t)
    (aZ : Apart0 (zetaC 3 (R.bound t + 2 + (R.bound t + 2)) (wLine t + wLine t) (FD_cdom (line_FD t)).1.1
      (FD_cdom (line_FD t)).1.2 ⟨3, (FD_cdom (line_FD t)).2⟩)) :
    R.Le ((zetaCD 3 (R.bound t + 2 + (R.bound t + 2)) 3 (wLine t + wLine t) (FD_cdom (line_FD t)) *
        inv _ aZ).re * R.ofQ 2) (R.ofQ (-(invSucc 2))) :=
  R.le_trans (R.le_of_eqv (speiser_line_id t aZ))
    (R.le_trans (R.add_le_add lpi_le_S (R.neg_le_neg (psi_line_low t ht)))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const lpiS) (.neg (.const psiLow)))
        (e2 := .const (lpiS + -psiLow)) fun _ => Q.eqv_refl _)) (R.ofQ_le (by decide +kernel))))

end Cx

end TDLean.Constructive

