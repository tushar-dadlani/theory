/-
  TDLean.Constructive.CxFELeftBd -- **W677: `(s−1)ζ_E(s)` bounded left of the strip by the functional equation**
  (practical Turing constants, part 26: the functional-equation route for `K₁`, step 5).

  With `w′ = ½ − z`, `s = 2z`: `π^{−z}Γ(z+3)·(s−1)ζ_E(s) = (z+1)(z+2)·2w′(w′−½)π^{−w′}Γ(w′)ζ(2w′)` (`Cx.H_zero`,
  `Cx.Xi_symm`, `Cx.Xi_strip`); `|Γ(w′)/Γ(z+3)| ≤ Γ(a)/Γ(b)` (`Cx.gam_hratio`), `Γ(b) ≥ 1/(2e_B(5)+1)`
  (`Cx.gam_real_low`), `|π^{z−w′}| ≤ 1`, `|ζ(2w′)| ≤ 35`: **`|(s−1)ζ_E(s)| ≲ T⁴`** at `Re s ≤ −1/16`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFELeft
import TDLean.Constructive.CxGamRealLow
import TDLean.Constructive.CxThetaDeriv
import TDLean.Constructive.CxStripId
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The real core**: from `nP·(nG₃·nE) = nQ·(nA·((nW·nΓ)·nZ))`, `nΓ·Gb ≤ nG₃·Ga`, `nG₃ > 0`, `1 ≤ nP`, `nW ≤ nP`:
  `nE·Gb ≤ nQ·nA·nZ·Ga`. -/
theorem fe_core_R {nP nG3 nE nQ nA nW nGw nZ Gb Ga : R} {K : Nat}
    (hE0 : R.Le (R.ofQ 0) nE) (hQ0 : R.Le (R.ofQ 0) nQ) (hA0 : R.Le (R.ofQ 0) nA) (hW0 : R.Le (R.ofQ 0) nW)
    (hZ0 : R.Le (R.ofQ 0) nZ) (hGb0 : R.Le (R.ofQ 0) Gb) (hGa0 : R.Le (R.ofQ 0) Ga)
    (hid : R.Eqv (nP * (nG3 * nE)) (nQ * (nA * ((nW * nGw) * nZ))))
    (hrat : R.Le (nGw * Gb) (nG3 * Ga)) (hG3 : R.Le (R.ofQ (invSucc K)) nG3)
    (hP : R.Le (R.ofQ 1) nP) (hW : R.Le nW nP) :
    R.Le (nE * Gb) (nQ * nA * nZ * Ga) := by
  have hX0 : R.Le (R.ofQ 0) (nQ * nA * nZ * Ga) := R.mul_nonneg (R.mul_nonneg (R.mul_nonneg hQ0 hA0) hZ0) hGa0
  have hQAZW := R.mul_nonneg (R.mul_nonneg (R.mul_nonneg hQ0 hA0) hW0) hZ0
  -- `nG₃·(nP·(nE·Gb)) ≤ nG₃·(nP·X)`
  have s1 : R.Le (nG3 * (nP * (nE * Gb))) (nG3 * (nW * (nQ * nA * nZ * Ga))) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' hQAZW hrat) (R.le_of_eqv ?_))
    · exact R.eqv_trans (RE.eqv [nG3, nP, nE, Gb] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
        (e2 := .mul (.mul (.var 1) (.mul (.var 0) (.var 2))) (.var 3)) fun v => by qringc)
        (R.eqv_trans (R.mul_respects hid (R.eqv_refl _)) (RE.eqv [nQ, nA, nW, nGw, nZ, Gb]
          (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.mul (.mul (.var 2) (.var 3)) (.var 4)))) (.var 5))
          (e2 := .mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 4)) (.mul (.var 3) (.var 5)))
          fun v => by qringc))
    · exact RE.eqv [nQ, nA, nW, nZ, nG3, Ga]
        (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.mul (.var 4) (.var 5)))
        (e2 := .mul (.var 4) (.mul (.var 2) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.var 5)))) fun v => by qringc
  have s2 := R.le_trans s1 (R.mul_le_mul_left' (R.le_trans (R.ofQ_le (invSucc_nonneg K)) hG3)
    (R.mul_le_mul_nonneg hW hX0))
  have c1 := R.le_of_mul_le_mul_pos (R.posBound_of_ge K hG3) s2
  have c2 := R.le_of_mul_le_mul_pos (R.posBound_of_ge 0 (R.le_trans (R.ofQ_le (invSucc_le_one 0)) hP)) c1
  exact c2

theorem fei_alg (Q2 z P G I E : Cx) : Eqv (Q2 * (z * (P * (G * I * E)))) (P * (G * E) * (Q2 * z * I)) :=
  ⟨RE.eqv [(Q2).re, (Q2).im, (z).re, (z).im, (P).re, (P).im, (G).re, (G).im, (I).re, (I).im, (E).re, (E).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11))))) (.neg (.mul (.var 5) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10))))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10)))) (.mul (.var 5) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11)))))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10)))) (.mul (.var 5) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11))))))) (.mul (.var 3) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11))))) (.neg (.mul (.var 5) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10))))))))))))
      (e2 := (.add (.mul (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11))))) (.neg (.mul (.var 5) (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10)))))) (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 9))))) (.neg (.mul (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10)))) (.mul (.var 5) (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))))) (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 8)))))))
      fun v => by qr2,
   RE.eqv [(Q2).re, (Q2).im, (z).re, (z).im, (P).re, (P).im, (G).re, (G).im, (I).re, (I).im, (E).re, (E).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10)))) (.mul (.var 5) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11))))))) (.mul (.var 3) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11))))) (.neg (.mul (.var 5) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10))))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11))))) (.neg (.mul (.var 5) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10))))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10)))) (.mul (.var 5) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11))))))))))))
      (e2 := (.add (.mul (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11))))) (.neg (.mul (.var 5) (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10)))))) (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 8)))) (.mul (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10)))) (.mul (.var 5) (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))))) (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 8)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 9)))))))
      fun v => by qr2⟩

theorem fe_assoc_alg (a b c : Cx) : Eqv (a * b * c) (a * (b * c)) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
      (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      fun v => by qr2,
   RE.eqv [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
      (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      fun v => by qr2⟩


section FE
variable {N0 Sx jg Sg Ss ks js : Nat} (hN : Ss + 2 ≤ N0 + 2)

/-- **The functional equation at `z` left of the strip**, `w′ = ½ − z` in the strip:
  `π^{−z}Γ(z+3)·E(2z) = (z+1)(z+2)·2w′(w′−½)·π^{−w′}Γ(w′)ζ_C(2w′)`. -/
theorem fe_ident {jf Sf kf : Nat} {z : Cx} (hzE : Ew Sx jg Sg Ss ks js z) (hH : Eqv (Hfn hN z hzE) (ofR (R.ofQ 0)))
    (hF : FD jf Sf kf (hf + -z)) :
    Eqv (exp (-(z * ofR R.lpi)) * (Gam jg Sg (shN 3 z) hzE.2.1.1.1 hzE.2.1.1.2 *
        EzE N0 Ss ks js hN (z + z) (ER_close hzE.2.2 (norm_self_sub _))))
      (((z + ofR (R.ofQ 1)) + ofR (R.ofQ 1)) * (z + ofR (R.ofQ 1)) * ((ofR (R.ofQ 2) * ((hf + -z) * ((hf + -z) + -hf))) *
        ((exp (-((hf + -z) * ofR R.lpi)) * Gam jf Sf (hf + -z) (FD_gd hF).1 (FD_gd hF).2) *
          zetaC jf (Sf + Sf) ((hf + -z) + (hf + -z)) (FD_cdom hF).1.1 (FD_cdom hF).1.2 ⟨kf, (FD_cdom hF).2⟩))) := by
  have x := eqv_of_sub_zero hH
  have st := eqv_trans (eqv_symm (Xi_symm z)) (Xi_strip hF)
  have e1 := eqv_trans (eqv_symm x) st
  have e2 := mul_respects (eqv_refl (((z + ofR (R.ofQ 1)) + ofR (R.ofQ 1)) * (z + ofR (R.ofQ 1)))) e1
  refine eqv_trans ?_ e2
  unfold GamL
  refine eqv_symm (eqv_trans (fei_alg _ _ _ _ _ _) ?_)
  have hp : Eqv ((((z + ofR (R.ofQ 1)) + ofR (R.ofQ 1)) * (z + ofR (R.ofQ 1))) * z) (Pp 3 z) :=
    eqv_trans (fe_assoc_alg _ _ _) (eqv_symm (pp3_alg z))
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects hp (eqv_refl _)) (mul_inv _ _)))
    (mul_one_eqv _)

theorem normSq_ge_re (u : Cx) : R.Le (u.re * u.re) (normSq u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [u.re * u.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))

theorem normSq_le_sqB {u : Cx} {B : Nat} (h : R.Le (norm u) (R.ofQ (mq B))) :
    R.Le (normSq u) (R.ofQ (mq B) * R.ofQ (mq B)) :=
  R.le_trans (normSq_le_norm_sq u) (rmul_le2 h h (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))

theorem nsq_mul3 (a b c : Cx) : R.Eqv (normSq (a * (b * c))) (normSq a * (normSq b * normSq c)) :=
  R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_mul _ _))

theorem nsq_mul5 (q a w g c : Cx) :
    R.Eqv (normSq (q * (a * ((w * g) * c)))) (normSq q * (normSq a * ((normSq w * normSq g) * normSq c))) :=
  R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (normSq_mul _ _) (R.mul_respects
    (R.eqv_refl _) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_mul _ _) (R.eqv_refl _))))))

/-- `|e^{−x π}|² = e^{−2 Re x · log π}`-type: `|exp(−(x·L))|² = exp(2·(−x.re·L))` for real `L`. -/
theorem nsq_exp_lin (x : Cx) (L : R) : R.Eqv (normSq (exp (-(x * ofR L))))
    (R.exp (-(x.re * L) + -(x.re * L))) :=
  R.eqv_trans (normSq_exp _) (R.exp_respects (RE.eqv [x.re, x.im, L]
    (e1 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))))
    (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 0) (.var 2)))) fun v => by qringc))

/-- The constant of the left bound: `2·B_Q·B_A·35·Γ-bound·(2e_B(5)+1)`. -/
abbrev XFc (BQ BA : Nat) : Nat := 2 * BQ * BA * 35 * GamB 1 2 * (2 * eB (eB 1) + 1)

/-- **`|(s−1)ζ_E(s)| ≤ 2B_QB_A·35·Γ(a)·/Γ(b)`** at `s = 2z` left of the strip, from the functional equation. -/
theorem E_left_core {jf Sf kf Sh BQ BA : Nat} {z : Cx} (hzE : Ew Sx jg Sg Ss ks js z)
    (hH : Eqv (Hfn hN z hzE) (ofR (R.ofQ 0))) (hF : FD jf Sf kf (hf + -z))
    (hz0 : R.Le z.re (R.ofQ 0)) (hu : R.Le (R.ofQ (invSucc (2 * 0 + 1))) (hf + -z).re)
    (hv : R.Le (R.ofQ (invSucc (2 * 0 + 1))) (shN 3 z).re)
    (hSu : R.Le (norm (hf + -z)) (R.ofQ (mq Sh))) (hSv : R.Le (norm (shN 3 z)) (R.ofQ (mq Sh)))
    (hSur : R.Le (norm (ofR (hf + -z).re)) (R.ofQ (mq Sh))) (hSvr : R.Le (norm (ofR (shN 3 z).re)) (R.ofQ (mq Sh)))
    (hSa2 : R.Le (norm (ofR (hf + -z).re)) (R.ofQ (mq 2))) (h1 : R.Le (hf + -z).re (shN 3 z).re)
    (hzh : ZHalf 15 ((hf + -z) + (hf + -z))) (hv3 : R.Le (R.ofQ (invSucc 3)) (shN 3 z).re)
    (hBQ : R.Le (norm (((z + ofR (R.ofQ 1)) + ofR (R.ofQ 1)) * (z + ofR (R.ofQ 1)))) (R.ofQ (mq BQ)))
    (hBA : R.Le (norm (ofR (R.ofQ 2) * ((hf + -z) * ((hf + -z) + -hf)))) (R.ofQ (mq BA))) (hBQ1 : 1 ≤ BQ)
    (hBA1 : 1 ≤ BA) :
    R.Le (norm (EzE N0 Ss ks js hN (z + z) (ER_close hzE.2.2 (norm_self_sub _)))) (R.ofQ (mq (XFc BQ BA))) := by
  have ident := fe_ident hN hzE hH hF
  generalize EzE N0 Ss ks js hN (z + z) (ER_close hzE.2.2 (norm_self_sub _)) = E at ident ⊢
  have hid := R.eqv_trans (R.eqv_symm (nsq_mul3 _ _ _)) (R.eqv_trans (normSq_respects ident) (nsq_mul5 _ _ _ _ _))
  -- the Gamma ratio
  have him : R.Eqv ((shN 3 z).im * (shN 3 z).im) ((hf + -z).im * (hf + -z).im) :=
    RE.eqv [z.im] (e1 := .mul (.add (.var 0) (.const 0)) (.add (.var 0) (.const 0)))
      (e2 := .mul (.add (.const 0) (.neg (.var 0))) (.add (.const 0) (.neg (.var 0)))) fun v => by qringc
  have hrat := gam_hratio (j := 0) (S := Sh) hu hv hu hv hSu hSv hSur hSvr h1 him
  have eGw : R.Eqv (normSq (Gam jf Sf (hf + -z) (FD_gd hF).1 (FD_gd hF).2)) (normSq (Gam (2 * 0 + 1) Sh (hf + -z) hu hSu)) :=
    normSq_respects (Gam_resp (eqv_refl _) _ _ _ _)
  have eG3 : R.Eqv (normSq (Gam jg Sg (shN 3 z) hzE.2.1.1.1 hzE.2.1.1.2)) (normSq (Gam (2 * 0 + 1) Sh (shN 3 z) hv hSv)) :=
    normSq_respects (Gam_resp (eqv_refl _) _ _ _ _)
  have hrat' : R.Le (normSq (Gam jf Sf (hf + -z) (FD_gd hF).1 (FD_gd hF).2) *
      normSq (Gam (2 * 0 + 1) Sh (ofR (shN 3 z).re) hv hSvr))
      (normSq (Gam jg Sg (shN 3 z) hzE.2.1.1.1 hzE.2.1.1.2) * normSq (Gam (2 * 0 + 1) Sh (ofR (hf + -z).re) hu hSur)) :=
    R.le_of_eqv_of_le (R.mul_respects eGw (R.eqv_refl _)) (R.le_of_le_of_eqv hrat (R.mul_respects (R.eqv_symm eG3)
      (R.eqv_refl _)))
  -- `|Γ(z+3)|² > 0`
  have hG3 : R.Le (R.ofQ (invSucc (GLA Sh))) (normSq (Gam jg Sg (shN 3 z) hzE.2.1.1.1 hzE.2.1.1.2)) :=
    R.le_of_le_of_eqv (gam_low_all hv3 hSv) (normSq_respects (Gam_resp (eqv_refl _) _ _ _ _))
  -- the factors `π^{−z}`, `π^{−w′}`
  have hL0 := R.lpi_nonneg
  have hP : R.Le (R.ofQ 1) (normSq (exp (-(z * ofR R.lpi)))) := by
    refine R.le_of_le_of_eqv (R.one_le_exp ?_) (R.eqv_symm (nsq_exp_lin z R.lpi))
    have h0 : R.Le (R.ofQ 0) (-(z.re * R.lpi)) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide)) (R.neg_le_neg (R.le_trans (R.mul_le_mul_nonneg hz0 hL0)
        (R.le_of_eqv (RE.eqv [R.lpi] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by qringc))))
    exact R.add_nn h0 h0
  have hW : R.Le (normSq (exp (-((hf + -z) * ofR R.lpi)))) (normSq (exp (-(z * ofR R.lpi)))) := by
    refine R.le_of_eqv_of_le (nsq_exp_lin _ _) (R.le_of_le_of_eqv (R.exp_mono ?_) (R.eqv_symm (nsq_exp_lin _ _)))
    have hzu : R.Le z.re (hf + -z).re := R.le_trans hz0 (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hu)
    have := R.neg_le_neg (R.mul_le_mul_nonneg hzu hL0)
    exact R.add_le_add this this
  -- the core
  have core := fe_core_R (nE := normSq E) (normSq_nn _) (normSq_nn _) (normSq_nn _) (normSq_nn _) (normSq_nn _)
    (normSq_nn _) (normSq_nn _) hid hrat' hG3 hP hW
  -- the four bounds
  have gr := gam_real_low (j := 2 * 0 + 1) (S := Sh) (b := (shN 3 z).re)
    (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hv) hv hSvr
  have hGb : R.Le (R.ofQ (invSucc (2 * eB (eB 1))) * R.ofQ (invSucc (2 * eB (eB 1))))
      (normSq (Gam (2 * 0 + 1) Sh (ofR (shN 3 z).re) hv hSvr)) :=
    R.le_trans (rmul_le2 gr gr (R.le_trans (R.ofQ_le (invSucc_nonneg _)) gr) (R.ofQ_le (invSucc_nonneg _)))
      (normSq_ge_re _)
  have hGa : R.Le (normSq (Gam (2 * 0 + 1) Sh (ofR (hf + -z).re) hu hSur))
      (R.ofQ (mq (GamB (2 * 0 + 1) 2)) * R.ofQ (mq (GamB (2 * 0 + 1) 2))) :=
    R.le_of_eqv_of_le (normSq_respects (Gam_resp (eqv_refl (ofR (hf + -z).re)) _ _ hu hSa2))
      (normSq_le_sqB (Gam_le (s := ofR (hf + -z).re) hu hSa2))
  have hZ : R.Le (normSq (zetaC jf (Sf + Sf) ((hf + -z) + (hf + -z)) (FD_cdom hF).1.1 (FD_cdom hF).1.2 ⟨kf, (FD_cdom hF).2⟩))
      (R.ofQ (mq (2 * (15 + 1) + 3)) * R.ofQ (mq (2 * (15 + 1) + 3))) :=
    R.le_of_eqv_of_le (normSq_respects (eqv_symm (zeta_eqv_zetaC hzh _ _ _))) (normSq_le_sqB (zeta_norm_le hzh))
  have hQ := normSq_le_sqB hBQ
  have hA := normSq_le_sqB hBA
  -- assemble: `|E|²·c₀² ≤ B_Q²B_A²35²Γ²`
  have hq0 : ∀ n : Nat, R.Le (R.ofQ 0) (R.ofQ (mq n) * R.ofQ (mq n)) := fun n => R.mul_self_nonneg _
  have hM := rmul_le2 (rmul_le2 (rmul_le2 hQ hA (hq0 _) (normSq_nn _)) hZ (R.mul_nonneg (hq0 _) (hq0 _)) (normSq_nn _))
    hGa (R.mul_nonneg (R.mul_nonneg (hq0 _) (hq0 _)) (hq0 _)) (normSq_nn _)
  have h1 := R.le_trans (R.mul_le_mul_left' (normSq_nn E) hGb) (R.le_trans core hM)
  generalize hGB : GamB (2 * 0 + 1) 2 = GB at h1
  generalize hK0 : 2 * eB (eB 1) = K0 at h1
  have h2 : R.Le (normSq E) (R.ofQ (mq (BQ * BQ * (BA * BA) * (35 * 35) * (GB * GB) * ((K0 + 1) * (K0 + 1))))) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg ((K0 + 1) * (K0 + 1)))) h1)
      (R.le_of_eqv ?_))
    · exact RE.eqv [normSq E] (e1 := .var 0) (e2 := .mul (.const (mq ((K0 + 1) * (K0 + 1))))
        (.mul (.var 0) (.mul (.const (invSucc K0)) (.const (invSucc K0))))) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt invSucc
          simp only [mul_num, mul_den]; push_cast; iring
    · exact RE.eqv [] (e1 := .mul (.const (mq ((K0 + 1) * (K0 + 1)))) (.mul (.mul (.mul (.mul (.const (mq BQ))
        (.const (mq BQ))) (.mul (.const (mq BA)) (.const (mq BA)))) (.mul (.const (mq (2 * (15 + 1) + 3)))
        (.const (mq (2 * (15 + 1) + 3))))) (.mul (.const (mq GB)) (.const (mq GB)))))
        (e2 := .const (mq (BQ * BQ * (BA * BA) * (35 * 35) * (GB * GB) * ((K0 + 1) * (K0 + 1))))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  have h3 := R.le_trans (norm_sq_le_two E) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h2)
    (R.le_of_eqv (lq_mul_eqv _ _)))
  have hGB' : GamB 1 2 = GB := hGB
  show R.Le (norm E) (R.ofQ (mq (2 * BQ * BA * 35 * GamB 1 2 * (2 * eB (eB 1) + 1))))
  rw [hGB', hK0]
  have hGB1 : 1 ≤ GB := by rw [← hGB']; unfold GamB; omega
  have hX1 : 1 ≤ 2 * BQ * BA * 35 * GB * (K0 + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hBQ1) hBA1) (by decide)) hGB1)
      (Nat.succ_pos _)
  refine R.le_of_sq_le_ge1 (norm_nonneg E) (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hX1))) (R.le_trans h3
    (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr ?_))) (R.le_of_eqv (R.eqv_symm (lq_mul_eqv _ _)))))
  have e : (2 * BQ * BA * 35 * GB * (K0 + 1)) * (2 * BQ * BA * 35 * GB * (K0 + 1)) =
      4 * (BQ * BQ * (BA * BA) * (35 * 35) * (GB * GB) * ((K0 + 1) * (K0 + 1))) := by iring
  rw [e]; omega

end FE

end Cx

end TDLean.Constructive
