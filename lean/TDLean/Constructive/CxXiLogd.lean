/-
  TDLean.Constructive.CxXiLogd -- **W346: EF11e, the logarithmic derivative of `ξ` is odd about `1/4`**.

  `Ξ(w) = π^{−w} Γ(w) ζ_C(2w)` on `Cx.FD j S k` has the explicit derivative
  `Ξ′ = (π^{−w}(−log π) Γ + π^{−w} Γ′) ζ_C(2w) + π^{−w} Γ · 2ζ_C′(2w)` (`Cx.XiP_hasDeriv`); `w ↦ Ξ(½ − w)` has the
  derivative `−Ξ′(½ − w)` (`Cx.reflDD`). Since `Ξ(w) = Ξ(½ − w)` (`Cx.refl_eqv`), the two derivatives agree
  (`Cx.deriv_agree`):
  * **`Cx.XiPD_refl`**: `Ξ′(w) = −Ξ′(½ − w)`;
  * **`Cx.xi_logd_refl`**: `−log π + ψ(w) + 2ζ′/ζ(2w) = −(−log π + ψ(½ − w) + 2ζ′/ζ(1 − 2w))`.
  With `s = 2w`: `ζ′/ζ(s) = log π − ½ψ(s/2) − ½ψ((1−s)/2) − ζ′/ζ(1−s)`, the functional equation for `ζ′/ζ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDigammaBd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem rf_alg (z h : Cx) : Eqv (hf + -(z + h)) (hf + -z + -h) :=
  ⟨RE.eqv [(z).re, (z).im, (h).re, (h).im]
      (e1 := (.add (.const (invSucc 1)) (.neg (.add (.var 0) (.var 2)))))
      (e2 := (.add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.var 2))))
      fun v => by qr2,
   RE.eqv [(z).re, (z).im, (h).re, (h).im]
      (e1 := (.add (.const 0) (.neg (.add (.var 1) (.var 3)))))
      (e2 := (.add (.add (.const 0) (.neg (.var 1))) (.neg (.var 3))))
      fun v => by qr2⟩

theorem ng_alg (G h : Cx) : Eqv (-G * h) (G * -h) :=
  ⟨RE.eqv [(G).re, (G).im, (h).re, (h).im]
      (e1 := (.add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 3)))))
      (e2 := (.add (.mul (.var 0) (.neg (.var 2))) (.neg (.mul (.var 1) (.neg (.var 3))))))
      fun v => by qr2,
   RE.eqv [(G).re, (G).im, (h).re, (h).im]
      (e1 := (.add (.mul (.neg (.var 0)) (.var 3)) (.mul (.neg (.var 1)) (.var 2))))
      (e2 := (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.neg (.var 2)))))
      fun v => by qr2⟩


/-- **Composition with `w ↦ ½ − w`.** -/
theorem reflDD {D E : Cx → Prop} (hEe : ∀ {a b : Cx}, Eqv a b → E a → E b)
    (hDE : ∀ w, D w → E (hf + -w)) {F G : (z : Cx) → E z → Cx} {ω : Nat → Nat}
    (hF : HasDerivOnD E F G ω) (hFe : ∀ a b (ha : E a) (hb : E b), Eqv a b → Eqv (F a ha) (F b hb)) :
    HasDerivOnD D (fun w hw => F (hf + -w) (hDE w hw)) (fun w hw => -G (hf + -w) (hDE w hw)) ω := by
  intro k z h hz hzh hh
  have hE' : E (hf + -z + -h) := hEe (rf_alg z h) (hDE _ hzh)
  have d := hF k (hf + -z) (-h) (hDE z hz) hE' (R.le_of_eqv_of_le (norm_neg _) hh)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe _ _ _ _ (rf_alg z h)) (eqv_refl _))
    (neg_respects (ng_alg _ h)))) (R.le_trans d (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_neg _))))

/-- `Ξ(w) = π^{−w} Γ(w) ζ_C(2w)`. -/
abbrev XiP (j S k : Nat) (w : Cx) (hw : FD j S k w) : Cx :=
  (exp (-(w * ofR R.lpi)) * Gam j S w (FD_gd hw).1 (FD_gd hw).2) *
    zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩

/-- `Ξ′`. -/
abbrev XiPD (j S k : Nat) (w : Cx) (hw : FD j S k w) : Cx :=
  (exp (-(w * ofR R.lpi)) * -(ofR (R.ofQ 1) * ofR R.lpi) * Gam j S w (FD_gd hw).1 (FD_gd hw).2 +
      exp (-(w * ofR R.lpi)) * GamD j S w (FD_gd hw).1 (FD_gd hw).2) *
    zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩ +
  (exp (-(w * ofR R.lpi)) * Gam j S w (FD_gd hw).1 (FD_gd hw).2) *
    (zetaCD j (S + S) k (w + w) (FD_cdom hw) * ofR (R.ofQ 2))

/-- **`Ξ` is differentiable** on `FD`, with the explicit derivative `Cx.XiPD`. -/
theorem XiP_hasDeriv (j S k : Nat) : ∃ ω, HasDerivOnD (FD j S k) (XiP j S k) (XiPD j S k) ω := by
  have hKE : ∀ z (hz : FD j S k z), R.Le (norm (-((z + ofR (R.ofQ 0)) * ofR R.lpi)))
      (R.ofQ (mq ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)))) := fun z hz =>
    bd_neg (bd_mul (bd_add hz.2.1 (norm_le_cxM _)) (norm_le_cxM _))
  have h0 := compD (D := FD j S k) (E := fun z => R.Le (norm z) (R.ofQ (mq ((S + cxM (ofR (R.ofQ 0))) *
      cxM (ofR R.lpi)))))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (exp_hasDerivOnD _)
    (fun e => exp_respects e) (affcD (ofR (R.ofQ 0)) (ofR R.lpi)) hKE
    (B := 2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)) + cxM (-(ofR (R.ofQ 1) * ofR R.lpi)))
    (fun z hz => R.le_mq_up (norm_exp_ball (hKE z hz)) (Nat.le_add_right _ _))
    (fun _ _ => R.le_mq_up (norm_le_cxM _) (Nat.le_add_left _ _))
  have hE := hasDerivOnD_congrG (hasDerivOnD_congr h0 (fun z _ => exp_respects (sh_ex_alg z _)))
    (G' := fun z _ => exp (-(z * ofR R.lpi)) * -(ofR (R.ofQ 1) * ofR R.lpi))
    (fun z _ => mul_respects (exp_respects (sh_ex_alg z _)) (eqv_refl _))
  have hEb : ∀ z (hz : FD j S k z), R.Le (norm (exp (-(z * ofR R.lpi))))
      (R.ofQ (mq (2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi))))) := fun z hz =>
    R.le_of_eqv_of_le (norm_respects (exp_respects (eqv_symm (sh_ex_alg z _)))) (norm_exp_ball (hKE z hz))
  have hG := hasDerivOnD_mono (D := GD j S) (D' := FD j S k) (fun _ hw => FD_gd hw) (Gam_hasDeriv j S)
  have hZ := dblD (D := FD j S k) (E := CDom j (S + S) k) (fun h ha => CDom_respects h ha)
    (fun w hw => FD_cdom hw) (zetaC_hasDeriv j (S + S) k) (fun a b ha hb e => zetaC_resp ha hb e)
  have hEG := mulD hE hG (BF := 2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)))
    (BF' := 2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)) * cxM (-(ofR (R.ofQ 1) * ofR R.lpi)))
    (BG := GamB j S) (BG' := GamDB j S)
    hEb (fun z hz => bd_mul (hEb z hz) (norm_le_cxM _)) (fun z hz => Gam_le _ _) (fun z hz => GamD_le _ _)
  have h := mulD hEG hZ
    (BF := 2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)) * GamB j S)
    (BF' := 2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)) * cxM (-(ofR (R.ofQ 1) * ofR R.lpi)) * GamB j S +
      2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM (ofR R.lpi)) * GamDB j S)
    (BG := 2 * (k + 1) + etaB j (S + S)) (BG' := (2 * (k + 1) * (2 * (k + 1)) + etaDB j (S + S)) * 2)
    (fun z hz => bd_mul (hEb z hz) (Gam_le _ _))
    (fun z hz => bd_add (bd_mul (bd_mul (hEb z hz) (norm_le_cxM _)) (Gam_le _ _)) (bd_mul (hEb z hz) (GamD_le _ _)))
    (fun z hz => zetaC_norm_le (FD_cdom hz)) (fun z hz => bd_mul (zetaCD_norm_le (FD_cdom hz)) norm_two_le)
  exact ⟨_, h⟩
theorem xl1_alg (E c G g Z z x y u : Cx) : Eqv (((E * c * G + E * g) * Z + E * G * (z * ofR (R.ofQ 2))) * (x * (y * u))) (E * x * (G * y) * (Z * u) * c + E * x * (Z * u) * (g * y) + E * x * (G * y) * (z * u) * ofR (R.ofQ 2)) :=
  ⟨RE.eqv [(E).re, (E).im, (c).re, (c).im, (G).re, (G).im, (g).re, (g).im, (Z).re, (Z).im, (z).re, (z).im, (x).re, (x).im, (y).re, (y).im, (u).re, (u).im]
      (e1 := (.add (.mul (.add (.add (.mul (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.var 8)) (.neg (.mul (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.var 9)))) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 10) (.const 2)) (.neg (.mul (.var 11) (.const 0))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 10) (.const 0)) (.mul (.var 11) (.const 2))))))) (.add (.mul (.var 12) (.add (.mul (.var 14) (.var 16)) (.neg (.mul (.var 15) (.var 17))))) (.neg (.mul (.var 13) (.add (.mul (.var 14) (.var 17)) (.mul (.var 15) (.var 16))))))) (.neg (.mul (.add (.add (.mul (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.var 9)) (.mul (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.var 8))) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 10) (.const 0)) (.mul (.var 11) (.const 2)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 10) (.const 2)) (.neg (.mul (.var 11) (.const 0))))))) (.add (.mul (.var 12) (.add (.mul (.var 14) (.var 17)) (.mul (.var 15) (.var 16)))) (.mul (.var 13) (.add (.mul (.var 14) (.var 16)) (.neg (.mul (.var 15) (.var 17))))))))))
      (e2 := (.add (.add (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15))))) (.neg (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))))) (.add (.mul (.var 8) (.var 16)) (.neg (.mul (.var 9) (.var 17))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))) (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15)))))) (.add (.mul (.var 8) (.var 17)) (.mul (.var 9) (.var 16)))))) (.var 2)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15))))) (.neg (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))))) (.add (.mul (.var 8) (.var 17)) (.mul (.var 9) (.var 16)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))) (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15)))))) (.add (.mul (.var 8) (.var 16)) (.neg (.mul (.var 9) (.var 17)))))) (.var 3)))) (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 8) (.var 16)) (.neg (.mul (.var 9) (.var 17))))) (.neg (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 8) (.var 17)) (.mul (.var 9) (.var 16)))))) (.add (.mul (.var 6) (.var 14)) (.neg (.mul (.var 7) (.var 15))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 8) (.var 17)) (.mul (.var 9) (.var 16)))) (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 8) (.var 16)) (.neg (.mul (.var 9) (.var 17)))))) (.add (.mul (.var 6) (.var 15)) (.mul (.var 7) (.var 14))))))) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15))))) (.neg (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))))) (.add (.mul (.var 10) (.var 16)) (.neg (.mul (.var 11) (.var 17))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))) (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15)))))) (.add (.mul (.var 10) (.var 17)) (.mul (.var 11) (.var 16)))))) (.const 2)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15))))) (.neg (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))))) (.add (.mul (.var 10) (.var 17)) (.mul (.var 11) (.var 16)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))) (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15)))))) (.add (.mul (.var 10) (.var 16)) (.neg (.mul (.var 11) (.var 17)))))) (.const 0))))))
      fun v => by qr2,
   RE.eqv [(E).re, (E).im, (c).re, (c).im, (G).re, (G).im, (g).re, (g).im, (Z).re, (Z).im, (z).re, (z).im, (x).re, (x).im, (y).re, (y).im, (u).re, (u).im]
      (e1 := (.add (.mul (.add (.add (.mul (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.var 8)) (.neg (.mul (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.var 9)))) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 10) (.const 2)) (.neg (.mul (.var 11) (.const 0))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 10) (.const 0)) (.mul (.var 11) (.const 2))))))) (.add (.mul (.var 12) (.add (.mul (.var 14) (.var 17)) (.mul (.var 15) (.var 16)))) (.mul (.var 13) (.add (.mul (.var 14) (.var 16)) (.neg (.mul (.var 15) (.var 17))))))) (.mul (.add (.add (.mul (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.var 9)) (.mul (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.var 8))) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 10) (.const 0)) (.mul (.var 11) (.const 2)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 10) (.const 2)) (.neg (.mul (.var 11) (.const 0))))))) (.add (.mul (.var 12) (.add (.mul (.var 14) (.var 16)) (.neg (.mul (.var 15) (.var 17))))) (.neg (.mul (.var 13) (.add (.mul (.var 14) (.var 17)) (.mul (.var 15) (.var 16)))))))))
      (e2 := (.add (.add (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15))))) (.neg (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))))) (.add (.mul (.var 8) (.var 16)) (.neg (.mul (.var 9) (.var 17))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))) (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15)))))) (.add (.mul (.var 8) (.var 17)) (.mul (.var 9) (.var 16)))))) (.var 3)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15))))) (.neg (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))))) (.add (.mul (.var 8) (.var 17)) (.mul (.var 9) (.var 16)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))) (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15)))))) (.add (.mul (.var 8) (.var 16)) (.neg (.mul (.var 9) (.var 17)))))) (.var 2))) (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 8) (.var 16)) (.neg (.mul (.var 9) (.var 17))))) (.neg (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 8) (.var 17)) (.mul (.var 9) (.var 16)))))) (.add (.mul (.var 6) (.var 15)) (.mul (.var 7) (.var 14)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 8) (.var 17)) (.mul (.var 9) (.var 16)))) (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 8) (.var 16)) (.neg (.mul (.var 9) (.var 17)))))) (.add (.mul (.var 6) (.var 14)) (.neg (.mul (.var 7) (.var 15))))))) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15))))) (.neg (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))))) (.add (.mul (.var 10) (.var 16)) (.neg (.mul (.var 11) (.var 17))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))) (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15)))))) (.add (.mul (.var 10) (.var 17)) (.mul (.var 11) (.var 16)))))) (.const 0)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15))))) (.neg (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))))) (.add (.mul (.var 10) (.var 17)) (.mul (.var 11) (.var 16)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13)))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))) (.mul (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15)))))) (.add (.mul (.var 10) (.var 16)) (.neg (.mul (.var 11) (.var 17)))))) (.const 2)))))
      fun v => by qr2⟩

theorem xl2_alg (c g z y u : Cx) : Eqv (ofR (R.ofQ 1) * ofR (R.ofQ 1) * ofR (R.ofQ 1) * c + ofR (R.ofQ 1) * ofR (R.ofQ 1) * (g * y) + ofR (R.ofQ 1) * ofR (R.ofQ 1) * (z * u) * ofR (R.ofQ 2)) (c + g * y + z * u * ofR (R.ofQ 2)) :=
  ⟨RE.eqv [(c).re, (c).im, (g).re, (g).im, (y).re, (y).im, (z).re, (z).im, (u).re, (u).im]
      (e1 := (.add (.add (.add (.mul (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.const 1)) (.neg (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.const 0)))) (.var 0)) (.neg (.mul (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.const 0)) (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.const 1))) (.var 1)))) (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) (.add (.mul (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))) (.const 2)) (.neg (.mul (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))) (.const 0))))))
      (e2 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.const 2)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.const 0))))))
      fun v => by qr2,
   RE.eqv [(c).re, (c).im, (g).re, (g).im, (y).re, (y).im, (z).re, (z).im, (u).re, (u).im]
      (e1 := (.add (.add (.add (.mul (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.const 1)) (.neg (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.const 0)))) (.var 1)) (.mul (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.const 0)) (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.const 1))) (.var 0))) (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) (.add (.mul (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))) (.const 0)) (.mul (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))) (.const 2)))))
      (e2 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.const 0)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.const 2)))))
      fun v => by qr2⟩

theorem xl3_alg (E G Z x y u : Cx) : Eqv (E * G * Z * (x * (y * u))) (E * x * (G * y) * (Z * u)) :=
  ⟨RE.eqv [(E).re, (E).im, (G).re, (G).im, (Z).re, (Z).im, (x).re, (x).im, (y).re, (y).im, (u).re, (u).im]
      (e1 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 7) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10))))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 7) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))))) (.add (.mul (.var 4) (.var 10)) (.neg (.mul (.var 5) (.var 11))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9)))))) (.add (.mul (.var 4) (.var 11)) (.mul (.var 5) (.var 10)))))))
      fun v => by qr2,
   RE.eqv [(E).re, (E).im, (G).re, (G).im, (Z).re, (Z).im, (x).re, (x).im, (y).re, (y).im, (u).re, (u).im]
      (e1 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 7) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 7) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))))) (.add (.mul (.var 4) (.var 11)) (.mul (.var 5) (.var 10)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9)))))) (.add (.mul (.var 4) (.var 10)) (.neg (.mul (.var 5) (.var 11)))))))
      fun v => by qr2⟩

theorem xl4_alg (X Y : Cx) : Eqv (-X * Y) (-(X * Y)) :=
  ⟨RE.eqv [(X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 3)))))
      (e2 := (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.mul (.neg (.var 0)) (.var 3)) (.mul (.neg (.var 1)) (.var 2))))
      (e2 := (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
      fun v => by qr2⟩


theorem XiP_resp (j S k : Nat) : ∀ a b (ha : FD j S k a) (hb : FD j S k b), Eqv a b → Eqv (XiP j S k a ha) (XiP j S k b hb) :=
  fun _ _ ha hb e => mul_respects (mul_respects (exp_respects (neg_respects (mul_respects e (eqv_refl _))))
    (Gam_resp e _ _ _ _)) (zetaC_resp (FD_cdom ha) (FD_cdom hb) (add_respects e e))

/-- **`Ξ′(w) = −Ξ′(½ − w)`.** -/
theorem XiPD_refl {j S k j' S' k' : Nat} {p : Cx} (hp : FD j S k p ∧ FD j' S' k' (hf + -p))
    {M0 : Nat} (hsh : ∀ M, M0 ≤ M → FD j S k (p + ofR (R.ofQ (invSucc M))) ∧ FD j' S' k' (hf + -(p + ofR (R.ofQ (invSucc M))))) :
    Eqv (XiPD j S k p hp.1) (-XiPD j' S' k' (hf + -p) hp.2) := by
  obtain ⟨ω1, h1⟩ := XiP_hasDeriv j S k
  obtain ⟨ω2, h2⟩ := XiP_hasDeriv j' S' k'
  have h1D := hasDerivOnD_mono (D := FD j S k) (D' := fun w => FD j S k w ∧ FD j' S' k' (hf + -w)) (fun _ h => h.1) h1
  have h2D := reflDD (D := fun w => FD j S k w ∧ FD j' S' k' (hf + -w)) (E := FD j' S' k')
    (fun e ha => FD_respects e ha) (fun w hw => hw.2) h2 (XiP_resp j' S' k')
  exact deriv_agree h1D h2D (fun z hz => refl_eqv hz.1 hz.2) hp hsh

/-- `Ξ′/Ξ = −log π + ψ + 2ζ′/ζ(2w)`, through the explicit inverse `1/(π^{−w}Γζ)`. -/
theorem XiPD_div {j S k : Nat} {w : Cx} (hw : FD j S k w) (aE : Apart0 (exp (-(w * ofR R.lpi))))
    (aG : Apart0 (Gam j S w (FD_gd hw).1 (FD_gd hw).2))
    (aZ : Apart0 (zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) :
    Eqv (XiPD j S k w hw * (inv _ aE * (inv _ aG * inv _ aZ)))
      (-(ofR (R.ofQ 1) * ofR R.lpi) + GamD j S w (FD_gd hw).1 (FD_gd hw).2 * inv _ aG +
        zetaCD j (S + S) k (w + w) (FD_cdom hw) * inv _ aZ * ofR (R.ofQ 2)) :=
  eqv_trans (xl1_alg _ _ _ _ _ _ _ _ _) (eqv_trans (add_respects (add_respects
    (mul_respects (mul_respects (mul_respects (mul_inv _ aE) (mul_inv _ aG)) (mul_inv _ aZ)) (eqv_refl _))
    (mul_respects (mul_respects (mul_inv _ aE) (mul_inv _ aZ)) (eqv_refl _)))
    (mul_respects (mul_respects (mul_respects (mul_inv _ aE) (mul_inv _ aG)) (eqv_refl _)) (eqv_refl _)))
    (xl2_alg _ _ _ _ _))

theorem XiP_inv {j S k : Nat} {w : Cx} (hw : FD j S k w) (aE : Apart0 (exp (-(w * ofR R.lpi))))
    (aG : Apart0 (Gam j S w (FD_gd hw).1 (FD_gd hw).2))
    (aZ : Apart0 (zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) :
    Eqv (XiP j S k w hw * (inv _ aE * (inv _ aG * inv _ aZ))) (ofR (R.ofQ 1)) :=
  eqv_trans (xl3_alg _ _ _ _ _ _) (eqv_trans (mul_respects (mul_respects (mul_inv _ aE) (mul_inv _ aG)) (mul_inv _ aZ))
    (eqv_trans (mul_respects (one_mul_eqv' _) (eqv_refl _)) (one_mul_eqv' _)))

/-- **The functional equation of `ξ′/ξ`**: `−log π + ψ(w) + 2ζ′/ζ(2w) = −(−log π + ψ(½−w) + 2ζ′/ζ(1−2w))`. -/
theorem xi_logd_refl {j S k j' S' k' : Nat} {p : Cx} (hp : FD j S k p ∧ FD j' S' k' (hf + -p))
    {M0 : Nat} (hsh : ∀ M, M0 ≤ M → FD j S k (p + ofR (R.ofQ (invSucc M))) ∧ FD j' S' k' (hf + -(p + ofR (R.ofQ (invSucc M)))))
    (aE : Apart0 (exp (-(p * ofR R.lpi)))) (aG : Apart0 (Gam j S p (FD_gd hp.1).1 (FD_gd hp.1).2))
    (aZ : Apart0 (zetaC j (S + S) (p + p) (FD_cdom hp.1).1.1 (FD_cdom hp.1).1.2 ⟨k, (FD_cdom hp.1).2⟩))
    (aE' : Apart0 (exp (-((hf + -p) * ofR R.lpi)))) (aG' : Apart0 (Gam j' S' (hf + -p) (FD_gd hp.2).1 (FD_gd hp.2).2))
    (aZ' : Apart0 (zetaC j' (S' + S') ((hf + -p) + (hf + -p)) (FD_cdom hp.2).1.1 (FD_cdom hp.2).1.2
      ⟨k', (FD_cdom hp.2).2⟩)) :
    Eqv (-(ofR (R.ofQ 1) * ofR R.lpi) + GamD j S p (FD_gd hp.1).1 (FD_gd hp.1).2 * inv _ aG +
        zetaCD j (S + S) k (p + p) (FD_cdom hp.1) * inv _ aZ * ofR (R.ofQ 2))
      (-(-(ofR (R.ofQ 1) * ofR R.lpi) + GamD j' S' (hf + -p) (FD_gd hp.2).1 (FD_gd hp.2).2 * inv _ aG' +
        zetaCD j' (S' + S') k' ((hf + -p) + (hf + -p)) (FD_cdom hp.2) * inv _ aZ' * ofR (R.ofQ 2))) := by
  have hY : Eqv (inv _ aE * (inv _ aG * inv _ aZ)) (inv _ aE' * (inv _ aG' * inv _ aZ')) :=
    inv_unique (XiP_inv hp.1 aE aG aZ) (eqv_trans (mul_respects (refl_eqv hp.1 hp.2) (eqv_refl _)) (XiP_inv hp.2 aE' aG' aZ'))
  refine eqv_trans (eqv_symm (XiPD_div hp.1 aE aG aZ)) (eqv_trans (mul_respects (XiPD_refl hp hsh) hY)
    (eqv_trans (xl4_alg _ _) (neg_respects (XiPD_div hp.2 aE' aG' aZ'))))

end Cx

end TDLean.Constructive
