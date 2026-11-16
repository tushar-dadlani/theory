/-
  TDLean.PureReal.CTuringAlg308 -- **H315: the algebra of Turing's bound in moment form, with no axioms at all** (the parts of `TDLean.Constructive.CxTuringAlg` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave415.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGamRight308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem tm_step1 (X : R) : R.Eqv (R.ofQ 2 * X) (X + X) :=
  RE.eqvQ [X] (e1 := .mul (.const 2) (.var 0)) (e2 := .add (.var 0) (.var 0)) (by decide +kernel)

/-- The two moment identities combined: the `G`-parts cancel. -/
theorem tm_step2 (UBg ZB UTg ZT A IBx IBg B ITx ITg WRg Wd WLg : R) :
    R.Eqv ((-(UBg + ZB) + (UTg + ZT) + -(A * IBx) + B * ITx + -(WRg + Wd)) +
        -(-UBg + UTg + -(A * IBg) + B * ITg + -WRg + WLg))
      ((ZT + -ZB) + -(A * (IBx + -IBg)) + B * (ITx + -ITg) + -Wd + -WLg) :=
  RE.eqvQ [UBg, ZB, UTg, ZT, A, IBx, IBg, B, ITx, ITg, WRg, Wd, WLg]
    (e1 := .add (.add (.add (.add (.add (.neg (.add (.var 0) (.var 1))) (.add (.var 2) (.var 3)))
      (.neg (.mul (.var 4) (.var 5)))) (.mul (.var 7) (.var 8))) (.neg (.add (.var 10) (.var 11))))
      (.neg (.add (.add (.add (.add (.add (.neg (.var 0)) (.var 2)) (.neg (.mul (.var 4) (.var 6))))
        (.mul (.var 7) (.var 9))) (.neg (.var 10))) (.var 12))))
    (e2 := .add (.add (.add (.add (.add (.var 3) (.neg (.var 1))) (.neg (.mul (.var 4) (.add (.var 5) (.neg (.var 6))))))
      (.mul (.var 7) (.add (.var 8) (.neg (.var 9))))) (.neg (.var 11))) (.neg (.var 12))) (by decide +kernel)

/-- The bottom difference `IBx − IBg` from the count (doubled to keep coefficients integral). -/
theorem tm_step3 (IBx IBg Lc Zl NP H Th1 : R) (hB : R.Eqv NP ((Lc + Zl) + (Lc + Zl) + -(IBx + IBx)))
    (hG : R.Eqv IBg ((Lc + -H) + -Th1)) :
    R.Eqv ((IBx + -IBg) + (IBx + -IBg)) ((Zl + Zl) + (H + H) + -NP + (Th1 + Th1)) := by
  refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects hG))
    (R.add_respects (R.eqv_refl _) (R.neg_respects hG))) ?_
  refine R.eqv_trans ?_ (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hB))) (R.eqv_refl _))
  exact RE.eqvQ [IBx, Lc, Zl, H, Th1]
    (e1 := .add (.add (.var 0) (.neg (.add (.add (.var 1) (.neg (.var 3))) (.neg (.var 4)))))
      (.add (.var 0) (.neg (.add (.add (.var 1) (.neg (.var 3))) (.neg (.var 4))))))
    (e2 := .add (.add (.add (.add (.var 2) (.var 2)) (.add (.var 3) (.var 3)))
      (.neg (.add (.add (.add (.var 1) (.var 2)) (.add (.var 1) (.var 2))) (.neg (.add (.var 0) (.var 0))))))
      (.add (.var 4) (.var 4))) (by decide +kernel)

/-- One copy of the combined difference. -/
theorem tm_step4a (ZT ZB y1 y2 D Wd Th1 Th2 ITh ITx ITg : R) :
    R.Eqv ((ZT + -ZB) + -((y1 + -y2) * D) + (y2 + -y2) * (ITx + -ITg) + -Wd +
        -((y2 + -y2) * Th2 + -((y1 + -y2) * Th1) + -ITh))
      ((ZT + -ZB) + (y2 + -y1) * (D + -Th1) + -Wd + ITh) :=
  RE.eqvQ [ZT, ZB, y1, y2, D, ITx, ITg, Wd, Th2, Th1, ITh]
    (e1 := .add (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.add (.var 2) (.neg (.var 3))) (.var 4))))
        (.mul (.add (.var 3) (.neg (.var 3))) (.add (.var 5) (.neg (.var 6))))) (.neg (.var 7)))
        (.neg (.add (.add (.mul (.add (.var 3) (.neg (.var 3))) (.var 8)) (.neg (.mul (.add (.var 2) (.neg (.var 3))) (.var 9))))
          (.neg (.var 10)))))
    (e2 := .add (.add (.add (.add (.var 0) (.neg (.var 1))) (.mul (.add (.var 3) (.neg (.var 2))) (.add (.var 4) (.neg (.var 9)))))
      (.neg (.var 7))) (.var 10)) (by decide +kernel)

/-- Doubling. -/
theorem tm_step4b (ZT ZB y1 y2 D Wd Th1 ITh : R) :
    R.Eqv (((ZT + -ZB) + (y2 + -y1) * (D + -Th1) + -Wd + ITh) + ((ZT + -ZB) + (y2 + -y1) * (D + -Th1) + -Wd + ITh))
      ((ZT + ZT) + -(ZB + ZB) + (y2 + -y1) * ((D + D) + -(Th1 + Th1)) + -(Wd + Wd) + (ITh + ITh)) :=
  RE.eqvQ [ZT, ZB, y1, y2, D, Wd, Th1, ITh]
    (e1 := .add (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.mul (.add (.var 3) (.neg (.var 2))) (.add (.var 4) (.neg (.var 6)))))
        (.neg (.var 5))) (.var 7))
      (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.mul (.add (.var 3) (.neg (.var 2))) (.add (.var 4) (.neg (.var 6)))))
        (.neg (.var 5))) (.var 7)))
    (e2 := .add (.add (.add (.add (.add (.var 0) (.var 0)) (.neg (.add (.var 1) (.var 1))))
      (.mul (.add (.var 3) (.neg (.var 2))) (.add (.add (.var 4) (.var 4)) (.neg (.add (.var 6) (.var 6))))))
      (.neg (.add (.var 5) (.var 5)))) (.add (.var 7) (.var 7))) (by decide +kernel)

/-- **The moment identity**: `Re M₁ = 2Z_T − 2Z_B + (y₂ − y₁)(2 arg ζ + π − nπ) − 2W + 2∫Θ`, from the side identities. -/
theorem turing_moment_alg (M1 UBx UTx IBx ITx WRx UBg UTg IBg ITg WRg WLg ZB ZT Wd Th1 Th2 ITh Lc Zl NP H y1 y2 : R)
    (h1 : R.Eqv M1 (R.ofQ 2 * (-UBx + UTx + -((y1 + -y2) * IBx) + (y2 + -y2) * ITx + -WRx)))
    (h2 : R.Eqv (R.ofQ 0) (-UBg + UTg + -((y1 + -y2) * IBg) + (y2 + -y2) * ITg + -WRg + WLg))
    (hUB : R.Eqv UBx (UBg + ZB)) (hUT : R.Eqv UTx (UTg + ZT)) (hW : R.Eqv WRx (WRg + Wd))
    (hL : R.Eqv WLg ((y2 + -y2) * Th2 + -((y1 + -y2) * Th1) + -ITh))
    (hB : R.Eqv NP ((Lc + Zl) + (Lc + Zl) + -(IBx + IBx)))
    (hG : R.Eqv IBg ((Lc + -H) + -Th1)) :
    R.Eqv M1 ((ZT + ZT) + -(ZB + ZB) + (y2 + -y1) * ((Zl + Zl) + (H + H) + -NP) + -(Wd + Wd) + (ITh + ITh)) := by
  have hX : R.Eqv (-UBx + UTx + -((y1 + -y2) * IBx) + (y2 + -y2) * ITx + -WRx)
      (-(UBg + ZB) + (UTg + ZT) + -((y1 + -y2) * IBx) + (y2 + -y2) * ITx + -(WRg + Wd)) :=
    R.add_respects (R.add_respects (R.add_respects (R.add_respects (R.neg_respects hUB) hUT) (R.eqv_refl _))
      (R.eqv_refl _)) (R.neg_respects hW)
  have hD := tm_step2 UBg ZB UTg ZT (y1 + -y2) IBx IBg (y2 + -y2) ITx ITg WRg Wd WLg
  have hz : R.Eqv (-(UBg + ZB) + (UTg + ZT) + -((y1 + -y2) * IBx) + (y2 + -y2) * ITx + -(WRg + Wd))
      ((-(UBg + ZB) + (UTg + ZT) + -((y1 + -y2) * IBx) + (y2 + -y2) * ITx + -(WRg + Wd)) +
        -(-UBg + UTg + -((y1 + -y2) * IBg) + (y2 + -y2) * ITg + -WRg + WLg)) :=
    R.eqv_trans (RE.eqvQ [-(UBg + ZB) + (UTg + ZT) + -((y1 + -y2) * IBx) + (y2 + -y2) * ITx + -(WRg + Wd)]
      (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) (by decide +kernel))
      (R.add_respects (R.eqv_refl _) (R.neg_respects h2))
  have h3 := tm_step3 IBx IBg Lc Zl NP H Th1 hB hG
  refine R.eqv_trans h1 (R.eqv_trans (tm_step1 _) ?_)
  refine R.eqv_trans (R.add_respects (R.eqv_trans hX (R.eqv_trans hz hD)) (R.eqv_trans hX (R.eqv_trans hz hD))) ?_
  refine R.eqv_trans (R.add_respects
    (R.add_respects (R.eqv_refl _) (R.neg_respects hL)) (R.add_respects (R.eqv_refl _) (R.neg_respects hL))) ?_
  refine R.eqv_trans (R.add_respects (tm_step4a ZT ZB y1 y2 (IBx + -IBg) Wd Th1 Th2 ITh ITx ITg)
    (tm_step4a ZT ZB y1 y2 (IBx + -IBg) Wd Th1 Th2 ITh ITx ITg)) (R.eqv_trans (tm_step4b _ _ _ _ _ _ _ _) ?_)
  refine R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) ?_)) (R.eqv_refl _))
    (R.eqv_refl _)
  refine R.eqv_trans (R.add_respects h3 (R.eqv_refl _)) ?_
  exact RE.eqvQ [Zl, H, NP, Th1] (e1 := .add (.add (.add (.add (.add (.var 0) (.var 0)) (.add (.var 1) (.var 1))) (.neg (.var 2)))
      (.add (.var 3) (.var 3))) (.neg (.add (.var 3) (.var 3))))
    (e2 := .add (.add (.add (.var 0) (.var 0)) (.add (.var 1) (.var 1))) (.neg (.var 2))) (by decide +kernel)

theorem tm_rest_alg (M1 ZT ZB y1 y2 Zl H NP Wd ITh : R)
    (h : R.Eqv M1 ((ZT + ZT) + -(ZB + ZB) + (y2 + -y1) * ((Zl + Zl) + (H + H) + -NP) + -(Wd + Wd) + (ITh + ITh))) :
    R.Eqv (M1 + -(ITh + ITh) + -((y2 + -y1) * ((H + H) + -NP)))
      ((((ZT + ZT) + -(ZB + ZB)) + (y2 + -y1) * (Zl + Zl)) + -(Wd + Wd)) := by
  refine R.eqv_trans (R.add_respects (R.add_respects h (R.eqv_refl _)) (R.eqv_refl _)) ?_
  exact RE.eqvQ [ZT, ZB, y1, y2, Zl, H, NP, Wd, ITh]
    (e1 := .add (.add (.add (.add (.add (.add (.add (.var 0) (.var 0)) (.neg (.add (.var 1) (.var 1))))
      (.mul (.add (.var 3) (.neg (.var 2))) (.add (.add (.add (.var 4) (.var 4)) (.add (.var 5) (.var 5))) (.neg (.var 6)))))
      (.neg (.add (.var 7) (.var 7)))) (.add (.var 8) (.var 8))) (.neg (.add (.var 8) (.var 8))))
      (.neg (.mul (.add (.var 3) (.neg (.var 2))) (.add (.add (.var 5) (.var 5)) (.neg (.var 6))))))
    (e2 := .add (.add (.add (.add (.var 0) (.var 0)) (.neg (.add (.var 1) (.var 1))))
      (.mul (.add (.var 3) (.neg (.var 2))) (.add (.var 4) (.var 4)))) (.neg (.add (.var 7) (.var 7)))) (by decide +kernel)

/-- **Turing's bound in moment form**: `|Re M₁ − 2∫Θ − (y₂ − y₁)(π − nπ)| ≤ 2|Z_T| + 2|Z_B| + 2(y₂ − y₁)|arg ζ| + 2|W|`. -/
theorem turing_moment_bd (M1 UBx UTx IBx ITx WRx UBg UTg IBg ITg WRg WLg ZB ZT Wd Th1 Th2 ITh Lc Zl NP H y1 y2 : R)
    (h1 : R.Eqv M1 (R.ofQ 2 * (-UBx + UTx + -((y1 + -y2) * IBx) + (y2 + -y2) * ITx + -WRx)))
    (h2 : R.Eqv (R.ofQ 0) (-UBg + UTg + -((y1 + -y2) * IBg) + (y2 + -y2) * ITg + -WRg + WLg))
    (hUB : R.Eqv UBx (UBg + ZB)) (hUT : R.Eqv UTx (UTg + ZT)) (hW : R.Eqv WRx (WRg + Wd))
    (hL : R.Eqv WLg ((y2 + -y2) * Th2 + -((y1 + -y2) * Th1) + -ITh))
    (hB : R.Eqv NP ((Lc + Zl) + (Lc + Zl) + -(IBx + IBx)))
    (hG : R.Eqv IBg ((Lc + -H) + -Th1)) (hy : R.Le y1 y2) :
    R.Le (R.abs (M1 + -(ITh + ITh) + -((y2 + -y1) * ((H + H) + -NP))))
      ((((R.abs ZT + R.abs ZT) + (R.abs ZB + R.abs ZB)) + (y2 + -y1) * (R.abs Zl + R.abs Zl)) + (R.abs Wd + R.abs Wd)) := by
  have e := tm_rest_alg _ _ _ _ _ _ _ _ _ _
    (turing_moment_alg M1 UBx UTx IBx ITx WRx UBg UTg IBg ITg WRg WLg ZB ZT Wd Th1 Th2 ITh Lc Zl NP H y1 y2 h1 h2 hUB hUT hW hL hB hG)
  have hd : R.Le (R.ofQ 0) (y2 + -y1) := R.le_trans (R.le_of_eqv (RE.eqvQ [y1] (e1 := .const 0)
    (e2 := .add (.var 0) (.neg (.var 0))) (by decide +kernel))) (R.add_le_add hy (R.le_refl _))
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.add_le_add
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.abs_add_le _ _)
      (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.abs_add_le _ _))))
      (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' hd) (R.eqv_refl _))))
        (R.mul_le_mul_left hd (R.abs_add_le _ _)))))
    (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.abs_add_le _ _))))

end C

end TDLean.PureReal
