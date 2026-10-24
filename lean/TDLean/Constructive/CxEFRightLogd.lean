/-
  TDLean.Constructive.CxEFRightLogd -- **W350: EF11i, `G′/G` is bounded on `Re s ≥ 1 + 1/(j+1)`**.

  * **`Cx.right_logd`**: on the clamp box and `Re s ≥ 1 + 1/(j+1)`, `‖G′/G(s)‖ ≤ ‖1/(s−1)‖ + ‖L(s)‖`, `L = Σ Λ(n)n^{−s}`
    (`Cx.lam_G`: `(L − 1/(s−1))G = −G′`), and `‖L(s)‖ ≤ 2(8j+8)(2j+3) + 2` (`Cx.Lam_le`), independent of the height.
  This bounds the explicit-formula integrand on the vertical sides at `Re s = 9/8` near the top of the contour.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFLeftPt

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem rl1_alg (L u G i : Cx) : Eqv (-((L + -u) * G) * i) (-(L + -u) * (G * i)) :=
  ⟨RE.eqv [(L).re, (L).im, (u).re, (u).im, (G).re, (G).im, (i).re, (i).im]
      (e1 := (.add (.mul (.neg (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5))))) (.var 6)) (.neg (.mul (.neg (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4)))) (.var 7)))))
      (e2 := (.add (.mul (.neg (.add (.var 0) (.neg (.var 2)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.neg (.add (.var 1) (.neg (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
      fun v => by qr2,
   RE.eqv [(L).re, (L).im, (u).re, (u).im, (G).re, (G).im, (i).re, (i).im]
      (e1 := (.add (.mul (.neg (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5))))) (.var 7)) (.mul (.neg (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4)))) (.var 6))))
      (e2 := (.add (.mul (.neg (.add (.var 0) (.neg (.var 2)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.neg (.add (.var 1) (.neg (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
      fun v => by qr2⟩

theorem rl2_alg (L u : Cx) : Eqv (-(L + -u) * ofR (R.ofQ 1)) (u + -L) :=
  ⟨RE.eqv [(L).re, (L).im, (u).re, (u).im]
      (e1 := (.add (.mul (.neg (.add (.var 0) (.neg (.var 2)))) (.const 1)) (.neg (.mul (.neg (.add (.var 1) (.neg (.var 3)))) (.const 0)))))
      (e2 := (.add (.var 2) (.neg (.var 0))))
      fun v => by qr2,
   RE.eqv [(L).re, (L).im, (u).re, (u).im]
      (e1 := (.add (.mul (.neg (.add (.var 0) (.neg (.var 2)))) (.const 0)) (.mul (.neg (.add (.var 1) (.neg (.var 3)))) (.const 1))))
      (e2 := (.add (.var 3) (.neg (.var 1))))
      fun v => by qr2⟩


theorem rnn_alg (X : Cx) : Eqv (-(-X)) (X) :=
  ⟨RE.eqv [(X).re, (X).im]
      (e1 := (.neg (.neg (.var 0))))
      (e2 := (.var 0))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im]
      (e1 := (.neg (.neg (.var 1))))
      (e2 := (.var 1))
      fun v => by qr2⟩


/-- `‖L(s)‖ ≤ 2(8j+8)(2j+3) + 2` on `Re s ≥ 1 + 1/(j+1)`. -/
theorem Lam_le {j : Nat} {s : Cx} (hs : ZHalf j s) :
    R.Le (norm (Lam j s hs)) (R.ofQ (mq (2 * (8 * j + 8) * (2 * j + 1 + 2) + 2))) :=
  dLim_bd (lamT_bound hs)

section
variable {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → EDom j S s)

/-- **`‖G′/G‖ ≤ ‖1/(s−1)‖ + ‖L‖`** on `Re s ≥ 1 + 1/(j₀+1)`. -/
theorem right_logd {j0 k : Nat} {s : Cx} (hs : Box x0 y0 w s) (h0 : ZHalf j0 s) (hP : PDom k s)
    (aG : Apart0 (GT hw hbox s)) :
    R.Le (norm (GTD hw hbox s * inv _ aG))
      (norm (inv (s + -ofR (R.ofQ 1)) ⟨k, hP⟩) + R.ofQ (mq (2 * (8 * j0 + 8) * (2 * j0 + 1 + 2) + 2))) := by
  have ee : Eqv (eT hw hbox s) (eta j S s (hbox s hs).1 (hbox s hs).2) := eta_eqv _ _ _ _ (clampSq_eqv hs)
  have ed : Eqv (eTD hw hbox s) (etaD j S s (hbox s hs).1 (hbox s hs).2) := etaD_eqv _ _ _ _ (clampSq_eqv hs)
  have hL := lam_G h0 (hbox s hs) hP
  have eG : Eqv (GT hw hbox s) (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s (hbox s hs).1 (hbox s hs).2) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) ee)
  have eD : Eqv (GTD hw hbox s) (-((Lam j0 s h0 + -inv (s + -ofR (R.ofQ 1)) ⟨k, hP⟩) * GT hw hbox s)) :=
    eqv_trans (add_respects ee (mul_respects (eqv_refl _) ed))
      (eqv_trans (eqv_symm (eqv_trans (neg_respects hL) (rnn_alg _))) (neg_respects (mul_respects (eqv_refl _) (eqv_symm eG))))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (mul_respects eD (eqv_refl _)) (eqv_trans (rl1_alg _ _ _ _)
    (eqv_trans (mul_respects (eqv_refl _) (mul_inv _ aG)) (rl2_alg _ _))))) (R.le_trans (norm_add_le _ _)
      (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (norm_neg _) (Lam_le h0))))

end

end Cx

end TDLean.Constructive
