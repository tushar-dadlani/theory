/-
  TDLean.Constructive.CxEFLeftLogd -- **W347: EF11f, `G′/G` through `ζ′/ζ`, and `ζ′/ζ` reflected**.

  * **`Cx.GT_logd`**: on the clamp box, `G′/G = 1/(s−1) + ζ′/ζ` for `G = 1 + (s−1)η`, `G′ = η + (s−1)η′`
    (`G = (s−1)ζ`, `G′ = ζ + (s−1)ζ′`, through the explicit inverses);
  * **`Cx.zeta_logd_refl_bd`**: from `Cx.xi_logd_refl`, with `s = 2w`:
    `2‖ζ′/ζ(s)‖ ≤ 2 log π + ‖ψ(s/2)‖ + ‖ψ((1−s)/2)‖ + 2‖ζ′/ζ(1−s)‖`.
  Together with `Cx.psi_all` (`ψ = O(log T)`), this bounds `G′/G` near `Re s = 0` by `G′/G` near `Re s = 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiLogd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem glg1_alg (m e u z : Cx) : Eqv ((ofR (R.ofQ 1) + m * e) * (u * z)) ((u + m * u * e) * z) :=
  ⟨RE.eqv [(m).re, (m).im, (e).re, (e).im, (u).re, (u).im, (z).re, (z).im]
      (e1 := (.add (.mul (.add (.const 1) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.const 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
      (e2 := (.add (.mul (.add (.var 4) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 3))))) (.var 6)) (.neg (.mul (.add (.var 5) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2)))) (.var 7)))))
      fun v => by qr2,
   RE.eqv [(m).re, (m).im, (e).re, (e).im, (u).re, (u).im, (z).re, (z).im]
      (e1 := (.add (.mul (.add (.const 1) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.const 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
      (e2 := (.add (.mul (.add (.var 4) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 3))))) (.var 7)) (.mul (.add (.var 5) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2)))) (.var 6))))
      fun v => by qr2⟩

theorem glg2_alg (e m d u z : Cx) : Eqv ((e + m * d) * (u * z)) ((e * u + m * u * d) * z) :=
  ⟨RE.eqv [(e).re, (e).im, (m).re, (m).im, (d).re, (d).im, (u).re, (u).im, (z).re, (z).im]
      (e1 := (.add (.mul (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))))
      (e2 := (.add (.mul (.add (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 4)) (.neg (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 5))))) (.var 8)) (.neg (.mul (.add (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 5)) (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 4)))) (.var 9)))))
      fun v => by qr2,
   RE.eqv [(e).re, (e).im, (m).re, (m).im, (d).re, (d).im, (u).re, (u).im, (z).re, (z).im]
      (e1 := (.add (.mul (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))))
      (e2 := (.add (.mul (.add (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 4)) (.neg (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 5))))) (.var 9)) (.mul (.add (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 5)) (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 4)))) (.var 8))))
      fun v => by qr2⟩

theorem glg3_alg (e u d z : Cx) : Eqv ((e * u + ofR (R.ofQ 1) * d) * z) (u * ((u + e) * z) + (-(u * u) + d) * z) :=
  ⟨RE.eqv [(e).re, (e).im, (u).re, (u).im, (d).re, (d).im, (z).re, (z).im]
      (e1 := (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.var 6)) (.neg (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4)))) (.var 7)))))
      (e2 := (.add (.add (.mul (.var 2) (.add (.mul (.add (.var 2) (.var 0)) (.var 6)) (.neg (.mul (.add (.var 3) (.var 1)) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.add (.var 2) (.var 0)) (.var 7)) (.mul (.add (.var 3) (.var 1)) (.var 6)))))) (.add (.mul (.add (.neg (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.var 4)) (.var 6)) (.neg (.mul (.add (.neg (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.var 5)) (.var 7))))))
      fun v => by qr2,
   RE.eqv [(e).re, (e).im, (u).re, (u).im, (d).re, (d).im, (z).re, (z).im]
      (e1 := (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.var 7)) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4)))) (.var 6))))
      (e2 := (.add (.add (.mul (.var 2) (.add (.mul (.add (.var 2) (.var 0)) (.var 7)) (.mul (.add (.var 3) (.var 1)) (.var 6)))) (.mul (.var 3) (.add (.mul (.add (.var 2) (.var 0)) (.var 6)) (.neg (.mul (.add (.var 3) (.var 1)) (.var 7)))))) (.add (.mul (.add (.neg (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.var 4)) (.var 7)) (.mul (.add (.neg (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.var 5)) (.var 6)))))
      fun v => by qr2⟩

theorem glg5_alg (u e : Cx) : Eqv (u + ofR (R.ofQ 1) * e) (u + e) :=
  ⟨RE.eqv [(u).re, (u).im, (e).re, (e).im]
      (e1 := (.add (.var 0) (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))
      (e2 := (.add (.var 0) (.var 2)))
      fun v => by qr2,
   RE.eqv [(u).re, (u).im, (e).re, (e).im]
      (e1 := (.add (.var 1) (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2)))))
      (e2 := (.add (.var 1) (.var 3)))
      fun v => by qr2⟩

theorem glr3_alg (c P X : Cx) : Eqv (X * ofR (R.ofQ 2)) (-c + P + X * ofR (R.ofQ 2) + c + -P) :=
  ⟨RE.eqv [(X).re, (X).im, (c).re, (c).im, (P).re, (P).im]
      (e1 := (.add (.mul (.var 0) (.const 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := (.add (.add (.add (.add (.neg (.var 2)) (.var 4)) (.add (.mul (.var 0) (.const 2)) (.neg (.mul (.var 1) (.const 0))))) (.var 2)) (.neg (.var 4))))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im, (c).re, (c).im, (P).re, (P).im]
      (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 2))))
      (e2 := (.add (.add (.add (.add (.neg (.var 3)) (.var 5)) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 2)))) (.var 3)) (.neg (.var 5))))
      fun v => by qr2⟩

theorem glr4_alg (c P Q Y : Cx) : Eqv (-(-c + Q + Y * ofR (R.ofQ 2)) + c + -P) (c + -P + (c + -Q + -(Y * ofR (R.ofQ 2)))) :=
  ⟨RE.eqv [(c).re, (c).im, (Q).re, (Q).im, (Y).re, (Y).im, (P).re, (P).im]
      (e1 := (.add (.add (.neg (.add (.add (.neg (.var 0)) (.var 2)) (.add (.mul (.var 4) (.const 2)) (.neg (.mul (.var 5) (.const 0)))))) (.var 0)) (.neg (.var 6))))
      (e2 := (.add (.add (.var 0) (.neg (.var 6))) (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.const 2)) (.neg (.mul (.var 5) (.const 0))))))))
      fun v => by qr2,
   RE.eqv [(c).re, (c).im, (Q).re, (Q).im, (Y).re, (Y).im, (P).re, (P).im]
      (e1 := (.add (.add (.neg (.add (.add (.neg (.var 1)) (.var 3)) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 2))))) (.var 1)) (.neg (.var 7))))
      (e2 := (.add (.add (.var 1) (.neg (.var 7))) (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 2)))))))
      fun v => by qr2⟩


section
variable {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → EDom j S s)

/-- **`G′/G = 1/(s−1) + ζ′/ζ`** on the clamp box. -/
theorem GT_logd {k : Nat} {s : Cx} (hs : Box x0 y0 w s) (aP : PDom k s)
    (aZ : Apart0 (zetaC j S s (hbox s hs).1 (hbox s hs).2 ⟨k, aP⟩)) (aG : Apart0 (GT hw hbox s)) :
    Eqv (GTD hw hbox s * inv _ aG) (pinv k s aP + zetaCD j S k s ⟨hbox s hs, aP⟩ * inv _ aZ) := by
  have ee : Eqv (eT hw hbox s) (eta j S s (hbox s hs).1 (hbox s hs).2) := eta_eqv _ _ _ _ (clampSq_eqv hs)
  have ed : Eqv (eTD hw hbox s) (etaD j S s (hbox s hs).1 (hbox s hs).2) := etaD_eqv _ _ _ _ (clampSq_eqv hs)
  have hmu : Eqv ((s + -ofR (R.ofQ 1)) * pinv k s aP) (ofR (R.ofQ 1)) := mul_inv _ _
  have hiG : Eqv (inv _ aG) (pinv k s aP * inv _ aZ) := by
    refine inv_unique (mul_inv _ aG) ?_
    exact eqv_trans (mul_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) ee)) (eqv_refl _))
      (eqv_trans (glg1_alg _ _ _ _) (eqv_trans (mul_respects (eqv_trans (add_respects (eqv_refl _)
        (mul_respects hmu (eqv_refl _))) (glg5_alg _ _)) (eqv_refl _)) (mul_inv _ aZ)))
  refine eqv_trans (mul_respects (add_respects ee (mul_respects (eqv_refl _) ed)) hiG) ?_
  refine eqv_trans (glg2_alg _ _ _ _ _) (eqv_trans (mul_respects (add_respects (eqv_refl _)
    (mul_respects hmu (eqv_refl _))) (eqv_refl _)) (eqv_trans (glg3_alg _ _ _ _) ?_))
  exact add_respects (eqv_trans (mul_respects (eqv_refl _) (mul_inv _ aZ)) (mul_one_eqv _)) (eqv_refl _)

end

theorem norm_two_mul (X : Cx) : R.Eqv (norm (X * ofR (R.ofQ 2))) (R.ofQ 2 * norm X) :=
  R.eqv_trans (norm_mul_ofR' _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide))) (R.eqv_refl _))

/-- **`ζ′/ζ` reflected**: `2‖ζ′/ζ(2p)‖ ≤ 2‖log π‖ + ‖ψ(p)‖ + ‖ψ(½−p)‖ + 2‖ζ′/ζ(1−2p)‖`. -/
theorem zeta_logd_refl_bd {j S k j' S' k' : Nat} {p : Cx} (hp : FD j S k p ∧ FD j' S' k' (hf + -p))
    {M0 : Nat} (hsh : ∀ M, M0 ≤ M → FD j S k (p + ofR (R.ofQ (invSucc M))) ∧ FD j' S' k' (hf + -(p + ofR (R.ofQ (invSucc M)))))
    (aE : Apart0 (exp (-(p * ofR R.lpi)))) (aG : Apart0 (Gam j S p (FD_gd hp.1).1 (FD_gd hp.1).2))
    (aZ : Apart0 (zetaC j (S + S) (p + p) (FD_cdom hp.1).1.1 (FD_cdom hp.1).1.2 ⟨k, (FD_cdom hp.1).2⟩))
    (aE' : Apart0 (exp (-((hf + -p) * ofR R.lpi)))) (aG' : Apart0 (Gam j' S' (hf + -p) (FD_gd hp.2).1 (FD_gd hp.2).2))
    (aZ' : Apart0 (zetaC j' (S' + S') ((hf + -p) + (hf + -p)) (FD_cdom hp.2).1.1 (FD_cdom hp.2).1.2
      ⟨k', (FD_cdom hp.2).2⟩)) :
    R.Le (R.ofQ 2 * norm (zetaCD j (S + S) k (p + p) (FD_cdom hp.1) * inv _ aZ))
      (norm (ofR (R.ofQ 1) * ofR R.lpi) + norm (GamD j S p (FD_gd hp.1).1 (FD_gd hp.1).2 * inv _ aG) +
        (norm (ofR (R.ofQ 1) * ofR R.lpi) + norm (GamD j' S' (hf + -p) (FD_gd hp.2).1 (FD_gd hp.2).2 * inv _ aG') +
          R.ofQ 2 * norm (zetaCD j' (S' + S') k' ((hf + -p) + (hf + -p)) (FD_cdom hp.2) * inv _ aZ'))) := by
  have H := xi_logd_refl hp hsh aE aG aZ aE' aG' aZ'
  have e := eqv_trans (glr3_alg (ofR (R.ofQ 1) * ofR R.lpi) (GamD j S p (FD_gd hp.1).1 (FD_gd hp.1).2 * inv _ aG) _)
    (eqv_trans (add_respects (add_respects H (eqv_refl _)) (eqv_refl _)) (glr4_alg _ _ _ _))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (norm_two_mul _)) (norm_respects e))) ?_
  refine R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _)))) ?_)
  exact R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _)))) (R.le_of_eqv (R.eqv_trans (norm_neg _) (norm_two_mul _))))

end Cx

end TDLean.Constructive
