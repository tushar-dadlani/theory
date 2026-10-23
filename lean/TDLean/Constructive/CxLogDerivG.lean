/-
  TDLean.Constructive.CxLogDerivG -- **W288b: `−ζ′/ζ` through `G = (s − 1)ζ`**.

  * **`(L − 1/(s−1))·G = −G′`** on `Re s > 1` (`Cx.lam_G`), with `L = −ζ′/ζ`, `G = 1 + (s−1)η` and
    `G′ = η + (s−1)η′` -- that is `−ζ′/ζ = 1/(s−1) − G′/G`, with no pole in `G`. The proof is one
    polynomial identity in `L, 1/(s−1), s−1, η, η′` plus `L ζ = −ζ′` and `(s−1)·1/(s−1) = 1`.
  * **`G` on a box**, with `η` clamped to the box (`Cx.eT`), has a uniform derivative `G′` on the disc
    `DB` and integer bounds (`Cx.GT_der`, `Cx.GT_bd`, `Cx.GTD_bd`): the input for Cauchy's estimate
    (`Cx.cauchy_lip`, `Cx.cauchy_deriv`) on `G − (polynomial model)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCauchyLip
import TDLean.Constructive.CxEtaHolo
import TDLean.Constructive.CxLamPole

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem tidn_alg (L i x e d : Cx) : Eqv ((L + -i) * (ofR (R.ofQ 1) + x * e) + (e + x * d))
    (x * (L * (i + e) + -(i * i + -d)) + (ofR (R.ofQ 1) + -(x * i)) * (L + -i + e)) :=
  ⟨RE.eqv [(L).re, (L).im, (i).re, (i).im, (x).re, (x).im, (e).re, (e).im, (d).re, (d).im]
      (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.const 1) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.const 0) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) (.add (.var 6) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))))))
      (e2 := (.add (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.var 2) (.var 6))) (.neg (.mul (.var 1) (.add (.var 3) (.var 7))))) (.neg (.add (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))) (.neg (.var 8)))))) (.neg (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.var 3) (.var 7))) (.mul (.var 1) (.add (.var 2) (.var 6)))) (.neg (.add (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))) (.neg (.var 9)))))))) (.add (.mul (.add (.const 1) (.neg (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))))) (.add (.add (.var 0) (.neg (.var 2))) (.var 6))) (.neg (.mul (.add (.const 0) (.neg (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))))) (.add (.add (.var 1) (.neg (.var 3))) (.var 7)))))))
      fun v => by qrc,
    RE.eqv [(L).re, (L).im, (i).re, (i).im, (x).re, (x).im, (e).re, (e).im, (d).re, (d).im]
      (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.const 0) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.const 1) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.add (.var 7) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))))))
      (e2 := (.add (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.var 3) (.var 7))) (.mul (.var 1) (.add (.var 2) (.var 6)))) (.neg (.add (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))) (.neg (.var 9)))))) (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.var 2) (.var 6))) (.neg (.mul (.var 1) (.add (.var 3) (.var 7))))) (.neg (.add (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))) (.neg (.var 8))))))) (.add (.mul (.add (.const 1) (.neg (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))))) (.add (.add (.var 1) (.neg (.var 3))) (.var 7))) (.mul (.add (.const 0) (.neg (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))))) (.add (.add (.var 0) (.neg (.var 2))) (.var 6))))))
      fun v => by qrc⟩

theorem negz_alg (i d : Cx) : Eqv (-(-(i * i) + d)) (i * i + -d) :=
  ⟨RE.eqv [(i).re, (i).im, (d).re, (d).im]
      (e1 := (.neg (.add (.neg (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.var 2))))
      (e2 := (.add (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) (.neg (.var 2))))
      fun v => by qrc,
    RE.eqv [(i).re, (i).im, (d).re, (d).im]
      (e1 := (.neg (.add (.neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.var 3))))
      (e2 := (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.neg (.var 3))))
      fun v => by qrc⟩

theorem gd_alg (e x d : Cx) : Eqv (ofR (R.ofQ 0) + (ofR (R.ofQ 1) * e + x * d)) (e + x * d) :=
  ⟨RE.eqv [(e).re, (e).im, (x).re, (x).im, (d).re, (d).im]
      (e1 := (.add (.const 0) (.add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
      fun v => by qrc,
    RE.eqv [(e).re, (e).im, (x).re, (x).im, (d).re, (d).im]
      (e1 := (.add (.const 0) (.add (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      (e2 := (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))
      fun v => by qrc⟩

/-- **`(L − 1/(s−1))·G = −G′`**: `−ζ′/ζ = 1/(s−1) − G′/G` with `G = (s−1)ζ = 1 + (s−1)η`. -/
theorem lam_G {j0 j S k : Nat} {s : Cx} (hs : ZHalf j0 s) (hE : EDom j S s) (hPD : PDom k s) :
    Eqv ((Lam j0 s hs + -inv (s + -ofR (R.ofQ 1)) ⟨k, hPD⟩) *
        (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hE.1 hE.2))
      (-(eta j S s hE.1 hE.2 + (s + -ofR (R.ofQ 1)) * etaD j S s hE.1 hE.2)) := by
  have hC : CDom j S k s := ⟨hE, hPD⟩
  have eZ : Eqv (zeta j0 s hs) (inv (s + -ofR (R.ofQ 1)) ⟨k, hPD⟩ + eta j S s hE.1 hE.2) :=
    zeta_eqv_zetaC hs hE.1 hE.2 ⟨k, hPD⟩
  have eD : Eqv (zetaD j0 s hs) (-(inv (s + -ofR (R.ofQ 1)) ⟨k, hPD⟩ * inv (s + -ofR (R.ofQ 1)) ⟨k, hPD⟩) +
      etaD j S s hE.1 hE.2) := zetaD_eq_zetaCD hs hC
  have hLZ := Lam_zeta hs
  have hx := mul_inv (s + -ofR (R.ofQ 1)) ⟨k, hPD⟩
  have A0 : Eqv (Lam j0 s hs * (inv (s + -ofR (R.ofQ 1)) ⟨k, hPD⟩ + eta j S s hE.1 hE.2) +
      -(inv (s + -ofR (R.ofQ 1)) ⟨k, hPD⟩ * inv (s + -ofR (R.ofQ 1)) ⟨k, hPD⟩ + -etaD j S s hE.1 hE.2))
      (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects (eqv_trans (mul_respects (eqv_refl _) (eqv_symm eZ)) (eqv_trans hLZ
      (eqv_trans (neg_respects eD) (negz_alg _ _)))) (eqv_refl _)) (sub_self_zero _)
  have B0 : Eqv (ofR (R.ofQ 1) + -((s + -ofR (R.ofQ 1)) * inv (s + -ofR (R.ofQ 1)) ⟨k, hPD⟩)) (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects (eqv_refl _) (neg_respects hx)) (sub_self_zero _)
  have T0 := eqv_trans (tidn_alg (Lam j0 s hs) (inv (s + -ofR (R.ofQ 1)) ⟨k, hPD⟩) (s + -ofR (R.ofQ 1))
    (eta j S s hE.1 hE.2) (etaD j S s hE.1 hE.2)) (eqv_trans (add_respects (eqv_trans (mul_respects (eqv_refl _) A0)
      (mul_zero_eqv _)) (eqv_trans (mul_respects B0 (eqv_refl _)) (zero_mul_alg _))) (zero_add' _))
  exact eqv_trans (lower_alg _ (eta j S s hE.1 hE.2 + (s + -ofR (R.ofQ 1)) * etaD j S s hE.1 hE.2))
    (eqv_trans (add_respects T0 (eqv_refl _)) (zero_add' _))

/-! ## `G` on a box -/

section
variable {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w)
  (hbox : ∀ s, Box x0 y0 w s → EDom j S s) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w) {Bs : Nat}
  (hS1 : ∀ s, DB (ctr x0 y0) m s → R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq Bs)))

/-- `G = 1 + (s − 1)η` with `η` clamped to the box. -/
abbrev GT (s : Cx) : Cx := ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eT hw hbox s
/-- `G′ = η + (s − 1)η′`. -/
abbrev GTD (s : Cx) : Cx := eT hw hbox s + (s + -ofR (R.ofQ 1)) * eTD hw hbox s

theorem one_bd1 : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by decide))))) (R.ofQ_le (by decide))

include hDB hS1 in
/-- **`G` has a uniform derivative on the disc.** -/
def GT_der : {ω : Nat → Nat // HasDerivOnD (DB (ctr x0 y0) m) (fun s _ => GT hw hbox s) (fun s _ => GTD hw hbox s) ω} :=
  ⟨_, hasDerivOnD_congrG (addD (const_hasDerivOnD _ (ofR (R.ofQ 1))) (mulD (sub1_hasDerivOnD _)
    (eT_hasDeriv hw hbox hDB) (fun z hz => hS1 z hz) (fun _ _ => one_bd1) (fun z _ => eT_bd hw hbox z)
    (fun z _ => eTD_bd hw hbox z))) (fun z _ => gd_alg _ _ _)⟩

theorem GT_resp {a b : Cx} (h : Eqv a b) : Eqv (GT hw hbox a) (GT hw hbox b) :=
  add_respects (eqv_refl _) (mul_respects (add_respects h (eqv_refl _)) (eT_resp hw hbox h))

theorem GTD_resp {a b : Cx} (h : Eqv a b) : Eqv (GTD hw hbox a) (GTD hw hbox b) :=
  add_respects (eT_resp hw hbox h) (mul_respects (add_respects h (eqv_refl _)) (eTD_resp hw hbox h))

include hS1 in
theorem GT_bd (s : Cx) (hs : DB (ctr x0 y0) m s) : R.Le (norm (GT hw hbox s)) (R.ofQ (mq (1 + Bs * etaB j S))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add one_bd1 (R.le_trans (norm_mul_le _ _)
    (rmul_le2 (hS1 s hs) (eT_bd hw hbox s) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq 1)) (.mul (.const (mq Bs)) (.const (mq (etaB j S)))))
      (e2 := .const (mq (1 + Bs * etaB j S))) fun v => by qrc)))

include hS1 in
theorem GTD_bd (s : Cx) (hs : DB (ctr x0 y0) m s) : R.Le (norm (GTD hw hbox s)) (R.ofQ (mq (etaB j S + Bs * etaDB j S))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (eT_bd hw hbox s) (R.le_trans (norm_mul_le _ _)
    (rmul_le2 (hS1 s hs) (eTD_bd hw hbox s) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq (etaB j S))) (.mul (.const (mq Bs)) (.const (mq (etaDB j S)))))
      (e2 := .const (mq (etaB j S + Bs * etaDB j S))) fun v => by qrc)))

end

end Cx

end TDLean.Constructive
