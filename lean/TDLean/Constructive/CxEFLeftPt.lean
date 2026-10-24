/-
  TDLean.Constructive.CxEFLeftPt -- **W349: EF11h, `G′/G` at `s` from `ψ` at `s/2`, `(1−s)/2` and `ζ′/ζ` at `1 − s`**.

  * `Cx.zetaCD_gen`: `ζ_C′` does not depend on the point's representative or on the parameters;
  * **`Cx.left_logd_glue`**: on the clamp box, if `s = 2p`, `‖ψ(p)‖ ≤ B_p`, `‖ψ(½−p)‖ ≤ B_q` and `‖ζ′/ζ(1−s)‖ ≤ B_z`, then
    `2‖G′/G(s)‖ ≤ 2‖1/(s−1)‖ + 2‖log π‖ + B_p + B_q + 2B_z` (`Cx.GT_logd`, `Cx.zeta_logd_refl_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaDNear1

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem zetaCD_gen {j S k j' S' k' : Nat} {a b : Cx} (h : Eqv a b) (ha : CDom j S k a) (hb : CDom j' S' k' b) :
    Eqv (zetaCD j S k a ha) (zetaCD j' S' k' b hb) :=
  add_respects (neg_respects (mul_respects (inv_resp (add_respects h (eqv_refl _)) _ _)
    (inv_resp (add_respects h (eqv_refl _)) _ _))) (etaD_eqv _ _ _ _ h)

section
variable {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → EDom j S s)

/-- **`G′/G` at `s` through the reflection.** -/
theorem left_logd_glue {k : Nat} {s : Cx} (hs : Box x0 y0 w s) (aP : PDom k s)
    (aZ : Apart0 (zetaC j S s (hbox s hs).1 (hbox s hs).2 ⟨k, aP⟩)) (aG : Apart0 (GT hw hbox s))
    {j1 S1 k1 j1' S1' k1' : Nat} {p : Cx} (hps : Eqv (p + p) s) (hp : FD j1 S1 k1 p ∧ FD j1' S1' k1' (hf + -p))
    {M0 : Nat} (hsh : ∀ M, M0 ≤ M → FD j1 S1 k1 (p + ofR (R.ofQ (invSucc M))) ∧ FD j1' S1' k1' (hf + -(p + ofR (R.ofQ (invSucc M)))))
    (aE : Apart0 (exp (-(p * ofR R.lpi)))) (aGp : Apart0 (Gam j1 S1 p (FD_gd hp.1).1 (FD_gd hp.1).2))
    (aZp : Apart0 (zetaC j1 (S1 + S1) (p + p) (FD_cdom hp.1).1.1 (FD_cdom hp.1).1.2 ⟨k1, (FD_cdom hp.1).2⟩))
    (aE' : Apart0 (exp (-((hf + -p) * ofR R.lpi)))) (aGq : Apart0 (Gam j1' S1' (hf + -p) (FD_gd hp.2).1 (FD_gd hp.2).2))
    (aZq : Apart0 (zetaC j1' (S1' + S1') ((hf + -p) + (hf + -p)) (FD_cdom hp.2).1.1 (FD_cdom hp.2).1.2
      ⟨k1', (FD_cdom hp.2).2⟩))
    {Bp Bq Bz : R} (hBp : R.Le (norm (GamD j1 S1 p (FD_gd hp.1).1 (FD_gd hp.1).2 * inv _ aGp)) Bp)
    (hBq : R.Le (norm (GamD j1' S1' (hf + -p) (FD_gd hp.2).1 (FD_gd hp.2).2 * inv _ aGq)) Bq)
    (hBz : R.Le (norm (zetaCD j1' (S1' + S1') k1' ((hf + -p) + (hf + -p)) (FD_cdom hp.2) * inv _ aZq)) Bz) :
    R.Le (R.ofQ 2 * norm (GTD hw hbox s * inv _ aG))
      (R.ofQ 2 * norm (pinv k s aP) + (norm (ofR (R.ofQ 1) * ofR R.lpi) + Bp +
        (norm (ofR (R.ofQ 1) * ofR R.lpi) + Bq + R.ofQ 2 * Bz))) := by
  have e1 := GT_logd hw hbox hs aP aZ aG
  have e2 : Eqv (zetaCD j S k s ⟨hbox s hs, aP⟩ * inv _ aZ)
      (zetaCD j1 (S1 + S1) k1 (p + p) (FD_cdom hp.1) * inv _ aZp) :=
    mul_respects (zetaCD_gen (eqv_symm hps) _ _) (inv_resp (zetaC_eqv2 (eqv_symm hps) _ _ _ _ _ _) aZ aZp)
  have B := zeta_logd_refl_bd hp hsh aE aGp aZp aE' aGq aZq
  have hX := R.le_trans B (R.add_le_add (R.add_le_add (R.le_refl _) hBp) (R.add_le_add (R.add_le_add (R.le_refl _) hBq)
    (R.mul_le_mul_ofQ (by unfold Q.Le; decide) hBz)))
  refine R.le_trans (R.mul_le_mul_ofQ (by unfold Q.Le; decide) (R.le_of_eqv_of_le (norm_respects
    (eqv_trans e1 (add_respects (eqv_refl _) e2))) (norm_add_le _ _))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (pinv k s aP), norm (zetaCD j1 (S1 + S1) k1 (p + p) (FD_cdom hp.1) * inv _ aZp)]
    (e1 := .mul (.const 2) (.add (.var 0) (.var 1))) (e2 := .add (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 1)))
    fun v => by qrpr)) (R.add_le_add (R.le_refl _) hX)

end

end Cx

end TDLean.Constructive
