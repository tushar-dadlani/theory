/-
  TDLean.Constructive.CxZetaTaylor -- **one explicit Taylor error for `(s − 1)ζ_E(s)` around `c`**.

  At `s = c + u`, `‖u‖ ≤ R`, `‖s‖ ≤ S`, `|s − 1| ≥ 1` and `Re s + 4 ≥ 1 + 1/(j+1) + 1/(i+1)`:
  `‖(s − 1)ζ_E(s) − η·mon(u)‖ ≤ zErr` (`Cx.zeta_taylor`), where `mon = mon K (gpoly c N₀ D)` is monic and
  `zErr = (S+1)(N₀+1)E(N₀) + E(N₀+1) + (S+1)E(N₀+1) + (S+1)S·E(N₀+1)
        + (S+1)(K_E (N₀+2)^{−1/(i+1)}(j+2) + 2/(k'+1)) + η Rⁿ`,
  combining `Cx.gpoly_err`, `Cx.emtail_small` and `Cx.mon_err`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPolyLine

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem tErr_nonneg (Rr N D : Nat) : R.Le (R.ofQ 0) (tErr Rr N D) :=
  R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (tm_nonneg 1 _)) (R.mul_nonneg
    (R.pw_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.lnat_nonneg _)) _) (R.ofQ_le (ofInt_nonneg _))))

/-- **The Taylor error budget.** -/
abbrev zErr (Rr N0 D S j i k' Kη len : Nat) : R :=
  R.ofQ (mq (S + 1)) * (R.ofQ (mq (N0 + 1)) * tErr Rr N0 D) + tErr Rr (N0 + 1) D +
    R.ofQ (mq (S + 1)) * tErr Rr (N0 + 1) D + R.ofQ (mq (S + 1)) * (R.ofQ (mq S) * tErr Rr (N0 + 1) D) +
    R.ofQ (mq (S + 1)) * ((R.ofQ (mq (emK S 0)) * R.rpowNeg (R.ofQ (invSucc i)) (N0 + 1)) * R.ofQ (mq (j + 2)) +
      R.ofQ (invSucc k' + invSucc k')) +
    R.ofQ (invSucc Kη) * R.pw (R.ofQ (mq Rr)) len

theorem norm_sm1_le {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) :
    R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (S + 1))) :=
  R.le_trans (norm_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hS (R.le_trans (R.le_of_eqv (R.eqv_trans (norm_neg _)
    norm_ofR_one)) lq_one_le)) (mq_add_eqv _ _))

/-- **`‖(s − 1)ζ_E(s) − η·mon(u)‖ ≤ zErr`** at `s = c + u`. -/
theorem zeta_taylor {c u : Cx} {Rr N0 D Kη S j i : Nat} (hc0 : R.Le (R.ofQ 0) c.re)
    (hc1 : R.Le (R.ofQ 0) (c + -ofR (R.ofQ 1)).re) (hc2 : R.Le (R.ofQ 0) (c + ofR (R.ofQ 1)).re)
    (hu : R.Le (norm u) (R.ofQ (mq Rr))) (hS : R.Le (norm (c + u)) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc 0)) (norm (c + u + -ofR (R.ofQ 1)))) (hN0 : S + 2 ≤ N0 + 2)
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j) + R.ofQ (invSucc i)) ((c + u).re + R.ofQ (mq 4))) (k' : Nat) :
    R.Le (norm ((c + u + -ofR (R.ofQ 1)) * zetaE N0 (c + u) ⟨0, hk⟩ (emtail_dbound hS hk hN0
        (R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.ofQ 1 + R.ofQ (invSucc j)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
          fun v => by qringc) (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg i)))) hσ)) +
        -(ofR (R.ofQ (invSucc Kη)) * peval (mon Kη (gpoly c N0 D)) u)))
      (zErr Rr N0 D S j i k' Kη (gpoly c N0 D).length) := by
  have hD := emtail_dbound hS hk hN0 (R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.ofQ 1 + R.ofQ (invSucc j)] (e1 := .var 0)
    (e2 := .add (.var 0) (.const 0)) fun v => by qringc) (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg i)))) hσ)
  have hg := gpoly_err (D := D) hc0 hc1 hc2 hu ⟨0, hk⟩ hD
  have ht := emtail_small (k := 0) hS hk hN0 hσ hD k'
  have hW := norm_sm1_le hS
  have hE0 := tErr_nonneg Rr N0 D
  have hE1 := tErr_nonneg Rr (N0 + 1) D
  have hS1 : R.Le (R.ofQ 0) (R.ofQ (mq (S + 1))) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (mon_err hg hu Kη) (R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add
    (R.mul_le_mul_nonneg hW (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hE0)) (R.le_refl _))
    (R.mul_le_mul_nonneg hW hE1)) (R.le_trans (R.mul_le_mul_nonneg hW (R.mul_nonneg (norm_nonneg _) hE1))
      (R.mul_le_mul_left' hS1 (R.mul_le_mul_nonneg hS hE1))))
    (R.le_trans (R.mul_le_mul_nonneg hW (norm_nonneg _)) (R.mul_le_mul_left' hS1 ht))) (R.le_refl _))

end Cx

end TDLean.Constructive
