/-
  TDLean.Constructive.CxGWRH -- **W1099: RH ⇒ Weil positivity for every admissible weight that is nonnegative on the
  real line** (move 16, option B, step 1; route M of W874–W879 made generic in the weight `A : AdmW`).

  * `Cx.GLinePos A`: `Re A.H(t) ≥ 0` for every real `t`.
  * `Cx.gtfW_near`: near the critical line `Re adW A ≥ −1/(k+1)` (uniform continuity of the entire `adW A`).
  * `Cx.grh_read_pos`, `Cx.grh_windW_small`, `Cx.grh_windW_pos`: the per-rectangle argument of W878–W879 with the
    weight `adW A` (readings of `Cx.box_xi`, which is weight-generic).
  * **`Cx.grh_weil_nonneg A hpos hRH : 0 ≤ Re gWArith A`** via `Cx.gweil_explicit`.

  This assumes RH; nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilRHMain
import TDLean.Constructive.CxGWLim
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The weight is nonnegative (real part) on the real line. -/
def GLinePos (A : AdmW) : Prop := ∀ t : R, R.Le (R.ofQ 0) (A.H (ofR t)).re

/-- The modulus of `adW A` on `‖w‖ ≤ S`. -/
abbrev gωT (A : AdmW) (S k : Nat) : Nat := (adWEnt A).ω S 0 + ((adWEnt A).B' S + 1) * (k + 1)

theorem gtfW_near (A : AdmW) (hpos : GLinePos A) {S k : Nat} {r : Cx} (hr : R.Le (norm r) (R.ofQ (mq S)))
    (hδ : R.Le (R.abs (r.re + -R.ofQ (invSucc 3))) (R.ofQ (invSucc (gωT A (S + 1) k)))) :
    R.Le (-R.ofQ (invSucc k)) (adW A r).re := by
  have hp : Ball (S + 1) (⟨R.ofQ (invSucc 3), r.im⟩ : Cx) := by
    show R.Le (R.abs (R.ofQ (invSucc 3)) + R.abs r.im) _
    refine R.le_trans (R.add_le_add (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 3)) (mq 1)))
      (R.le_trans (abs_im_le r) hr)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const (mq 1)) (.const (mq S))) (e2 := .const (mq (S + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring
  have hr1 : Ball (S + 1) r := R.le_trans hr (mq_cast_le (Nat.le_succ S))
  have hd : R.Le (norm (r + -(⟨R.ofQ (invSucc 3), r.im⟩ : Cx))) (R.ofQ (invSucc (gωT A (S + 1) k))) := by
    show R.Le (R.abs (r.re + -R.ofQ (invSucc 3)) + R.abs (r.im + -r.im)) _
    refine R.le_trans (R.add_le_add hδ (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [r.im]
      (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrc)) (R.abs_of_nonneg (R.le_refl _)))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (gωT A (S + 1) k))) (.const 0))
        (e2 := .const (invSucc (gωT A (S + 1) k))) fun v => by qrc))
  have hu := deriv_ucF (fun e ha => Ball_respects (S + 1) e ha) ((adWEnt A).der (S + 1)) (fun z hz => (adWEnt A).bF' (S + 1) z hz)
    (fun e => (adWEnt A).eF e) k r _ hr1 hp hd
  have h0 : R.Le (R.ofQ 0) (adW A ⟨R.ofQ (invSucc 3), r.im⟩).re :=
    R.le_trans (hpos (R.ofQ (mq 2) * r.im)) (R.le_of_eqv (eqv_trans (eqv_symm (adW_line A _))
      ((adWEnt A).eF (eqv_symm (line_pt r.im)))).1)
  have hre := R.le_trans (abs_re_le _) hu
  have hre' : R.Le (-((adW A r).re + -(adW A ⟨R.ofQ (invSucc 3), r.im⟩).re)) (R.ofQ (invSucc k)) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) hre
  refine R.le_trans (R.neg_le_neg hre') (R.le_trans (R.le_of_eqv (RE.eqv [(adW A r).re, (adW A ⟨R.ofQ (invSucc 3), r.im⟩).re]
    (e1 := .neg (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h0)) (R.le_of_eqv (RE.eqv [(adW A r).re]
      (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc))))


/-- **The Weil integral with the kernel index of `Cx.box_xi`.** -/
theorem gwindW_eqk (A : AdmW) {k Kg : Nat} (G : WSide k Kg) {ω : Nat → Nat}
    (hU : UCS (rWk G).In (fun z => adW A z * wF Xi Xid (2 * cWk G + 2) z) ω) :
    Eqv (gwindW A G) (rint (fun z => adW A z * wF Xi Xid (2 * cWk G + 2) z) (rWk G) hU (rWk_bd G)) := by
  have hl := windW_low G
  have pt : ∀ z, R.Le (R.ofQ (invSucc (cWk G))) (norm (Xi z)) →
      Eqv (wFh (adW A) Xi Xid (mWk G) z) (adW A z * wF Xi Xid (2 * cWk G + 2) z) := fun z hz =>
    mul_respects (eqv_refl _) (wF_agree (eqv_refl _) (eqv_refl _) hz (by unfold mWk; omega) (Nat.le_refl _))
  exact rint_congr_bd _ hU _ _
    (fun y t hy => by
      rcases hy with rfl | rfl
      · exact pt _ (hl t).1
      · exact pt _ (hl t).2.1)
    (fun x t hx => by
      rcases hx with rfl | rfl
      · exact pt _ (hl t).2.2.1
      · exact pt _ (hl t).2.2.2)


/-- **Under RH a reading near a small value of `ξ` has `Re adW A ≥ −1/(k+1)`**: the reading `q` (with `‖q‖ ≤ S`) is
  within `1/(E+1)` of `z`, `|ξ(z)| ≤ 1/(A0+1)`, `1/(A0+1) < 1/(c+1)` for the RH bound `c` at distance `1/(2D+1+1)`
  from the line on `‖w‖ ≤ S + 1`, `D = gωT A (S+1) k`. -/
theorem grh_read_pos (A : AdmW) (hpos : GLinePos A) {S k E A0 c : Nat} (hc : ∀ w : Cx, R.Le (norm w) (R.ofQ (mq (S + 1))) →
      R.Le (R.ofQ (invSucc (2 * gωT A (S + 1) k + 1))) (R.abs (w.re + -R.ofQ (invSucc 3))) →
      R.Le (R.ofQ (invSucc c)) (norm (Xi w)))
    (hAc : Q.Lt (invSucc A0) (invSucc c)) (hE : 2 * gωT A (S + 1) k + 1 ≤ E) {q : Q × Q}
    (hq : R.Le (norm (ctr q.1 q.2)) (R.ofQ (mq S))) {z : Cx} (hz : R.Le (norm (Xi z)) (R.ofQ (invSucc A0)))
    (hzq : R.Le (norm (z + -ctr q.1 q.2)) (R.ofQ (invSucc E))) :
    R.Le (R.ofQ (-invSucc k)) (adW A (ctr q.1 q.2)).re :=
  match (inferInstance : Decidable (Q.Le (Q.abs (q.1 + -invSucc 3)) (invSucc (gωT A (S + 1) k)))) with
  | isTrue h => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-invSucc k)) (e2 := .neg (.const (invSucc k)))
      fun _ => Q.eqv_refl _)) (gtfW_near A hpos hq (near_line h))
  | isFalse h => by
    have hzr : R.Le (R.abs (z.re + -R.ofQ q.1)) (R.ofQ (invSucc E)) := R.le_trans (abs_re_le (z + -ctr q.1 q.2)) hzq
    have hfar := far_line (z := z) (qx := q.1) (D := gωT A (S + 1) k) (E := E) hzr hE (Q.lt_of_not_le h)
    have hzS : R.Le (norm z) (R.ofQ (mq (S + 1))) :=
      R.le_trans (norm_split_le z (ctr q.1 q.2)) (R.le_trans (R.add_le_add hq (R.le_trans hzq
        (R.ofQ_le (Q.le_trans (invSucc_le_one E) (by unfold Q.Le mq ofInt; decide))))) (R.le_of_eqv
          (R.eqv_trans R.ofQ_add (R.ofQ_eqv (mq_addQ S 1)))))
    exact absurd (Q.lt_of_lt_of_le hAc (R.ofQ_le_reflect (R.le_trans (hc z hzS hfar) hz))) (Q.lt_irrefl _)


/-- **Under RH, `Im ∮ adW A ξ′/ξ ≥ −1/(n+1)` on every Weil rectangle, for every `n`.** -/
theorem grh_windW_small (A : AdmW) (hpos : GLinePos A) (hRH : RiemannHypothesis) {k Kg : Nat} (G : WSide k Kg) (n : Nat) :
    R.Le (-(R.ofQ (invSucc n))) (gwindW A G).im := by
  have hM := rWk_bd G
  have hM1 : 1 ≤ k + 2 := Nat.le_add_left 1 (k + 1)
  have hlow := windW_low G
  have hW1 : ∀ z, (rWk G).In z → R.Le (norm (wF Xi Xid (2 * cWk G + 2) z))
      (R.ofQ (mq ((xiHolo hM).B' * (2 * (xiHolo hM).B * ((2 * cWk G + 2) * (2 * cWk G + 2)))))) :=
    fun z hz => wF_bd_r (xiHolo hM) _ hz
  obtain ⟨c, hc⟩ := rh_xi_off hRH (2 * (k + 2) + 1)
    (2 * gωT A (2 * (k + 2) + 1) (kkW (4 * ((xiHolo hM).B' * (2 * (xiHolo hM).B * ((2 * cWk G + 2) * (2 * cWk G + 2)))) *
      (4 * (k + 2)) + 1) n) + 1)
  have hE := EWr_ge ((adWEnt A).holo hM).B (k + 2) n
    (2 * gωT A (2 * (k + 2) + 1) (kkW (4 * ((xiHolo hM).B' * (2 * (xiHolo hM).B * ((2 * cWk G + 2) * (2 * cWk G + 2)))) *
      (4 * (k + 2)) + 1) n) + 1)
  obtain ⟨L, hL1, hL2⟩ := box_xi hM hM1 hlow (EWr ((adWEnt A).holo hM).B (k + 2) n
    (2 * gωT A (2 * (k + 2) + 1) (kkW (4 * ((xiHolo hM).B' * (2 * (xiHolo hM).B * ((2 * cWk G + 2) * (2 * cWk G + 2)))) *
      (4 * (k + 2)) + 1) n) + 1)) (c + 1)
  obtain ⟨ω1, U1⟩ := ucs_FwF (holoOne (rWk G)) (fun z hz => hz) (xiHolo hM) (2 * cWk G + 2)
  obtain ⟨ω2, U2⟩ := ucs_FwF ((adWEnt A).holo hM) (fun z hz => hz) (xiHolo hM) (2 * cWk G + 2)
  have hcnt := R.le_trans (hL2 (holoOne (rWk G)) (fun z hz => hz) U1)
    (R.le_trans (err_le hM (B := 1) hE.2.1) (R.ofQ_le (invSucc_le_one _)))
  have hlen := count_le hM hW1 L U1 hcnt
  have htf := R.le_trans (hL2 ((adWEnt A).holo hM) (fun z hz => hz) U2) (err_le hM hE.1)
  have hre : ∀ q ∈ L, R.Le (R.ofQ (-invSucc (kkW (4 * ((xiHolo hM).B' * (2 * (xiHolo hM).B *
      ((2 * cWk G + 2) * (2 * cWk G + 2)))) * (4 * (k + 2)) + 1) n))) (adW A (ctr q.1 q.2)).re := fun q hq =>
    match hL1 q hq with
    | ⟨hin, z, hz, hzq⟩ => grh_read_pos A hpos hc (inv_succ_lt c) hE.2.2 (ball_rin hM hin) hz hzq
  have hsum := fSum_re_lb L hre
  have him := im_c2pi_lb (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) hsum
  have him2 := R.le_trans (R.ofQ_le (Q.neg_le_neg' (kkW_q n hlen))) him
  have hn1 : R.Le (norm (gwindW A G + -(c2pi * fSum (adW A) L))) (R.ofQ (invSucc (2 * n + 1))) :=
    R.le_of_eqv_of_le (norm_respects (add_respects (gwindW_eqk A G U2) (eqv_refl _))) htf
  exact R.le_trans (R.le_of_eqv (neg_half_eqv n)) (R.le_trans (R.add_le_add him2 (R.neg_le_neg hn1))
    (im_ge_sub _ _))

/-- **Under RH, `Im ∮_{∂R} adW A ξ′/ξ ≥ 0` on every Weil rectangle**, i.e. `Re (1/2πi)∮ adW A ξ′/ξ ≥ 0`. -/
theorem grh_windW_pos (A : AdmW) (hpos : GLinePos A) (hRH : RiemannHypothesis) {k Kg : Nat} (G : WSide k Kg) : R.Le (R.ofQ 0) (gwindW A G).im :=
  R.le_of_le_add_small (c := 1) fun n => R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 0) (e2 := .add (.neg (.const (invSucc n))) (.const (ofInt ((1 : Nat) : Int) * invSucc n)))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))
    (R.add_le_add (grh_windW_small A hpos hRH G n) (R.le_refl _))


/-- Positivity of the arithmetic side from positivity of the contour integrals and the explicit formula. -/
theorem gweil_nonneg_of (A : AdmW) {C : Nat}
    (hK : ∀ n, ∃ k Kg, ∃ G : WSide k Kg, R.Le (norm (gwindW A G + -(cI * gWArith A + cI * gWArith A))) (R.ofQ (mq C * invSucc n)))
    (hpos : ∀ k Kg (G : WSide k Kg), R.Le (R.ofQ 0) (gwindW A G).im) : R.Le (R.ofQ 0) (gWArith A).re := by
  refine R.le_of_le_add_small (c := C) fun n => ?_
  obtain ⟨k, Kg, G, hG⟩ := hK n
  have hp := hpos k Kg G
  have hx0 : R.Le (R.ofQ 0) (R.ofQ (ofInt (C : Int) * invSucc n)) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have hg := im_ge_sub (cI * gWArith A + cI * gWArith A) (gwindW A G)
  have hn : R.Le (norm (cI * gWArith A + cI * gWArith A + -gwindW A G)) (R.ofQ (ofInt (C : Int) * invSucc n)) :=
    R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) hG
  have h1 : R.Le (R.ofQ 0) ((gWArith A).re + (gWArith A).re + R.ofQ (ofInt (C : Int) * invSucc n)) :=
    R.le_trans hp (R.le_trans (R.le_of_eqv (RE.eqv [(gwindW A G).im, norm (cI * gWArith A + cI * gWArith A + -gwindW A G)]
      (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qrc))
      (R.add_le_add (R.le_trans hg (R.le_of_eqv (im_2cI _))) hn))
  exact half_nonnegW hx0 h1

/-- **Weil positivity under RH**: if the Riemann Hypothesis holds, then `Re gWArith A ≥ 0`, where
  `gWArith A = wPole + wLogPi + wPsi − 2 Σ_{m ≤ 6} wPrimeT m` is the arithmetic side of Weil's explicit formula for the test
  function `g = f ∗ f̃` (`f` the hat function on `[−1, 1]`; `(1/2πi)∮ adW A ξ′/ξ → gWArith A/π` along good heights). -/
theorem grh_weil_nonneg (A : AdmW) (hpos : GLinePos A) (hRH : RiemannHypothesis) : R.Le (R.ofQ 0) (gWArith A).re :=
  match gweil_explicit A with
  | ⟨K, hK⟩ => gweil_nonneg_of A (C := 8 + 16 * (gedgeF_dec A).1 + 4 * (A.CH * KZw K))
      (fun n => ⟨gkW A n, KZw K, hK n (gkW A n) (Nat.le_refl _)⟩) (fun _ _ G => grh_windW_pos A hpos hRH G)

end Cx

end TDLean.Constructive
