/-
  TDLean.Constructive.CxWeilRHPos -- **W878: the pieces of per-rectangle positivity under RH** (Move 7, stage 4,
  route M step 6).

  * **`Cx.windW_low`**: `|ξ| ≥ 1/(cWk G + 1)` on all four sides of the Weil rectangle `rWk G` (bottom from `WSide.low`,
    top by conjugation, right edge `Cx.xiE_low`, left edge by `ξ(1/2 − w) = ξ(w)`).
  * **`Cx.windW_eqk`**: the Weil contour integral with the kernel index `2·cWk G + 2` of `Cx.box_xi` (`Cx.wF_agree`).
  * `Cx.fSum_re_lb`: `Re Σ F(q) ≥ −|L|·a` from `Re F(q) ≥ −a`.
  * **`Cx.rh_read_pos`**: under RH, a reading `q` of `r` within `1/(E+1)` of a point `z` with `|ξ(z)|` small
    (below the RH bound off the line) has `Re tfW(q) ≥ −1/(k+1)`: either `q` is near the critical line
    (`Cx.tfW_near`) or `z` is far from it and `Cx.rh_xi_off` contradicts the smallness (a rational decision on `q`).
  * `Cx.im_c2pi_lb`: `Im(2πi X) ≥ −8a` from `Re X ≥ −a`, `a ≥ 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilRHBox
import TDLean.Constructive.CxEFStackZ
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `|ξ|` on the boundary of the Weil rectangle -/

theorem clampW_abs {k Kg : Nat} (G : WSide k Kg) (t : R) :
    R.Le (R.abs (R.clampQ (-G.y) G.y t)) (R.ofQ (mq (k + 2))) :=
  R.abs_le_of_both (R.le_trans (R.clampQ_hi (Q.le_of_lt (ylt_k G)) t) (R.ofQ_le (Q.le_of_lt G.yhi)))
    (R.le_trans (R.neg_le_neg (R.clampQ_lo _ _ t)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (-G.y))) (e2 := .const G.y) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)) (R.ofQ_le (Q.le_of_lt G.yhi))))

theorem topW_eqv (x : R) (y : Q) : Eqv (⟨x, R.ofQ y⟩ : Cx) (conj ⟨x, R.ofQ (-y)⟩) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const y) (e2 := .neg (.const (-y))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring⟩

theorem leftW_eqv (s : R) : Eqv (⟨R.ofQ (-invSucc 3), s⟩ : Cx) (hf + -rE (-s)) :=
  ⟨RE.eqv [] (e1 := .const (-invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3 + invSucc 1))))
      fun v => by simp only [RE.ev]; decide,
   RE.eqv [s] (e1 := .var 0) (e2 := .add (.const 0) (.neg (.neg (.var 0)))) fun v => by qrc⟩

/-- **`|ξ| ≥ 1/(cWk G + 1)` on the four sides of the Weil rectangle.** -/
theorem windW_low {k Kg : Nat} (G : WSide k Kg) : BdLowF (rWk G) Xi (cWk G) := fun t =>
  have hre1 : R.Le (R.ofQ (-invSucc 3)) (R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t) := R.clampQ_lo _ _ _
  have hre2 : R.Le (R.clampQ (-invSucc 3) (invSucc 3 + invSucc 1) t) (R.ofQ (invSucc 3 + invSucc 1)) :=
    R.clampQ_hi (by decide) _
  have hb := G.low _ hre1 hre2
  have hr : R.Le (R.ofQ (invSucc (cXE (k + 2)))) (norm (Xi (rE (R.clampQ (-G.y) G.y t)))) := xiE_low (clampW_abs G t)
  have hl : R.Le (R.ofQ (invSucc (cXE (k + 2)))) (norm (Xi (rE (-R.clampQ (-G.y) G.y t)))) :=
    xiE_low (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (clampW_abs G t))
  ⟨R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) hb,
   R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (R.le_trans hb (R.le_of_eqv
     (R.eqv_trans (R.eqv_symm (norm_conj _)) (norm_respects (eqv_trans (cj_Xi _) (Xi_respects (eqv_symm (topW_eqv _ _)))))))),
   R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (R.le_trans hl (R.le_of_eqv
     (norm_respects (eqv_trans (eqv_symm (Xi_symm _)) (Xi_respects (eqv_symm (leftW_eqv _))))))),
   R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) hr⟩

/-- **The Weil integral with the kernel index of `Cx.box_xi`.** -/
theorem windW_eqk {k Kg : Nat} (G : WSide k Kg) {ω : Nat → Nat}
    (hU : UCS (rWk G).In (fun z => tfW z * wF Xi Xid (2 * cWk G + 2) z) ω) :
    Eqv (windW G) (rint (fun z => tfW z * wF Xi Xid (2 * cWk G + 2) z) (rWk G) hU (rWk_bd G)) := by
  have hl := windW_low G
  have pt : ∀ z, R.Le (R.ofQ (invSucc (cWk G))) (norm (Xi z)) →
      Eqv (wFh tfW Xi Xid (mWk G) z) (tfW z * wF Xi Xid (2 * cWk G + 2) z) := fun z hz =>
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

/-! ## Sums of readings -/

theorem fsum_q0 (a : Q) : Q.Le (-(mq 0 * a)) 0 := by
  have e : Q.Eqv (-(mq 0 * a)) 0 := by
    unfold Q.Eqv mq ofInt; simp only [neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  exact Q.le_of_eqv e

theorem fsum_qs (a : Q) (n : Nat) : Q.Eqv (-a + -(mq n * a)) (-(mq (n + 1) * a)) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

/-- `Re Σ_{q ∈ L} F(q) ≥ −|L|·a` from `Re F(q) ≥ −a`. -/
theorem fSum_re_lb {F : Cx → Cx} {a : Q} : ∀ L : List (Q × Q), (∀ q ∈ L, R.Le (R.ofQ (-a)) (F (ctr q.1 q.2)).re) →
    R.Le (R.ofQ (-(mq L.length * a))) (fSum F L).re
  | [], _ => R.ofQ_le (fsum_q0 a)
  | q :: L, h => by
    have ih := fSum_re_lb L (fun q' hq' => h q' (List.Mem.tail _ hq'))
    have hq := h q (List.Mem.head _)
    show R.Le _ ((F (ctr q.1 q.2)).re + (fSum F L).re)
    exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm (fsum_qs a L.length)))
      (R.eqv_symm R.ofQ_add))) (R.add_le_add hq ih)

/-! ## A reading under RH -/

/-- A point within `1/(E+1)` of a reading far from the line is itself off the line. -/
theorem far_line {z : Cx} {qx : Q} {D E : Nat} (hz : R.Le (R.abs (z.re + -R.ofQ qx)) (R.ofQ (invSucc E)))
    (hE : 2 * D + 1 ≤ E) (hq : Q.Lt (invSucc D) (Q.abs (qx + -invSucc 3))) :
    R.Le (R.ofQ (invSucc (2 * D + 1))) (R.abs (z.re + -R.ofQ (invSucc 3))) := by
  have e : R.Eqv (R.ofQ (qx + -invSucc 3)) ((z.re + -R.ofQ (invSucc 3)) + -(z.re + -R.ofQ qx)) :=
    RE.eqv [z.re] (e1 := .const (qx + -invSucc 3))
      (e2 := .add (.add (.var 0) (.neg (.const (invSucc 3)))) (.neg (.add (.var 0) (.neg (.const qx))))) fun v => by qrc
  have h1 : R.Le (R.ofQ (Q.abs (qx + -invSucc 3))) (R.abs (z.re + -R.ofQ (invSucc 3)) + R.ofQ (invSucc E)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv _))) (R.le_trans (R.le_of_eqv (R.abs_respects e))
      (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) hz))))
  have h2 : R.Le (R.ofQ (invSucc (2 * D + 1)) + R.ofQ (invSucc (2 * D + 1)))
      (R.abs (z.re + -R.ofQ (invSucc 3)) + R.ofQ (invSucc (2 * D + 1))) := by
    refine R.le_trans (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv (invSucc_double D)))) ?_
    exact R.le_trans (R.ofQ_le (Q.le_of_lt hq)) (R.le_trans h1 (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_anti hE))))
  exact R.le_of_add_le_add_r h2

theorem near_line {qx qy : Q} {D : Nat} (h : Q.Le (Q.abs (qx + -invSucc 3)) (invSucc D)) :
    R.Le (R.abs ((ctr qx qy).re + -R.ofQ (invSucc 3))) (R.ofQ (invSucc D)) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [] (e1 := .add (.const qx) (.neg (.const (invSucc 3))))
    (e2 := .const (qx + -invSucc 3)) fun _ => Q.eqv_refl _))) (R.abs_ofQ_le h)

/-- **Under RH a reading near a small value of `ξ` has `Re tfW ≥ −1/(k+1)`**: the reading `q` (with `‖q‖ ≤ S`) is
  within `1/(E+1)` of `z`, `|ξ(z)| ≤ 1/(A+1)`, `1/(A+1) < 1/(c+1)` for the RH bound `c` at distance `1/(2D+1+1)`
  from the line on `‖w‖ ≤ S + 1`, `D = ωT (S+1) k`. -/
theorem rh_read_pos {S k E A c : Nat} (hc : ∀ w : Cx, R.Le (norm w) (R.ofQ (mq (S + 1))) →
      R.Le (R.ofQ (invSucc (2 * ωT (S + 1) k + 1))) (R.abs (w.re + -R.ofQ (invSucc 3))) →
      R.Le (R.ofQ (invSucc c)) (norm (Xi w)))
    (hAc : Q.Lt (invSucc A) (invSucc c)) (hE : 2 * ωT (S + 1) k + 1 ≤ E) {q : Q × Q}
    (hq : R.Le (norm (ctr q.1 q.2)) (R.ofQ (mq S))) {z : Cx} (hz : R.Le (norm (Xi z)) (R.ofQ (invSucc A)))
    (hzq : R.Le (norm (z + -ctr q.1 q.2)) (R.ofQ (invSucc E))) :
    R.Le (R.ofQ (-invSucc k)) (tfW (ctr q.1 q.2)).re :=
  match (inferInstance : Decidable (Q.Le (Q.abs (q.1 + -invSucc 3)) (invSucc (ωT (S + 1) k)))) with
  | isTrue h => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-invSucc k)) (e2 := .neg (.const (invSucc k)))
      fun _ => Q.eqv_refl _)) (tfW_near hq (near_line h))
  | isFalse h => by
    have hzr : R.Le (R.abs (z.re + -R.ofQ q.1)) (R.ofQ (invSucc E)) := R.le_trans (abs_re_le (z + -ctr q.1 q.2)) hzq
    have hfar := far_line (z := z) (qx := q.1) (D := ωT (S + 1) k) (E := E) hzr hE (Q.lt_of_not_le h)
    have hzS : R.Le (norm z) (R.ofQ (mq (S + 1))) :=
      R.le_trans (norm_split_le z (ctr q.1 q.2)) (R.le_trans (R.add_le_add hq (R.le_trans hzq
        (R.ofQ_le (Q.le_trans (invSucc_le_one E) (by unfold Q.Le mq ofInt; decide))))) (R.le_of_eqv
          (R.eqv_trans R.ofQ_add (R.ofQ_eqv (mq_addQ S 1)))))
    exact absurd (Q.lt_of_lt_of_le hAc (R.ofQ_le_reflect (R.le_trans (hc z hzS hfar) hz))) (Q.lt_irrefl _)

/-! ## The imaginary part of `2πi X` -/

theorem im_c2pi_eqv (X : Cx) : R.Eqv (c2pi * X).im (R.ofQ 2 * R.pi * X.re) :=
  RE.eqv [X.im, R.ofQ 2 * R.pi * X.re] (e1 := .add (.mul (.const 0) (.var 0)) (.var 1)) (e2 := .var 1) fun v => by qrc

/-- `Im(2πi X) ≥ −8a` when `Re X ≥ −a`, `a ≥ 0`. -/
theorem im_c2pi_lb {X : Cx} {a : Q} (ha : Q.Le 0 a) (h : R.Le (R.ofQ (-a)) X.re) :
    R.Le (R.ofQ (-(mq 8 * a))) (c2pi * X).im := by
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (im_c2pi_eqv X)))
  -- `2π·Re X ≥ 2π·(−a) ≥ 8·(−a)`
  have hpi0 : R.Le (R.ofQ 0) (R.ofQ 2 * R.pi) := R.mul_nonneg (R.ofQ_le (by decide)) (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi)
  have hpi8 : R.Le (R.ofQ 2 * R.pi) (R.ofQ (mq 8)) :=
    R.le_trans (R.mul_le_mul_ofQ (by decide) R.pi_le_four) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 2) (.const 4))
      (e2 := .const (mq 8)) fun v => by simp only [RE.ev]; decide))
  have h1 := R.mul_le_mul_left' hpi0 h
  have h2 : R.Le ((R.ofQ 2 * R.pi) * R.ofQ a) (R.ofQ (mq 8) * R.ofQ a) := R.mul_le_mul_nonneg hpi8 (R.ofQ_le ha)
  refine R.le_trans ?_ h1
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq 8 * a))) (e2 := .neg (.mul (.const (mq 8)) (.const a)))
    fun _ => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ 2 * R.pi] (e1 := .neg (.mul (.var 0) (.const a))) (e2 := .mul (.var 0) (.const (-a))) fun v => by qrc

end Cx

end TDLean.Constructive
