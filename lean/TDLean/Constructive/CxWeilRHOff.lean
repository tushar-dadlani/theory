/-
  TDLean.Constructive.CxWeilRHOff -- **W874: the test weight near the critical line, and `|ξ|` off the line under RH**
  (move 7, stage 4, route M, steps 1–2).

  * **`Cx.tfW_near`**: if `|Re r − 1/4|` is small (below `1/(ωT S k + 1)`) and `‖r‖ ≤ S`, then `Re tfW(r) ≥ −1/(k+1)`
    (`tfW(1/4 + iy) = h(2y) ≥ 0`, `Cx.tfW_line_nonneg`, and the uniform continuity of the entire `tfW`).
  * **`Cx.rh_xi_off`**: under RH, for every radius `S` and margin `1/(d+1)` there is `c` with `|ξ(w)| ≥ 1/(c+1)` for
    `‖w‖ ≤ S`, `−1/4 ≤ Re w ≤ 3/4`, `|Re w − 1/4| ≥ 1/(d+1)`. Right of the line: near `w = 1/2` from `ξ(1/2) = 1/2`
    and continuity, elsewhere from the factorisation (`Cx.xi_lowN`) and the uniform form of RH (`Cx.rh_rhU`) for
    `ζ₁ = (s − 1)ζ` at `s = 2w`; left of the line by `ξ(1/2 − w) = ξ(w)`.

  Nothing here is progress on RH (the second item assumes it).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilLandau
import TDLean.Constructive.CxRHUniform
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The weight near the line -/

/-- The modulus of `tfW` on `‖w‖ ≤ S`. -/
abbrev ωT (S k : Nat) : Nat := tfWEnt.ω S 0 + (tfWEnt.B' S + 1) * (k + 1)

theorem line_pt (y : R) : Eqv (⟨R.ofQ (invSucc 3), y⟩ : Cx) ⟨R.ofQ (invSucc 3), R.ofQ (invSucc 1) * (R.ofQ (mq 2) * y)⟩ :=
  ⟨R.eqv_refl _, RE.eqv [y] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) fun v => by qrc⟩

/-- **`Re tfW ≥ −1/(k+1)` near the critical line.** -/
theorem tfW_near {S k : Nat} {r : Cx} (hr : R.Le (norm r) (R.ofQ (mq S)))
    (hδ : R.Le (R.abs (r.re + -R.ofQ (invSucc 3))) (R.ofQ (invSucc (ωT (S + 1) k)))) :
    R.Le (-R.ofQ (invSucc k)) (tfW r).re := by
  have hp : Ball (S + 1) (⟨R.ofQ (invSucc 3), r.im⟩ : Cx) := by
    show R.Le (R.abs (R.ofQ (invSucc 3)) + R.abs r.im) _
    refine R.le_trans (R.add_le_add (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 3)) (mq 1)))
      (R.le_trans (abs_im_le r) hr)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const (mq 1)) (.const (mq S))) (e2 := .const (mq (S + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring
  have hr1 : Ball (S + 1) r := R.le_trans hr (mq_cast_le (Nat.le_succ S))
  have hd : R.Le (norm (r + -(⟨R.ofQ (invSucc 3), r.im⟩ : Cx))) (R.ofQ (invSucc (ωT (S + 1) k))) := by
    show R.Le (R.abs (r.re + -R.ofQ (invSucc 3)) + R.abs (r.im + -r.im)) _
    refine R.le_trans (R.add_le_add hδ (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [r.im]
      (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrc)) (R.abs_of_nonneg (R.le_refl _)))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (ωT (S + 1) k))) (.const 0))
        (e2 := .const (invSucc (ωT (S + 1) k))) fun v => by qrc))
  have hu := deriv_ucF (fun e ha => Ball_respects (S + 1) e ha) (tfWEnt.der (S + 1)) (fun z hz => tfWEnt.bF' (S + 1) z hz)
    (fun e => tfWEnt.eF e) k r _ hr1 hp hd
  have h0 : R.Le (R.ofQ 0) (tfW ⟨R.ofQ (invSucc 3), r.im⟩).re :=
    R.le_trans (tfW_line_nonneg _) (R.le_of_eqv (tfWEnt.eF (eqv_symm (line_pt r.im))).1)
  have hre := R.le_trans (abs_re_le _) hu
  have hre' : R.Le (-((tfW r).re + -(tfW ⟨R.ofQ (invSucc 3), r.im⟩).re)) (R.ofQ (invSucc k)) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) hre
  refine R.le_trans (R.neg_le_neg hre') (R.le_trans (R.le_of_eqv (RE.eqv [(tfW r).re, (tfW ⟨R.ofQ (invSucc 3), r.im⟩).re]
    (e1 := .neg (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h0)) (R.le_of_eqv (RE.eqv [(tfW r).re]
      (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc))))

/-! ## `|ξ|` off the critical line under RH -/

/-- `ξ(1/2) = 1/2` (a copy of `Cx.Xi_half`). -/
theorem Xi_halfW : Eqv (Xi hf) hf :=
  eqv_trans (Xi_respects (show Eqv hf (hf + -ofR (R.ofQ 0)) from ⟨RE.eqv [] (e1 := .const (invSucc 1))
      (e2 := .add (.const (invSucc 1)) (.neg (.const 0))) fun _ => by simp only [RE.ev]; decide,
    RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun _ => by simp only [RE.ev]; decide⟩))
    (eqv_trans (Xi_symm _) Xi_zero)

theorem norm_hf_eq : R.Eqv (norm hf) (R.ofQ (invSucc 1)) :=
  RE.eqv [] (e1 := .add (.abs (.const (invSucc 1))) (.abs (.const 0))) (e2 := .const (invSucc 1)) fun _ => by
    simp only [RE.ev]; decide

/-- The radius around `w = 1/2` where `|ξ| ≥ 1/4` by continuity. -/
abbrev ωh (S : Nat) : Nat := (Xi_hasDeriv (S + 1)).1 0 + (XB' (S + 1) + 1) * (3 + 1)

theorem xi_near_hf {S : Nat} {w : Cx} (hn : R.Le (norm w) (R.ofQ (mq S)))
    (h : R.Le (norm (w + -hf)) (R.ofQ (invSucc (ωh S)))) : R.Le (R.ofQ (invSucc 3)) (norm (Xi w)) := by
  have hw1 : Ball (S + 1) w := R.le_trans hn (mq_cast_le (Nat.le_succ S))
  have hh1 : Ball (S + 1) hf := R.le_trans norm_hf_le (mq_cast_le (Nat.le_add_left 1 S))
  have hu := Xi_ucs (S + 1) 3 w hf hw1 hh1 h
  have t : R.Le (norm (Xi hf)) (norm (Xi w) + norm (Xi hf + -Xi w)) :=
    R.le_trans (R.le_of_eqv (norm_respects (CE.eqv [Xi hf, Xi w] (e1 := .var 0)
      (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering)))) (norm_add_le _ _)
  have t2 := R.le_trans t (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) hu))
  have t3 : R.Le (R.ofQ (invSucc 1)) (norm (Xi w) + R.ofQ (invSucc 3)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects Xi_halfW) norm_hf_eq))) t2
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3))))
    fun _ => by simp only [RE.ev]; decide)) (R.le_trans (R.add_le_add t3 (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [norm (Xi w)] (e1 := .add (.add (.var 0) (.const (invSucc 3))) (.neg (.const (invSucc 3)))) (e2 := .var 0)
    fun _ => by qrc

/-- `|ξ|` from a lower bound for `ζ₁(2w)` on `FD`. -/
theorem xi_far_bd {S kk k : Nat} {w : Cx} (hw : FD 3 S kk w)
    (z1 : R.Le (R.ofQ (invSucc k)) (norm (zeta1 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2))) :
    R.Le (R.ofQ (invSucc (cmW 15 (cmW 3 (cmW kk (cmW (2 * eB (S * cxM (ofR R.lpi))) (cmW (GLA S) ((k + 1) * (S + S + 1)))))))))
      (norm (Xi w)) := by
  have hζ : R.Le (R.ofQ (invSucc ((k + 1) * (S + S + 1))))
      (norm (zetaC 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨kk, (FD_cdom hw).2⟩)) :=
    (apart_div (B := S + S + 1) (bd_add (FD_cdom hw).1.2 (bd_neg one_bd1))
      ((⟨k, z1⟩ : Apart0 (zeta1 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2)).congr
        (eqv_symm (zeta1_eq (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨kk, (FD_cdom hw).2⟩)))).bound
  have hE := exp_neg_low (bd_mul hw.2.1 (norm_le_cxM (ofR R.lpi)))
  exact R.le_trans (R.ofQ_le (wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _)
    (wcm_le (Q.le_refl _) (Q.le_refl _))))))) (xi_lowN hw hζ hE)

/-- **Under the uniform RH, `|ξ| ≥ 1/(c+1)` right of the line**: `‖w‖ ≤ S`, `1/4 + 1/(d+1) ≤ Re w ≤ 3/4`. -/
theorem rh_xi_right (hU : RiemannHypothesisU) (S d : Nat) : ∃ c : Nat, ∀ w : Cx, R.Le (norm w) (R.ofQ (mq S)) →
    R.Le (R.ofQ (invSucc 3) + R.ofQ (invSucc d)) w.re → R.Le (R.ofQ (invSucc c)) (norm (Xi w)) := by
  obtain ⟨k, hk⟩ := hU d (S + S) 1
  refine ⟨cmW 15 (cmW 3 (cmW (ωh S) (cmW (2 * eB (S * cxM (ofR R.lpi))) (cmW (GLA S) ((k + 1) * (S + S + 1)))))) + 3,
    fun w hn h1 => ?_⟩
  have h14 : R.Le (R.ofQ (invSucc 3)) w.re := R.le_trans (ws_le_add _ (invSucc_nonneg d)) (R.le_trans
    (R.le_of_eqv (R.ofQ_add)) h1) |> fun h => R.le_trans (R.le_of_eqv (R.eqv_refl _)) h
  refine R.le_cases (norm (w + -hf) + -R.ofQ (invSucc (ωh S))) (fun hl => ?_) (fun hg => ?_)
  · exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (xi_near_hf hn (le_of_sub_le0 hl))
  · have hw : FD 3 S (ωh S) w := ⟨h14, hn, ge_of_sub_ge0 hg⟩
    have hc := FD_cdom hw
    have hre : R.Le (R.ofQ (invSucc 1)) (w + w).re :=
      R.le_trans (re2_of h14) (R.le_refl _)
    have hm : R.Le (R.ofQ (invSucc d)) (R.abs ((w + w).re + -R.ofQ (invSucc 1))) := by
      refine R.le_trans ?_ (R.le_abs_self' _)
      have e : R.Eqv ((w + w).re + -R.ofQ (invSucc 1)) ((w.re + -(R.ofQ (invSucc 3) + R.ofQ (invSucc d))) +
          (w.re + -(R.ofQ (invSucc 3) + R.ofQ (invSucc d))) + R.ofQ (invSucc d) + R.ofQ (invSucc d)) :=
        RE.eqv [w.re, R.ofQ (invSucc d)] (e1 := .add (.add (.var 0) (.var 0)) (.neg (.const (invSucc 1))))
          (e2 := .add (.add (.add (.add (.var 0) (.neg (.add (.const (invSucc 3)) (.var 1))))
            (.add (.var 0) (.neg (.add (.const (invSucc 3)) (.var 1))))) (.var 1)) (.var 1)) fun v => by qrc
      have p := R.sub_nonneg h1
      refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc d)] (e1 := .var 0)
        (e2 := .add (.add (.add (.const 0) (.const 0)) (.const 0)) (.var 0)) fun v => by qrc))
        (R.add_le_add (R.add_le_add (R.add_le_add p p) (R.ofQ_le (invSucc_nonneg d))) (R.le_refl _))
    have z1 := hk 3 (S + S) (w + w) hc.1.1 hc.1.2 hc.1.2 (R.le_trans (R.ofQ_le (by decide)) hre) hm
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (xi_far_bd hw z1)

theorem refl_re_ge {w : Cx} {d : Nat} (h : R.Le (R.ofQ (invSucc d)) (-(w.re + -R.ofQ (invSucc 3)))) :
    R.Le (R.ofQ (invSucc 3) + R.ofQ (invSucc d)) (hf + -w).re :=
  R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv (RE.eqv [w.re]
    (e1 := .add (.const (invSucc 3)) (.neg (.add (.var 0) (.neg (.const (invSucc 3))))))
    (e2 := .add (.const (invSucc 1)) (.neg (.var 0))) fun _ => by qrc))

theorem right_re_ge {w : Cx} {d : Nat} (h : R.Le (R.ofQ (invSucc d)) (w.re + -R.ofQ (invSucc 3))) :
    R.Le (R.ofQ (invSucc 3) + R.ofQ (invSucc d)) w.re :=
  R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv (RE.eqv [w.re]
    (e1 := .add (.const (invSucc 3)) (.add (.var 0) (.neg (.const (invSucc 3))))) (e2 := .var 0) fun _ => by qrc))

/-- **Under RH, `|ξ| ≥ 1/(c+1)` off the critical line**: for `‖w‖ ≤ S` and `|Re w − 1/4| ≥ 1/(d+1)`. -/
theorem rh_xi_off (hRH : RiemannHypothesis) (S d : Nat) : ∃ c : Nat, ∀ w : Cx, R.Le (norm w) (R.ofQ (mq S)) →
    R.Le (R.ofQ (invSucc d)) (R.abs (w.re + -R.ofQ (invSucc 3))) → R.Le (R.ofQ (invSucc c)) (norm (Xi w)) := by
  obtain ⟨c, hc⟩ := rh_xi_right (rh_rhU hRH) (S + 1) d
  refine ⟨c, fun w hn hd => R.le_cases (w.re + -R.ofQ (invSucc 3)) (fun hl => ?_) (fun hg => ?_)⟩
  · have hneg : R.Le (R.ofQ (invSucc d)) (-(w.re + -R.ofQ (invSucc 3))) :=
      R.le_trans hd (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_neg_eqv _)) (R.abs_of_nonneg (by
        have := R.neg_le_neg hl
        exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => by
          simp only [RE.ev]; decide)) this))))
    have hv : R.Le (norm (hf + -w)) (R.ofQ (mq (S + 1))) :=
      R.le_trans (bd_add norm_hf_le (bd_neg hn)) (mq_cast_le (by omega))
    exact R.le_of_le_of_eqv (hc _ hv (refl_re_ge hneg)) (norm_respects (Xi_symm w))
  · have hpos : R.Le (R.ofQ (invSucc d)) (w.re + -R.ofQ (invSucc 3)) :=
      R.le_trans hd (R.le_of_eqv (R.abs_of_nonneg hg))
    exact hc w (R.le_trans hn (mq_cast_le (Nat.le_succ S))) (right_re_ge hpos)

end Cx

end TDLean.Constructive
