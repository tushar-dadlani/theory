/-
  TDLean.Constructive.CxLiPiece -- **W1060: under RH, the damped Li contour integral over one piece has
  `Im ≥ −ε`** (move 14, L4).

  * **`Cx.li_read`**: at a point `q` with `|Re q − 1/4| ≤ δ` (`δ` from `Cx.lr_read` and the modulus of continuity of
    `φ_C`), `Re (W_n(q)·φ_C(q)) ≥ −(1/(k₁+1) + B_W/(k₂+1))`: `φ_C(1/4 + i Im q) = e^{−ct²} ∈ [0, 1]` is real
    (`Cx.dpPhi_line`), `Re W_n ≥ −1/(k₁+1)` there (`Cx.lr_read`), and `φ_C(q)` is within `1/(k₂+1)` of it;
  * **`Cx.li_piece_rh`**: under RH, for every rectangle `r` avoiding the clamp square around `w = 1/2`, with
    `|ξ| ≥ 1/(k_g+1)` on `∂r`, and every `N`,
    `Im ∮_{∂r} W_n·φ_C·ξ′/ξ ≥ −1/(N+1)` — the pattern of `Cx.rh_windW_small` (W879): the readings of `Cx.box_xi`
    sit near the critical line (`Cx.rh_xi_off`), where the weight is almost nonnegative, and there are at most
    `16·W₁·M + 1` of them (`Cx.count_le`).

  This is a consequence of RH, used towards `RH ⇒ λ_n ≥ 0`; RH is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiWt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## One reading -/

theorem lp_re_alg (W d : Cx) (p : R) : R.Eqv (W * (ofR p + d)).re (p * W.re + (W * d).re) :=
  RE.eqv [W.re, W.im, p, d.re, d.im]
    (e1 := .add (.mul (.var 0) (.add (.var 2) (.var 3))) (.neg (.mul (.var 1) (.add (.const 0) (.var 4)))))
    (e2 := .add (.mul (.var 2) (.var 0)) (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.var 4))))) fun v => by qrc

theorem lp_split (a b : Cx) : Eqv a (b + (a + -b)) :=
  CE.eqv [a, b] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (fun v => by cering)
    (fun v => by cering)

/-- `p·x ≥ −a` from `x ≥ −a`, `0 ≤ p ≤ 1`, `0 ≤ a`. -/
theorem lp_pmul {p x : R} {a : Q} (ha : Q.Le 0 a) (hp0 : R.Le (R.ofQ 0) p) (hp1 : R.Le p (R.ofQ 1))
    (hx : R.Le (R.ofQ (-a)) x) : R.Le (R.ofQ (-a)) (p * x) := by
  have h1 : R.Le (p * R.ofQ (-a)) (p * x) := R.mul_le_mul_left' hp0 hx
  have h2 : R.Le (p * R.ofQ a) (R.ofQ a) :=
    R.le_trans (R.mul_le_mul_nonneg hp1 (R.ofQ_le ha)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const a))
      (e2 := .const a) fun v => by qrc))
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-a)) (e2 := .neg (.const a))
    fun v => by qrc)) (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv ?_))) h1
  exact RE.eqv [p] (e1 := .neg (.mul (.var 0) (.const a))) (e2 := .mul (.var 0) (.const (-a))) fun v => by qrc

theorem lp_q0_norm (q : Cx) : R.Le (norm (q + -(⟨R.ofQ (invSucc 3), q.im⟩ : Cx))) (R.abs (q.re + -R.ofQ (invSucc 3))) := by
  show R.Le (R.abs (q.re + -R.ofQ (invSucc 3)) + R.abs (q.im + -q.im)) _
  refine R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_trans (R.abs_respects
    (RE.eqv [q.im] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrc)) R.abs_zero_eqv))
      (RE.eqv [R.abs (q.re + -R.ofQ (invSucc 3))] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrc))

theorem lp_q0_ball {S : Nat} {q : Cx} (hq : Ball S q) : Ball (S + 1) (⟨R.ofQ (invSucc 3), q.im⟩ : Cx) := by
  show R.Le (R.abs (R.ofQ (invSucc 3)) + R.abs q.im) _
  refine R.le_trans (R.add_le_add (R.abs_ofQ_le (c := 1) (by decide)) (R.le_trans (abs_im_le q) hq)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.const 1) (.const (mq S))) (e2 := .const (mq (S + 1))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- `Re X ≥ −c` from `‖X‖ ≤ c`. -/
theorem lp_re_lb {X : Cx} {c : Q} (h : R.Le (norm X) (R.ofQ c)) : R.Le (R.ofQ (-c)) X.re :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-c)) (e2 := .neg (.const c)) fun v => by qrc))
    (R.le_trans (R.neg_le_neg h) (R.le_trans (R.neg_le_neg (abs_re_le X)) (R.le_trans (R.neg_le_neg (R.neg_le_abs X.re))
      (R.le_of_eqv (RE.eqv [X.re] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrc)))))

/-- **A reading of the damped Li weight near the critical line.** -/
theorem li_read {n k1 k2 E0 C S BW : Nat} (hE0 : 7 ≤ E0) {q : Cx} (hq : Ball S q)
    (hfar : R.Le (R.ofQ (invSucc 7)) (R.abs (q.re + -R.ofQ (invSucc 1))))
    (h1 : R.Le (R.abs (q.re + -R.ofQ (invSucc 3))) (R.ofQ (invSucc (128 * n * (k1 + 1)))))
    (h2 : R.Le (R.abs (q.re + -R.ofQ (invSucc 3))) (R.ofQ (invSucc ((dpEnt C).ωu (S + 1) k2))))
    (hW : R.Le (norm (lbW n E0 q)) (R.ofQ (mq BW))) :
    R.Le (R.ofQ (-(invSucc k1 + mq BW * invSucc k2))) (lbW n E0 q * dpPhi C q).re := by
  have hS : Ball (S + 1) q := R.le_trans hq (mq_cast_le (Nat.le_succ S))
  have hd : R.Le (norm (dpPhi C q + -dpPhi C ⟨R.ofQ (invSucc 3), q.im⟩)) (R.ofQ (invSucc k2)) :=
    (dpEnt C).uc (S + 1) k2 q _ hS (lp_q0_ball hq) (R.le_trans (lp_q0_norm q) h2)
  have e : Eqv (dpPhi C q) (ofR (dpLine C q.im) + (dpPhi C q + -dpPhi C ⟨R.ofQ (invSucc 3), q.im⟩)) :=
    eqv_trans (lp_split _ (dpPhi C ⟨R.ofQ (invSucc 3), q.im⟩)) (add_respects (dpPhi_line C q.im) (eqv_refl _))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans (mul_respects (eqv_refl _) e).1 (lp_re_alg _ _ _))))
  have hr := lp_pmul (invSucc_nonneg k1) (dpline_nonneg C q.im) (dpline_le1 C q.im) (lr_read n k1 E0 hE0 q hfar h1)
  have hWd : R.Le (R.ofQ (-(mq BW * invSucc k2)))
      (lbW n E0 q * (dpPhi C q + -dpPhi C ⟨R.ofQ (invSucc 3), q.im⟩)).re :=
    lp_re_lb (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hW hd (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))))
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add hr hWd)
  exact RE.eqv [] (e1 := .const (-(invSucc k1 + mq BW * invSucc k2)))
    (e2 := .add (.const (-invSucc k1)) (.const (-(mq BW * invSucc k2)))) fun v => by qrc

/-! ## One piece of the contour -/

/-- `|Re q − 1/2| ≥ 1/8` from `|Re q − 1/4| ≤ 1/(D+1)`, `8 ≤ D`. -/
theorem lp_far8 {x : R} {D : Nat} (hD : 8 ≤ D) (h : R.Le (R.abs (x + -R.ofQ (invSucc 3))) (R.ofQ (invSucc D))) :
    R.Le (R.ofQ (invSucc 7)) (R.abs (x + -R.ofQ (invSucc 1))) := by
  have h1 : R.Le (R.ofQ (invSucc 3) + -R.ofQ (invSucc D)) (R.ofQ (invSucc 3) + -(x + -R.ofQ (invSucc 3))) :=
    R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_abs_self' _) h))
  have h2 : Q.Le (invSucc 7) (invSucc 3 + -invSucc D) := by
    have h' : ((8 : Nat) : Int) ≤ ((D : Nat) : Int) := Int.ofNat_le.2 hD
    unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast at h' ⊢; omega
  refine R.le_trans (R.le_trans (R.ofQ_le h2) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) h1))
    (R.le_trans (R.le_of_eqv ?_) (R.neg_le_abs _))
  exact RE.eqv [x] (e1 := .add (.const (invSucc 3)) (.neg (.add (.var 0) (.neg (.const (invSucc 3))))))
    (e2 := .neg (.add (.var 0) (.neg (.const (invSucc 1))))) fun v => by qrc

/-- The bound of `W_n` on a rectangle avoiding the clamp square. -/
abbrev lpBW (m E0 M : Nat) : Nat := 1 + (1 + 1 * rxBK E0 (roBB M 1)) ^ (m + 1)

theorem lp_W_bd {r : Rct} {M : Nat} (hM : r.Bd M) (m E0 : Nat) {z : Cx} (hz : r.In z) :
    R.Le (norm (lbW (m + 1) E0 z)) (R.ofQ (mq (lpBW m E0 M))) :=
  R.le_of_eqv_of_le (norm_respects (lr_W (m + 1) E0 z)) (bd_add one_bd1 (bd_neg (pow_DB (lw_Ib hM hz) (m + 1))))

/-- The closeness to the line used by the readings. -/
abbrev lpDD (m K BW C M : Nat) : Nat :=
  128 * (m + 1) * (2 * K + 1 + 1) + (dpEnt C).ωu (2 * M + 1) (BW * (2 * K + 1 + 1)) + 8

theorem lp_q (K BW : Nat) : Q.Le (invSucc (2 * K + 1) + mq BW * invSucc (BW * (2 * K + 1 + 1))) (invSucc K) :=
  halves_le (a := 2 * K + 1) (Nat.le_refl _) (Q.le_refl _) (qmi_le (Nat.le_succ _))

/-- **A reading of a piece under RH**: `Re (W_n φ_C)(q) ≥ −1/(K+1)`. -/
theorem lp_read {r : Rct} {M : Nat} (hM : r.Bd M) {E0 : Nat} (hE0 : 7 ≤ E0) (m C K : Nat) {c A E : Nat}
    (hc : ∀ w : Cx, R.Le (norm w) (R.ofQ (mq (2 * M + 1))) →
      R.Le (R.ofQ (invSucc (2 * lpDD m K (lpBW m E0 M) C M + 1))) (R.abs (w.re + -R.ofQ (invSucc 3))) →
      R.Le (R.ofQ (invSucc c)) (norm (Xi w)))
    (hAc : Q.Lt (invSucc A) (invSucc c)) (hE : 2 * lpDD m K (lpBW m E0 M) C M + 1 ≤ E) {q : Q × Q}
    (hin : r.In (ctr q.1 q.2)) {z : Cx} (hz : R.Le (norm (Xi z)) (R.ofQ (invSucc A)))
    (hzq : R.Le (norm (z + -ctr q.1 q.2)) (R.ofQ (invSucc E))) :
    R.Le (R.ofQ (-invSucc K)) (lwG (m + 1) E0 C (ctr q.1 q.2)).re :=
  match (inferInstance : Decidable (Q.Le (Q.abs (q.1 + -invSucc 3)) (invSucc (lpDD m K (lpBW m E0 M) C M)))) with
  | isTrue h => by
    have hn := near_line (qy := q.2) h
    have h1 : R.Le (R.abs ((ctr q.1 q.2).re + -R.ofQ (invSucc 3))) (R.ofQ (invSucc (128 * (m + 1) * (2 * K + 1 + 1)))) :=
      R.le_trans hn (R.ofQ_le (invSucc_anti (by unfold lpDD; omega)))
    have h2 : R.Le (R.abs ((ctr q.1 q.2).re + -R.ofQ (invSucc 3)))
        (R.ofQ (invSucc ((dpEnt C).ωu (2 * M + 1) (lpBW m E0 M * (2 * K + 1 + 1))))) :=
      R.le_trans hn (R.ofQ_le (invSucc_anti (by unfold lpDD; omega)))
    have hrd := li_read (k1 := 2 * K + 1) hE0 (ball_rin hM hin) (lp_far8 (by unfold lpDD; omega) hn) h1 h2
      (lp_W_bd hM m E0 hin)
    exact R.le_trans (R.ofQ_le (Q.neg_le_neg' (lp_q K (lpBW m E0 M)))) (R.le_trans hrd
      (R.le_of_eqv (eqv_symm (lw_eqv (m + 1) E0 C _)).1))
  | isFalse h => by
    have hzr : R.Le (R.abs (z.re + -R.ofQ q.1)) (R.ofQ (invSucc E)) := R.le_trans (abs_re_le (z + -ctr q.1 q.2)) hzq
    have hfr := far_line (z := z) (qx := q.1) (D := lpDD m K (lpBW m E0 M) C M) (E := E) hzr hE (Q.lt_of_not_le h)
    have hzS : R.Le (norm z) (R.ofQ (mq (2 * M + 1))) :=
      R.le_trans (norm_split_le z (ctr q.1 q.2)) (R.le_trans (R.add_le_add (ball_rin hM hin) (R.le_trans hzq
        (R.ofQ_le (Q.le_trans (invSucc_le_one E) (by unfold Q.Le mq ofInt; decide))))) (R.le_of_eqv
          (R.eqv_trans R.ofQ_add (R.ofQ_eqv (mq_addQ (2 * M) 1)))))
    exact absurd (Q.lt_of_lt_of_le hAc (R.ofQ_le_reflect (R.le_trans (hc z hzS hfr) hz))) (Q.lt_irrefl _)

/-- The number of readings allowed by the weight-one formula. -/
abbrev lpLc (r : Rct) {M : Nat} (hM : r.Bd M) (kg : Nat) : Nat :=
  4 * ((xiHolo hM).B' * (2 * (xiHolo hM).B * ((2 * kg + 2) * (2 * kg + 2)))) * (4 * M) + 1

/-- **Under RH, `Im ∮_{∂r} W_n·φ_C·ξ′/ξ ≥ −1/(N+1)` on every piece** avoiding the clamp square around `1/2`
  with `|ξ| ≥ 1/(k_g+1)` on `∂r`. -/
theorem li_piece_rh (hRH : RiemannHypothesis) {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {kg : Nat}
    (hlow : BdLowF r Xi kg) {E0 : Nat} (hE0 : 7 ≤ E0) (hfar : ∀ z, r.In z → Far (invSucc 1) 0 E0 z)
    (m C N : Nat) {ω : Nat → Nat}
    (hU : UCS r.In (fun z => lbW (m + 1) E0 z * dpPhi C z * wF Xi Xid (2 * kg + 2) z) ω) :
    R.Le (-(R.ofQ (invSucc N))) (rint (fun z => lbW (m + 1) E0 z * dpPhi C z * wF Xi Xid (2 * kg + 2) z) r hU hM).im := by
  obtain ⟨H⟩ := lw_holo hM hfar m C
  have hW1 : ∀ z, r.In z → R.Le (norm (wF Xi Xid (2 * kg + 2) z))
      (R.ofQ (mq ((xiHolo hM).B' * (2 * (xiHolo hM).B * ((2 * kg + 2) * (2 * kg + 2)))))) :=
    fun z hz => wF_bd_r (xiHolo hM) _ hz
  obtain ⟨c, hc⟩ := rh_xi_off hRH (2 * M + 1) (2 * lpDD m (kkW (lpLc r hM kg) N) (lpBW m E0 M) C M + 1)
  have hE := EWr_ge H.B M N (2 * lpDD m (kkW (lpLc r hM kg) N) (lpBW m E0 M) C M + 1)
  obtain ⟨L, hL1, hL2⟩ := box_xi hM hM1 hlow (EWr H.B M N (2 * lpDD m (kkW (lpLc r hM kg) N) (lpBW m E0 M) C M + 1))
    (c + 1)
  obtain ⟨ω1, U1⟩ := ucs_FwF (holoOne r) (fun z hz => hz) (xiHolo hM) (2 * kg + 2)
  obtain ⟨ω2, U2⟩ := ucs_FwF H (fun z hz => hz) (xiHolo hM) (2 * kg + 2)
  have hcnt := R.le_trans (hL2 (holoOne r) (fun z hz => hz) U1)
    (R.le_trans (err_le hM (B := 1) hE.2.1) (R.ofQ_le (invSucc_le_one _)))
  have hlen := count_le hM hW1 L U1 hcnt
  have htf := R.le_trans (hL2 H (fun z hz => hz) U2) (err_le hM hE.1)
  have hre : ∀ q ∈ L, R.Le (R.ofQ (-invSucc (kkW (lpLc r hM kg) N))) (lwG (m + 1) E0 C (ctr q.1 q.2)).re :=
    fun q hq => match hL1 q hq with
    | ⟨hin, z, hz, hzq⟩ => lp_read hM hE0 m C _ hc (inv_succ_lt c) hE.2.2 hin hz hzq
  have hsum := fSum_re_lb L hre
  have him := im_c2pi_lb (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) hsum
  have him2 := R.le_trans (R.ofQ_le (Q.neg_le_neg' (kkW_q N hlen))) him
  have ec : Eqv (rint (fun z => lbW (m + 1) E0 z * dpPhi C z * wF Xi Xid (2 * kg + 2) z) r hU hM)
      (rint (fun z => lwG (m + 1) E0 C z * wF Xi Xid (2 * kg + 2) z) r U2 hM) :=
    rint_congr hU U2 hM hM fun z _ => mul_respects (eqv_symm (lw_eqv (m + 1) E0 C z)) (eqv_refl _)
  have hn1 : R.Le (norm (rint (fun z => lbW (m + 1) E0 z * dpPhi C z * wF Xi Xid (2 * kg + 2) z) r hU hM +
      -(c2pi * fSum (lwG (m + 1) E0 C) L))) (R.ofQ (invSucc (2 * N + 1))) :=
    R.le_of_eqv_of_le (norm_respects (add_respects ec (eqv_refl _))) htf
  exact R.le_trans (R.le_of_eqv (neg_half_eqv N)) (R.le_trans (R.add_le_add him2 (R.neg_le_neg hn1))
    (im_ge_sub _ _))

end Cx

end TDLean.Constructive
