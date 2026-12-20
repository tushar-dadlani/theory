/-
  TDLean.Constructive.CxZCertComp -- **completeness of the zero certificates: `ZCut` is Σ⁰₁**
  (follow-up 6e (d), stages 4–5; W814).

  * **`Cx.zcert_complete`**: `ZCut q → ∃ d, zcertChk q d = true`. A zero `w₀` with `q + 1/(k+1) ≤ Re w₀` is reached
    by the chain of Hurwitz centres of `Cx.zc_chain` (W813), started at `ξ(½) = ½` (`Cx.Xi_half`), aimed at rational
    approximants of `w₀`, at the disc index `m' = k`. At the last centre `w₀` lies in the inner square, so
    `closeB = false` would give `‖ξ(w₀)‖ ≥ 1/A > 0` (`Cx.xiCB_false`); hence the test passes. The other checks are
    rational inequalities that hold by construction.
  * **`Cx.zcut_sigma01`**: `ZCut q ↔ ∃ d : ZData, zcertChk q d = true` (with `Cx.zcert_sound`, W811): the lower cut
    of `Θ` is a Σ⁰₁ predicate of `q`, a search over finite certificates.
  * **`Cx.rh_iff_zcert`**: `RiemannHypothesis ↔ ∀ q d, 1/4 < q → zcertChk q d = false` (through `Cx.rh_iff_zcut`):
    RH is a Π⁰₁ statement about a Bool-valued certificate check. A reformulation; RH stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZCertStep
import TDLean.Constructive.CxThetaBracket

namespace TDLean.Constructive

open Q


namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qeqN" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; iring))


/-- The start: `‖ξ(½)‖ ≥ ½`. -/
theorem zc_start : R.Le (R.ofQ (invSucc 1)) (norm (Xi (ctr (invSucc 1) 0))) := by
  have e : R.Eqv (norm hf) (R.ofQ (Q.abs (invSucc 1) + Q.abs 0)) :=
    RE.eqv [] (e1 := .add (.abs (.const (invSucc 1))) (.abs (.const 0))) (e2 := .const (Q.abs (invSucc 1) + Q.abs 0))
      fun _ => Q.eqv_refl _
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects Xi_half) e)))
  unfold Q.Le Q.abs invSucc; decide

theorem zc_init {x : Q} {A : Nat} (h : Q.Le x (mq A)) : Q.Le x (mq (46 * A + 1) * (zh0 + -ze0) + zh0) := by
  refine Q.le_trans h ?_
  unfold zh0 ze0 mq ofInt invSucc Q.Le; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; omega

theorem zc_ub {M a σ : Q} (hM : Q.Le 0 M) {x : R} (h : R.Le x (R.ofQ a)) :
    R.Le (R.ofQ M * (x + -R.ofQ σ)) (R.ofQ (M * (a + -σ))) :=
  R.le_trans (R.mul_le_mul_left' (R.ofQ_le hM) (R.add_le_add h (R.le_refl _)))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const M) (.add (.const a) (.neg (.const σ)))) (e2 := .const (M * (a + -σ)))
      fun _ => by qrc))

theorem zc_lb {M a σ : Q} (hM : Q.Le 0 M) {x : R} (h : R.Le (R.ofQ a) x) :
    R.Le (-(R.ofQ M * (x + -R.ofQ σ))) (R.ofQ (M * (σ + -a))) :=
  R.le_trans (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le hM) (R.add_le_add h (R.le_refl (-R.ofQ σ)))))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.mul (.const M) (.add (.const a) (.neg (.const σ))))) (e2 := .const (M * (σ + -a)))
      fun _ => by qrc))

/-- The scaled offset `v = (16m'+16)(w − c)` lies in the inner square once both rational offsets are `≤ 1/10` and the
  approximants are `1/(160m'+160)`-close. -/
theorem zc_inner {w : Cx} {σ y0 : Q} {m' : Nat}
    (hx : Q.Le (Q.abs (zcD m' (w.re.seq (160 * m' + 159)) σ)) zh0)
    (hy : Q.Le (Q.abs (zcD m' (w.im.seq (160 * m' + 159)) y0)) zh0) :
    R.Le (R.abs (ofR (R.ofQ (mq (16 * m' + 16))) * (w + -ctr σ y0)).re) (R.ofQ q15) ∧
      R.Le (R.abs (ofR (R.ofQ (mq (16 * m' + 16))) * (w + -ctr σ y0)).im) (R.ofQ q15) := by
  have hM : Q.Le 0 (mq (16 * m' + 16)) := ofInt_nonneg _
  have er : R.Eqv (ofR (R.ofQ (mq (16 * m' + 16))) * (w + -ctr σ y0)).re (R.ofQ (mq (16 * m' + 16)) * (w.re + -R.ofQ σ)) :=
    RE.eqv [w.re, w.im] (e1 := .add (.mul (.const (mq (16 * m' + 16))) (.add (.var 0) (.neg (.const σ))))
      (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const y0))))))
      (e2 := .mul (.const (mq (16 * m' + 16))) (.add (.var 0) (.neg (.const σ)))) fun v => by qrc
  have ei : R.Eqv (ofR (R.ofQ (mq (16 * m' + 16))) * (w + -ctr σ y0)).im (R.ofQ (mq (16 * m' + 16)) * (w.im + -R.ofQ y0)) :=
    RE.eqv [w.re, w.im] (e1 := .add (.mul (.const (mq (16 * m' + 16))) (.add (.var 1) (.neg (.const y0))))
      (.mul (.const 0) (.add (.var 0) (.neg (.const σ)))))
      (e2 := .mul (.const (mq (16 * m' + 16))) (.add (.var 1) (.neg (.const y0)))) fun v => by qrc
  have bx := qabs_lo hx
  have by' := qabs_lo hy
  refine ⟨R.abs_le_of_both (R.le_trans (R.le_of_eqv er) (R.le_trans (zc_ub hM (seq_hi' w.re (160 * m' + 159))) (R.ofQ_le ?_)))
      (R.le_trans (R.le_of_eqv (R.neg_respects er)) (R.le_trans (zc_lb hM (seq_lo' w.re (160 * m' + 159))) (R.ofQ_le ?_))),
    R.abs_le_of_both (R.le_trans (R.le_of_eqv ei) (R.le_trans (zc_ub hM (seq_hi' w.im (160 * m' + 159))) (R.ofQ_le ?_)))
      (R.le_trans (R.le_of_eqv (R.neg_respects ei)) (R.le_trans (zc_lb hM (seq_lo' w.im (160 * m' + 159))) (R.ofQ_le ?_)))⟩
  · exact zc_cert (X := zh0 + -zcD m' (w.re.seq (160 * m' + 159)) σ) (by unfold q15 zcD zh0; qeqN) (zc_nn bx.2)
  · exact zc_cert (X := zcD m' (w.re.seq (160 * m' + 159)) σ + -(-zh0)) (by unfold q15 zcD zh0; qeqN) (zc_nn bx.1)
  · exact zc_cert (X := zh0 + -zcD m' (w.im.seq (160 * m' + 159)) y0) (by unfold q15 zcD zh0; qeqN) (zc_nn by'.2)
  · exact zc_cert (X := zcD m' (w.im.seq (160 * m' + 159)) y0 + -(-zh0)) (by unfold q15 zcD zh0; qeqN) (zc_nn by'.1)

/-- `c + r·v` gives back `w` (`r·(16m'+16) = 1`). -/
theorem zc_back (w : Cx) (σ y0 : Q) (m' : Nat) :
    Eqv (ctr σ y0 + ofR (R.ofQ (invSucc (16 * m' + 15))) * (ofR (R.ofQ (mq (16 * m' + 16))) * (w + -ctr σ y0))) w :=
  ⟨RE.eqv [w.re, w.im] (e1 := .add (.const σ) (.add (.mul (.const (invSucc (16 * m' + 15)))
      (.add (.mul (.const (mq (16 * m' + 16))) (.add (.var 0) (.neg (.const σ))))
        (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const y0)))))))
      (.neg (.mul (.const 0) (.add (.mul (.const (mq (16 * m' + 16))) (.add (.var 1) (.neg (.const y0))))
        (.mul (.const 0) (.add (.var 0) (.neg (.const σ)))))))))
      (e2 := .var 0) fun v => by qrc,
   RE.eqv [w.re, w.im] (e1 := .add (.const y0) (.add (.mul (.const (invSucc (16 * m' + 15)))
      (.add (.mul (.const (mq (16 * m' + 16))) (.add (.var 1) (.neg (.const y0))))
        (.mul (.const 0) (.add (.var 0) (.neg (.const σ))))))
      (.mul (.const 0) (.add (.mul (.const (mq (16 * m' + 16))) (.add (.var 0) (.neg (.const σ))))
        (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const y0)))))))))
      (e2 := .var 1) fun v => by qrc⟩

/-- A certificate passes once its three rational checks hold and the closeness test passes. -/
theorem zcert_of {q : Q} {d : ZData} (hS : Q.Le (Q.abs d.σ + Q.abs d.y0 + mq 4 * rho d.m') (mq d.S))
    (hg : Q.Le (invSucc d.z + invSucc d.n) ((norm (Xi (ctr d.σ d.y0))).seq d.n))
    (hw : Q.Le (q + invSucc d.K + q920 * invSucc (16 * d.m' + 15)) d.σ)
    (hc : xiCB (m' := d.m') hS (zc_center hg) = true) : zcertChk q d = true := by
  unfold zcertChk
  rw [dif_pos (decide_eq_true hS), dif_pos (decide_eq_true hg)]
  simp only [decide_eq_true hw, Bool.true_and]
  exact hc

/-- The same, with the fields named by equations (so that no projection of a structure literal is ever unfolded:
  comparing those would evaluate the approximants of `ξ`). -/
theorem zcert_ofE {q σ y0 : Q} {S m' z n K : Nat} (d : ZData) (e1 : d.σ = σ) (e2 : d.y0 = y0) (e3 : d.S = S)
    (e4 : d.m' = m') (e5 : d.z = z) (e6 : d.n = n) (e7 : d.K = K) (hS : Q.Le (Q.abs σ + Q.abs y0 + mq 4 * rho m') (mq S))
    (hg : Q.Le (invSucc z + invSucc n) ((norm (Xi (ctr σ y0))).seq n))
    (hw : Q.Le (q + invSucc K + q920 * invSucc (16 * m' + 15)) σ)
    (hc : xiCB (m' := m') hS (zc_center hg) = true) : zcertChk q d = true := by
  subst e1 e2 e3 e4 e5 e6 e7
  exact zcert_of hS hg hw hc

/-- **Completeness**: every member of the cut has a passing certificate. -/
theorem zc_npos (n : Nat) (h : Q.Le (invSucc n) (Q.abs 0 + Q.abs 0)) : False := by
  have h2 := Q.le_of_le_of_eqv h (show Q.Eqv (Q.abs 0 + Q.abs 0) 0 by unfold Q.Eqv; decide)
  unfold Q.Le invSucc at h2
  simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h2
  omega

theorem zcert_complete {q : Q} (h : ZCut q) : ∃ d, zcertChk q d = true := by
  obtain ⟨w, hz, k, hk⟩ := h
  have hA := le_qCeil (Q.abs (zcD k (w.re.seq (160 * k + 159)) (invSucc 1)) + Q.abs (zcD k (w.im.seq (160 * k + 159)) 0))
  have h1 : Q.Le (Q.abs (zcD k (w.re.seq (160 * k + 159)) (invSucc 1))) (mq (qCeil (Q.abs (zcD k (w.re.seq (160 * k + 159)) (invSucc 1)) + Q.abs (zcD k (w.im.seq (160 * k + 159)) 0)))) :=
    Q.le_trans (Q.le_add_of_nonneg_right (Q.abs_nonneg _)) hA
  have h2 : Q.Le (Q.abs (zcD k (w.im.seq (160 * k + 159)) 0)) (mq (qCeil (Q.abs (zcD k (w.re.seq (160 * k + 159)) (invSucc 1)) + Q.abs (zcD k (w.im.seq (160 * k + 159)) 0)))) :=
    Q.le_trans (zc_cert (X := Q.abs (zcD k (w.re.seq (160 * k + 159)) (invSucc 1))) (by qeq) (Q.abs_nonneg _)) hA
  obtain ⟨σ, y0, z', hg, hx, hy⟩ := zc_chain k (w.re.seq (160 * k + 159)) (w.im.seq (160 * k + 159)) (46 * qCeil (Q.abs (zcD k (w.re.seq (160 * k + 159)) (invSucc 1)) + Q.abs (zcD k (w.im.seq (160 * k + 159)) 0))) (invSucc 1) 0 1 zc_start (zc_init h1) (zc_init h2)
  have hS := le_qCeil (Q.abs σ + Q.abs y0 + mq 4 * rho k)
  have hgq : Q.Le (invSucc (2 * z' + 1) + invSucc (4 * z' + 3)) ((norm (Xi (ctr σ y0))).seq (4 * z' + 3)) := by
    have t := R.ofQ_le_reflect (R.le_trans hg (seq_hi' _ (4 * z' + 3)))
    exact zc_cert (X := ((norm (Xi (ctr σ y0))).seq (4 * z' + 3) + invSucc (4 * z' + 3)) + -invSucc z') (by qeq) (zc_nn t)
  have hwq : Q.Le (q + invSucc (16 * k + 15) + q920 * invSucc (16 * k + 15)) σ := by
    have t := R.ofQ_le_reflect (R.le_trans hk (seq_hi' w.re (160 * k + 159)))
    have hdx := (qabs_lo hx).2
    exact zc_cert (X := (((w.re.seq (160 * k + 159)) + invSucc (160 * k + 159)) + -(q + invSucc k)) + (zh0 + -zcD k (w.re.seq (160 * k + 159)) σ) * invSucc (16 * k + 15) +
      mq 287 * invSucc (320 * k + 319)) (by unfold q920 zcD zh0; qeqN)
      (Q.add_nonneg (Q.add_nonneg (zc_nn t) (Q.mul_nonneg (zc_nn hdx) (invSucc_nonneg _)))
        (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
  have key : xiCB (m' := k) hS (zc_center hgq) = true := by
    cases hb : xiCB (m' := k) hS (zc_center hgq)
    · exfalso
      obtain ⟨hx1, hx2⟩ := zc_inner (w := w) hx hy
      have t := xiCB_false hS (zc_center hgq) hb hx1 hx2
      have e0 : R.Eqv (norm (ofR (R.ofQ 0))) (R.ofQ (Q.abs 0 + Q.abs 0)) :=
        RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const 0))) (e2 := .const (Q.abs 0 + Q.abs 0)) fun _ => Q.eqv_refl _
      have t2 := R.ofQ_le_reflect (R.le_trans t (R.le_of_eqv (R.eqv_trans
        (norm_respects (eqv_trans (Xi_respects (zc_back w σ y0 k)) hz)) e0)))
      exact zc_npos _ t2
    · rfl
  exact ⟨_, zcert_ofE (σ := σ) (y0 := y0) (S := zcBall σ y0 k) (m' := k) (z := 2 * z' + 1) (n := 4 * z' + 3)
    (K := 16 * k + 15) ⟨σ, y0, zcBall σ y0 k, k, 2 * z' + 1, 4 * z' + 3, 16 * k + 15⟩ rfl rfl rfl rfl rfl rfl rfl hS hgq hwq key⟩

/-- **`ZCut` is Σ⁰₁**: a member of the cut is the same as a passing finite certificate. -/
theorem zcut_sigma01 {q : Q} : ZCut q ↔ ∃ d : ZData, zcertChk q d = true :=
  ⟨zcert_complete, fun ⟨_, h⟩ => zcert_sound h⟩

/-- **RH as a Π⁰₁ statement**: no certificate passes for any `q > 1/4`. A reformulation; RH stays open. -/
theorem rh_iff_zcert : RiemannHypothesis ↔ ∀ q d, Q.Lt (invSucc 3) q → zcertChk q d = false := by
  rw [rh_iff_zcut]
  refine ⟨fun h q d hq => ?_, fun h q hq hz => ?_⟩
  · cases hb : zcertChk q d
    · rfl
    · exact absurd (zcert_sound hb) (h q hq)
  · obtain ⟨d, hd⟩ := zcert_complete hz
    rw [h q d hq] at hd
    exact absurd hd (by decide)

end Cx

end TDLean.Constructive
