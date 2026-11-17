/-
  TDLean.PureReal.CZCertComp308 -- **H367: the lower cut of `Θ` is Σ⁰₁, with no axioms at all** (from
  `TDLean.Constructive.CxZCertComp`, W812–W814): **`C.zcert_complete`** (every member of the cut has a passing
  certificate: a chain of Hurwitz centres from `ξ(½) = ½`, `C.zc_start`, aimed at rational approximants of a zero) and
  **`C.zcut_sigma01 : ZCut q ↔ ∃ d, zcertChk q d = true`**. (`C.rh_iff_zcert` is in `CXiOnRH308`, after the bridge
  `RH ↔ XiOnLine`.) `C.Xi_half` is taken from `CThetaBracket308`.

  Guards: `TDLean/Audit/PureRealWave467.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZCertStep308
import TDLean.PureReal.CThetaBracket308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C


/-- The start: `‖ξ(½)‖ ≥ ½`. -/
theorem zc_start : R.Le (R.ofQ (invSucc 1)) (n1 (Xi (ctr (invSucc 1) 0))) := by
  have e : R.Eqv (n1 hf) (R.ofQ (Q.abs (invSucc 1) + Q.abs 0)) :=
    RE.eqv [] (e1 := .add (.abs (.const (invSucc 1))) (.abs (.const 0))) (e2 := .const (Q.abs (invSucc 1) + Q.abs 0))
      fun _ => Q.eqv_refl' _
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (n1_respects Xi_half) e)))
  decide

theorem zc_init {x : Q} {A : Nat} (h : Q.Le x (qn A)) : Q.Le x (qn (46 * A + 1) * (zh0 + -ze0) + zh0) := by
  refine Q.le_trans h ?_
  refine Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.ofNat_nonneg (2 * A + 39)) (Q.invSucc_nonneg 319))) ?_
  unfold zh0 ze0; pring

theorem zzc_re1 (M a σ : Q) :
    Q.Eqv ((M) * ((a) + (-(σ)))) (M * (a + -σ)) := by pring

theorem zc_ub {M a σ : Q} (hM : Q.Le 0 M) {x : R} (h : R.Le x (R.ofQ a)) :
    R.Le (R.ofQ M * (x + -R.ofQ σ)) (R.ofQ (M * (a + -σ))) :=
  R.le_trans (R.mul_le_mul_left (R.ofQ_le hM) (R.add_le_add h (R.le_refl _)))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const M) (.add (.const a) (.neg (.const σ)))) (e2 := .const (M * (a + -σ)))
      fun v => zzc_re1 M a σ))

theorem zzc_re2 (M a σ : Q) :
    Q.Eqv (-((M) * ((a) + (-(σ))))) (M * (σ + -a)) := by pring

theorem zc_lb {M a σ : Q} (hM : Q.Le 0 M) {x : R} (h : R.Le (R.ofQ a) x) :
    R.Le (-(R.ofQ M * (x + -R.ofQ σ))) (R.ofQ (M * (σ + -a))) :=
  R.le_trans (R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le hM) (R.add_le_add h (R.le_refl (-R.ofQ σ)))))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.mul (.const M) (.add (.const a) (.neg (.const σ))))) (e2 := .const (M * (σ + -a)))
      fun v => zzc_re2 M a σ))

/-- The scaled offset `v = (16m'+16)(w − c)` lies in the inner square once both rational offsets are `≤ 1/10` and the
  approximants are `1/(160m'+160)`-close. -/
theorem zzc_re3 (v0 v1 σ y0 : Q) (m' : Nat) :
    Q.Eqv (((qn (16 * m' + 16)) * ((v0) + (-(σ)))) + (-((0) * ((v1) + (-(y0)))))) ((qn (16 * m' + 16)) * ((v0) + (-(σ)))) := by pring

theorem zzc_re4 (v0 v1 y0 σ : Q) (m' : Nat) :
    Q.Eqv (((qn (16 * m' + 16)) * ((v1) + (-(y0)))) + ((0) * ((v0) + (-(σ))))) ((qn (16 * m' + 16)) * ((v1) + (-(y0)))) := by pring

theorem zc_inner {w : C} {σ y0 : Q} {m' : Nat}
    (hx : Q.Le (Q.abs (zcD m' (w.re.seq (160 * m' + 159)) σ)) zh0)
    (hy : Q.Le (Q.abs (zcD m' (w.im.seq (160 * m' + 159)) y0)) zh0) :
    R.Le (R.abs (ofR (R.ofQ (qn (16 * m' + 16))) * (w + -ctr σ y0)).re) (R.ofQ q15) ∧
      R.Le (R.abs (ofR (R.ofQ (qn (16 * m' + 16))) * (w + -ctr σ y0)).im) (R.ofQ q15) := by
  have hM : Q.Le 0 (qn (16 * m' + 16)) := Q.ofNat_nonneg _
  have er : R.Eqv (ofR (R.ofQ (qn (16 * m' + 16))) * (w + -ctr σ y0)).re (R.ofQ (qn (16 * m' + 16)) * (w.re + -R.ofQ σ)) :=
    RE.eqv [w.re, w.im] (e1 := .add (.mul (.const (qn (16 * m' + 16))) (.add (.var 0) (.neg (.const σ))))
      (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const y0))))))
      (e2 := .mul (.const (qn (16 * m' + 16))) (.add (.var 0) (.neg (.const σ)))) fun v => zzc_re3 (v 0) (v 1) σ y0 m'
  have ei : R.Eqv (ofR (R.ofQ (qn (16 * m' + 16))) * (w + -ctr σ y0)).im (R.ofQ (qn (16 * m' + 16)) * (w.im + -R.ofQ y0)) :=
    RE.eqv [w.re, w.im] (e1 := .add (.mul (.const (qn (16 * m' + 16))) (.add (.var 1) (.neg (.const y0))))
      (.mul (.const 0) (.add (.var 0) (.neg (.const σ)))))
      (e2 := .mul (.const (qn (16 * m' + 16))) (.add (.var 1) (.neg (.const y0)))) fun v => zzc_re4 (v 0) (v 1) y0 σ m'
  have bx := qabs_lo hx
  have by' := qabs_lo hy
  refine ⟨R.abs_le_of_both' (R.le_trans (R.le_of_eqv er) (R.le_trans (zc_ub hM (seq_hi' w.re (160 * m' + 159))) (R.ofQ_le ?_)))
      (R.le_trans (R.le_of_eqv (R.neg_respects er)) (R.le_trans (zc_lb hM (seq_lo' w.re (160 * m' + 159))) (R.ofQ_le ?_))),
    R.abs_le_of_both' (R.le_trans (R.le_of_eqv ei) (R.le_trans (zc_ub hM (seq_hi' w.im (160 * m' + 159))) (R.ofQ_le ?_)))
      (R.le_trans (R.le_of_eqv (R.neg_respects ei)) (R.le_trans (zc_lb hM (seq_lo' w.im (160 * m' + 159))) (R.ofQ_le ?_)))⟩
  · exact zc_cert (X := zh0 + -zcD m' (w.re.seq (160 * m' + 159)) σ) (by unfold q15 zcD zh0; generalize w.re.seq (160 * m' + 159) = W; generalize w.im.seq (160 * m' + 159) = W'; pring) (zc_nn bx.2)
  · exact zc_cert (X := zcD m' (w.re.seq (160 * m' + 159)) σ + -(-zh0)) (by unfold q15 zcD zh0; generalize w.re.seq (160 * m' + 159) = W; generalize w.im.seq (160 * m' + 159) = W'; pring) (zc_nn bx.1)
  · exact zc_cert (X := zh0 + -zcD m' (w.im.seq (160 * m' + 159)) y0) (by unfold q15 zcD zh0; generalize w.re.seq (160 * m' + 159) = W; generalize w.im.seq (160 * m' + 159) = W'; pring) (zc_nn by'.2)
  · exact zc_cert (X := zcD m' (w.im.seq (160 * m' + 159)) y0 + -(-zh0)) (by unfold q15 zcD zh0; generalize w.re.seq (160 * m' + 159) = W; generalize w.im.seq (160 * m' + 159) = W'; pring) (zc_nn by'.1)

/-- `c + r·v` gives back `w` (`r·(16m'+16) = 1`). -/
theorem zzc_re5 (v0 v1 σ y0 : Q) (m' : Nat) :
    Q.Eqv ((σ) + (((invSucc (16 * m' + 15)) * (((qn (16 * m' + 16)) * ((v0) + (-(σ)))) + (-((0) * ((v1) + (-(y0))))))) + (-((0) * (((qn (16 * m' + 16)) * ((v1) + (-(y0)))) + ((0) * ((v0) + (-(σ))))))))) (v0) := by pring

theorem zzc_re6 (v0 v1 y0 σ : Q) (m' : Nat) :
    Q.Eqv ((y0) + (((invSucc (16 * m' + 15)) * (((qn (16 * m' + 16)) * ((v1) + (-(y0)))) + ((0) * ((v0) + (-(σ)))))) + ((0) * (((qn (16 * m' + 16)) * ((v0) + (-(σ)))) + (-((0) * ((v1) + (-(y0))))))))) (v1) := by pring

theorem zc_back (w : C) (σ y0 : Q) (m' : Nat) :
    Eqv (ctr σ y0 + ofR (R.ofQ (invSucc (16 * m' + 15))) * (ofR (R.ofQ (qn (16 * m' + 16))) * (w + -ctr σ y0))) w :=
  ⟨RE.eqv [w.re, w.im] (e1 := .add (.const σ) (.add (.mul (.const (invSucc (16 * m' + 15)))
      (.add (.mul (.const (qn (16 * m' + 16))) (.add (.var 0) (.neg (.const σ))))
        (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const y0)))))))
      (.neg (.mul (.const 0) (.add (.mul (.const (qn (16 * m' + 16))) (.add (.var 1) (.neg (.const y0))))
        (.mul (.const 0) (.add (.var 0) (.neg (.const σ)))))))))
      (e2 := .var 0) fun v => zzc_re5 (v 0) (v 1) σ y0 m',
   RE.eqv [w.re, w.im] (e1 := .add (.const y0) (.add (.mul (.const (invSucc (16 * m' + 15)))
      (.add (.mul (.const (qn (16 * m' + 16))) (.add (.var 1) (.neg (.const y0))))
        (.mul (.const 0) (.add (.var 0) (.neg (.const σ))))))
      (.mul (.const 0) (.add (.mul (.const (qn (16 * m' + 16))) (.add (.var 0) (.neg (.const σ))))
        (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const y0)))))))))
      (e2 := .var 1) fun v => zzc_re6 (v 0) (v 1) y0 σ m'⟩

theorem zc_true_and (b : Bool) : (true && b) = b := rfl

/-- Any two proofs give the same test (stated for variables, so the kernel never unfolds `xiCB`). -/
theorem zc_xiCB_congr' {σ y0 : Q} {m' S z : Nat} (hS hS' : Q.Le (Q.abs σ + Q.abs y0 + qn 4 * rho m') (qn S))
    (hg hg' : R.Le (R.ofQ (invSucc z)) (n1 (Xi (ctr σ y0)))) : xiCB (m' := m') hS hg = xiCB (m' := m') hS' hg' := rfl

/-- A certificate passes once its three rational checks hold and the closeness test passes. -/
theorem zcert_of {q : Q} {d : ZData} (hS : Q.Le (Q.abs d.σ + Q.abs d.y0 + qn 4 * rho d.m') (qn d.S))
    (hg : Q.Le (invSucc d.z + invSucc d.n) ((n1 (Xi (ctr d.σ d.y0))).seq d.n))
    (hw : Q.Le (q + invSucc d.K + q920 * invSucc (16 * d.m' + 15)) d.σ)
    (hc : xiCB (m' := d.m') hS (zc_center hg) = true) : zcertChk q d = true := by
  unfold zcertChk
  rw [dif_pos (decide_eq_true hS), dif_pos (decide_eq_true hg)]
  rw [decide_eq_true hw, zc_true_and]
  exact (zc_xiCB_congr' _ hS _ (zc_center hg)).trans hc

/-- The same, with the fields named by equations (so that no projection of a structure literal is ever unfolded:
  comparing those would evaluate the approximants of `ξ`). -/
theorem zcert_ofE {q σ y0 : Q} {S m' z n K : Nat} (d : ZData) (e1 : d.σ = σ) (e2 : d.y0 = y0) (e3 : d.S = S)
    (e4 : d.m' = m') (e5 : d.z = z) (e6 : d.n = n) (e7 : d.K = K) (hS : Q.Le (Q.abs σ + Q.abs y0 + qn 4 * rho m') (qn S))
    (hg : Q.Le (invSucc z + invSucc n) ((n1 (Xi (ctr σ y0))).seq n))
    (hw : Q.Le (q + invSucc K + q920 * invSucc (16 * m' + 15)) σ)
    (hc : xiCB (m' := m') hS (zc_center hg) = true) : zcertChk q d = true := by
  subst e1 e2 e3 e4 e5 e6 e7
  exact zcert_of hS hg hw hc

/-- **Completeness**: every member of the cut has a passing certificate. -/
theorem zc_npos (n : Nat) (h : Q.Le (invSucc n) (Q.abs 0 + Q.abs 0)) : False := by
  have h2 := Q.le_of_le_of_eqv h (show Q.Eqv (Q.abs 0 + Q.abs 0) 0 by decide)
  exact Q.not_lt_of_le h2 (Q.invSucc_pos n)

theorem zcert_complete {q : Q} (h : ZCut q) : ∃ d, zcertChk q d = true := by
  obtain ⟨w, hz, k, hk⟩ := h
  have hA := le_qCeil (Q.abs (zcD k (w.re.seq (160 * k + 159)) (invSucc 1)) + Q.abs (zcD k (w.im.seq (160 * k + 159)) 0))
  have h1 : Q.Le (Q.abs (zcD k (w.re.seq (160 * k + 159)) (invSucc 1))) (qn (qCeil (Q.abs (zcD k (w.re.seq (160 * k + 159)) (invSucc 1)) + Q.abs (zcD k (w.im.seq (160 * k + 159)) 0)))) :=
    Q.le_trans (Q.le_add_of_nonneg_right (Q.abs_nonneg _)) hA
  have h2 : Q.Le (Q.abs (zcD k (w.im.seq (160 * k + 159)) 0)) (qn (qCeil (Q.abs (zcD k (w.re.seq (160 * k + 159)) (invSucc 1)) + Q.abs (zcD k (w.im.seq (160 * k + 159)) 0)))) :=
    Q.le_trans (zc_cert (X := Q.abs (zcD k (w.re.seq (160 * k + 159)) (invSucc 1))) (by pring) (Q.abs_nonneg _)) hA
  obtain ⟨σ, y0, z', hg, hx, hy⟩ := zc_chain k (w.re.seq (160 * k + 159)) (w.im.seq (160 * k + 159)) (46 * qCeil (Q.abs (zcD k (w.re.seq (160 * k + 159)) (invSucc 1)) + Q.abs (zcD k (w.im.seq (160 * k + 159)) 0))) (invSucc 1) 0 1 zc_start (zc_init h1) (zc_init h2)
  have hS := le_qCeil (Q.abs σ + Q.abs y0 + qn 4 * rho k)
  have hgq : Q.Le (invSucc (2 * z' + 1) + invSucc (4 * z' + 3)) ((n1 (Xi (ctr σ y0))).seq (4 * z' + 3)) := by
    have t := R.le_of_ofQ_le (R.le_trans hg (seq_hi' _ (4 * z' + 3)))
    generalize (n1 (Xi (ctr σ y0))).seq (4 * z' + 3) = V at t ⊢
    exact zc_cert (X := (V + invSucc (4 * z' + 3)) + -invSucc z') (by pring) (zc_nn t)
  have hwq : Q.Le (q + invSucc (16 * k + 15) + q920 * invSucc (16 * k + 15)) σ := by
    have t := R.le_of_ofQ_le (R.le_trans hk (seq_hi' w.re (160 * k + 159)))
    have hdx := (qabs_lo hx).2
    exact zc_cert (X := (((w.re.seq (160 * k + 159)) + invSucc (160 * k + 159)) + -(q + invSucc k)) + (zh0 + -zcD k (w.re.seq (160 * k + 159)) σ) * invSucc (16 * k + 15) +
      qn 287 * invSucc (320 * k + 319)) (by unfold q920 zcD zh0; generalize w.re.seq (160 * k + 159) = W; pring)
      (Q.add_nonneg (Q.add_nonneg (zc_nn t) (Q.mul_nonneg (zc_nn hdx) (Q.invSucc_nonneg _)))
        (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)))
  have key : xiCB (m' := k) hS (zc_center hgq) = true := by
    cases hb : xiCB (m' := k) hS (zc_center hgq)
    · exfalso
      obtain ⟨hx1, hx2⟩ := zc_inner (w := w) hx hy
      have t := xiCB_false hS (zc_center hgq) hb hx1 hx2
      have e0 : R.Eqv (n1 (ofR (R.ofQ 0))) (R.ofQ (Q.abs 0 + Q.abs 0)) :=
        RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const 0))) (e2 := .const (Q.abs 0 + Q.abs 0)) fun _ => Q.eqv_refl' _
      have t2 := R.le_of_ofQ_le (R.le_trans t (R.le_of_eqv (R.eqv_trans
        (n1_respects (eqv_trans (Xi_respects (zc_back w σ y0 k)) hz)) e0)))
      exact zc_npos _ t2
    · rfl
  exact ⟨_, zcert_ofE (σ := σ) (y0 := y0) (S := zcBall σ y0 k) (m' := k) (z := 2 * z' + 1) (n := 4 * z' + 3)
    (K := 16 * k + 15) ⟨σ, y0, zcBall σ y0 k, k, 2 * z' + 1, 4 * z' + 3, 16 * k + 15⟩ rfl rfl rfl rfl rfl rfl rfl hS hgq hwq key⟩

/-- **`ZCut` is Σ⁰₁**: a member of the cut is the same as a passing finite certificate. -/
theorem zcut_sigma01 {q : Q} : ZCut q ↔ ∃ d : ZData, zcertChk q d = true :=
  ⟨zcert_complete, fun ⟨_, h⟩ => zcert_sound h⟩

end C

end TDLean.PureReal
