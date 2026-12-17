/-
  TDLean.Constructive.CxWinThetaI -- **W1166: the local identity for the exponent-shifted Landau transform**
  (move 18 / Θ link, step 4; exponent-shifted CxQShiftG + CxQShiftI).

  For `F(u) = Ce^{δu} − qSh u ≥ 0` (`Cx.QsHd`), `E_δ(s) = ∫₀^∞ F e^{−su}` (`Cx.twE`):
  * `Cx.twy δ s k = c_k·μ_k(3−δ)`, `c_k = (3−s)ᵏ/k!`; **`Cx.twy_geo`**: `(s−δ)·Σ_{k≤n} y_k + (3−δ)·y_{n+1} = 1`;
  * `Cx.twy_sum`: `Σ_{k≤n} c_k m̃_k = C·Σ y_k − Σ c_k a_k`;
  * **`Cx.twg_main`**: `‖(s−δ)E_δ(s) − C + C(3−δ)y_{n+1} + (s−δ)Σ_{k≤n} c_k a_k‖ ≤ ‖s−δ‖·2θ^{n+1}(C+M)(j_d+1)`;
  * `Cx.twy_rn`: `‖(3−δ)y_{n+1}‖ ≤ 2θ^{n+1}`, `θ = 41/44`, for `s` near `1/2` and `δ ≤ 1/4`
    (`(3−δ)y_{n+1} = ((3−s)/(3−δ))^{n+1}`);
  * **`Cx.twq_ident`**: at a rational `w₊ = p` near `1/2` (`s = 2p − 1/2`), for `δ + 1/(j_d+1) ≤ 1/4`:
    `(s−δ)·E_δ(s) − C + (s−δ)·(Φ(s) − i·(2πi·¼·H(p))) = 0`.

  Nothing here is progress on RH (RH is open). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinThetaX
import TDLean.Constructive.CxQShiftI
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The `C`-part: `y_k = c_k·μ_k(3−δ)` -/

/-- `s − δ`. -/
abbrev twsd (δ : Q) (s : Cx) : Cx := s + -ofR (R.ofQ δ)

abbrev twy {δ : Q} (hδ : Q.Le δ 1) (s : Cx) (k : Nat) : Cx := qxc s k * qmu (twc δ) (twc_two hδ) k

theorem twy_rec {δ : Q} (hδ : Q.Le δ 1) (s : Cx) (k : Nat) :
    Eqv (twc δ * twy hδ s (k + 1)) (qxr s * twy hδ s k) := by
  have r := qm_rec (twc_two hδ) k
  have eq : Eqv (ecoef (k + 1) * ofR (R.ofQ (mq (k + 1)))) (ecoef k) := by
    refine eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_)))
    show Q.Eqv ((tm (mq 1) k * mq 1 * invSucc k) * mq (k + 1)) (tm (mq 1) k)
    generalize tm (mq 1) k = T; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
  show Eqv (twc δ * ((ecoef (k + 1) * (pow (qxr s) k * qxr s)) * qmu (twc δ) (twc_two hδ) (k + 1)))
    (qxr s * ((ecoef k * pow (qxr s) k) * qmu (twc δ) (twc_two hδ) k))
  refine eqv_trans (CE.eqv [twc δ, ecoef (k + 1), pow (qxr s) k, qxr s, qmu (twc δ) (twc_two hδ) (k + 1)]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.mul (.var 2) (.var 3))) (.var 4)))
    (e2 := .mul (.mul (.var 1) (.mul (.var 2) (.var 3))) (.mul (.var 0) (.var 4)))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) r) ?_
  refine eqv_trans (CE.eqv [ecoef (k + 1), pow (qxr s) k, qxr s, ofR (R.ofQ (mq (k + 1))), qmu (twc δ) (twc_two hδ) k]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.var 4)))
    (e2 := .mul (.mul (.var 0) (.var 3)) (.mul (.var 2) (.mul (.var 1) (.var 4))))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects eq (eqv_refl _)) ?_
  exact CE.eqv [ecoef k, pow (qxr s) k, qxr s, qmu (twc δ) (twc_two hδ) k]
    (e1 := .mul (.var 0) (.mul (.var 2) (.mul (.var 1) (.var 3))))
    (e2 := .mul (.var 2) (.mul (.mul (.var 0) (.var 1)) (.var 3))) (fun v => by cering) (fun v => by cering)

theorem twc_split2 (δ : Q) (s : Cx) : Eqv (twc δ) (twsd δ s + qxr s) :=
  eqv_trans (twc_eq δ) (CE.eqv [s, ofR (R.ofQ δ), ofR (R.ofQ 3)] (e1 := .add (.var 2) (.neg (.var 1)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 0)))) (fun v => by cering) (fun v => by cering))

/-- **`(s−δ)·Σ_{k≤n} y_k + (3−δ)·y_{n+1} = 1`.** -/
theorem twy_geo {δ : Q} (hδ : Q.Le δ 1) (s : Cx) : ∀ n,
    Eqv (twsd δ s * dsum (twy hδ s) n + twc δ * twy hδ s (n + 1)) (ofR (R.ofQ 1))
  | 0 => by
    show Eqv (twsd δ s * twy hδ s 0 + twc δ * twy hδ s (0 + 1)) (ofR (R.ofQ 1))
    refine eqv_trans (add_respects (eqv_refl _) (twy_rec hδ s 0)) ?_
    have hz := qm_zero (twc_two hδ)
    have e0 : Eqv (twy hδ s 0) (qmu (twc δ) (twc_two hδ) 0) := by
      show Eqv ((ofR (R.ofQ (tm (mq 1) 0)) * ofR (R.ofQ 1)) * qmu (twc δ) (twc_two hδ) 0) _
      exact CE.eqv [qmu (twc δ) (twc_two hδ) 0] (e1 := .mul (.mul (.const 1) (.const 1)) (.var 0)) (e2 := .var 0)
        (fun v => by cering) (fun v => by cering)
    refine eqv_trans ?_ hz
    refine eqv_trans (add_respects (mul_respects (eqv_refl _) e0) (mul_respects (eqv_refl _) e0)) ?_
    refine eqv_trans ?_ (mul_respects (eqv_symm (twc_split2 δ s)) (eqv_refl _))
    exact CE.eqv [twsd δ s, qxr s, qmu (twc δ) (twc_two hδ) 0]
      (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) (e2 := .mul (.add (.var 0) (.var 1)) (.var 2))
      (fun v => by cering) (fun v => by cering)
  | n + 1 => twg_alg _ _ _ _ _ _ (twc_split2 δ s) (twy_geo hδ s n) (twy_rec hδ s (n + 1))

/-! ## The moment side -/

theorem twy_term (H : QsHd) (s : Cx) (k : Nat) :
    Eqv (qxc s k * HInt (twtF H.δ H.C k) (twt_loc H.hG H.δ H.C k).2 (twt_dec H.hG H.hδ1 H.C k))
      (ofR H.C * twy H.hδ1 s k + ofR (R.ofQ (-1)) * (qxc s k * qak H.hG k)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (twt_mom H.hG H.hδ1 H.C k)) ?_
  exact CE.eqv [qxc s k, ofR H.C, qmu (twc H.δ) (twc_two H.hδ1) k, qak H.hG k]
    (e1 := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.const (-1)) (.var 3))))
    (e2 := .add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.const (-1)) (.mul (.var 0) (.var 3))))
    (fun v => by cering) (fun v => by cering)

theorem twy_sum (H : QsHd) (s : Cx) : ∀ n,
    Eqv (dsum (fun k => qxc s k * HInt (twtF H.δ H.C k) (twt_loc H.hG H.δ H.C k).2 (twt_dec H.hG H.hδ1 H.C k)) n)
      (ofR H.C * dsum (twy H.hδ1 s) n + ofR (R.ofQ (-1)) * dsum (fun k => qxc s k * qak H.hG k) n)
  | 0 => twy_term H s 0
  | n + 1 => eqv_trans (add_respects (twy_sum H s n) (twy_term H s (n + 1)))
      (CE.eqv [ofR H.C, dsum (twy H.hδ1 s) n, dsum (fun k => qxc s k * qak H.hG k) n, twy H.hδ1 s (n + 1),
        qxc s (n + 1) * qak H.hG (n + 1)]
        (e1 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.const (-1)) (.var 2)))
          (.add (.mul (.var 0) (.var 3)) (.mul (.const (-1)) (.var 4))))
        (e2 := .add (.mul (.var 0) (.add (.var 1) (.var 3))) (.mul (.const (-1)) (.add (.var 2) (.var 4))))
        (fun v => by cering) (fun v => by cering))

/-- **The moment side of the local identity**:
  `‖(s−δ)E_δ(s) − C + C·(3−δ)y_{n+1} + (s−δ)·Σ_{k≤n} c_k a_k‖ ≤ ‖s−δ‖·2θ^{n+1}(C + M)(j_d + 1)`. -/
theorem twg_main (H : QsHd) {j : Nat} {s : Cx} (hs : tweDom H.δ j s) {θ : Q} (hθ0 : Q.Le 0 θ) (hθ1 : Q.Le θ 1)
    {jb jd : Nat} (hq : Q.Le (H.δ + invSucc jd) (invSucc jb)) (hr : R.Le (norm (qxr s)) (R.ofQ θ * R.ofQ (qxb jb)))
    (n : Nat) :
    R.Le (norm (twsd H.δ s * twE H j s hs + ofR (R.ofQ (-1)) * ofR H.C +
        ofR H.C * (twc H.δ * twy H.hδ1 s (n + 1)) + twsd H.δ s * dsum (fun k => qxc s k * qak H.hG k) n))
      (norm (twsd H.δ s) * ((R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1)) * ((H.C + R.ofQ (mq H.M)) * R.ofQ (mq (jd + 1))))) := by
  have t := twx_taylor H hs hθ0 hθ1 hq hr n
  have e := qg_alg (twsd H.δ s) (twE H j s hs) (ofR H.C) (dsum (twy H.hδ1 s) n)
    (dsum (fun k => qxc s k * qak H.hG k) n) (twc H.δ * twy H.hδ1 s (n + 1)) (twy_geo H.hδ1 s n)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _)
    (R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (eqv_symm (twy_sum H s n)))))) t)))

/-! ## `(3−δ)y_{n+1} = ((3−s)/(3−δ))^{n+1} → 0` -/

theorem twc_ge {δ : Q} (hδ : Q.Le δ (invSucc 3)) : R.Le (R.ofQ (mq 11 * invSucc 3)) (R.ofQ 3 + -R.ofQ δ) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 11 * invSucc 3)) (e2 := .add (.const 3) (.neg (.const (invSucc 3))))
    fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hδ)))

theorem twc_apart {δ : Q} (hδ : Q.Le δ (invSucc 3)) : R.Le (R.ofQ (invSucc 0)) (norm (twc δ)) := by
  show R.Le (R.ofQ (invSucc 0)) (R.abs (R.ofQ 3 + -R.ofQ δ) + R.abs (R.ofQ 0))
  have h := twc_ge hδ
  refine R.le_trans (R.ofQ_le (show Q.Le (invSucc 0) (mq 11 * invSucc 3) by decide)) (R.le_trans h
    (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ 3 + -R.ofQ δ)] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.abs_nonneg _)))))

theorem twc_nsq {δ : Q} (hδ : Q.Le δ (invSucc 3)) :
    R.Le (R.ofQ (mq 11 * invSucc 3) * R.ofQ (mq 11 * invSucc 3)) (normSq (twc δ)) := by
  have h := twc_ge hδ
  have h0 : R.Le (R.ofQ 0) (R.ofQ (mq 11 * invSucc 3)) := R.ofQ_le (by decide)
  show R.Le _ ((R.ofQ 3 + -R.ofQ δ) * (R.ofQ 3 + -R.ofQ δ) + R.ofQ 0 * R.ofQ 0)
  exact R.le_trans (rmul_le2 h h (R.le_trans h0 h) h0) (R.le_of_eqv (RE.eqv [(R.ofQ 3 + -R.ofQ δ) * (R.ofQ 3 + -R.ofQ δ)]
    (e1 := .var 0) (e2 := .add (.var 0) (.mul (.const 0) (.const 0))) fun v => by qrc))

/-- `c·a = 1`, `normSq c ≥ (11/4)²` ⇒ `normSq a ≤ (4/11)²`. -/
theorem tw_nsq_inv {c a : Cx} (ha : Eqv (c * a) (ofR (R.ofQ 1)))
    (hc : R.Le (R.ofQ (mq 11 * invSucc 3) * R.ofQ (mq 11 * invSucc 3)) (normSq c)) :
    R.Le (normSq a) (R.ofQ (mq 4 * invSucc 10) * R.ofQ (mq 4 * invSucc 10)) := by
  have E : R.Eqv (normSq c * normSq a) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (normSq_mul c a)) (R.eqv_trans (normSq_respects ha) qz_nsq_one)
  refine R.le_trans (R.le_of_eqv (RE.eqv [normSq a] (e1 := .var 0)
    (e2 := .mul (.mul (.const (mq 4 * invSucc 10)) (.const (mq 4 * invSucc 10)))
      (.mul (.mul (.const (mq 11 * invSucc 3)) (.const (mq 11 * invSucc 3))) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]
      push_cast; iring)) (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (mq 4 * invSucc 10) by decide))
        (R.ofQ_le (show Q.Le 0 (mq 4 * invSucc 10) by decide)))
        (R.le_trans (R.mul_le_mul_nonneg hc (normSq_nn a)) (R.le_of_eqv E))) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.mul (.const (mq 4 * invSucc 10)) (.const (mq 4 * invSucc 10))) (.const 1))
          (e2 := .mul (.const (mq 4 * invSucc 10)) (.const (mq 4 * invSucc 10))) fun v => by
            simp only [RE.ev]; decide)))

theorem tw_ratio {r a : Cx} (hr : R.Le (norm r) (R.ofQ (mq 41 * invSucc 15)))
    (ha : R.Le (normSq a) (R.ofQ (mq 4 * invSucc 10) * R.ofQ (mq 4 * invSucc 10))) :
    R.Le (normSq (r * a)) (R.ofQ qvθ * R.ofQ qvθ) :=
  R.le_trans (normSq_mul_le (by decide) (normSq_le_of_norm hr) ha) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq 41 * invSucc 15 * (mq 4 * invSucc 10))) (.const (mq 41 * invSucc 15 * (mq 4 * invSucc 10))))
    (e2 := .mul (.const qvθ) (.const qvθ)) fun v => by simp only [RE.ev]; decide))

theorem tw_ecf (k : Nat) : Eqv (ecoef k * ofR (R.ofQ (mq (fact k)))) (ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv
    (Q.eqv_trans (by generalize tm (mq 1) k = t; generalize fact k = F; unfold Q.Eqv mq ofInt
                     simp only [mul_num, mul_den]; push_cast; iring) (tm_fact k)))))

/-- **`(3−δ)·y_{n+1} = ((3−s)/(3−δ))^{n+1}`.** -/
theorem twy_closed {δ : Q} (hδ : Q.Le δ (invSucc 3)) (hδ1 : Q.Le δ 1) (s : Cx) (n : Nat) :
    Eqv (twc δ * twy hδ1 s (n + 1)) (qmpw (qxr s * inv (twc δ) ⟨0, twc_apart hδ⟩) (n + 1)) := by
  have hm := qz_mu (twc_two hδ1) ⟨0, twc_apart hδ⟩ (n + 1)
  have hc := mul_inv (twc δ) ⟨0, twc_apart hδ⟩
  generalize inv (twc δ) ⟨0, twc_apart hδ⟩ = ic at hm hc ⊢
  show Eqv (twc δ * ((ecoef (n + 1) * pow (qxr s) (n + 1)) * qmu (twc δ) (twc_two hδ1) (n + 1))) _
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (mul_respects (eqv_refl _) (qv_pow_eq _ _)) hm)) ?_
  show Eqv (twc δ * ((ecoef (n + 1) * qmpw (qxr s) (n + 1)) * (ofR (R.ofQ (mq (fact (n + 1)))) * (qmpw ic (n + 1) * ic)))) _
  refine eqv_trans (CE.eqv [twc δ, ecoef (n + 1), qmpw (qxr s) (n + 1), ofR (R.ofQ (mq (fact (n + 1)))), qmpw ic (n + 1), ic]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 3) (.mul (.var 4) (.var 5)))))
    (e2 := .mul (.mul (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 5))) (.mul (.var 2) (.var 4)))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects (mul_respects (tw_ecf _) hc) (qz_pw_mul _ _ _)) ?_
  exact CE.eqv [qmpw (qxr s * ic) (n + 1)] (e1 := .mul (.mul (.const 1) (.const 1)) (.var 0)) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering)

/-- `‖(3−δ)y_{n+1}‖ ≤ 2θ^{n+1}` for `s` near `1/2`. -/
theorem twy_rn {δ : Q} (hδ : Q.Le δ (invSucc 3)) (hδ1 : Q.Le δ 1) {x y : Q} (hp : QkP x y) (n : Nat) :
    R.Le (norm (twc δ * twy hδ1 (qks x y) (n + 1))) (R.ofQ (mq 2) * R.ofQ (qkq (n + 1))) := by
  have hi := tw_nsq_inv (mul_inv (twc δ) ⟨0, twc_apart hδ⟩) (twc_nsq hδ)
  exact R.le_trans (R.le_of_eqv (norm_respects (twy_closed hδ hδ1 _ n)))
    (R.le_trans (qv_norm_pow qvθ_nonneg (tw_ratio (qk_r hp) hi) (n + 1))
      (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (qk_pwq _))))

/-! ## The identity -/

theorem tw_sd_le {δ : Q} (hδ0 : Q.Le 0 δ) (hδ1 : Q.Le δ 1) {s : Cx} (hs : R.Le (norm s) (R.ofQ (mq 1))) :
    R.Le (norm (twsd δ s)) (R.ofQ (mq 2)) := by
  have h1 : R.Le (norm (-ofR (R.ofQ δ))) (R.ofQ (mq 1)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (norm_neg _) (norm_ofR _))) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg
      (R.ofQ_le hδ0))) (R.ofQ_le (Q.le_trans hδ1 (by decide))))
  exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hs h1) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq 1)) (.const (mq 1))) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; decide)))

theorem tw_ns2 {s X : Cx} {b : R} (hs : R.Le (norm s) (R.ofQ (mq 2))) (hX : R.Le (norm X) b) :
    R.Le (norm (s * X)) (R.ofQ (mq 2) * b) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hs (norm_nonneg _))
    (R.mul_le_mul_left' (R.ofQ_le (by decide)) hX))

/-- **The local identity at a rational `w₊ = p`**:
  `(s−δ)·E_δ(s) − C + (s−δ)·(Φ(s) − i·(2πi·¼·H(p))) = 0`, `s = 2p − 1/2`, for `δ + 1/(j_d+1) ≤ 1/4`. -/
theorem twq_ident (H : QsHd) {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {x y : Q}
    (hp : QkP x y) {j jd : Nat} (hq : Q.Le (H.δ + invSucc jd) (invSucc 3)) (hs : tweDom H.δ j (qks x y)) :
    Eqv (twsd H.δ (qks x y) * twE H j (qks x y) hs + ofR (R.ofQ (-1)) * ofR H.C +
      twsd H.δ (qks x y) * (qvPhi H.hG (qk_s0 hp) (qk_s1 hp) (qk_S hp) +
        -(cI * (c2pi * (ofR (R.ofQ (invSucc 3)) * qkH (2 * (2 * c + 1) + 1 + 1) (ctr x y))))))
      (ofR (R.ofQ 0)) := by
  have hδq : Q.Le H.δ (invSucc 3) := Q.le_trans (Q.le_of_lt (qlt_add_pos _ _ (invSucc_pos' _))) hq
  refine qq_small (Kc := 4 * (jd + 1) * (cxM (ofR H.C) + H.M) + 2 * cxM (ofR H.C) + 256 * H.K + 260 * (qwH0 hl).2.B)
    fun n => ?_
  have hS := qk_S hp
  have hSd := tw_sd_le H.hδ0 H.hδ1 hS
  have b1 := twg_main H hs qvθ_nonneg qvθ_le1 (jb := 3) hq (qk_r' hp) n
  have b3 := qv_line H.hG (qk_s0 hp) (qk_s1 hp) hS (qk_r hp) n
  have b4 := qk_box H.hG hl hp n
  have bR := twy_rn hδq H.hδ1 hp n
  have bC : R.Le (norm (ofR H.C)) (R.ofQ (mq (cxM (ofR H.C)))) := norm_le_cxM _
  have hCC : R.Le H.C (R.ofQ (mq (cxM (ofR H.C)))) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.eqv_symm (norm_ofR _)) bC)
  have pw := qk_pwq (n + 1)
  refine R.le_trans (R.le_of_eqv (norm_respects (qq_alg _ _ _ _ _ _ _ _))) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _)
      (R.add_le_add b1 (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 bC bR
        (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))))))
      (R.le_of_eqv_of_le (norm_neg _) (tw_ns2 hSd b3))))
      (R.le_of_eqv_of_le (norm_neg _) (tw_ns2 hSd (R.le_trans (qq_nci _) b4)))) ?_))
  -- the constants
  have hM0 : R.Le (R.ofQ 0) (H.C + R.ofQ (mq H.M)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
      simp only [RE.ev]; decide))
      (R.add_le_add H.hC0 (R.ofQ_le (ofInt_nonneg _)))
  have hq0 := qkq_nonneg (n + 1)
  have t1 : R.Le (norm (twsd H.δ (qks x y)) * ((R.ofQ (mq 2) * R.pw (R.ofQ qvθ) (n + 1)) *
      ((H.C + R.ofQ (mq H.M)) * R.ofQ (mq (jd + 1)))))
      (R.ofQ (mq 2) * ((R.ofQ (mq 2) * R.ofQ (qkq (n + 1))) * ((R.ofQ (mq (cxM (ofR H.C))) + R.ofQ (mq H.M)) *
        R.ofQ (mq (jd + 1))))) :=
    rmul_le2 hSd (R.le_of_eqv_of_le (R.mul_respects (R.mul_respects (R.eqv_refl _) pw) (R.eqv_refl _))
      (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (by decide)) (R.ofQ_le hq0))
        (R.mul_le_mul_nonneg (R.add_le_add hCC (R.le_refl _)) (R.ofQ_le (ofInt_nonneg _)))))
      (R.ofQ_le (by decide)) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (by decide)) (R.pw_nonneg (R.ofQ_le qvθ_nonneg) _))
        (R.mul_nonneg hM0 (R.ofQ_le (ofInt_nonneg _))))
  have t3 : R.Le (R.ofQ (mq 2) * ((R.ofQ (mq 2) * (R.ofQ (mq (16 * H.K)) * R.pw (R.ofQ qvθ) (n + 1))) * R.ofQ (mq (0 + 2)) +
      (R.ofQ (mq 2) * (R.ofQ (mq (16 * H.K)) * R.pw (R.ofQ qvθ) (n + 1))) * R.ofQ (mq (0 + 2))))
      (R.ofQ (mq 2) * ((R.ofQ (mq 2) * (R.ofQ (mq (16 * H.K)) * R.ofQ (qkq (n + 1)))) * R.ofQ (mq (0 + 2)) +
      (R.ofQ (mq 2) * (R.ofQ (mq (16 * H.K)) * R.ofQ (qkq (n + 1)))) * R.ofQ (mq (0 + 2)))) :=
    R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.mul_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_refl _) pw)) (R.eqv_refl _)) (R.mul_respects (R.mul_respects (R.eqv_refl _)
        (R.mul_respects (R.eqv_refl _) pw)) (R.eqv_refl _))))
  refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add t1 (R.le_refl _)) t3) (R.le_refl _)) (R.le_of_eqv ?_)
  generalize cxM (ofR H.C) = a
  generalize H.M = b
  generalize H.K = k
  generalize (qwH0 hl).2.B = B
  generalize qkq (n + 1) = q
  exact RE.eqv [] (e1 := .add (.add (.add (.mul (.const (mq 2)) (.mul (.mul (.const (mq 2)) (.const q))
      (.mul (.add (.const (mq a)) (.const (mq b))) (.const (mq (jd + 1)))))) (.mul (.const (mq a)) (.mul (.const (mq 2)) (.const q))))
      (.mul (.const (mq 2)) (.add (.mul (.mul (.const (mq 2)) (.mul (.const (mq (16 * k))) (.const q))) (.const (mq (0 + 2))))
        (.mul (.mul (.const (mq 2)) (.mul (.const (mq (16 * k))) (.const q))) (.const (mq (0 + 2)))))))
      (.mul (.const (mq 2)) (.const (mq 10 * (mq (13 * B) * q)))))
    (e2 := .mul (.const (mq (4 * (jd + 1) * (a + b) + 2 * a + 256 * k + 260 * B))) (.const q)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
        Int.natCast_add]; push_cast; iring

end Cx

end TDLean.Constructive
