/-
  TDLean.Constructive.CxLiTheta -- **W1033: the moments of the two theta terms on a piece** (move 14, L2).

  For `g_v(x) = e^{vx − πeˣ} + e^{vx − 4πeˣ}` (`Cx.gT`), `Re v ≤ 1/2`, and a piece `[m − δ, m + δ] ⊂ [0, 3]`,
  the cubic Taylor model of each term (`Cx.quart_rem`, W564) and the moment rule of W1032 give, for every `k`,

      | ∫_{m−δ}^{m+δ} xᵏ g_v(x) dx − Σ_{i ≤ 3} e_i J_{k,i} | ≤ (2/5)(K₀ + K₁)(m+δ)ᵏ δ⁵,
      J_{k,i} = ∫_{m−δ}^{m+δ} xᵏ (x − m)ⁱ dx  (exact rationals, `Cx.liJ`),

  with `e_i` the Taylor coefficients of `g_v` at `m` (`Cx.li_piece_gT`, `Cx.li_piece_J`). The integrals `J_{k,i}` are
  computed in the `(x − m)`-basis, so the radii of the coefficients are not amplified by cancellation.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiPoly
import TDLean.Constructive.CxThetaTrunc
import TDLean.Constructive.CxThetaQuart
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The Taylor coefficients of a theta term at `m` -/

/-- `Φ_c(m)`, `y_c = π(c+1)²eᵐ` and `a_c = v − y_c`. -/
abbrev liPh (v : Cx) (c : Nat) (m : Q) : Cx := thPhi v (R.exp (R.Lm c)) (R.ofQ m)
abbrev liY (c : Nat) (m : Q) : Cx := ofR (R.exp (R.Lm c) * R.exp (R.ofQ m))
abbrev liA (v : Cx) (c : Nat) (m : Q) : Cx := v + -liY c m

/-- The coefficients `e_i` of `(x − m)ⁱ` (`e₂, e₃` carry `1/2, 1/6`). -/
abbrev liE0 (v : Cx) (c : Nat) (m : Q) : Cx := liPh v c m
abbrev liE1 (v : Cx) (c : Nat) (m : Q) : Cx := liA v c m * liPh v c m
abbrev liE2 (v : Cx) (c : Nat) (m : Q) : Cx :=
  ((liA v c m * liA v c m + -liY c m) * liPh v c m) * ofR (R.ofQ (invSucc 1))
abbrev liE3 (v : Cx) (c : Nat) (m : Q) : Cx :=
  ((liA v c m * liA v c m * liA v c m + -(liA v c m * liY c m + liA v c m * liY c m + liA v c m * liY c m) +
    -liY c m) * liPh v c m) * ofR (R.ofQ (invSucc 5))

theorem li_quart_alg (X B A1 A2 A3 : Cx) (y : R) :
    Eqv (X + -(B + A1 * ofR y + (A2 * ofR (R.ofQ (invSucc 1))) * ofR (y * y) +
        (A3 * ofR (R.ofQ (invSucc 5))) * ofR (y * y * y)))
      (X + -B + -(A1 * ofR y) + -(A2 * ofR (y * y * R.ofQ (invSucc 1))) +
        -(A3 * ofR (y * y * y * R.ofQ (invSucc 5)))) :=
  ⟨RE.eqv [(X).re, (X).im, (B).re, (B).im, (A1).re, (A1).im, (A2).re, (A2).im, (A3).re, (A3).im, y]
      (e1 := (.add (.var 0) (.neg (.add (.add (.add (.var 2) (.add (.mul (.var 4) (.var 10)) (.neg (.mul (.var 5) (.const 0))))) (.add (.mul (.add (.mul (.var 6) (.const (invSucc 1))) (.neg (.mul (.var 7) (.const 0)))) (.mul (.var 10) (.var 10))) (.neg (.mul (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.const (invSucc 1)))) (.const 0))))) (.add (.mul (.add (.mul (.var 8) (.const (invSucc 5))) (.neg (.mul (.var 9) (.const 0)))) (.mul (.mul (.var 10) (.var 10)) (.var 10))) (.neg (.mul (.add (.mul (.var 8) (.const 0)) (.mul (.var 9) (.const (invSucc 5)))) (.const 0))))))))
      (e2 := (.add (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 10)) (.neg (.mul (.var 5) (.const 0)))))) (.neg (.add (.mul (.var 6) (.mul (.mul (.var 10) (.var 10)) (.const (invSucc 1)))) (.neg (.mul (.var 7) (.const 0)))))) (.neg (.add (.mul (.var 8) (.mul (.mul (.mul (.var 10) (.var 10)) (.var 10)) (.const (invSucc 5)))) (.neg (.mul (.var 9) (.const 0)))))))
      fun v => by qrc,
    RE.eqv [(X).re, (X).im, (B).re, (B).im, (A1).re, (A1).im, (A2).re, (A2).im, (A3).re, (A3).im, y]
      (e1 := (.add (.var 1) (.neg (.add (.add (.add (.var 3) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 10)))) (.add (.mul (.add (.mul (.var 6) (.const (invSucc 1))) (.neg (.mul (.var 7) (.const 0)))) (.const 0)) (.mul (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.const (invSucc 1)))) (.mul (.var 10) (.var 10))))) (.add (.mul (.add (.mul (.var 8) (.const (invSucc 5))) (.neg (.mul (.var 9) (.const 0)))) (.const 0)) (.mul (.add (.mul (.var 8) (.const 0)) (.mul (.var 9) (.const (invSucc 5)))) (.mul (.mul (.var 10) (.var 10)) (.var 10))))))))
      (e2 := (.add (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.var 10))))) (.neg (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.mul (.mul (.var 10) (.var 10)) (.const (invSucc 1))))))) (.neg (.add (.mul (.var 8) (.const 0)) (.mul (.var 9) (.mul (.mul (.mul (.var 10) (.var 10)) (.var 10)) (.const (invSucc 5))))))))
      fun v => by qrc⟩

set_option maxHeartbeats 2000000 in
theorem li_T3add_alg (g0 g1 a0 a1 a2 a3 b0 b1 b2 b3 : Cx) (y : R) :
    Eqv ((g0 + g1) + -((a0 + b0) + (a1 + b1) * ofR y + (a2 + b2) * ofR (y * y) + (a3 + b3) * ofR (y * y * y)))
      ((g0 + -(a0 + a1 * ofR y + a2 * ofR (y * y) + a3 * ofR (y * y * y))) +
        (g1 + -(b0 + b1 * ofR y + b2 * ofR (y * y) + b3 * ofR (y * y * y)))) :=
  ⟨RE.eqv [(g0).re, (g0).im, (g1).re, (g1).im, (a0).re, (a0).im, (a1).re, (a1).im, (a2).re, (a2).im, (a3).re, (a3).im, (b0).re, (b0).im, (b1).re, (b1).im, (b2).re, (b2).im, (b3).re, (b3).im, y]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.add (.add (.add (.var 4) (.var 12)) (.add (.mul (.add (.var 6) (.var 14)) (.var 20)) (.neg (.mul (.add (.var 7) (.var 15)) (.const 0))))) (.add (.mul (.add (.var 8) (.var 16)) (.mul (.var 20) (.var 20))) (.neg (.mul (.add (.var 9) (.var 17)) (.const 0))))) (.add (.mul (.add (.var 10) (.var 18)) (.mul (.mul (.var 20) (.var 20)) (.var 20))) (.neg (.mul (.add (.var 11) (.var 19)) (.const 0))))))))
      (e2 := (.add (.add (.var 0) (.neg (.add (.add (.add (.var 4) (.add (.mul (.var 6) (.var 20)) (.neg (.mul (.var 7) (.const 0))))) (.add (.mul (.var 8) (.mul (.var 20) (.var 20))) (.neg (.mul (.var 9) (.const 0))))) (.add (.mul (.var 10) (.mul (.mul (.var 20) (.var 20)) (.var 20))) (.neg (.mul (.var 11) (.const 0))))))) (.add (.var 2) (.neg (.add (.add (.add (.var 12) (.add (.mul (.var 14) (.var 20)) (.neg (.mul (.var 15) (.const 0))))) (.add (.mul (.var 16) (.mul (.var 20) (.var 20))) (.neg (.mul (.var 17) (.const 0))))) (.add (.mul (.var 18) (.mul (.mul (.var 20) (.var 20)) (.var 20))) (.neg (.mul (.var 19) (.const 0)))))))))
      fun v => by qrc,
    RE.eqv [(g0).re, (g0).im, (g1).re, (g1).im, (a0).re, (a0).im, (a1).re, (a1).im, (a2).re, (a2).im, (a3).re, (a3).im, (b0).re, (b0).im, (b1).re, (b1).im, (b2).re, (b2).im, (b3).re, (b3).im, y]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.add (.add (.add (.var 5) (.var 13)) (.add (.mul (.add (.var 6) (.var 14)) (.const 0)) (.mul (.add (.var 7) (.var 15)) (.var 20)))) (.add (.mul (.add (.var 8) (.var 16)) (.const 0)) (.mul (.add (.var 9) (.var 17)) (.mul (.var 20) (.var 20))))) (.add (.mul (.add (.var 10) (.var 18)) (.const 0)) (.mul (.add (.var 11) (.var 19)) (.mul (.mul (.var 20) (.var 20)) (.var 20))))))))
      (e2 := (.add (.add (.var 1) (.neg (.add (.add (.add (.var 5) (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.var 20)))) (.add (.mul (.var 8) (.const 0)) (.mul (.var 9) (.mul (.var 20) (.var 20))))) (.add (.mul (.var 10) (.const 0)) (.mul (.var 11) (.mul (.mul (.var 20) (.var 20)) (.var 20))))))) (.add (.var 3) (.neg (.add (.add (.add (.var 13) (.add (.mul (.var 14) (.const 0)) (.mul (.var 15) (.var 20)))) (.add (.mul (.var 16) (.const 0)) (.mul (.var 17) (.mul (.var 20) (.var 20))))) (.add (.mul (.var 18) (.const 0)) (.mul (.var 19) (.mul (.mul (.var 20) (.var 20)) (.var 20)))))))))
      fun v => by qrc⟩

/-- **The cubic model of one theta term**, in the form of `Cx.li_piece`. -/
theorem li_term_rem {v : Cx} {Nv : Q} (hv : R.Le (norm v) (R.ofQ Nv)) (c : Nat) {x : R} {m δ Ce Fm eδ eA : Q}
    (hx0 : R.Le (R.ofQ 0) x) (hh : R.Le (R.abs (x + -R.ofQ m)) (R.ofQ δ))
    (hCe : R.Le (R.exp (R.Lm c) * R.exp (R.ofQ m)) (R.ofQ Ce)) (hF : R.Le (norm (liPh v c m)) (R.ofQ Fm))
    (heδ : R.Le (R.exp (R.ofQ δ)) (R.ofQ eδ)) (heA : R.Le (R.exp (R.ofQ ((Nv + Ce * eδ) * δ))) (R.ofQ eA)) :
    R.Le (norm (thTc v c x + -liT3 (liE0 v c m) (liE1 v c m) (liE2 v c m) (liE3 v c m) m x))
      (R.ofQ (quartK Nv Ce Fm eδ eA) * ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m))) := by
  have hC : R.Le (R.ofQ 0) (R.exp (R.Lm c)) := R.exp_nonneg _
  have q := quart_rem hC hh hv hCe hF heδ heA
  have e1 : Eqv (thTc v c x) (thPhi v (R.exp (R.Lm c)) x) := thT_respects_u v c (R.rpos_of_nonneg hx0)
  exact R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects e1 (eqv_refl _)) (li_quart_alg _ _ _ _ _ _))) q

/-! ## Bounds of the two terms on `[−3, 3]` -/

theorem li_e32_le : R.Le (R.exp (R.ofQ (mq 3 * invSucc 1))) (R.ofQ (mq 5)) :=
  R.le_trans (expEnc_spec (x := mq 3 * invSucc 1) (K := 20) (by decide +kernel)).2 (R.ofQ_le (by decide +kernel))

theorem li_thTc_bd {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) (c : Nat) (u : R)
    (hu : R.Le (R.abs u) (R.ofQ (mq 3))) : R.Le (norm (thTc v c u)) (R.ofQ (mq 10)) := by
  have hr0 := rpos_ge0 u
  have hr3 : R.Le (R.rpos u) (R.ofQ (mq 3)) := by
    refine R.le_trans (R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) ?_) hu
    show R.Le (R.ofQ (invSucc 1) * (u + R.abs u)) (R.abs u)
    have hl : R.Le u (R.abs u) := R.le_abs_self' u
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.add_le_add hl (R.le_refl _)))
      (R.le_of_eqv (RE.eqv [R.abs u] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0)
        fun v => by qrh2))
  have hre := re_thV hv hr0 c
  have hpi : R.Le (R.ofQ 0) (R.pi * (R.ofQ (mq (c + 1)) * R.ofQ (mq (c + 1))) * R.exp (R.rpos u)) :=
    R.mul_nonneg (R.mul_nonneg (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) pi_ge_cert2)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))) (R.exp_nonneg _)
  have hle : R.Le (v * ofR (R.rpos u) + -ofR (R.exp (R.Lm c) * R.exp (R.rpos u))).re (R.ofQ (mq 3 * invSucc 1)) := by
    refine R.le_trans hre (R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hr3)
      (R.neg_le_neg hpi)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (invSucc 1)) (.const (mq 3)))
        (.neg (.const 0))) (e2 := .const (mq 3 * invSucc 1)) fun v => by qrh2)))
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_trans (R.exp_mono hle) li_e32_le)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq 5)))
      (e2 := .const (mq 10)) fun v => by qrh2)))

theorem li_gT_bd {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) (u : R)
    (hu : R.Le (R.abs u) (R.ofQ (mq 3))) : R.Le (norm (gT v u)) (R.ofQ (mq 20)) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (li_thTc_bd hv 0 u hu) (li_thTc_bd hv 1 u hu))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 10)) (.const (mq 10))) (e2 := .const (mq 20)) fun v => by qrh2)))

/-- The integrand `xᵏ g_v(x)` on `[−3, 3]`. -/
abbrev li_uci_kgT {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) (k : Nat) :=
  li_uci_mul (li_pw_locuc k 3) (gT_uci v) (fun u hu => li_pw_bd k u hu) (li_gT_bd hv)

/-! ## The piece -/

theorem li_q_add0 (m : Q) : Q.Eqv (m + 0) m := by
  unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; iring

theorem li_quartK_nonneg {Nv Ce Fm eδ eA : Q} (h1 : Q.Le 0 Nv) (h2 : Q.Le 0 Ce) (h3 : Q.Le 0 Fm) (h4 : Q.Le 0 eδ)
    (h5 : Q.Le 0 eA) : Q.Le 0 (quartK Nv Ce Fm eδ eA) := by
  have hA : Q.Le 0 (Nv + Ce * eδ) := add_nonneg h1 (Q.mul_nonneg h2 h4)
  have hB : Q.Le 0 (Nv + Ce) := add_nonneg h1 h2
  unfold quartK
  exact Q.mul_nonneg h3 (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hA hA) hA) hA)) h5)
    (Q.mul_nonneg h2 (Q.mul_nonneg (invSucc_nonneg _) h4)))
    (Q.mul_nonneg (Q.mul_nonneg hB h2) (Q.mul_nonneg (invSucc_nonneg _) h4)))
    (Q.mul_nonneg (Q.mul_nonneg h2 h2) (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg h4 h4))))
    (Q.mul_nonneg (Q.mul_nonneg h2 h4) (Q.mul_nonneg (invSucc_nonneg _) (add_nonneg (add_nonneg
      (Q.mul_nonneg hA hA) (Q.mul_nonneg hA hB)) (Q.mul_nonneg hB hB)))))

theorem li_abs_m {m δ : Q} (hδ : Q.Le 0 δ) (h0 : Q.Le 0 (m + -δ)) (h3 : Q.Le (m + δ) (mq 3)) :
    Q.Le (Q.abs m) (mq 3) ∧ Q.Le (Q.abs (m + -δ)) (mq 3) ∧ Q.Le (Q.abs (m + δ)) (mq 3) := by
  have hmd : Q.Le (m + -δ) m := Q.le_trans (Q.add_le_add (Q.le_refl m) (Q.le_trans (Q.neg_le_neg' hδ)
    (Q.le_of_eqv neg0_eqv))) (Q.le_of_eqv (li_q_add0 m))
  have hdm : Q.Le m (m + δ) := Q.le_trans (Q.le_of_eqv (Q.eqv_symm (li_q_add0 m))) (Q.add_le_add (Q.le_refl m) hδ)
  have hm0 : Q.Le 0 m := Q.le_trans h0 hmd
  refine ⟨?_, ?_, ?_⟩
  · exact Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg hm0)) (Q.le_trans hdm h3)
  · exact Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg h0)) (Q.le_trans hmd (Q.le_trans hdm h3))
  · exact Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_trans hm0 hdm))) h3

/-- **The `k`-th moment of the two theta terms on a piece** `[m − δ, m + δ] ⊂ [0, 3]`. -/
theorem li_piece_gT {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) {Nv : Q} (hNv : R.Le (norm v) (R.ofQ Nv))
    {m δ : Q} (hδ : Q.Le 0 δ) (h0 : Q.Le 0 (m + -δ)) (h3 : Q.Le (m + δ) (mq 3))
    {Ce0 Ce1 Fm0 Fm1 eδ eA0 eA1 : Q}
    (hCe0 : R.Le (R.exp (R.Lm 0) * R.exp (R.ofQ m)) (R.ofQ Ce0)) (hF0 : R.Le (norm (liPh v 0 m)) (R.ofQ Fm0))
    (hCe1 : R.Le (R.exp (R.Lm 1) * R.exp (R.ofQ m)) (R.ofQ Ce1)) (hF1 : R.Le (norm (liPh v 1 m)) (R.ofQ Fm1))
    (heδ : R.Le (R.exp (R.ofQ δ)) (R.ofQ eδ)) (heA0 : R.Le (R.exp (R.ofQ ((Nv + Ce0 * eδ) * δ))) (R.ofQ eA0))
    (heA1 : R.Le (R.exp (R.ofQ ((Nv + Ce1 * eδ) * δ))) (R.ofQ eA1)) (k : Nat) :
    R.Le (norm (intI (fun x => ofR (R.pw x k) * gT v x) (li_uci_kgT hv k) (li_abs_m hδ h0 h3).2.1 (li_abs_m hδ h0 h3).2.2 +
        -(lantiQ (liE (liE0 v 0 m + liE0 v 1 m) (liE1 v 0 m + liE1 v 1 m) (liE2 v 0 m + liE2 v 1 m)
            (liE3 v 0 m + liE3 v 1 m) m) k (m + δ) +
          -lantiQ (liE (liE0 v 0 m + liE0 v 1 m) (liE1 v 0 m + liE1 v 1 m) (liE2 v 0 m + liE2 v 1 m)
            (liE3 v 0 m + liE3 v 1 m) m) k (m + -δ))))
      (R.ofQ ((quartK Nv Ce0 Fm0 eδ eA0 + quartK Nv Ce1 Fm1 eδ eA1) * liPq (m + δ) k * (δ * δ * δ * δ * δ) *
        (invSucc 4 + invSucc 4))) := by
  obtain ⟨hm, ha, hb⟩ := li_abs_m hδ h0 h3
  have nn : ∀ {x : R} {q : Q}, R.Le (R.ofQ 0) x → R.Le x (R.ofQ q) → Q.Le 0 q := fun h1 h2 =>
    R.ofQ_le_reflect (R.le_trans h1 h2)
  have hNv0 := nn (norm_nonneg _) hNv
  have heδ0 := nn (R.exp_nonneg _) heδ
  have hK0 : Q.Le 0 (quartK Nv Ce0 Fm0 eδ eA0 + quartK Nv Ce1 Fm1 eδ eA1) :=
    add_nonneg (li_quartK_nonneg hNv0 (nn (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)) hCe0)
      (nn (norm_nonneg _) hF0) heδ0 (nn (R.exp_nonneg _) heA0))
      (li_quartK_nonneg hNv0 (nn (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)) hCe1)
      (nn (norm_nonneg _) hF1) heδ0 (nn (R.exp_nonneg _) heA1))
  refine li_piece (gT_uci v) (li_gT_bd hv) (fun x y h => gT_respT v h) (by decide) hδ h0 hm ha hb _ _ _ _ hK0
    (fun x hx1 hx2 => ?_) k
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le h0) hx1
  have hh : R.Le (R.abs (x + -R.ofQ m)) (R.ofQ δ) := by
    refine R.abs_le_of_both (R.le_trans (R.add_le_add hx2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (m + δ)) (.neg (.const m))) (e2 := .const δ) fun v => by qrc)))
      (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const m))))
        (e2 := .add (.const m) (.neg (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _)
          (R.neg_le_neg hx1)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const m) (.neg (.const (m + -δ))))
            (e2 := .const δ) fun v => by qrc))))
  have r0 := li_term_rem hNv 0 hx0 hh hCe0 hF0 heδ heA0
  have r1 := li_term_rem hNv 1 hx0 hh hCe1 hF1 heδ heA1
  refine R.le_of_eqv_of_le (norm_respects (li_T3add_alg _ _ _ _ _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add r0 r1) (R.le_of_eqv ?_)))
  generalize x + -R.ofQ m = u
  exact RE.eqv [u] (e1 := .add (.mul (.const (quartK Nv Ce0 Fm0 eδ eA0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)))
      (.mul (.const (quartK Nv Ce1 Fm1 eδ eA1)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))))
    (e2 := .mul (.const (quartK Nv Ce0 Fm0 eδ eA0 + quartK Nv Ce1 Fm1 eδ eA1)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)))
    fun v => by qrc

/-! ## The integrals in the `(x − m)`-basis -/

set_option maxHeartbeats 4000000 in
theorem li_J_alg (e0 e1 e2 e3 : Cx) (m A0 A1 A2 A3 B0 B1 B2 B3 : Q) :
    Eqv (((e0 + -(ofR (R.ofQ m) * e1) + ofR (R.ofQ (m * m)) * e2 + -(ofR (R.ofQ (m * m * m)) * e3)) * ofR (R.ofQ A0) +
        ((e1 + -(ofR (R.ofQ (mq 2 * m)) * e2) + ofR (R.ofQ (mq 3 * m * m)) * e3) * ofR (R.ofQ A1) +
        ((e2 + -(ofR (R.ofQ (mq 3 * m)) * e3)) * ofR (R.ofQ A2) + (e3 * ofR (R.ofQ A3) + ofR (R.ofQ 0))))) +
      -((e0 + -(ofR (R.ofQ m) * e1) + ofR (R.ofQ (m * m)) * e2 + -(ofR (R.ofQ (m * m * m)) * e3)) * ofR (R.ofQ B0) +
        ((e1 + -(ofR (R.ofQ (mq 2 * m)) * e2) + ofR (R.ofQ (mq 3 * m * m)) * e3) * ofR (R.ofQ B1) +
        ((e2 + -(ofR (R.ofQ (mq 3 * m)) * e3)) * ofR (R.ofQ B2) + (e3 * ofR (R.ofQ B3) + ofR (R.ofQ 0))))))
      (e0 * ofR (R.ofQ (A0 + -B0)) + e1 * ofR (R.ofQ (-(m * (A0 + -B0)) + (A1 + -B1))) +
        e2 * ofR (R.ofQ (m * m * (A0 + -B0) + -(mq 2 * m * (A1 + -B1)) + (A2 + -B2))) +
        e3 * ofR (R.ofQ (-(m * m * m * (A0 + -B0)) + mq 3 * m * m * (A1 + -B1) + -(mq 3 * m * (A2 + -B2)) + (A3 + -B3)))) :=
  ⟨RE.eqv [(e0).re, (e0).im, (e1).re, (e1).im, (e2).re, (e2).im, (e3).re, (e3).im]
      (e1 := (.add (.add (.add (.mul (.add (.add (.add (.var 0) (.neg (.add (.mul (.const m) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))) (.add (.mul (.const (m * m)) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.add (.mul (.const (m * m * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7)))))) (.const A0)) (.neg (.mul (.add (.add (.add (.var 1) (.neg (.add (.mul (.const m) (.var 3)) (.mul (.const 0) (.var 2))))) (.add (.mul (.const (m * m)) (.var 5)) (.mul (.const 0) (.var 4)))) (.neg (.add (.mul (.const (m * m * m)) (.var 7)) (.mul (.const 0) (.var 6))))) (.const 0)))) (.add (.add (.mul (.add (.add (.var 2) (.neg (.add (.mul (.const (mq 2 * m)) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))) (.add (.mul (.const (mq 3 * m * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7))))) (.const A1)) (.neg (.mul (.add (.add (.var 3) (.neg (.add (.mul (.const (mq 2 * m)) (.var 5)) (.mul (.const 0) (.var 4))))) (.add (.mul (.const (mq 3 * m * m)) (.var 7)) (.mul (.const 0) (.var 6)))) (.const 0)))) (.add (.add (.mul (.add (.var 4) (.neg (.add (.mul (.const (mq 3 * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7)))))) (.const A2)) (.neg (.mul (.add (.var 5) (.neg (.add (.mul (.const (mq 3 * m)) (.var 7)) (.mul (.const 0) (.var 6))))) (.const 0)))) (.add (.add (.mul (.var 6) (.const A3)) (.neg (.mul (.var 7) (.const 0)))) (.const 0))))) (.neg (.add (.add (.mul (.add (.add (.add (.var 0) (.neg (.add (.mul (.const m) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))) (.add (.mul (.const (m * m)) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.add (.mul (.const (m * m * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7)))))) (.const B0)) (.neg (.mul (.add (.add (.add (.var 1) (.neg (.add (.mul (.const m) (.var 3)) (.mul (.const 0) (.var 2))))) (.add (.mul (.const (m * m)) (.var 5)) (.mul (.const 0) (.var 4)))) (.neg (.add (.mul (.const (m * m * m)) (.var 7)) (.mul (.const 0) (.var 6))))) (.const 0)))) (.add (.add (.mul (.add (.add (.var 2) (.neg (.add (.mul (.const (mq 2 * m)) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))) (.add (.mul (.const (mq 3 * m * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7))))) (.const B1)) (.neg (.mul (.add (.add (.var 3) (.neg (.add (.mul (.const (mq 2 * m)) (.var 5)) (.mul (.const 0) (.var 4))))) (.add (.mul (.const (mq 3 * m * m)) (.var 7)) (.mul (.const 0) (.var 6)))) (.const 0)))) (.add (.add (.mul (.add (.var 4) (.neg (.add (.mul (.const (mq 3 * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7)))))) (.const B2)) (.neg (.mul (.add (.var 5) (.neg (.add (.mul (.const (mq 3 * m)) (.var 7)) (.mul (.const 0) (.var 6))))) (.const 0)))) (.add (.add (.mul (.var 6) (.const B3)) (.neg (.mul (.var 7) (.const 0)))) (.const 0))))))))
      (e2 := (.add (.add (.add (.add (.mul (.var 0) (.const (A0 + -B0))) (.neg (.mul (.var 1) (.const 0)))) (.add (.mul (.var 2) (.const (-(m * (A0 + -B0)) + (A1 + -B1)))) (.neg (.mul (.var 3) (.const 0))))) (.add (.mul (.var 4) (.const (m * m * (A0 + -B0) + -(mq 2 * m * (A1 + -B1)) + (A2 + -B2)))) (.neg (.mul (.var 5) (.const 0))))) (.add (.mul (.var 6) (.const (-(m * m * m * (A0 + -B0)) + mq 3 * m * m * (A1 + -B1) + -(mq 3 * m * (A2 + -B2)) + (A3 + -B3)))) (.neg (.mul (.var 7) (.const 0))))))
      fun v => by qrc,
    RE.eqv [(e0).re, (e0).im, (e1).re, (e1).im, (e2).re, (e2).im, (e3).re, (e3).im]
      (e1 := (.add (.add (.add (.mul (.add (.add (.add (.var 0) (.neg (.add (.mul (.const m) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))) (.add (.mul (.const (m * m)) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.add (.mul (.const (m * m * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7)))))) (.const 0)) (.mul (.add (.add (.add (.var 1) (.neg (.add (.mul (.const m) (.var 3)) (.mul (.const 0) (.var 2))))) (.add (.mul (.const (m * m)) (.var 5)) (.mul (.const 0) (.var 4)))) (.neg (.add (.mul (.const (m * m * m)) (.var 7)) (.mul (.const 0) (.var 6))))) (.const A0))) (.add (.add (.mul (.add (.add (.var 2) (.neg (.add (.mul (.const (mq 2 * m)) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))) (.add (.mul (.const (mq 3 * m * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7))))) (.const 0)) (.mul (.add (.add (.var 3) (.neg (.add (.mul (.const (mq 2 * m)) (.var 5)) (.mul (.const 0) (.var 4))))) (.add (.mul (.const (mq 3 * m * m)) (.var 7)) (.mul (.const 0) (.var 6)))) (.const A1))) (.add (.add (.mul (.add (.var 4) (.neg (.add (.mul (.const (mq 3 * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7)))))) (.const 0)) (.mul (.add (.var 5) (.neg (.add (.mul (.const (mq 3 * m)) (.var 7)) (.mul (.const 0) (.var 6))))) (.const A2))) (.add (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.const A3))) (.const 0))))) (.neg (.add (.add (.mul (.add (.add (.add (.var 0) (.neg (.add (.mul (.const m) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))) (.add (.mul (.const (m * m)) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.add (.mul (.const (m * m * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7)))))) (.const 0)) (.mul (.add (.add (.add (.var 1) (.neg (.add (.mul (.const m) (.var 3)) (.mul (.const 0) (.var 2))))) (.add (.mul (.const (m * m)) (.var 5)) (.mul (.const 0) (.var 4)))) (.neg (.add (.mul (.const (m * m * m)) (.var 7)) (.mul (.const 0) (.var 6))))) (.const B0))) (.add (.add (.mul (.add (.add (.var 2) (.neg (.add (.mul (.const (mq 2 * m)) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))) (.add (.mul (.const (mq 3 * m * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7))))) (.const 0)) (.mul (.add (.add (.var 3) (.neg (.add (.mul (.const (mq 2 * m)) (.var 5)) (.mul (.const 0) (.var 4))))) (.add (.mul (.const (mq 3 * m * m)) (.var 7)) (.mul (.const 0) (.var 6)))) (.const B1))) (.add (.add (.mul (.add (.var 4) (.neg (.add (.mul (.const (mq 3 * m)) (.var 6)) (.neg (.mul (.const 0) (.var 7)))))) (.const 0)) (.mul (.add (.var 5) (.neg (.add (.mul (.const (mq 3 * m)) (.var 7)) (.mul (.const 0) (.var 6))))) (.const B2))) (.add (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.const B3))) (.const 0))))))))
      (e2 := (.add (.add (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (A0 + -B0)))) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const (-(m * (A0 + -B0)) + (A1 + -B1)))))) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const (m * m * (A0 + -B0) + -(mq 2 * m * (A1 + -B1)) + (A2 + -B2)))))) (.add (.mul (.var 6) (.const 0)) (.mul (.var 7) (.const (-(m * m * m * (A0 + -B0)) + mq 3 * m * m * (A1 + -B1) + -(mq 3 * m * (A2 + -B2)) + (A3 + -B3)))))))
      fun v => by qrc⟩

/-- `x^{k+1}/(k+1)` at `q`. -/
abbrev liAq (k : Nat) (q : Q) : Q := invSucc k * liPq q (k + 1)
/-- `D_t = ∫_{m−δ}^{m+δ} x^{k+t}`. -/
abbrev liDq (k : Nat) (m δ : Q) : Q := liAq k (m + δ) + -liAq k (m + -δ)

/-- **`J_{k,i} = ∫_{m−δ}^{m+δ} xᵏ (x − m)ⁱ dx`**, `i = 0, …, 3`. -/
def liJ (k : Nat) (m δ : Q) : Nat → Q
  | 0 => liDq k m δ
  | 1 => -(m * liDq k m δ) + liDq (k + 1) m δ
  | 2 => m * m * liDq k m δ + -(mq 2 * m * liDq (k + 1) m δ) + liDq (k + 1 + 1) m δ
  | _ => -(m * m * m * liDq k m δ) + mq 3 * m * m * liDq (k + 1) m δ + -(mq 3 * m * liDq (k + 1 + 1) m δ) +
      liDq (k + 1 + 1 + 1) m δ

/-- **The moment of the cubic model in the `(x − m)`-basis.** -/
theorem li_piece_J (e0 e1 e2 e3 : Cx) (k : Nat) (m δ : Q) :
    Eqv (lantiQ (liE e0 e1 e2 e3 m) k (m + δ) + -lantiQ (liE e0 e1 e2 e3 m) k (m + -δ))
      (e0 * ofR (R.ofQ (liJ k m δ 0)) + e1 * ofR (R.ofQ (liJ k m δ 1)) + e2 * ofR (R.ofQ (liJ k m δ 2)) +
        e3 * ofR (R.ofQ (liJ k m δ 3))) :=
  li_J_alg e0 e1 e2 e3 m _ _ _ _ _ _ _ _

end Cx

end TDLean.Constructive
