/-
  TDLean.PureReal.CXiOnRH308 -- **H368: every zero of `ξ` on the line implies RH, hence `RH ↔ XiOnLine`,
  `RH ↔ Θ ≤ ½` and the Π⁰₁ form, with no axioms at all** (the pure counterparts of `Cx.rh_iff_xi_online` (W808),
  `Cx.rh_iff_zcut` (W809) and `Cx.rh_iff_zcert` (W814); reformulations, RH stays open).

  The converse direction is proved by the Hurwitz dichotomy instead of the uniform route of the Constructive tower:
  * **`C.xi_low_at`**: under `XiOnLine`, `ξ` is apart from `0` at every point off the critical line. A chain of
    Hurwitz centres from `ξ(½) = ½` (`C.zc_chain`) reaches a rational centre next to the point; there the closeness
    test either fails (then `‖ξ‖ ≥ 1/A` on the inner square, which contains the point) or finds an exact zero within
    `13/20` of a window unit, which is off the line and contradicts `XiOnLine`.
  * **`C.xi_online_rh`**: near `s = 1`, `(s − 1)ζ(s) = 1 + (s − 1)η(s)` is close to `1`; away from it,
    `ξ(w) = w·π^{−w}Γ(w)·(s − 1)ζ(s)` (`s = 2w`) with the first three factors bounded above (`C.Gam_le`,
    `C.n1_cexp_le`), so the lower bound of `C.xi_low_at` passes to `(s − 1)ζ(s)`.
  * **`C.rh_iff_xi_online`**, **`C.rh_iff_zcut`** (`RH ↔ ∀ q > 1/4, ¬ ZCut q`) and **`C.rh_iff_zcert`**
    (`RH ↔` no zero certificate to the right of the line passes).

  Guards: `TDLean/Audit/PureRealWave468.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZCertComp308
import TDLean.PureReal.CRHXi308
import TDLean.PureReal.CMellin
import TDLean.PureReal.CGamFac308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Off the line, `ξ` is apart from `0` (under `XiOnLine`) -/

/-- The real part of a scaled point: `Re(c + r v) = σ + r Re v`. -/
theorem xo_re (σ y0 r : Q) (v : C) : R.Eqv (ctr σ y0 + ofR (R.ofQ r) * v).re (R.ofQ σ + R.ofQ r * v.re) :=
  RE.eqv [v.re, v.im] (e1 := .add (.const σ) (.add (.mul (.const r) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
    (e2 := .add (.const σ) (.mul (.const r) (.var 0))) fun vv => by
      dsimp only [RE.ev]; generalize vv 0 = a; generalize vv 1 = b; pring

/-- `1/(M+1) ≤ (13/20)/(16M+16)` is false. -/
theorem xo_qfalse (M : Nat) (h : Q.Le (invSucc M) (invSucc (16 * M + 15) * (q15 + q920))) : False := by
  have e1 : Q.Eqv (invSucc M) (qn 320 * invSucc (320 * M + 319)) := by pring
  have e2 : Q.Eqv (invSucc (16 * M + 15) * (q15 + q920)) (qn 13 * invSucc (320 * M + 319)) := by
    unfold q15 q920; pring
  have h1 : Q.Le (qn 320 * invSucc (320 * M + 319)) (qn 13 * invSucc (320 * M + 319)) :=
    Q.le_of_eqv_of_le e1 (Q.le_of_le_of_eqv h e2)
  have h2 : Q.Le (qn 307 * invSucc (320 * M + 319) + qn 13 * invSucc (320 * M + 319)) (0 + qn 13 * invSucc (320 * M + 319)) :=
    Q.le_of_eqv_of_le (show Q.Eqv (qn 320 * invSucc (320 * M + 319)) (qn 307 * invSucc (320 * M + 319) + qn 13 * invSucc (320 * M + 319)) by
      generalize invSucc (320 * M + 319) = I; pring)
      (Q.le_of_le_of_eqv h1 (show Q.Eqv (qn 13 * invSucc (320 * M + 319)) (0 + qn 13 * invSucc (320 * M + 319)) by
        generalize invSucc (320 * M + 319) = I; pring))
  have h3 := Q.le_of_add_le_add_right h2
  exact Q.not_lt_of_le (Q.le_trans (qms_one (320 * M + 319) (Nat.le_add_left 1 306)) h3) (Q.invSucc_pos _)

/-- **The contradiction**: a zero at `σ + rV` on the line and a point `σ + rX` at distance `≥ 1/(M+1)` from the line,
  with `|X| ≤ 1/5`, `|V| ≤ 9/20`, `r = 1/(16M+16)`. -/
theorem xo_contra {a z X V : R} {M : Nat} {σ : Q}
    (ha : R.Eqv a (R.ofQ σ + R.ofQ (invSucc (16 * M + 15)) * X))
    (hz : R.Eqv z (R.ofQ σ + R.ofQ (invSucc (16 * M + 15)) * V))
    (hX : R.Le (R.abs X) (R.ofQ q15)) (hV : R.Le (R.abs V) (R.ofQ q920))
    (hz4 : R.Eqv z (R.ofQ (invSucc 3)))
    (hoff : R.Le (R.ofQ (invSucc M)) (R.abs (a + -R.ofQ (invSucc 3)))) : False := by
  have e : R.Eqv (a + -R.ofQ (invSucc 3)) (R.ofQ (invSucc (16 * M + 15)) * (X + -V)) := by
    refine R.eqv_trans (R.add_respects ha (R.neg_respects (R.eqv_trans (R.eqv_symm hz4) hz))) ?_
    exact RE.eqv [X, V] (e1 := .add (.add (.const σ) (.mul (.const (invSucc (16 * M + 15))) (.var 0)))
      (.neg (.add (.const σ) (.mul (.const (invSucc (16 * M + 15))) (.var 1)))))
      (e2 := .mul (.const (invSucc (16 * M + 15))) (.add (.var 0) (.neg (.var 1)))) fun vv => by
        dsimp only [RE.ev]; generalize vv 0 = x; generalize vv 1 = y; generalize invSucc (16 * M + 15) = r; pring
  have hXV : R.Le (R.abs (X + -V)) (R.ofQ (q15 + q920)) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hX (R.le_of_eqv_of_le (R.abs_neg_eqv _) hV)) (R.le_of_eqv R.ofQ_add))
  have hb : R.Le (R.abs (a + -R.ofQ (invSucc 3))) (R.ofQ (invSucc (16 * M + 15) * (q15 + q920))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects e) (R.abs_mul_eqv _ _))) ?_
    refine R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg _))) (R.eqv_refl _))) ?_
    exact R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hXV) (R.le_of_eqv (R.ofQ_mulE _ _))
  exact xo_qfalse M (R.le_of_ofQ_le (R.le_trans hoff hb))

/-- **Under `XiOnLine`, `ξ` is apart from `0` off the critical line**: `|Re w − 1/4| ≥ 1/(M+1)` gives
  `‖ξ(w)‖ ≥ 1/(k+1)` for some `k`. -/
theorem xi_low_at (hX : XiOnLine) {w : C} {M : Nat}
    (hoff : R.Le (R.ofQ (invSucc M)) (R.abs (w.re + -R.ofQ (invSucc 3)))) :
    ∃ k : Nat, R.Le (R.ofQ (invSucc k)) (n1 (Xi w)) := by
  have hA := le_qCeil (Q.abs (zcD M (w.re.seq (160 * M + 159)) (invSucc 1)) + Q.abs (zcD M (w.im.seq (160 * M + 159)) 0))
  have h1 : Q.Le (Q.abs (zcD M (w.re.seq (160 * M + 159)) (invSucc 1))) (qn (qCeil (Q.abs (zcD M (w.re.seq (160 * M + 159)) (invSucc 1)) + Q.abs (zcD M (w.im.seq (160 * M + 159)) 0)))) :=
    Q.le_trans (Q.le_add_of_nonneg_right (Q.abs_nonneg _)) hA
  have h2 : Q.Le (Q.abs (zcD M (w.im.seq (160 * M + 159)) 0)) (qn (qCeil (Q.abs (zcD M (w.re.seq (160 * M + 159)) (invSucc 1)) + Q.abs (zcD M (w.im.seq (160 * M + 159)) 0)))) :=
    Q.le_trans (zc_cert (X := Q.abs (zcD M (w.re.seq (160 * M + 159)) (invSucc 1))) (by pring) (Q.abs_nonneg _)) hA
  obtain ⟨σ, y0, z', hg, hx, hy⟩ := zc_chain M (w.re.seq (160 * M + 159)) (w.im.seq (160 * M + 159))
    (46 * qCeil (Q.abs (zcD M (w.re.seq (160 * M + 159)) (invSucc 1)) + Q.abs (zcD M (w.im.seq (160 * M + 159)) 0)))
    (invSucc 1) 0 1 zc_start (zc_init h1) (zc_init h2)
  have hS := le_qCeil (Q.abs σ + Q.abs y0 + qn 4 * rho M)
  have hgq : Q.Le (invSucc (2 * z' + 1) + invSucc (4 * z' + 3)) ((n1 (Xi (ctr σ y0))).seq (4 * z' + 3)) := by
    have t := R.le_of_ofQ_le (R.le_trans hg (seq_hi' _ (4 * z' + 3)))
    generalize (n1 (Xi (ctr σ y0))).seq (4 * z' + 3) = V at t ⊢
    exact zc_cert (X := (V + invSucc (4 * z' + 3)) + -invSucc z') (by pring) (zc_nn t)
  obtain ⟨hx1, hx2⟩ := zc_inner (w := w) hx hy
  cases hb : xiCB (m' := M) hS (zc_center hgq)
  · exact ⟨_, R.le_trans (xiCB_false hS (zc_center hgq) hb hx1 hx2)
      (R.le_of_eqv (n1_respects (Xi_respects (zc_back w σ y0 M))))⟩
  · exfalso
    obtain ⟨v, hv, h0⟩ := xiCB_true hS (zc_center hgq) hb
    have hz4 := hX _ h0
    have ha : R.Eqv w.re (R.ofQ σ + R.ofQ (invSucc (16 * M + 15)) *
        (ofR (R.ofQ (qn (16 * M + 16))) * (w + -ctr σ y0)).re) :=
      R.eqv_trans (R.eqv_symm (zc_back w σ y0 M).1) (xo_re σ y0 _ _)
    exact xo_contra ha (xo_re σ y0 _ v) hx1 (abs_le_win hv.1.1 hv.1.2) hz4 hoff

/-! ## From `ξ` to `(s − 1)ζ(s)` -/

theorem zeta1_congr {j j' S S' : Nat} {s s' : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S)))
    (hs' : ZStrip j' s') (hS' : R.Le (n1 s') (R.ofQ (qn S'))) (h : Eqv s s') :
    Eqv (zeta1 j S s hs hS) (zeta1 j' S' s' hs' hS') :=
  add_respects (eqv_refl _) (mul_respects (add_respects h (eqv_refl _)) (eta_eqv hs hS hs' hS' h))

/-- `1/(k+1) ≤ C·y` gives `1/((k+1)(C+1)) ≤ y`. -/
theorem xo_div {y : R} {k Cn : Nat} (hy : R.Le (R.ofQ 0) y) (h : R.Le (R.ofQ (invSucc k)) (R.ofQ (qn Cn) * y)) :
    R.Le (R.ofQ (invSucc (k * Cn + k + Cn))) y := by
  have h1 : R.Le (R.ofQ (invSucc k)) (R.ofQ (qn (Cn + 1)) * y) :=
    R.le_trans h (R.mul_le_mul_right_r (R.ofQ_le (mq_le_of (Nat.le_succ Cn))) hy)
  have h2 := R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg Cn)) h1
  refine R.le_trans (R.le_trans (R.le_of_eqv ?_) h2) (R.le_of_eqv ?_)
  · exact R.eqv_trans (R.ofQ_eqv (Q.eqv_trans' (Q.eqv_symm' (bu_comb k Cn)) (by generalize invSucc k = a; generalize invSucc Cn = b; pring)))
      (R.eqv_symm (R.ofQ_mulE _ _))
  · exact RE.eqv [y] (e1 := .mul (.const (invSucc Cn)) (.mul (.const (qn (Cn + 1))) (.var 0))) (e2 := .var 0) fun v => by
      dsimp only [RE.ev]; generalize v 0 = u; pring

def xo_halfL : CE := .add (.mul (.ofQ (invSucc 1)) (.var 0)) (.mul (.ofQ (invSucc 1)) (.var 0))

theorem xo_half2 (s : C) : Eqv (ofR (R.ofQ (invSucc 1)) * s + ofR (R.ofQ (invSucc 1)) * s) s := by
  have e : Eqv (xo_halfL.toC [s]) ((CE.var 0).toC [s]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def xo_whfL : CE := .add (.mul (.ofQ (invSucc 1)) (.var 0)) (.neg (.ofQ (invSucc 1)))
def xo_whfR : CE := .mul (.ofQ (invSucc 1)) (.add (.var 0) (.neg (.ofQ 1)))

theorem xo_whf (s : C) : Eqv (ofR (R.ofQ (invSucc 1)) * s + -hf) (ofR (R.ofQ (invSucc 1)) * (s + -ofR (R.ofQ 1))) := by
  have e : Eqv (xo_whfL.toC [s]) (xo_whfR.toC [s]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def xo_sub1L : CE := .add (.add (.ofQ 1) (.var 0)) (.neg (.ofQ 1))

theorem xo_sub1 (A : C) : Eqv ((ofR (R.ofQ 1) + A) + -ofR (R.ofQ 1)) A := by
  have e : Eqv (xo_sub1L.toC [A]) ((CE.var 0).toC [A]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem xo_re_half (s : C) : R.Eqv (ofR (R.ofQ (invSucc 1)) * s).re (R.ofQ (invSucc 1) * s.re) :=
  RE.eqvQ [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .mul (.const (invSucc 1)) (.var 0)) (by decide +kernel)

theorem xo_n1_half (s : C) : R.Eqv (n1 (ofR (R.ofQ (invSucc 1)) * s)) (R.ofQ (invSucc 1) * n1 s) :=
  R.eqv_trans (norm_ofR_mulE _ _) (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 1))) (R.eqv_refl _))

/-- **Every zero of `ξ` on the critical line ⇒ RH.** -/
theorem xi_online_rh (hX : XiOnLine) : RiemannHypothesis := by
  intro j S s hs hS m hm
  rcases (ltQ_margin (2 * etaB j S + 1)).cotrans (n1 (s + -ofR (R.ofQ 1))) with hfar | hnear
  · -- away from `s = 1`: through `ξ(s/2)`
    have hfar' := R.le_of_lt hfar
    have hww := xo_half2 s
    have hre : R.Eqv (ofR (R.ofQ (invSucc 1)) * s).re (R.ofQ (invSucc 1) * s.re) := xo_re_half s
    have hzs : ZStrip (2 * j + 1) (ofR (R.ofQ (invSucc 1)) * s) :=
      R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (show Q.Eqv (invSucc (2 * j + 1)) (invSucc 1 * invSucc j) by pring))
        (R.eqv_symm (R.ofQ_mulE _ _)))) (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) hs)) (R.le_of_eqv (R.eqv_symm hre))
    have hSw : R.Le (n1 (ofR (R.ofQ (invSucc 1)) * s)) (R.ofQ (qn S)) :=
      R.le_trans (R.le_of_eqv (xo_n1_half s)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) hS)
        (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.le_trans (Q.mul_le_mul (Q.invSucc_nonneg 1) (Q.invSucc_le_one 1)
          (Q.ofNat_nonneg _) (Q.le_refl _)) (Q.le_of_eqv (by generalize qn S = A; pring))))))
    have hk : R.Le (R.ofQ (invSucc (4 * (2 * etaB j S + 1) + 3))) (n1 (ofR (R.ofQ (invSucc 1)) * s + -hf)) :=
      R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (show Q.Eqv (invSucc (4 * (2 * etaB j S + 1) + 3))
          (invSucc 1 * invSucc (2 * (2 * etaB j S + 1) + 1)) by generalize etaB j S = B; pring)) (R.eqv_symm (R.ofQ_mulE _ _))))
        (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) hfar'))
        (R.le_of_eqv (R.eqv_symm (R.eqv_trans (n1_respects (xo_whf s)) (xo_n1_half _))))
    have hfd : FD (2 * j + 1) S (4 * (2 * etaB j S + 1) + 3) (ofR (R.ofQ (invSucc 1)) * s) := ⟨hzs, hSw, hk⟩
    -- the lower bound for `ξ`
    have hoff : R.Le (R.ofQ (invSucc (2 * m + 1))) (R.abs ((ofR (R.ofQ (invSucc 1)) * s).re + -R.ofQ (invSucc 3))) := by
      have e : R.Eqv ((ofR (R.ofQ (invSucc 1)) * s).re + -R.ofQ (invSucc 3)) (R.ofQ (invSucc 1) * (s.re + -R.ofQ (invSucc 1))) :=
        R.eqv_trans (R.add_respects hre (R.eqv_refl _)) (RE.eqvQ [s.re] (e1 := .add (.mul (.const (invSucc 1)) (.var 0))
          (.neg (.const (invSucc 3)))) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.neg (.const (invSucc 1))))) (by decide +kernel))
      refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.abs_respects e) (R.eqv_trans (R.abs_mul_eqv _ _)
        (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 1))) (R.eqv_refl _))))))
      exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (show Q.Eqv (invSucc (2 * m + 1)) (invSucc 1 * invSucc m) by pring))
        (R.eqv_symm (R.ofQ_mulE _ _)))) (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) hm)
    obtain ⟨k, hxk⟩ := xi_low_at hX hoff
    -- the factorisation
    have hc := FD_cdom hfd
    have e1 := zeta1_eq hc.1.1 hc.1.2 ⟨4 * (2 * etaB j S + 1) + 3, hc.2⟩
    have hX2 : Eqv (Xi (ofR (R.ofQ (invSucc 1)) * s))
        (((ofR (R.ofQ (invSucc 1)) * s) * (cexp (-((ofR (R.ofQ (invSucc 1)) * s) * ofR R.lpi)) *
          Gam (2 * j + 1) S (ofR (R.ofQ (invSucc 1)) * s) (FD_gd hfd).1 (FD_gd hfd).2)) *
          zeta1 (2 * j + 1) (S + S) ((ofR (R.ofQ (invSucc 1)) * s) + (ofR (R.ofQ (invSucc 1)) * s)) hc.1.1 hc.1.2) :=
      eqv_trans (Xi_strip hfd) (eqv_trans (mul_respects (pw_fact _) (eqv_refl _)) (eqv_trans (swap4 _ _ _ _)
        (mul_respects (eqv_refl _) e1)))
    have hlpi : R.Le (n1 (ofR R.lpi)) (R.ofQ (qn 4)) :=
      R.le_trans (R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' R.lpi_nonneg))) R.lpi_le4
    have hE : R.Le (n1 (cexp (-((ofR (R.ofQ (invSucc 1)) * s) * ofR R.lpi)))) (R.ofQ (qn (cxB (S * 4)))) :=
      n1_cexp_le (R.le_trans (R.le_of_eqv (n1_neg _)) (R.le_trans (n1_mul_le _ _) (R.le_trans
        (rmul_le2 hSw hlpi (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (R.le_of_eqv (lq_mul_eqv S 4)))))
    have hG := Gam_le (FD_gd hfd).1 (FD_gd hfd).2
    have hup : R.Le (n1 (Xi (ofR (R.ofQ (invSucc 1)) * s)))
        (R.ofQ (qn (S * (cxB (S * 4) * GamB (2 * j + 1) S))) *
          n1 (zeta1 (2 * j + 1) (S + S) ((ofR (R.ofQ (invSucc 1)) * s) + (ofR (R.ofQ (invSucc 1)) * s)) hc.1.1 hc.1.2)) := by
      refine R.le_trans (R.le_of_eqv (n1_respects hX2)) (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r ?_ (n1_nonneg _)))
      refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hSw (R.le_trans (n1_mul_le _ _)
        (rmul_le2 hE hG (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))) (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) ?_)
      exact R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (lq_mul_eqv _ _)) (lq_mul_eqv _ _))
    have hz := xo_div (n1_nonneg _) (R.le_trans hxk hup)
    exact ⟨_, R.le_trans hz (R.le_of_eqv (n1_respects (zeta1_congr _ _ _ _ hww)))⟩
  · -- near `s = 1`: `(s − 1)ζ(s) = 1 + (s − 1)η(s)` is within `1/2` of `1`
    have hb : R.Le (n1 ((s + -ofR (R.ofQ 1)) * eta j S s hs hS)) (R.ofQ (invSucc 1)) := by
      refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (R.le_of_lt hnear) (eta_n1_le hs hS)
        (R.ofQ_le (Q.invSucc_nonneg _)) (n1_nonneg _)) (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le ?_)))
      refine Q.le_of_eqv_of_le (show Q.Eqv (qn (etaB j S) * invSucc (2 * etaB j S + 1)) (invSucc (2 * etaB j S + 1) * qn (etaB j S)) by
        generalize etaB j S = B; generalize invSucc (2 * B + 1) = I; generalize qn B = A; pring) (Q.ofNat_mul_invSucc_le ?_)
      generalize etaB j S = B
      exact Nat.le_trans (Nat.le_of_eq (show B * (1 + 1) = B + B by nring)) (Nat.le_trans
        (Nat.le_of_eq (Nat.two_mul _).symm) (Nat.le_succ_of_le (Nat.le_succ _)))
    have h1 := sub_le_norm (a := zeta1 j S s hs hS) (b := ofR (R.ofQ 1)) (R.le_trans (R.le_of_eqv (n1_respects (xo_sub1 _))) hb)
    refine ⟨1, R.le_trans (R.le_of_eqv ?_) h1⟩
    exact R.eqv_trans (RE.eqvQ [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1)))) (by decide +kernel))
      (R.add_respects (R.eqv_symm n1_ofR_one) (R.eqv_refl _))

/-! ## The equivalences -/

/-- **The Riemann hypothesis, in terms of the zeros of ξ**: `RiemannHypothesis ↔ XiOnLine`. A reformulation;
  RH stays open. -/
theorem rh_iff_xi_online : RiemannHypothesis ↔ XiOnLine :=
  ⟨rh_xi_online, xi_online_rh⟩

/-- **RH ⇔ `Θ ≤ ½`**: no rational above `1/4` (in `w`) is in the lower cut. A reformulation. -/
theorem rh_iff_zcut : RiemannHypothesis ↔ ∀ q, Q.Lt (invSucc 3) q → ¬ ZCut q :=
  rh_iff_xi_online.trans xi_online_iff_zcut

/-- **RH as a Π⁰₁ statement**: no certificate passes for any `q > 1/4`. A reformulation; RH stays open. -/
theorem rh_iff_zcert : RiemannHypothesis ↔ ∀ q d, Q.Lt (invSucc 3) q → zcertChk q d = false := by
  refine ⟨fun h q d hq => ?_, fun h => rh_iff_zcut.2 fun q hq hz => ?_⟩
  · cases hb : zcertChk q d
    · rfl
    · exact absurd (zcert_sound hb) (rh_iff_zcut.1 h q hq)
  · obtain ⟨d, hd⟩ := zcert_complete hz
    rw [h q d hq] at hd
    exact absurd hd (by decide)

end C

end TDLean.PureReal
