/-
  TDLean.PureReal.CLogHolo308 -- **H204: the logarithm is holomorphic with derivative `1/z`, with no axioms at all** (the
  parts of `TDLean.Constructive.CxLogHolo` the height-308 chain uses). On `LD e S = {Re z ≥ 1/(e+1), n1 z ≤ S}`,
  `log` has the derivative `1/z` with the modulus `lgW e S k = K²e^K (k+1)`, `K = lgK e S` (`C.lg_hasDeriv`): with
  `Δ = log(z+h) − log z`, `h = z(e^Δ − 1)` and `Δ − h/z = −(e^Δ − 1 − Δ)`, bounded by `|Δ|² e^{|Δ|}` and the
  Lipschitz bound `|Δ| ≤ K n1 h` (`C.lg_lip`).

  Guards: `TDLean/Audit/PureRealWave244.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CMomentExact308
import TDLean.PureReal.CLogHolo2
import TDLean.PureReal.CZetaDeriv
import TDLean.PureReal.CGammaScale
import TDLean.PureReal.CTheta2
import TDLean.PureReal.CBeta

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def lh_iz_algL : CE := (.mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.neg (.var 1))))
def lh_iz_algR : CE := (.add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.var 0) (.var 1))))

theorem lh_iz_alg (I_ Z E : C) : Eqv (I_ * (Z * E + -Z)) ((I_ * Z) * E + -(I_ * Z)) := by
  have e : Eqv (lh_iz_algL.toC [I_, Z, E]) (lh_iz_algR.toC [I_, Z, E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def lh_fin_algL : CE := (.add (.var 0) (.neg (.add (.var 1) (.neg (.ofQ 1)))))
def lh_fin_algR : CE := (.neg (.add (.var 1) (.neg (.add (.ofQ 1) (.var 0)))))

theorem lh_fin_alg (D E : C) : Eqv (D + -(E + -ofR (R.ofQ 1))) (-(E + -(ofR (R.ofQ 1) + D))) := by
  have e : Eqv (lh_fin_algL.toC [D, E]) (lh_fin_algR.toC [D, E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def lh_ld_algL : CE := (.add (.var 0) (.add (.var 1) (.neg (.var 0))))
def lh_ld_algR : CE := (.var 1)

theorem lh_ld_alg (L Lp : C) : Eqv (L + (Lp + -L)) (Lp) := by
  have e : Eqv (lh_ld_algL.toC [L, Lp]) (lh_ld_algR.toC [L, Lp]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def lh_h_algL : CE := (.var 1)
def lh_h_algR : CE := (.add (.add (.var 0) (.var 1)) (.neg (.var 0)))

theorem lh_h_alg (Z h : C) : Eqv (h) ((Z + h) + -Z) := by
  have e : Eqv (lh_h_algL.toC [Z, h]) (lh_h_algR.toC [Z, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem lgw_re1 (K x : Q) (E : Q) : Q.Eqv (K * x * (K * x) * E) (K * K * E * x * x) := by pring

/-- The modulus of the derivative of `log`. -/
abbrev lgW (e S k : Nat) : Nat := lgK e S * lgK e S * eB (lgK e S) * (k + 1)

/-- **`log` is holomorphic** on `Re z ≥ 1/(e+1)`, `n1 z ≤ S`, with `log' z = 1/z`. -/
theorem lg_hasDeriv (e S : Nat) :
    HasDerivOnD (LD e S) (lgD e S) (fun z hz => invA z (apart_of_re hz.1)) (lgW e S) := by
  intro k z h hz hzh hh
  have hl := lg_lip hz hzh
  have hn := n1_nonneg h
  have hh1 : R.Le (n1 h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (Q.invSucc_le_one _))
  have eL : Eqv (cexp (lgD e S z hz)) z := exp_log z (R.posBound_of_ge e hz.1)
  have eL' : Eqv (cexp (lgD e S (z + h) hzh)) (z + h) := exp_log (z + h) (R.posBound_of_ge e hzh.1)
  generalize lgD e S z hz = L at hl eL ⊢
  generalize lgD e S (z + h) hzh = L' at hl eL' ⊢
  have hΔ : R.Le (n1 (L' + -L)) (R.ofQ (qn (lgK e S)) * n1 h) :=
    R.le_trans hl (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (n1_respects (eqv_symm (lh_h_alg z h)))))
  generalize hD : L' + -L = Δ at hΔ
  have ee : Eqv h (z * cexp Δ + -z) := by
    refine eqv_trans (lh_h_alg z h) (add_respects ?_ (eqv_refl _))
    rw [← hD]
    exact eqv_trans (eqv_symm eL') (eqv_trans (cexp_respects (eqv_symm (lh_ld_alg L L'))) (eqv_trans (cexp_add _ _)
      (mul_respects eL (eqv_refl _))))
  have hiz : Eqv (invA z (apart_of_re hz.1) * z) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_comm _ _) (mul_invA _ _)
  have alg : Eqv (Δ + -(invA z (apart_of_re hz.1) * h)) (-(cexp Δ + -(ofR (R.ofQ 1) + Δ))) :=
    eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans (mul_respects (eqv_refl _) ee)
      (eqv_trans (lh_iz_alg _ _ _) (add_respects (eqv_trans (mul_respects hiz (eqv_refl _)) (one_mul_eqv' _))
        (neg_respects hiz)))))) (lh_fin_alg _ _)
  have er := exp_rem_sharp Δ
  have hK0 : R.Le (R.ofQ 0) (R.ofQ (qn (lgK e S))) := R.ofQ_le (Q.ofNat_nonneg _)
  have hΔ1 : R.Le (n1 Δ) (R.ofQ (qn (lgK e S))) :=
    R.le_trans hΔ (R.le_trans (R.mul_le_mul_left hK0 hh1) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qn (lgK e S))) (.const 1)) (e2 := .const (qn (lgK e S))) fun _ => by
        show Q.Eqv (qn (lgK e S) * 1) (qn (lgK e S)); generalize qn (lgK e S) = a; pring)))
  have hd0 := n1_nonneg Δ
  have hKh0 := R.mul_nonneg hK0 hn
  have b1 : R.Le (n1 Δ * n1 Δ * R.exp (n1 Δ))
      ((R.ofQ (qn (lgK e S)) * n1 h) * (R.ofQ (qn (lgK e S)) * n1 h) * R.ofQ (qn (eB (lgK e S)))) :=
    rmul_le2 (rmul_le2 hΔ hΔ hKh0 hd0) (rexp_le_eB' hΔ1) (R.mul_nonneg hKh0 hKh0) (R.exp_nonneg _)
  refine R.le_of_eqv_of_le (R.eqv_trans (n1_respects alg) (n1_neg _)) (R.le_trans er (R.le_trans b1 ?_))
  have hq := qsmall (lgK e S * lgK e S * eB (lgK e S)) k
  refine R.le_trans (R.le_of_eqv (RE.eqv [n1 h] (e1 := .mul (.mul (.mul (.const (qn (lgK e S))) (.var 0))
    (.mul (.const (qn (lgK e S))) (.var 0))) (.const (qn (eB (lgK e S)))))
    (e2 := .mul (.mul (.const (qn (lgK e S * lgK e S * eB (lgK e S)))) (.var 0)) (.var 0)) fun v => by
      show Q.Eqv (qn (lgK e S) * v 0 * (qn (lgK e S) * v 0) * qn (eB (lgK e S)))
        (qn (lgK e S * lgK e S * eB (lgK e S)) * v 0 * v 0)
      generalize v 0 = x; generalize lgK e S = K; generalize eB K = E; pring)) ?_
  refine R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hh) hn)
    (R.mul_le_mul_right_r (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le hq)) hn)

end C

end TDLean.PureReal
