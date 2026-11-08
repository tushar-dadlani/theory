/-
  TDLean.PureReal.CXiGamma308 -- **H186: the continuous logarithm of `ξ(2w)/ζ(2w)`, with no axioms at all** (the
  parts of `TDLean.Constructive.CxXiGamma` and `CxLogHolo` the height-308 chain uses).

  * `L(w) = log w + log(u(w − ½)) − w log π + Sx(w)` (`C.Lxi`) and **`ξ(2w)/ζ(2w) = K e^{L(w)}`** with
    `K = 2ū Γ(w₀) e^{−Sx(w₀)}` (`C.xi_ratio`), from the strip identity (`C.Xi_strip`) and Stirling (`C.stirling_exp`);
  * `L` respects equality (`C.Lxi_respects`, with `C.lg_resp` and `C.Sx_eqv`) and is bounded on the region
    (`C.Lxi_bd`, with the bound `C.BLx`).

  Guards: `TDLean/Audit/PureRealWave226.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CStirCont308
import TDLean.PureReal.CStirling
import TDLean.PureReal.CXi

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def xr_algL : CE := .mul (.mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (.var 4)
def xr_algR : CE := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.var 4))

theorem xr_alg (P E G Z I : C) : Eqv ((P * ((E * G) * Z)) * I) ((P * (E * G)) * (Z * I)) := by
  have e : Eqv (xr_algL.toC [P, E, G, Z, I]) (xr_algR.toC [P, E, G, Z, I]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def rearr_algL : CE := .mul (.mul (.var 0) (.mul (.var 2) (.mul (.var 1) (.var 3)))) (.mul (.var 4) (.mul (.var 5) (.var 6)))
def rearr_algR : CE := .mul (.mul (.mul (.var 0) (.var 1)) (.var 5)) (.mul (.mul (.mul (.var 2) (.var 3)) (.var 4)) (.var 6))

theorem rearr_alg (T u e1 e2 eP K0 eS : C) :
    Eqv ((T * (e1 * (u * e2))) * (eP * (K0 * eS))) ((T * u * K0) * (((e1 * e2) * eP) * eS)) := by
  have e : Eqv (rearr_algL.toC [T, u, e1, e2, eP, K0, eS]) (rearr_algR.toC [T, u, e1, e2, eP, K0, eS]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def uass_algL : CE := .mul (.var 0) (.mul (.var 1) (.var 2))
def uass_algR : CE := .mul (.mul (.var 0) (.var 1)) (.var 2)

theorem uass_alg (ub u x : C) : Eqv (ub * (u * x)) ((ub * u) * x) := by
  have e : Eqv (uass_algL.toC [ub, u, x]) (uass_algR.toC [ub, u, x]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def l4_algL : CE := .add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.neg (.add (.add (.add (.var 4) (.var 5)) (.var 6)) (.var 7)))
def l4_algR : CE := .add (.add (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 1) (.neg (.var 5)))) (.add (.var 2) (.neg (.var 6))))
  (.add (.var 3) (.neg (.var 7)))

theorem l4_alg (a b c d a' b' c' d' : C) :
    Eqv ((((a + b) + c) + d) + -(((a' + b') + c') + d')) ((((a + -a') + (b + -b')) + (c + -c')) + (d + -d')) := by
  have e : Eqv (l4_algL.toC [a, b, c, d, a', b', c', d']) (l4_algR.toC [a, b, c, d, a', b', c', d']) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def negmul_sub_algL : CE := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.neg (.mul (.var 1) (.var 2))))
def negmul_sub_algR : CE := .neg (.mul (.add (.var 0) (.neg (.var 1))) (.var 2))

theorem negmul_sub_alg (w w' p : C) : Eqv (-(w * p) + -(-(w' * p))) (-((w + -w') * p)) := by
  have e : Eqv (negmul_sub_algL.toC [w, w', p]) (negmul_sub_algR.toC [w, w', p]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def usub_algL : CE := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))
def usub_algR : CE := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))

theorem usub_alg (u x y : C) : Eqv (u * x + -(u * y)) (u * (x + -y)) := by
  have e : Eqv (usub_algL.toC [u, x, y]) (usub_algR.toC [u, x, y]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- **`log` respects equality** (any witnesses). -/
theorem lg_resp {e S : Nat} {z w : C} (hz : LD e S z) (hw : LD e S w) (h : Eqv z w) :
    Eqv (lgD e S z hz) (lgD e S w hw) :=
  eqv_symm (eqv_of_n1_sub (R.le_trans (lg_lip hz hw) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (n1_zero_eqv (sub_zero_of (eqv_symm h)))) (RE.eqv [] (e1 := .mul (.const (qn (lgK e S))) (.const 0))
      (e2 := .const 0) fun _ => by show Q.Eqv (qn (lgK e S) * 0) 0; generalize qn (lgK e S) = c; pring)))))

/-- **The continuous logarithm of `ξ(2w)/ζ(2w)`** up to a constant: `log w + log(u(w − ½)) − w log π + Sx(w)`. -/
abbrev Lxi {j S e' S' : Nat} (u w : C) (h1 : LD (2 * j + 1) S w) (h2 : LD e' S' (u * (w + -hf)))
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) : C :=
  ((lgD (2 * j + 1) S w h1 + lgD e' S' (u * (w + -hf)) h2) + -(w * ofR R.lpi)) + Sx w h1.1 hZ

/-- **`ξ(2w)/ζ(2w) = K e^{L(w)}`** with `K = 2ū Γ(w₀)e^{−Sx(w₀)}`. -/
theorem xi_ratio {j S k e' S' j0 S0 : Nat} {u ub w w0 : C} (hu : Eqv (ub * u) (ofR (R.ofQ 1)))
    (hw : FD (2 * j + 1) S k w) (h2 : LD e' S' (u * (w + -hf))) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w))
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS0 : R.Le (n1 w0) (R.ofQ (qn S0)))
    (hZ0 : R.Le (R.ofQ (qn Z0)) (n1 w0))
    (a : Apart0 (zetaC (2 * j + 1) (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) :
    Eqv (Xi w * invA _ a) ((ofR (R.ofQ 2) * ub * (Gam (2 * j0 + 1) S0 w0 hd0 hS0 * cexp (-Sx w0 hd0 hZ0))) *
      cexp (Lxi u w ⟨hw.1, hw.2.1⟩ h2 hZ)) := by
  have hx := Xi_strip hw
  have hG := stirling_exp (j := j) (j0 := j0) hw.1 hd0 hw.2.1 hS0 hZ hZ0
  have e1 := exp_log w (R.posBound_of_ge (2 * j + 1) hw.1)
  have e2 := exp_log (u * (w + -hf)) (R.posBound_of_ge e' h2.1)
  have hH : Eqv (w + -hf) (ub * cexp (lgD e' S' _ h2)) :=
    eqv_symm (eqv_trans (mul_respects (eqv_refl _) e2) (eqv_trans (uass_alg _ _ _)
      (eqv_trans (mul_respects hu (eqv_refl _)) (one_mul_eqv' _))))
  have hL : Eqv (cexp (Lxi u w ⟨hw.1, hw.2.1⟩ h2 hZ))
      (((cexp (lgD (2 * j + 1) S w ⟨hw.1, hw.2.1⟩) * cexp (lgD e' S' _ h2)) * cexp (-(w * ofR R.lpi))) *
        cexp (Sx w hw.1 hZ)) :=
    eqv_trans (cexp_add _ _) (mul_respects (eqv_trans (cexp_add _ _) (mul_respects (cexp_add _ _) (eqv_refl _)))
      (eqv_refl _))
  refine eqv_trans (mul_respects hx (eqv_refl _)) (eqv_trans (xr_alg _ _ _ _ _) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (mul_invA _ a)) (eqv_trans (mul_one_eqv _) ?_)
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (mul_respects (eqv_symm e1) hH))
    (mul_respects (eqv_refl _) hG)) (eqv_trans (rearr_alg _ _ _ _ _ _ _) ?_)
  exact mul_respects (eqv_refl _) (eqv_symm hL)

/-- `Sx` respects equality. -/
theorem Sx_eqv {j S : Nat} {w w' : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w))
    (hZ' : R.Le (R.ofQ (qn Z0)) (n1 w')) (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (hS' : R.Le (n1 w') (R.ofQ (qn S))) (h : Eqv w w') : Eqv (Sx w hd hZ) (Sx w' hd' hZ') :=
  conv_eqv (R.ofQ 1) fun k => R.le_trans (Sx_close hd hd' hZ hZ' hS hS' k
    (R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_zero_of h))) (R.ofQ_le (Q.invSucc_nonneg _))))
    (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k)) (e2 := .mul (.const 1) (.const (invSucc k)))
      fun _ => by show Q.Eqv (invSucc k) (1 * invSucc k); generalize invSucc k = i; pring))

theorem Lxi_respects {j S e' S' : Nat} {u w w' : C} (h : Eqv w w') (h1 : LD (2 * j + 1) S w)
    (h1' : LD (2 * j + 1) S w') (h2 : LD e' S' (u * (w + -hf))) (h2' : LD e' S' (u * (w' + -hf)))
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (hZ' : R.Le (R.ofQ (qn Z0)) (n1 w')) :
    Eqv (Lxi u w h1 h2 hZ) (Lxi u w' h1' h2' hZ') :=
  add_respects (add_respects (add_respects (lg_resp h1 h1' h)
    (lg_resp h2 h2' (mul_respects (eqv_refl _) (add_respects h (eqv_refl _)))))
    (neg_respects (mul_respects h (eqv_refl _)))) (Sx_eqv h1.1 h1'.1 hZ hZ' h1.2 h1'.2 h)

theorem norm_lpi_le : R.Le (n1 (ofR R.lpi)) (R.ofQ (qn 4)) :=
  R.le_of_eqv_of_le (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' R.lpi_nonneg)) R.lpi_le4

/-- The bound of `L`. -/
abbrev BLx (j S e' S' : Nat) : Nat :=
  lgK (2 * j + 1) S * (S + 1) + lgK e' S' * (S' + 1) + S * 4 +
    ((S + 1 + 1) * (lgK (2 * j + 1) (S + 1) * (S + 1 + 1)) + (S + 1) + (rhoK j * 2 + 2))

theorem lgK_mul_alg (A T : Nat) : Q.Eqv (qn A * (qn T + qn 1)) (qn (A * (T + 1))) := by pring

theorem lgD_bdN {e T : Nat} {z : C} (hz : LD e T z) (hT : 1 ≤ T) :
    R.Le (n1 (lgD e T z hz)) (R.ofQ (qn (lgK e T * (T + 1)))) :=
  R.le_trans (lgD_norm_le hz hT) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (qn (lgK e T))) (.add (.const (qn T)) (.const (qn 1))))
    (e2 := .const (qn (lgK e T * (T + 1)))) fun _ => lgK_mul_alg _ _))

/-- **`L` is bounded** on the region. -/
theorem Lxi_bd {j S e' S' : Nat} {u w : C} (hS1 : 1 ≤ S) (hS1' : 1 ≤ S') (h1 : LD (2 * j + 1) S w)
    (h2 : LD e' S' (u * (w + -hf))) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) :
    R.Le (n1 (Lxi u w h1 h2 hZ)) (R.ofQ (qn (BLx j S e' S'))) := by
  have ha := lgD_bdN h1 hS1
  have hb := lgD_bdN h2 hS1'
  have hc : R.Le (n1 (-(w * ofR R.lpi))) (R.ofQ (qn (S * 4))) :=
    R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 h1.2 norm_lpi_le
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (R.le_of_eqv (qn_mul_eqv _ _))))
  have h0 := wk_LD h1.1 h1.2 (k := 0) (N := 1) (Nat.zero_le _)
  have hl0 := lgD_bdN h0 (Nat.le_add_left 1 S)
  have hX : R.Le (n1 (wk w 0 + -ofR (R.ofQ qhalf))) (R.ofQ (qn (S + 1 + 1))) :=
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add h0.2 (R.le_of_eqv_of_le (n1_neg _) norm_half_le))
      (R.le_of_eqv (mq_addR _ _)))
  have hp : R.Le (n1 (phk w h1.1 0)) (R.ofQ (qn ((S + 1 + 1) * (lgK (2 * j + 1) (S + 1) * (S + 1 + 1)) + (S + 1)))) :=
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_mul_le _ _) (R.le_trans
      (rmul_le2 hX hl0 (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (R.le_of_eqv (qn_mul_eqv _ _))))
      (R.le_of_eqv_of_le (n1_neg _) h0.2)) (R.le_of_eqv (mq_addR _ _)))
  have hd : R.Le (n1 (Sx w h1.1 hZ)) (R.ofQ (qn ((S + 1 + 1) * (lgK (2 * j + 1) (S + 1) * (S + 1 + 1)) + (S + 1) +
      (rhoK j * 2 + 2)))) :=
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hp (rhoS_bd h1.1 hZ)) (R.le_of_eqv (mq_addR _ _)))
  exact R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add ha hb) (R.le_of_eqv (mq_addR _ _)))) hc)) hd)
    (R.le_of_eqv (R.eqv_trans (R.add_respects (mq_addR _ _) (R.eqv_refl _)) (mq_addR _ _))))

end C

end TDLean.PureReal
