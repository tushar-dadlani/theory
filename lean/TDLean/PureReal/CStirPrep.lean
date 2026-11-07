/-
  TDLean.PureReal.CStirPrep -- **H53: the real and algebraic pieces of Stirling's formula, with no axioms at all** (the
  parts of `TDLean.Constructive.CxStirR`, `CxStirTel`, `CxStirAsym`, `CxStirSer` and `CxStirling` the RH chain uses
  that do not need the complex logarithm or the line integrals).

  * The shifts `wk w k = w + k` (`C.wk`, `C.wk_succ`, `C.wk_zero`), `n1 (wk w k) ≥ n1 w` and `≥ (k+1)/(2j+2)` on
    `Re w ≥ 1/(2j+2)` (`C.norm_wk_ge`, `C.norm_wk_ge_k`), **`n1 z · n1 (1/z) ≤ 2`** (`C.norm_mul_norm_inv`), so
    `n1 (1/(w+k)) ≤ (4j+4)/(k+1)` (`C.inv_wk_k`) and the large-`w` regime (`C.inv_wk_regime`).
  * `(n+1)! = exp(Σ_{m<n+1} log(m+1))` (`C.fact_exp`), `log(n+2) − log(n+1) ≤ 1/(n+1)` (`R.lnat_inc_le`), the products
    `Gn w n = e^{w log(n+1)} Pc w (n+1)` (`C.Gn`) and the polynomial bounds of the remainders (`C.rS_real`,
    `C.phB_real`, `C.stir_est`, `C.dd_final`, `C.regime_m`), the constants `C.Z0`, `C.rCst`, `C.rhoK`.
  * The algebraic identities of the telescoping and of the asymptotic expansion (`C.ts_alg`, `C.ph_alg`, `C.ad_alg`, …).
  `qhalf` is `1/2` (`C.qhalf`); the constant `C.lgK` is the tower's (see `TDLean.PureReal.CLogHolo`).

  Guards: `TDLean/Audit/PureRealWave93.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLog1p

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem R.inv_resp {x x' : R} (hx : R.PosBound x) (hx' : R.PosBound x') (h : R.Eqv x x') : R.Eqv (R.inv x hx) (R.inv x' hx') :=
  C.R.inv_unique' (R.mul_inv x hx) (R.eqv_trans (R.mul_respects h (R.eqv_refl _)) (R.mul_inv x' hx'))

namespace C

/-- `1/2`. -/
abbrev qhalf : Q := invSucc 1

theorem R.add_nn {a b : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) : R.Le (R.ofQ 0) (a + b) := R.add_nonneg' ha hb

def z2_algL : CE := (.add (.add (.add (.var 0) (.mul (.ofQ 0) (.var 1))) (.mul (.ofQ 0) (.var 2))) (.var 3))
def z2_algR : CE := (.add (.var 0) (.var 3))

theorem z2_alg (A B Cc D : C) : Eqv (((A + ((ofR (R.ofQ 0)) * B)) + ((ofR (R.ofQ 0)) * Cc)) + D) (A + D) := by
  have e : Eqv (z2_algL.toC [A, B, Cc, D]) (z2_algR.toC [A, B, Cc, D]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def rsi_algL : CE := (.add (.mul (.add (.var 0) (.var 3)) (.var 2)) (.neg (.ofQ 1)))
def rsi_algR : CE := (.add (.add (.add (.mul (.add (.var 0) (.var 3)) (.add (.add (.var 2) (.neg (.var 1))) (.mul (.var 4) (.mul (.mul (.ofQ 1) (.var 1)) (.var 1))))) (.mul (.add (.mul (.var 0) (.var 1)) (.neg (.ofQ 1))) (.add (.ofQ 1) (.neg (.mul (.var 4) (.var 1)))))) (.mul (.add (.var 3) (.neg (.var 4))) (.var 1))) (.neg (.mul (.var 3) (.mul (.var 4) (.mul (.mul (.ofQ 1) (.var 1)) (.var 1))))))

theorem rsi_alg (z u v h c : C) : Eqv (((z + h) * v) + (-(ofR (R.ofQ 1)))) (((((z + h) * ((v + (-u)) + (c * (((ofR (R.ofQ 1)) * u) * u)))) + (((z * u) + (-(ofR (R.ofQ 1)))) * ((ofR (R.ofQ 1)) + (-((c * u)))))) + ((h + (-c)) * u)) + (-((h * (c * (((ofR (R.ofQ 1)) * u) * u)))))) := by
  have e : Eqv (rsi_algL.toC [z, u, v, h, c]) (rsi_algR.toC [z, u, v, h, c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def tsum_algL : CE := (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.add (.add (.var 3) (.neg (.var 0))) (.neg (.var 4))))
def tsum_algR : CE := (.add (.add (.var 3) (.neg (.var 1))) (.neg (.add (.var 2) (.var 4))))

theorem tsum_alg (P1 P0 RN P2 r : C) : Eqv (((P1 + (-P0)) + (-RN)) + ((P2 + (-P1)) + (-r))) ((P2 + (-P0)) + (-((RN + r)))) := by
  have e : Eqv (tsum_algL.toC [P1, P0, RN, P2, r]) (tsum_algR.toC [P1, P0, RN, P2, r]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ts_algL : CE := (.var 1)
def ts_algR : CE := (.add (.add (.add (.mul (.add (.add (.var 0) (.ofQ 1)) (.neg (.ofQ (invSucc 1)))) (.var 2)) (.neg (.add (.var 0) (.ofQ 1)))) (.neg (.add (.mul (.add (.var 0) (.neg (.ofQ (invSucc 1)))) (.var 1)) (.neg (.var 0))))) (.neg (.add (.mul (.add (.var 0) (.ofQ (invSucc 1))) (.add (.var 2) (.neg (.var 1)))) (.neg (.ofQ 1)))))

theorem ts_alg (Z L Lp : C) : Eqv L ((((((Z + (ofR (R.ofQ 1))) + (-(ofR (R.ofQ qhalf)))) * Lp) + (-((Z + (ofR (R.ofQ 1)))))) + (-((((Z + (-(ofR (R.ofQ qhalf)))) * L) + (-Z))))) + (-((((Z + (ofR (R.ofQ qhalf))) * (Lp + (-L))) + (-(ofR (R.ofQ 1))))))) := by
  have e : Eqv (ts_algL.toC [Z, L, Lp]) (ts_algR.toC [Z, L, Lp]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ph_algL : CE := (.add (.mul (.add (.add (.var 0) (.var 4)) (.neg (.ofQ (invSucc 1)))) (.add (.var 5) (.var 2))) (.neg (.add (.var 0) (.var 4))))
def ph_algR : CE := (.add (.add (.mul (.add (.add (.var 0) (.var 4)) (.neg (.ofQ (invSucc 1)))) (.var 5)) (.neg (.var 4))) (.add (.add (.add (.mul (.add (.var 0) (.neg (.ofQ (invSucc 1)))) (.var 1)) (.add (.mul (.var 4) (.var 1)) (.neg (.var 0)))) (.neg (.mul (.var 3) (.mul (.add (.add (.var 0) (.var 4)) (.neg (.ofQ (invSucc 1)))) (.mul (.mul (.ofQ 1) (.var 1)) (.var 1)))))) (.mul (.add (.add (.var 0) (.var 4)) (.neg (.ofQ (invSucc 1)))) (.add (.add (.var 2) (.neg (.var 1))) (.mul (.var 3) (.mul (.mul (.ofQ 1) (.var 1)) (.var 1)))))))

theorem ph_alg (w u v c Mr Lr : C) : Eqv ((((w + Mr) + (-(ofR (R.ofQ qhalf)))) * (Lr + v)) + (-((w + Mr)))) (((((w + Mr) + (-(ofR (R.ofQ qhalf)))) * Lr) + (-Mr)) + (((((w + (-(ofR (R.ofQ qhalf)))) * u) + ((Mr * u) + (-w))) + (-((c * (((w + Mr) + (-(ofR (R.ofQ qhalf)))) * (((ofR (R.ofQ 1)) * u) * u)))))) + (((w + Mr) + (-(ofR (R.ofQ qhalf)))) * ((v + (-u)) + (c * (((ofR (R.ofQ 1)) * u) * u)))))) := by
  have e : Eqv (ph_algL.toC [w, u, v, c, Mr, Lr]) (ph_algR.toC [w, u, v, c, Mr, Lr]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ad_algL : CE := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.var 4))) (.neg (.add (.mul (.var 1) (.var 2)) (.neg (.var 5)))))
def ad_algR : CE := (.add (.add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3)))) (.neg (.add (.var 4) (.neg (.add (.mul (.add (.add (.var 0) (.var 6)) (.neg (.ofQ (invSucc 1)))) (.var 3)) (.neg (.var 6))))))) (.add (.var 5) (.neg (.add (.mul (.add (.add (.var 1) (.var 6)) (.neg (.ofQ (invSucc 1)))) (.var 3)) (.neg (.var 6))))))

theorem ad_alg (w w0 Ln Ln1 P P0 Mr : C) : Eqv (((w * Ln) + (-P)) + (-(((w0 * Ln) + (-P0))))) ((((w + (-w0)) * (Ln + (-Ln1))) + (-((P + (-(((((w + Mr) + (-(ofR (R.ofQ qhalf)))) * Ln1) + (-Mr)))))))) + (P0 + (-(((((w0 + Mr) + (-(ofR (R.ofQ qhalf)))) * Ln1) + (-Mr)))))) := by
  have e : Eqv (ad_algL.toC [w, w0, Ln, Ln1, P, P0, Mr]) (ad_algR.toC [w, w0, Ln, Ln1, P, P0, Mr]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ga_z3L : CE := (.add (.add (.add (.var 0) (.ofQ 0)) (.var 1)) (.var 2))
def ga_z3R : CE := (.add (.add (.var 0) (.var 1)) (.var 2))

theorem ga_z3 (x y z : C) : Eqv (((x + (ofR (R.ofQ 0))) + y) + z) ((x + y) + z) := by
  have e : Eqv (ga_z3L.toC [x, y, z]) (ga_z3R.toC [x, y, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ga_xbL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.var 0)))
def ga_xbR : CE := (.var 1)

theorem ga_xb (X B : C) : Eqv ((X + B) + (-X)) B := by
  have e : Eqv (ga_xbL.toC [X, B]) (ga_xbR.toC [X, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def g0h_algL : CE := (.var 1)
def g0h_algR : CE := (.add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))

theorem g0h_alg (H0 G0 : C) : Eqv G0 (H0 + (-((H0 + (-G0))))) := by
  have e : Eqv (g0h_algL.toC [H0, G0]) (g0h_algR.toC [H0, G0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def exa_algL : CE := (.add (.add (.add (.var 0) (.var 1)) (.neg (.add (.add (.var 2) (.neg (.var 3))) (.neg (.var 4))))) (.neg (.add (.var 3) (.var 5))))
def exa_algR : CE := (.add (.add (.var 1) (.add (.var 0) (.neg (.var 2)))) (.add (.var 4) (.neg (.var 5))))

theorem exa_alg (wL F P2 P0 Rs rho : C) : Eqv (((wL + F) + (-(((P2 + (-P0)) + (-Rs))))) + (-((P0 + rho)))) ((F + (wL + (-P2))) + (Rs + (-rho))) := by
  have e : Eqv (exa_algL.toC [wL, F, P2, P0, Rs, rho]) (exa_algR.toC [wL, F, P2, P0, Rs, rho]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def st_bd_algL : CE := (.add (.add (.var 0) (.var 1)) (.var 3))
def st_bd_algR : CE := (.add (.add (.add (.var 0) (.var 2)) (.var 4)) (.add (.add (.var 1) (.neg (.var 2))) (.add (.var 3) (.neg (.var 4)))))

theorem st_bd_alg (F A A0 t t0 : C) : Eqv ((F + A) + t) (((F + A0) + t0) + ((A + (-A0)) + (t + (-t0)))) := by
  have e : Eqv (st_bd_algL.toC [F, A, A0, t, t0]) (st_bd_algR.toC [F, A, A0, t, t0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def bdd_algL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.var 0)))
def bdd_algR : CE := (.var 1)

theorem bdd_alg (b d : C) : Eqv ((b + d) + (-b)) d := by
  have e : Eqv (bdd_algL.toC [b, d]) (bdd_algR.toC [b, d]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def tri_alg'L : CE := (.add (.var 0) (.neg (.var 1)))
def tri_alg'R : CE := (.add (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 3)))) (.neg (.add (.var 1) (.neg (.var 3)))))

theorem tri_alg' (H H0 G G0 : C) : Eqv (H + (-H0)) (((H + (-G)) + (G + (-G0))) + (-((H0 + (-G0))))) := by
  have e : Eqv (tri_alg'L.toC [H, H0, G, G0]) (tri_alg'R.toC [H, H0, G, G0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def me_algL : CE := (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
def me_algR : CE := (.mul (.add (.var 0) (.neg (.var 1))) (.var 2))

theorem me_alg (A B E : C) : Eqv ((A * E) + (-((B * E)))) ((A + (-B)) * E) := by
  have e : Eqv (me_algL.toC [A, B, E]) (me_algR.toC [A, B, E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem st_abs_sq (x : R) : R.Eqv (R.abs x * R.abs x) (x * x) :=
  R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg' (R.sq_nonneg _))
theorem lcK_nonneg (E : Nat) : R.Le (R.ofQ 0) (lcK E) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.add (.const 0) (.const 0)) (.const 0)) fun _ => by
          show Q.Eqv (0) (0 + 0 + 0)
          pring)) (R.add_le_add (R.add_le_add (R.ofQ_le (Q.ofNat_nonneg _)) (R.mul_nonneg
      (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _)))) (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _))
        (R.ofQ_le (Q.ofNat_nonneg _))))
theorem norm_qhalf_le : R.Le (n1 (ofR (R.ofQ qhalf))) (R.ofQ (qn 1)) :=
  R.le_of_eqv_of_le (n1_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg' (R.ofQ_le (by decide)))
    (R.ofQ_le (by decide)))
theorem norm_mul_norm_inv (z : C) (a : Apart0 z) : R.Le (n1 z * n1 (invA z a)) (R.ofQ (qn 2)) := by
  have hI0 := R.inv_nonneg (normSqPB a)
  have hI := R.mul_inv (normSq z) (normSqPB a)
  have hre : R.Eqv (invA z a).re (z.re * R.inv (normSq z) (normSqPB a)) :=
    RE.eqv [z.re, z.im, R.inv (normSq z) (normSqPB a)] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.neg (.var 1)) (.const 0))))
      (e2 := .mul (.var 0) (.var 2)) fun v => by
        show Q.Eqv (v 0 * v 2 + -(-v 1 * 0)) (v 0 * v 2)
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring
  have him : R.Eqv (invA z a).im (-(z.im * R.inv (normSq z) (normSqPB a))) :=
    RE.eqv [z.re, z.im, R.inv (normSq z) (normSqPB a)] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.neg (.var 1)) (.var 2)))
      (e2 := .neg (.mul (.var 1) (.var 2))) fun v => by
        show Q.Eqv (v 0 * 0 + -v 1 * v 2) (-(v 1 * v 2))
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring
  have hn : R.Eqv (n1 (invA z a)) (R.abs z.re * R.inv (normSq z) (normSqPB a) + R.abs z.im * R.inv (normSq z) (normSqPB a)) :=
    R.add_respects (R.eqv_trans (R.abs_respects hre) (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg' hI0))))
      (R.eqv_trans (R.abs_respects him) (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _)
        (R.abs_of_nonneg' hI0)))))
  have ex := st_abs_sq z.re
  have ey := st_abs_sq z.im
  change R.Eqv ((z.re * z.re + z.im * z.im) * R.inv (normSq z) (normSqPB a)) (R.ofQ 1) at hI
  have hY := R.mul_nonneg (R.sq_nonneg (R.abs z.re + -R.abs z.im)) hI0
  change R.Le ((R.abs z.re + R.abs z.im) * n1 (invA z a)) _
  generalize R.inv (normSq z) (normSqPB a) = I at hn hI hY hI0
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) hn)) (R.le_trans (R.le_trans
    (R.le_of_eqv (RE.eqv [R.abs z.re, R.abs z.im, I] (e1 := .mul (.add (.var 0) (.var 1))
      (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))) (e2 := .add (.mul (.add (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))))
        (.const 0)) fun v => by
          show Q.Eqv (((v 0) + (v 1)) * ((v 0) * (v 2) + (v 1) * (v 2))) (((v 0) + (v 1)) * ((v 0) * (v 2) + (v 1) * (v 2)) + 0)
          generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring)) (R.add_le_add (R.le_refl _) hY)) (R.le_of_eqv ?_))
  refine R.eqv_trans (RE.eqv [R.abs z.re, R.abs z.im, I] (e1 := .add (.mul (.add (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))))
      (.mul (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))) (.var 2))) (e2 := .mul (.const (qn 2)) (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 2))) fun v => by
          show Q.Eqv (((v 0) + (v 1)) * ((v 0) * (v 2) + (v 1) * (v 2)) + ((v 0) + -(v 1)) * ((v 0) + -(v 1)) * (v 2)) ((qn 2) * (((v 0) * (v 0) + (v 1) * (v 1)) * (v 2)))
          generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.add_respects ex ey)
    (R.eqv_refl _)) hI)) (RE.eqv [] (e1 := .mul (.const (qn 2)) (.const 1)) (e2 := .const (qn 2)) fun _ => by
          show Q.Eqv ((qn 2) * 1) ((qn 2))
          pring)
theorem re_succ1 {e : Nat} {z : C} (hz : R.Le (R.ofQ (invSucc e)) z.re) :
    R.Le (R.ofQ (invSucc e)) (z + ofR (R.ofQ 1)).re :=
  R.le_trans hz (R.le_trans (R.le_of_eqv (RE.eqv [z.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
          show Q.Eqv ((v 0)) ((v 0) + 0)
          generalize v 0 = x0; pring)) (R.add_le_add (R.le_refl _) (R.ofQ_le (by decide))))
theorem rS_real {n b vv ev K L : R} (hn : R.Le (R.ofQ 0) n) (hb : R.Le (R.ofQ 0) b)
    (hvv : R.Le (R.ofQ 0) vv) (hK0 : R.Le (R.ofQ 0) K) (hL0 : R.Le (R.ofQ 0) L)
    (hb1 : R.Le b (R.ofQ (qn 1))) (hnb : R.Le (n * b) (R.ofQ (qn 2)))
    (hv : R.Le vv (K * b)) (he : R.Le ev (L * (vv * vv * vv))) :
    R.Le ((n + R.ofQ (qn 1)) * ev + R.ofQ (qn 1) * (R.ofQ (qn 1) * ((R.ofQ (qn 1) * b) * b)))
      ((R.ofQ (qn 3) * (L * (K * K * K)) + R.ofQ (qn 1)) * (b * b)) := by
  have h3 : R.Le (vv * vv * vv) ((K * b) * (K * b) * (K * b)) :=
    R.le_trans (R.mul_le_mul_right_r (R.le_trans (R.mul_le_mul_right_r hv hvv) (R.mul_le_mul_left
      (R.mul_nonneg hK0 hb) hv)) hvv) (R.mul_le_mul_left (R.mul_nonneg (R.mul_nonneg hK0 hb)
        (R.mul_nonneg hK0 hb)) hv)
  have hKL := R.mul_nonneg hL0 (R.mul_nonneg (R.mul_nonneg hK0 hK0) hK0)
  have hn1 : R.Le (R.ofQ 0) (n + R.ofQ (qn 1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
          show Q.Eqv (0) (0 + 0)
          pring)) (R.add_le_add hn (R.ofQ_le (Q.ofNat_nonneg 1)))
  have t1 : R.Le ((n + R.ofQ (qn 1)) * ev) ((n + R.ofQ (qn 1)) * (L * ((K * b) * (K * b) * (K * b)))) :=
    R.mul_le_mul_left hn1 (R.le_trans he (R.mul_le_mul_left hL0 h3))
  refine R.le_trans (R.add_le_add t1 (R.le_refl _)) ?_
  have t2 : R.Le ((n * b) * (L * (K * K * K) * (b * b))) (R.ofQ (qn 2) * (L * (K * K * K) * (b * b))) :=
    R.mul_le_mul_right_r hnb (R.mul_nonneg hKL (R.sq_nonneg b))
  have t3 : R.Le (b * (L * (K * K * K) * (b * b))) (R.ofQ (qn 1) * (L * (K * K * K) * (b * b))) :=
    R.mul_le_mul_right_r hb1 (R.mul_nonneg hKL (R.sq_nonneg b))
  refine R.le_trans (R.le_of_eqv (RE.eqv [n, b, L, K] (e1 := .add (.mul (.add (.var 0) (.const (qn 1))) (.mul (.var 2) (.mul (.mul (.mul (.var 3) (.var 1))
      (.mul (.var 3) (.var 1))) (.mul (.var 3) (.var 1)))))
      (.mul (.const (qn 1)) (.mul (.const (qn 1)) (.mul (.mul (.const (qn 1)) (.var 1)) (.var 1))))) (e2 := .add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.mul (.mul (.var 3) (.var 3)) (.var 3)))
      (.mul (.var 1) (.var 1)))) (.mul (.var 1) (.mul (.mul (.var 2) (.mul (.mul (.var 3) (.var 3)) (.var 3)))
      (.mul (.var 1) (.var 1))))) (.mul (.var 1) (.var 1))) fun v => by
          show Q.Eqv (((v 0) + (qn 1)) * ((v 2) * ((v 3) * (v 1) * ((v 3) * (v 1)) * ((v 3) * (v 1)))) + (qn 1) * ((qn 1) * ((qn 1) * (v 1) * (v 1)))) ((v 0) * (v 1) * ((v 2) * ((v 3) * (v 3) * (v 3)) * ((v 1) * (v 1))) + (v 1) * ((v 2) * ((v 3) * (v 3) * (v 3)) * ((v 1) * (v 1))) + (v 1) * (v 1))
          generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; pring))
    (R.le_trans (R.add_le_add (R.add_le_add t2 t3) (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [b, L, K] (e1 := .add (.add (.mul (.const (qn 2)) (.mul (.mul (.var 1) (.mul (.mul (.var 2) (.var 2)) (.var 2)))
      (.mul (.var 0) (.var 0)))) (.mul (.const (qn 1)) (.mul (.mul (.var 1) (.mul (.mul (.var 2) (.var 2)) (.var 2)))
      (.mul (.var 0) (.var 0))))) (.mul (.var 0) (.var 0))) (e2 := .mul (.add (.mul (.const (qn 3)) (.mul (.var 1) (.mul (.mul (.var 2) (.var 2)) (.var 2))))
      (.const (qn 1))) (.mul (.var 0) (.var 0))) fun v => by
          show Q.Eqv ((qn 2) * ((v 1) * ((v 2) * (v 2) * (v 2)) * ((v 0) * (v 0))) + (qn 1) * ((v 1) * ((v 2) * (v 2) * (v 2)) * ((v 0) * (v 0))) + (v 0) * (v 0)) (((qn 3) * ((v 1) * ((v 2) * (v 2) * (v 2))) + (qn 1)) * ((v 0) * (v 0)))
          generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring
abbrev wk (w : C) (k : Nat) : C := w + ofR (R.ofQ (qn k))
theorem wk_succ (w : C) (k : Nat) : Eqv (wk w (k + 1)) (wk w k + ofR (R.ofQ 1)) :=
  ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) (mq_succ_eqv' k)) (RE.eqv [w.re, R.ofQ (qn k)] (e1 := .add (.var 0) (.add (.var 1) (.const 1))) (e2 := .add (.add (.var 0) (.var 1)) (.const 1)) fun v => by
          show Q.Eqv ((v 0) + ((v 1) + 1)) ((v 0) + (v 1) + 1)
          generalize v 0 = x0; generalize v 1 = x1; pring),
    RE.eqv [w.im] (e1 := .add (.var 0) (.const 0)) (e2 := .add (.add (.var 0) (.const 0)) (.const 0)) fun v => by
          show Q.Eqv ((v 0) + 0) ((v 0) + 0 + 0)
          generalize v 0 = x0; pring⟩
theorem wk_zero (w : C) : Eqv (wk w 0) w :=
  ⟨RE.eqv [w.re] (e1 := .add (.var 0) (.const (qn 0))) (e2 := .var 0) fun v => by
          show Q.Eqv ((v 0) + (qn 0)) ((v 0))
          generalize v 0 = x0; pring,
    RE.eqv [w.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by
          show Q.Eqv ((v 0) + 0) ((v 0))
          generalize v 0 = x0; pring⟩
abbrev phS (z L : C) : C := (z + -ofR (R.ofQ qhalf)) * L + -z
theorem fact_exp : ∀ n, Eqv (ofR (R.ofQ (qn (fact (n + 1))))) (cexp (dsum (fun m => ofR (R.lnat m)) n))
  | 0 => eqv_symm (eqv_trans (cexp_ofR _) (ofR_respects' (R.eqv_trans (R.exp_lnat 0)
      (R.ofQ_eqv (by decide)))))
  | n + 1 => by
    refine eqv_symm (eqv_trans (cexp_add _ _) (eqv_trans (mul_respects (eqv_symm (fact_exp n))
      (eqv_trans (cexp_ofR _) (ofR_respects' (R.exp_lnat (n + 1))))) (eqv_trans (eqv_symm
        (ofR_mul_real _ _)) (ofR_respects' ?_))))
    exact RE.eqv [] (e1 := .mul (.const (qn (fact (n + 1)))) (.const (qn (n + 1 + 1)))) (e2 := .const (qn (fact (n + 1 + 1)))) fun _ => by
          show Q.Eqv (qn (fact (n + 1)) * qn (n + 1 + 1)) (qn ((n + 1 + 1) * fact (n + 1)))
          generalize fact (n + 1) = F; pring
theorem R.lnat_inc_le (n : Nat) : R.Le (R.lnat (n + 1) + -R.lnat n) (R.ofQ (invSucc n)) := by
  refine R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_add _ _) (R.mul_respects
    (R.exp_lnat (n + 1)) (R.exp_neg_lnat n)))) (R.le_trans (R.le_of_eqv ?_)
      (R.one_add_le_exp (R.ofQ_le (Q.invSucc_nonneg n)))))
  exact RE.eqv [] (e1 := .mul (.const (qn (n + 1 + 1))) (.const (invSucc n))) (e2 := .add (.const 1) (.const (invSucc n))) fun _ => by
          show Q.Eqv ((qn (n + 1 + 1)) * (invSucc n)) (1 + (invSucc n))
          pring
theorem sc_alg (w : C) (m : Nat) :
    Eqv (w + ofR (R.ofQ (qn (m + 1)))) (ofR (R.ofQ (qn (m + 1))) * (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w)) :=
  ⟨RE.eqv [w.re, w.im] (e1 := (.add (.var 0) (.const (qn (m + 1))))) (e2 := (.add (.mul (.const (qn (m + 1))) (.add (.const 1) (.add (.mul (.const (invSucc m)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.neg (.mul (.const 0) (.add (.const 0) (.add (.mul (.const (invSucc m)) (.var 1)) (.mul (.const 0) (.var 0)))))))) fun v => by
          show Q.Eqv ((v 0) + (qn (m + 1))) ((qn (m + 1)) * (1 + ((invSucc m) * (v 0) + -(0 * (v 1)))) + -(0 * (0 + ((invSucc m) * (v 1) + 0 * (v 0)))))
          generalize v 0 = x0; generalize v 1 = x1; pring,
    RE.eqv [w.re, w.im] (e1 := (.add (.var 1) (.const 0))) (e2 := (.add (.mul (.const (qn (m + 1))) (.add (.const 0) (.add (.mul (.const (invSucc m)) (.var 1)) (.mul (.const 0) (.var 0))))) (.mul (.const 0) (.add (.const 1) (.add (.mul (.const (invSucc m)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))))) fun v => by
          show Q.Eqv ((v 1) + 0) ((qn (m + 1)) * (0 + ((invSucc m) * (v 1) + 0 * (v 0))) + 0 * (1 + ((invSucc m) * (v 0) + -(0 * (v 1)))))
          generalize v 0 = x0; generalize v 1 = x1; pring⟩
theorem mu_alg (w : C) (m : Nat) :
    Eqv (ofR (R.ofQ (qn (m + 1))) * (ofR (R.ofQ (invSucc m)) * w) + -w) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [w.re, w.im] (e1 := (.add (.add (.mul (.const (qn (m + 1))) (.add (.mul (.const (invSucc m)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.const (invSucc m)) (.var 1)) (.mul (.const 0) (.var 0)))))) (.neg (.var 0)))) (e2 := (.const 0)) fun v => by
          show Q.Eqv ((qn (m + 1)) * ((invSucc m) * (v 0) + -(0 * (v 1))) + -(0 * ((invSucc m) * (v 1) + 0 * (v 0))) + -(v 0)) (0)
          generalize v 0 = x0; generalize v 1 = x1; pring,
    RE.eqv [w.re, w.im] (e1 := (.add (.add (.mul (.const (qn (m + 1))) (.add (.mul (.const (invSucc m)) (.var 1)) (.mul (.const 0) (.var 0)))) (.mul (.const 0) (.add (.mul (.const (invSucc m)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.neg (.var 1)))) (e2 := (.const 0)) fun v => by
          show Q.Eqv ((qn (m + 1)) * ((invSucc m) * (v 1) + 0 * (v 0)) + 0 * ((invSucc m) * (v 0) + -(0 * (v 1))) + -(v 1)) (0)
          generalize v 0 = x0; generalize v 1 = x1; pring⟩
theorem phB_real {s b nv e i M K L S : R} (hs0 : R.Le (R.ofQ 0) s) (hsS : R.Le s S)
    (hb0 : R.Le (R.ofQ 0) b) (hbi : R.Le b (i * s)) (hnv0 : R.Le (R.ofQ 0) nv) (hnv : R.Le nv (K * b))
    (he : R.Le e (L * (nv * nv * nv))) (he0 : R.Le (R.ofQ 0) e) (hi0 : R.Le (R.ofQ 0) i) (hi1 : R.Le i (R.ofQ 1))
    (hM1 : R.Le (R.ofQ 1) M) (hMi : R.Eqv (M * i) (R.ofQ 1)) (hK0 : R.Le (R.ofQ 0) K)
    (hL0 : R.Le (R.ofQ 0) L) :
    R.Le ((s + R.ofQ (qn 1)) * b + R.ofQ (qn 1) * ((s + M + R.ofQ (qn 1)) * ((R.ofQ (qn 1) * b) * b)) +
        (s + M + R.ofQ (qn 1)) * e)
      (((S + R.ofQ (qn 1)) * S + (S + R.ofQ (qn 2)) * (S * S) +
        (S + R.ofQ (qn 2)) * (L * ((K * S) * (K * S) * (K * S)))) * i) := by
  have hS0 : R.Le (R.ofQ 0) S := R.le_trans hs0 hsS
  have hM0 : R.Le (R.ofQ 0) M := R.le_trans (R.ofQ_le (by decide)) hM1
  have hbS : R.Le b (i * S) := R.le_trans hbi (R.mul_le_mul_left hi0 hsS)
  have hiS := R.mul_nonneg hi0 hS0
  have hS1 : R.Le (R.ofQ 0) (S + R.ofQ (qn 1)) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
          show Q.Eqv (0) (0 + 0)
          pring)) (R.add_le_add hS0 (R.ofQ_le (Q.ofNat_nonneg 1)))
  have hS2 : R.Le (R.ofQ 0) (S + R.ofQ (qn 2)) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
          show Q.Eqv (0) (0 + 0)
          pring)) (R.add_le_add hS0 (R.ofQ_le (Q.ofNat_nonneg 2)))
  -- `s + M + 1 ≤ (S + 2) M`
  have hW : R.Le (s + M + R.ofQ (qn 1)) ((S + R.ofQ (qn 2)) * M) := by
    have a1 : R.Le (s + R.ofQ (qn 1)) ((S + R.ofQ (qn 1)) * M) :=
      R.le_trans (R.add_le_add hsS (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [S + R.ofQ (qn 1)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
          show Q.Eqv ((v 0)) ((v 0) * 1)
          generalize v 0 = x0; pring)) (R.mul_le_mul_left hS1 hM1))
    refine R.le_trans (R.le_of_eqv (RE.eqv [s, M] (e1 := .add (.add (.var 0) (.var 1)) (.const (qn 1))) (e2 := .add (.add (.var 0) (.const (qn 1))) (.var 1)) fun v => by
          show Q.Eqv ((v 0) + (v 1) + (qn 1)) ((v 0) + (qn 1) + (v 1))
          generalize v 0 = x0; generalize v 1 = x1; pring)) (R.le_trans
      (R.add_le_add a1 (R.le_refl _)) (R.le_of_eqv (RE.eqv [S, M] (e1 := .add (.mul (.add (.var 0) (.const (qn 1))) (.var 1)) (.var 1)) (e2 := .mul (.add (.var 0) (.const (qn 2))) (.var 1)) fun v => by
          show Q.Eqv (((v 0) + (qn 1)) * (v 1) + (v 1)) (((v 0) + (qn 2)) * (v 1))
          generalize v 0 = x0; generalize v 1 = x1; pring)))
  -- `M b² ≤ i S²`
  have hb2 : R.Le (M * (b * b)) (i * (S * S)) := by
    refine R.le_trans (R.mul_le_mul_left hM0 (rmul_le2 hbS hbS hiS hb0)) (R.le_of_eqv ?_)
    refine R.eqv_trans (RE.eqv [M, i, S] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2)))) (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 1) (.mul (.var 2) (.var 2)))) fun v => by
          show Q.Eqv ((v 0) * ((v 1) * (v 2) * ((v 1) * (v 2)))) ((v 0) * (v 1) * ((v 1) * ((v 2) * (v 2))))
          generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring)
      (R.eqv_trans (R.mul_respects hMi (R.eqv_refl _)) (RE.eqv [i * (S * S)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
          show Q.Eqv (1 * (v 0)) ((v 0))
          generalize v 0 = x0; pring))
  -- `M e ≤ i L (KS)³`
  have he3 : R.Le (M * e) (i * (L * ((K * S) * (K * S) * (K * S)))) := by
    have hKb : R.Le nv (K * (i * S)) := R.le_trans hnv (R.mul_le_mul_left hK0 hbS)
    have hKiS := R.mul_nonneg hK0 hiS
    have h3 : R.Le (nv * nv * nv) ((K * (i * S)) * (K * (i * S)) * (K * (i * S))) :=
      rmul_le2 (rmul_le2 hKb hKb hKiS hnv0) hKb (R.mul_nonneg hKiS hKiS) hnv0
    refine R.le_trans (R.mul_le_mul_left hM0 (R.le_trans he (R.mul_le_mul_left hL0 h3))) ?_
    have hii : R.Le (i * i) i := R.le_trans (R.mul_le_mul_left hi0 hi1) (R.le_of_eqv (RE.eqv [i] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
          show Q.Eqv ((v 0) * 1) ((v 0))
          generalize v 0 = x0; pring))
    have hX := R.mul_nonneg hL0 (R.mul_nonneg (R.mul_nonneg (R.mul_nonneg hK0 hS0) (R.mul_nonneg hK0 hS0))
      (R.mul_nonneg hK0 hS0))
    refine R.le_trans (R.le_of_eqv (RE.eqv [M, i, L, K, S] (e1 := .mul (.var 0) (.mul (.var 2) (.mul (.mul (.mul (.var 3) (.mul (.var 1) (.var 4)))
        (.mul (.var 3) (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.mul (.var 1) (.var 4)))))) (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 2) (.mul (.mul
        (.mul (.var 3) (.var 4)) (.mul (.var 3) (.var 4))) (.mul (.var 3) (.var 4)))))) fun v => by
          show Q.Eqv ((v 0) * ((v 2) * ((v 3) * ((v 1) * (v 4)) * ((v 3) * ((v 1) * (v 4))) * ((v 3) * ((v 1) * (v 4)))))) ((v 0) * (v 1) * ((v 1) * (v 1) * ((v 2) * ((v 3) * (v 4) * ((v 3) * (v 4)) * ((v 3) * (v 4))))))
          generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; generalize v 4 = x4; pring))
      (R.le_trans (R.mul_le_mul_right_r (R.le_of_eqv hMi) (R.mul_nonneg (R.sq_nonneg i) hX)) ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [i, L * ((K * S) * (K * S) * (K * S))] (e1 := .mul (.const 1) (.mul (.mul (.var 0) (.var 0)) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) fun v => by
          show Q.Eqv (1 * ((v 0) * (v 0) * (v 1))) ((v 0) * (v 0) * (v 1))
          generalize v 0 = x0; generalize v 1 = x1; pring)) (R.mul_le_mul_right_r hii hX)
  have t1 : R.Le ((s + R.ofQ (qn 1)) * b) ((S + R.ofQ (qn 1)) * (i * S)) :=
    rmul_le2 (R.add_le_add hsS (R.le_refl _)) hbS hS1 hb0
  have t3 : R.Le (R.ofQ (qn 1) * ((s + M + R.ofQ (qn 1)) * ((R.ofQ (qn 1) * b) * b)))
      ((S + R.ofQ (qn 2)) * (i * (S * S))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [s + M + R.ofQ (qn 1), b] (e1 := .mul (.const (qn 1)) (.mul (.var 0) (.mul (.mul (.const (qn 1)) (.var 1)) (.var 1)))) (e2 := .mul (.var 0) (.mul (.var 1) (.var 1))) fun v => by
          show Q.Eqv ((qn 1) * ((v 0) * ((qn 1) * (v 1) * (v 1)))) ((v 0) * ((v 1) * (v 1)))
          generalize v 0 = x0; generalize v 1 = x1; pring)) ?_
    refine R.le_trans (R.mul_le_mul_right_r hW (R.sq_nonneg b)) (R.le_trans (R.le_of_eqv
      (RE.eqv [S + R.ofQ (qn 2), M, b * b] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by
          show Q.Eqv ((v 0) * (v 1) * (v 2)) ((v 0) * ((v 1) * (v 2)))
          generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring)) (R.mul_le_mul_left hS2 hb2))
  have t4 : R.Le ((s + M + R.ofQ (qn 1)) * e) ((S + R.ofQ (qn 2)) * (i * (L * ((K * S) * (K * S) * (K * S))))) := by
    refine R.le_trans (R.mul_le_mul_right_r hW he0) (R.le_trans (R.le_of_eqv
      (RE.eqv [S + R.ofQ (qn 2), M, e] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by
          show Q.Eqv ((v 0) * (v 1) * (v 2)) ((v 0) * ((v 1) * (v 2)))
          generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring)) (R.mul_le_mul_left hS2 he3))
  refine R.le_trans (R.add_le_add (R.add_le_add t1 t3) t4) (R.le_of_eqv ?_)
  exact RE.eqv [S, i, L * ((K * S) * (K * S) * (K * S))] (e1 := .add (.add (.mul (.add (.var 0) (.const (qn 1))) (.mul (.var 1) (.var 0)))
      (.mul (.add (.var 0) (.const (qn 2))) (.mul (.var 1) (.mul (.var 0) (.var 0)))))
      (.mul (.add (.var 0) (.const (qn 2))) (.mul (.var 1) (.var 2)))) (e2 := .mul (.add (.add (.mul (.add (.var 0) (.const (qn 1))) (.var 0))
      (.mul (.add (.var 0) (.const (qn 2))) (.mul (.var 0) (.var 0))))
      (.mul (.add (.var 0) (.const (qn 2))) (.var 2))) (.var 1)) fun v => by
          show Q.Eqv (((v 0) + (qn 1)) * ((v 1) * (v 0)) + ((v 0) + (qn 2)) * ((v 1) * ((v 0) * (v 0))) + ((v 0) + (qn 2)) * ((v 1) * (v 2))) ((((v 0) + (qn 1)) * (v 0) + ((v 0) + (qn 2)) * ((v 0) * (v 0)) + ((v 0) + (qn 2)) * (v 2)) * (v 1))
          generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring
abbrev Z0 : Nat := 8 * (l1pK + 1)
abbrev rCst : R :=
  R.ofQ (qn 3) * (lcK (eB 1) * (R.ofQ (qn (l1pK)) * R.ofQ (qn (l1pK)) * R.ofQ (qn (l1pK)))) +
    R.ofQ (qn 1)
/-- The constant of the Stirling tail. Irreducible: unfolding it would make the elaborator evaluate `R.bound rCst`,
the integer bound of a real built from `exp` and `log`, with enormous intermediate integers (out of memory). -/
@[irreducible] def rhoK (j : Nat) : Nat := R.bound rCst * ((4 * j + 4) * (4 * j + 4))

theorem rhoK_eq (j : Nat) : rhoK j = R.bound rCst * ((4 * j + 4) * (4 * j + 4)) := by unfold rhoK; rfl
theorem norm_wk_re (w : C) (k : Nat) : R.Le (w.re + R.ofQ (qn k)) (n1 (wk w k)) := by
  change R.Le _ (R.abs (w.re + R.ofQ (qn k)) + R.abs (w.im + R.ofQ 0))
  exact R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (w.re + R.ofQ (qn k))] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
          show Q.Eqv ((v 0)) ((v 0) + 0)
          generalize v 0 = x0; pring)) (R.add_le_add (R.le_refl _)
      (R.abs_nonneg _)))
theorem norm_wk_ge {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    R.Le (n1 w) (n1 (wk w k)) := by
  have h0 := re_nonneg_of hd
  have hk : R.Le (R.ofQ 0) (w.re + R.ofQ (qn k)) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
          show Q.Eqv (0) (0 + 0)
          pring)) (R.add_le_add h0 (R.ofQ_le (Q.ofNat_nonneg k)))
  change R.Le (R.abs w.re + R.abs w.im) (R.abs (w.re + R.ofQ (qn k)) + R.abs (w.im + R.ofQ 0))
  refine R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_of_nonneg' h0)) (R.le_trans (R.le_trans
    (R.le_of_eqv (RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
          show Q.Eqv ((v 0)) ((v 0) + 0)
          generalize v 0 = x0; pring))
    (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.ofNat_nonneg k)))) (R.le_of_eqv (R.eqv_symm (R.abs_of_nonneg' hk)))))
    (R.le_of_eqv (R.abs_respects (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
          show Q.Eqv ((v 0)) ((v 0) + 0)
          generalize v 0 = x0; pring)))
theorem norm_wk_ge_k {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    R.Le (R.ofQ (qn (k + 1) * invSucc (2 * j + 1))) (n1 (wk w k)) := by
  have h1 : Q.Le (invSucc (2 * j + 1)) 1 := Q.invSucc_le_one _
  have e : Q.Eqv (qn (k + 1) * invSucc (2 * j + 1)) (invSucc (2 * j + 1) + qn k * invSucc (2 * j + 1)) := by
    generalize invSucc (2 * j + 1) = i; pring
  have hq : Q.Le (qn (k + 1) * invSucc (2 * j + 1)) (invSucc (2 * j + 1) + qn k) :=
    Q.le_of_eqv_of_le (Q.eqv_symm' e) (Q.add_le_add (Q.le_refl _) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (Q.ofNat_nonneg k) h1)
      (qmul_one _)))
  exact R.le_trans (R.ofQ_le hq) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.le_trans
    (R.add_le_add hd (R.le_refl _)) (norm_wk_re w k)))
theorem inv_wk_le2 {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (k : Nat) :
    R.Le (R.ofQ (qn Z0) * n1 (invA (wk w k) (apart_of_re (re_shift hd k)))) (R.ofQ (qn 2)) :=
  R.le_trans (R.mul_le_mul_right_r (R.le_trans hZ (norm_wk_ge hd k)) (n1_nonneg _))
    (norm_mul_norm_inv _ _)
theorem inv_wk_regime {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (k : Nat) :
    R.Le (n1 (invA (wk w k) (apart_of_re (re_shift hd k)))) (R.ofQ (invSucc 1)) ∧
      R.Le (R.ofQ (qn (l1pK)) * n1 (invA (wk w k) (apart_of_re (re_shift hd k)))) (R.ofQ (invSucc 3)) := by
  have h := inv_wk_le2 hd hZ k
  have hx := n1_nonneg (invA (wk w k) (apart_of_re (re_shift hd k)))
  generalize n1 (invA (wk w k) (apart_of_re (re_shift hd k))) = x at h hx ⊢
  refine ⟨?_, ?_⟩
  · have h4 : R.Le (R.ofQ (qn 4) * x) (R.ofQ (qn 2)) :=
      R.le_trans (R.mul_le_mul_right_r (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (by decide)))) hx) h
    refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const (invSucc 3)) (.mul (.const (qn 4)) (.var 0))) fun v => by
          show Q.Eqv ((v 0)) ((invSucc 3) * ((qn 4) * (v 0)))
          generalize v 0 = x0; pring))
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 3)) h4) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 3)) (.const (qn 2))) (e2 := .const (invSucc 1)) fun _ => by
          show Q.Eqv ((invSucc 3) * (qn 2)) ((invSucc 1))
          pring)))
  · have h8 : R.Le (R.ofQ (qn 8) * (R.ofQ (qn (l1pK)) * x)) (R.ofQ (qn 2)) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.const (qn 8)) (.mul (.const (qn (l1pK))) (.var 0))) (e2 := .mul (.const (qn (8 * l1pK))) (.var 0)) fun v => by
          show Q.Eqv ((qn 8) * ((qn (l1pK)) * (v 0))) ((qn (8 * l1pK)) * (v 0))
          generalize v 0 = x0; pring)) (R.le_trans
          (R.mul_le_mul_right_r (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (by decide)))) hx) h)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (qn (l1pK)) * x] (e1 := .var 0) (e2 := .mul (.const (invSucc 7)) (.mul (.const (qn 8)) (.var 0))) fun v => by
          show Q.Eqv ((v 0)) ((invSucc 7) * ((qn 8) * (v 0)))
          generalize v 0 = x0; pring))
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 7)) h8) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 7)) (.const (qn 2))) (e2 := .const (invSucc 3)) fun _ => by
          show Q.Eqv ((invSucc 7) * (qn 2)) ((invSucc 3))
          pring)))
theorem inv_wk_k {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    R.Le (n1 (invA (wk w k) (apart_of_re (re_shift hd k)))) (R.ofQ (qn (4 * j + 4) * invSucc k)) := by
  have h := R.le_trans (R.mul_le_mul_right_r (norm_wk_ge_k hd k) (n1_nonneg (invA (wk w k) (apart_of_re (re_shift hd k)))))
    (norm_mul_norm_inv (wk w k) (apart_of_re (re_shift hd k)))
  have hx := n1_nonneg (invA (wk w k) (apart_of_re (re_shift hd k)))
  generalize n1 (invA (wk w k) (apart_of_re (re_shift hd k))) = x at h hx ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const (invSucc k * qn (2 * j + 2))) (.mul (.const (qn (k + 1) * invSucc (2 * j + 1))) (.var 0))) fun v => by
          show Q.Eqv ((v 0)) ((invSucc k * qn (2 * j + 2)) * ((qn (k + 1) * invSucc (2 * j + 1)) * (v 0)))
          generalize v 0 = x0; pring)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg _)
      (Q.ofNat_nonneg _))) h) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc k * qn (2 * j + 2))) (.const (qn 2))) (e2 := .const (qn (4 * j + 4) * invSucc k)) fun _ => by
          show Q.Eqv ((invSucc k * qn (2 * j + 2)) * (qn 2)) ((qn (4 * j + 4) * invSucc k))
          pring)))
theorem cb_nonneg (S : Nat) : R.Le (R.ofQ 0)
    ((R.ofQ (qn S) + R.ofQ (qn 1)) * R.ofQ (qn S) + (R.ofQ (qn S) + R.ofQ (qn 2)) *
      (R.ofQ (qn S) * R.ofQ (qn S)) + (R.ofQ (qn S) + R.ofQ (qn 2)) * (lcK (eB 1) *
        ((R.ofQ (qn (lgK 1 2)) * R.ofQ (qn S)) * (R.ofQ (qn (lgK 1 2)) * R.ofQ (qn S)) *
          (R.ofQ (qn (lgK 1 2)) * R.ofQ (qn S))))) := by
  have h0 : ∀ n : Nat, R.Le (R.ofQ 0) (R.ofQ (qn n)) := fun n => R.ofQ_le (Q.ofNat_nonneg n)
  have hKS := R.mul_nonneg (h0 (lgK 1 2)) (h0 S)
  exact R.add_nn (R.add_nn (R.mul_nonneg (R.add_nn (h0 S) (h0 1)) (h0 S)) (R.mul_nonneg (R.add_nn (h0 S) (h0 2))
    (R.mul_nonneg (h0 S) (h0 S)))) (R.mul_nonneg (R.add_nn (h0 S) (h0 2)) (R.mul_nonneg (lcK_nonneg _)
      (R.mul_nonneg (R.mul_nonneg hKS hKS) hKS)))
theorem half_bound (B N : Nat) (h : 2 * B + 2 ≤ N) :
    R.Le (R.ofQ (qn B) * R.ofQ (invSucc N)) (R.ofQ (invSucc 1)) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn B)) (.const (invSucc N))) (e2 := .mul (.const (invSucc 1)) (.mul (.const (qn (2 * B))) (.const (invSucc N)))) fun _ => by
          show Q.Eqv ((qn B) * (invSucc N)) ((invSucc 1) * ((qn (2 * B)) * (invSucc N)))
          pring))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (R.mul_le_mul_right_r
      (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_trans (Nat.le_add_right (2 * B) 2) (Nat.le_trans h (Nat.le_succ N)))))) (R.ofQ_le (Q.invSucc_nonneg N))))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.mul (.const (qn (N + 1))) (.const (invSucc N)))) (e2 := .const (invSucc 1)) fun _ => by
          show Q.Eqv ((invSucc 1) * ((qn (N + 1)) * (invSucc N))) ((invSucc 1))
          pring)))
abbrev lFn (n : Nat) : C := dsum (fun m => ofR (R.lnat m)) n
abbrev Gn {j : Nat} (w : C) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (n : Nat) : C :=
  cexp (w * ofR (R.lnat n)) * Pc w hd (n + 1)
theorem dd_final {X DD : R} {N k : Nat} (hDD0 : R.Le (R.ofQ 0) DD) (hNB : 2 * R.bound DD + 2 ≤ N)
    (hNk : k ≤ N)
    (hdt : R.Le X (DD * R.ofQ (invSucc N) + R.ofQ (qn 4) * R.ofQ (invSucc (k + 7)))) :
    R.Le X (DD * R.ofQ (invSucc N) + R.ofQ (qn 4) * R.ofQ (invSucc k)) ∧ R.Le X (R.ofQ (qn 1)) := by
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (invSucc N)) := R.ofQ_le (Q.invSucc_nonneg N)
  refine ⟨R.le_trans hdt (R.add_le_add (R.le_refl _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 4))
    (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right k 7))))), ?_⟩
  have hDb : R.Le (DD * R.ofQ (invSucc N)) (R.ofQ (invSucc 1)) :=
    R.le_trans (R.mul_le_mul_right_r (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)) hi0) (half_bound _ N hNB)
  have h4 : R.Le (R.ofQ (qn 4) * R.ofQ (invSucc (k + 7))) (R.ofQ (invSucc 1)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn 4)) (.const (invSucc (k + 7)))) (e2 := .const (qn 4 * invSucc (k + 7))) fun _ => by
          show Q.Eqv ((qn 4) * (invSucc (k + 7))) ((qn 4 * invSucc (k + 7)))
          pring)) (R.ofQ_le ?_)
    exact Q.ofNat_mul_invSucc_le (S := 4) (p := k + 7) (m := 1) (Nat.le_add_left 8 k)
  exact R.le_trans hdt (R.le_trans (R.add_le_add hDb h4) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (invSucc 1))) (e2 := .const (qn 1)) fun _ => by
          show Q.Eqv ((invSucc 1) + (invSucc 1)) ((qn 1))
          pring)))
theorem conv_eqv {X Y : C} (C : R) (h : ∀ k, R.Le (n1 (X + -Y)) (C * R.ofQ (invSucc k))) : Eqv X Y :=
  eqv_of_n1_sub (R.le_of_le_add_small (c := R.bound C) fun k => R.le_trans (h k) (R.le_trans
    (R.mul_le_mul_right_r (R.le_trans (R.le_abs_self' C) (R.abs_le_bound C)) (R.ofQ_le (Q.invSucc_nonneg k)))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn (R.bound C))) (.const (invSucc k))) (e2 := .add (.const 0) (.const (qn (R.bound C) * invSucc k)))
      fun _ => by
        show Q.Eqv (qn (R.bound C) * invSucc k) (0 + qn (R.bound C) * invSucc k)
        generalize R.bound C = B; generalize invSucc k = i; pring))))
theorem stir_est {H H0 G G0 b d : C} {A1 A2 DD i ik : R} (hA1 : R.Le (R.ofQ 0) A1)
    (hA2 : R.Le (R.ofQ 0) A2) (hDD : R.Le (R.ofQ 0) DD) (hi0 : R.Le (R.ofQ 0) i) (hik : R.Le i ik)
    (hi1 : R.Le i (R.ofQ 1))
    (h1 : R.Le (n1 (H + -G)) (A1 * i)) (h2 : R.Le (n1 (H0 + -G0)) (A2 * i))
    (hG : Eqv G (cexp (b + d))) (hG0 : Eqv G0 (cexp b))
    (hd : R.Le (n1 d) (DD * i + R.ofQ (qn 4) * ik)) (hd1 : R.Le (n1 d) (R.ofQ (qn 1))) :
    R.Le (n1 (H + -H0))
      ((A1 + A2 + (n1 H0 + A2) * (R.ofQ (qn (1 + 1 * eB 1)) * (DD + R.ofQ (qn 4)))) * ik) := by
  have hik0 := R.le_trans hi0 hik
  have hd1' : R.Le (n1 ((b + d) + -b)) (R.ofQ (qn 1)) := R.le_of_eqv_of_le (n1_respects (bdd_alg b d)) hd1
  have hE := exp_sub_le (b + d) b hd1'
  have hGG : R.Le (n1 (G + -G0)) (n1 G0 * (R.ofQ (qn (1 + 1 * eB 1)) * n1 d)) :=
    R.le_of_eqv_of_le (n1_respects (add_respects hG (neg_respects hG0))) (R.le_trans hE
      (R.le_of_eqv (R.mul_respects (n1_respects (eqv_symm hG0)) (R.mul_respects (R.eqv_refl _)
        (n1_respects (bdd_alg b d))))))
  have hG0n : R.Le (n1 G0) (n1 H0 + A2) :=
    R.le_of_eqv_of_le (n1_respects (g0h_alg H0 G0)) (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _)
      (R.le_of_eqv_of_le (n1_neg _) (R.le_trans h2 (R.le_trans (R.mul_le_mul_left hA2 hi1)
        (R.le_of_eqv (RE.eqv [A2] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
          show Q.Eqv ((v 0) * 1) ((v 0))
          generalize v 0 = x0; pring)))))))
  have hEc : R.Le (R.ofQ 0) (R.ofQ (qn (1 + 1 * eB 1))) := R.ofQ_le (Q.ofNat_nonneg _)
  have hB0 : R.Le (R.ofQ 0) (n1 H0 + A2) := R.le_trans (n1_nonneg _) hG0n
  have hdk : R.Le (n1 d) ((DD + R.ofQ (qn 4)) * ik) :=
    R.le_trans hd (R.le_trans (R.add_le_add (R.mul_le_mul_left hDD hik) (R.le_refl _)) (R.le_of_eqv
      (RE.eqv [DD, ik] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const (qn 4)) (.var 1))) (e2 := .mul (.add (.var 0) (.const (qn 4))) (.var 1)) fun v => by
          show Q.Eqv ((v 0) * (v 1) + (qn 4) * (v 1)) (((v 0) + (qn 4)) * (v 1))
          generalize v 0 = x0; generalize v 1 = x1; pring)))
  have t2 : R.Le (n1 (G + -G0)) ((n1 H0 + A2) * (R.ofQ (qn (1 + 1 * eB 1)) * ((DD + R.ofQ (qn 4)) * ik))) :=
    R.le_trans hGG (rmul_le2 hG0n (R.mul_le_mul_left hEc hdk) hB0 (R.mul_nonneg hEc (n1_nonneg _)))
  refine R.le_of_eqv_of_le (n1_respects (tri_alg' H H0 G G0)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans h1
      (R.mul_le_mul_left hA1 hik)) t2)) (R.le_of_eqv_of_le (n1_neg _) (R.le_trans h2
        (R.mul_le_mul_left hA2 hik)))) (R.le_of_eqv ?_)))
  exact RE.eqv [A1, A2, ik, n1 H0 + A2, R.ofQ (qn (1 + 1 * eB 1)), DD + R.ofQ (qn 4)] (e1 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.var 3) (.mul (.var 4) (.mul (.var 5) (.var 2)))))
      (.mul (.var 1) (.var 2))) (e2 := .mul (.add (.add (.var 0) (.var 1)) (.mul (.var 3) (.mul (.var 4) (.var 5)))) (.var 2)) fun v => by
          show Q.Eqv ((v 0) * (v 2) + (v 3) * ((v 4) * ((v 5) * (v 2))) + (v 1) * (v 2)) (((v 0) + (v 1) + (v 3) * ((v 4) * (v 5))) * (v 2))
          generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; generalize v 4 = x4; generalize v 5 = x5; pring
theorem regime_mK (K S m : Nat) (h : 2 * ((K + 1) * (S + 1)) ≤ m) :
    R.Le (R.ofQ (invSucc m) * R.ofQ (qn S)) (R.ofQ (invSucc 1)) ∧
      R.Le (R.ofQ (qn K) * (R.ofQ (invSucc m) * R.ofQ (qn S))) (R.ofQ (qn 1)) := by
  have hP : S + 1 ≤ (K + 1) * (S + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hKS : K * S ≤ (K + 1) * (S + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (invSucc m)) := R.ofQ_le (Q.invSucc_nonneg m)
  have hMi : R.Eqv (R.ofQ (qn (m + 1)) * R.ofQ (invSucc m)) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (qn (m + 1))) (.const (invSucc m))) (e2 := .const 1) fun _ =>
      show Q.Eqv (qn (m + 1) * invSucc m) 1 by pring
  generalize (K + 1) * (S + 1) = P at h hP hKS
  have h2S : 2 * S ≤ m + 1 := Nat.le_trans (Nat.le_add_right (2 * S) 2) (Nat.le_trans (Nat.mul_le_mul_left 2 hP) (Nat.le_trans h (Nat.le_succ m)))
  have hKS' : K * S ≤ m + 1 := Nat.le_trans hKS (Nat.le_trans (nle_two_mul P) (Nat.le_trans h (Nat.le_succ m)))
  refine ⟨?_, ?_⟩
  · refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc m)) (.const (qn S)))
      (e2 := .mul (.const (invSucc 1)) (.mul (.const (qn (2 * S))) (.const (invSucc m)))) fun _ =>
        show Q.Eqv (invSucc m * qn S) (invSucc 1 * (qn (2 * S) * invSucc m)) by generalize invSucc m = i; pring))
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (R.mul_le_mul_right_r
        (R.ofQ_le (Q.ofZ_le (Z.ofNat_le h2S))) hi0)) (R.le_trans (R.mul_le_mul_left
          (R.ofQ_le (Q.invSucc_nonneg 1)) (R.le_of_eqv hMi)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 1))
            (e2 := .const (invSucc 1)) fun _ => show Q.Eqv (invSucc 1 * 1) (invSucc 1) by decide))))
  · refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn K)) (.mul (.const (invSucc m)) (.const (qn S))))
      (e2 := .mul (.const (qn (K * S))) (.const (invSucc m))) fun _ =>
        show Q.Eqv (qn K * (invSucc m * qn S)) (qn (K * S) * invSucc m) by generalize invSucc m = i; pring))
      (R.le_trans (R.mul_le_mul_right_r (R.ofQ_le (Q.ofZ_le (Z.ofNat_le hKS'))) hi0)
        (R.le_trans (R.le_of_eqv hMi) (R.ofQ_le (by decide))))

theorem regime_m (S m : Nat) (h : 2 * ((lgK 1 2 + 1) * (S + 1)) ≤ m) :
    R.Le (R.ofQ (invSucc m) * R.ofQ (qn S)) (R.ofQ (invSucc 1)) ∧
      R.Le (R.ofQ (qn (lgK 1 2)) * (R.ofQ (invSucc m) * R.ofQ (qn S))) (R.ofQ (qn 1)) :=
  regime_mK (lgK 1 2) S m h

end C

end TDLean.PureReal
