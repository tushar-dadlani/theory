/-
  TDLean.PureReal.CDivZero308 -- **H195: dividing a holomorphic function by a linear factor at a zero, with no axioms
  at all** (the parts of `TDLean.Constructive.CxDivZero` the height-308 chain uses).

  `F` has a derivative on a rectangle `rB` containing the disc `n1 (z − z₀) ≤ 4L`, and `F(z*) = 0` at a point `z*` of
  the quarter disc. The quotient `G = F/(z − z*)` is a Cauchy-type integral of the rescaled `Φ(u) = F(z₀ + Lu)` on the
  unit circle (`C.qKq`, derivative `C.qKq'`); `G` is `HoloR` on every rectangle inside the quarter disc
  (`C.Gq_holo`), `F(z) = (z − z*) G(z)` (`C.Gq_eq`), `F'(z) = G(z) + (z − z*) G'(z)` (`C.Gq_eq'`, by the product rule
  and uniqueness of derivatives on a rectangle, `C.deriv_unique_rect`), and `|G|` is bounded below on the boundary
  where `|F|` is (`C.Gq_low`).

  Guards: `TDLean/Audit/PureRealWave235.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CWindNonneg308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def qd_split_algL : CE := (.mul (.add (.var 5) (.neg (.var 6))) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)))
def qd_split_algR : CE := (.add (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.add (.var 4) (.neg (.var 6))) (.var 3))) (.neg (.mul (.mul (.mul (.var 0) (.var 3)) (.var 2)) (.mul (.add (.var 4) (.neg (.var 5))) (.var 1)))))

theorem qd_split_alg (P A D As g u s : C) : Eqv ((u + -s) * (((P * A) * D) * As)) (((P * A) * D) * ((g + -s) * As) + -(((P * As) * D) * ((g + -u) * A))) := by
  have e : Eqv (qd_split_algL.toC [P, A, D, As, g, u, s]) (qd_split_algR.toC [P, A, D, As, g, u, s]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def invd_algL : CE := (.add (.mul (.var 0) (.mul (.var 2) (.var 1))) (.neg (.mul (.mul (.var 3) (.var 0)) (.var 1))))
def invd_algR : CE := (.mul (.mul (.add (.var 2) (.neg (.var 3))) (.var 1)) (.var 0))

theorem invd_alg (Bh A a b : C) : Eqv (Bh * (a * A) + -((b * Bh) * A)) (((a + -b) * A) * Bh) := by
  have e : Eqv (invd_algL.toC [Bh, A, a, b]) (invd_algR.toC [Bh, A, a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gsubw_algL : CE := (.add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.add (.var 1) (.var 2))))))
def gsubw_algR : CE := (.var 2)

theorem gsubw_alg (g u h : C) : Eqv ((g + -u) + -(g + -(u + h))) (h) := by
  have e : Eqv (gsubw_algL.toC [g, u, h]) (gsubw_algR.toC [g, u, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gsub2_algL : CE := (.add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 2)))))
def gsub2_algR : CE := (.add (.var 2) (.neg (.var 1)))

theorem gsub2_alg (g u s : C) : Eqv ((g + -u) + -(g + -s)) (s + -u) := by
  have e : Eqv (gsub2_algL.toC [g, u, s]) (gsub2_algR.toC [g, u, s]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def qd1_algL : CE := (.add (.add (.mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.var 4)) (.neg (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.var 4)))) (.neg (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.var 4)) (.var 2)) (.var 5))))
def qd1_algR : CE := (.add (.mul (.mul (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (.var 3)) (.var 4)) (.neg (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.var 4)) (.var 2)) (.var 5))))

theorem qd1_alg (P Bh A D As h : C) : Eqv (((P * Bh) * D) * As + -(((P * A) * D) * As) + -(((((P * A) * D) * As) * A) * h)) (((P * (Bh + -A)) * D) * As + -(((((P * A) * D) * As) * A) * h)) := by
  have e : Eqv (qd1_algL.toC [P, Bh, A, D, As, h]) (qd1_algR.toC [P, Bh, A, D, As, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def qd2_algL : CE := (.add (.mul (.mul (.mul (.var 0) (.mul (.mul (.var 5) (.var 2)) (.var 1))) (.var 3)) (.var 4)) (.neg (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.var 4)) (.var 2)) (.var 5))))
def qd2_algR : CE := (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.add (.var 1) (.neg (.var 2))))

theorem qd2_alg (P Bh A D As h : C) : Eqv (((P * ((h * A) * Bh)) * D) * As + -(((((P * A) * D) * As) * A) * h)) (((((P * A) * D) * As) * h) * (Bh + -A)) := by
  have e : Eqv (qd2_algL.toC [P, Bh, A, D, As, h]) (qd2_algR.toC [P, Bh, A, D, As, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def qd3_algL : CE := (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.mul (.mul (.var 5) (.var 2)) (.var 1)))
def qd3_algR : CE := (.mul (.mul (.var 5) (.var 5)) (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.var 4)) (.var 2)) (.var 1)))

theorem qd3_alg (P Bh A D As h : C) : Eqv (((((P * A) * D) * As) * h) * ((h * A) * Bh)) ((h * h) * (((((P * A) * D) * As) * A) * Bh)) := by
  have e : Eqv (qd3_algL.toC [P, Bh, A, D, As, h]) (qd3_algR.toC [P, Bh, A, D, As, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ql1_algL : CE := (.add (.mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.var 4)) (.neg (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.var 4))))
def ql1_algR : CE := (.mul (.mul (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (.var 3)) (.var 4))

theorem ql1_alg (P Ap A D As : C) : Eqv (((P * Ap) * D) * As + -(((P * A) * D) * As)) (((P * (Ap + -A)) * D) * As) := by
  have e : Eqv (ql1_algL.toC [P, Ap, A, D, As]) (ql1_algR.toC [P, Ap, A, D, As]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ql2_algL : CE := (.mul (.mul (.mul (.var 0) (.mul (.mul (.var 5) (.var 2)) (.var 1))) (.var 3)) (.var 4))
def ql2_algR : CE := (.mul (.var 5) (.mul (.mul (.mul (.mul (.var 0) (.var 2)) (.var 1)) (.var 3)) (.var 4)))

theorem ql2_alg (P Ap A D As d : C) : Eqv (((P * ((d * A) * Ap)) * D) * As) (d * ((((P * A) * Ap) * D) * As)) := by
  have e : Eqv (ql2_algL.toC [P, Ap, A, D, As, d]) (ql2_algR.toC [P, Ap, A, D, As, d]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def qm1_algL : CE := (.add (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.var 4)) (.var 1)) (.neg (.mul (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.var 4)) (.var 2))))
def qm1_algR : CE := (.mul (.mul (.mul (.var 0) (.var 3)) (.var 4)) (.mul (.add (.var 1) (.neg (.var 2))) (.add (.var 1) (.var 2))))

theorem qm1_alg (P Ap A D As : C) : Eqv ((((P * Ap) * D) * As) * Ap + -(((((P * A) * D) * As) * A))) (((P * D) * As) * ((Ap + -A) * (Ap + A))) := by
  have e : Eqv (qm1_algL.toC [P, Ap, A, D, As]) (qm1_algR.toC [P, Ap, A, D, As]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def qm2_algL : CE := (.mul (.mul (.mul (.var 0) (.var 3)) (.var 4)) (.mul (.mul (.mul (.var 5) (.var 2)) (.var 1)) (.add (.var 1) (.var 2))))
def qm2_algR : CE := (.mul (.var 5) (.mul (.mul (.mul (.mul (.var 0) (.var 3)) (.var 4)) (.mul (.var 2) (.var 1))) (.add (.var 1) (.var 2))))

theorem qm2_alg (P Ap A D As d : C) : Eqv (((P * D) * As) * (((d * A) * Ap) * (Ap + A))) (d * ((((P * D) * As) * (A * Ap)) * (Ap + A))) := by
  have e : Eqv (qm2_algL.toC [P, Ap, A, D, As, d]) (qm2_algR.toC [P, Ap, A, D, As, d]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def dhw_algL : CE := (.add (.var 0) (.neg (.var 1)))
def dhw_algR : CE := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))

theorem dhw_alg (u s z0 : C) : Eqv (u + -s) ((u + -z0) + -(s + -z0)) := by
  have e : Eqv (dhw_algL.toC [u, s, z0]) (dhw_algR.toC [u, s, z0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def uh_algL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.var 0)))
def uh_algR : CE := (.var 1)

theorem uh_alg (u h : C) : Eqv ((u + h) + -u) (h) := by
  have e : Eqv (uh_algL.toC [u, h]) (uh_algR.toC [u, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def lm_algL : CE := (.add (.add (.mul (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.var 3)) (.neg (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)))) (.neg (.mul (.add (.mul (.ofQ 1) (.var 4)) (.mul (.add (.var 0) (.neg (.var 2))) (.var 5))) (.var 1))))
def lm_algR : CE := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.var 5) (.var 1))))) (.mul (.var 1) (.add (.var 3) (.neg (.var 4)))))

theorem lm_alg (z h zs G1 G0 Gp : C) : Eqv (((z + h) + -zs) * G1 + -((z + -zs) * G0) + -((ofR (R.ofQ 1) * G0 + (z + -zs) * Gp) * h)) ((z + -zs) * (G1 + -G0 + -(Gp * h)) + h * (G1 + -G0)) := by
  have e : Eqv (lm_algL.toC [z, h, zs, G1, G0, Gp]) (lm_algR.toC [z, h, zs, G1, G0, Gp]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def dq_algL : CE := (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 3) (.var 4)))) (.neg (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 4))))))
def dq_algR : CE := (.mul (.add (.var 2) (.neg (.var 3))) (.var 4))

theorem dq_alg (A1 A0 F1 F2 h : C) : Eqv ((A1 + -A0 + -(F2 * h)) + -(A1 + -A0 + -(F1 * h))) ((F1 + -F2) * h) := by
  have e : Eqv (dq_algL.toC [A1, A0, F1, F2, h]) (dq_algR.toC [A1, A0, F1, F2, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gqw_algL : CE := (.add (.add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 0) (.mul (.var 1) (.var 3))))) (.neg (.mul (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.var 4)))) (.var 5))))
def gqw_algR : CE := (.mul (.mul (.var 0) (.var 1)) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.var 4) (.mul (.var 1) (.var 5))))))

theorem gqw_alg (ic Li K1 K0 Kp h : C) : Eqv (ic * (Li * K1) + -(ic * (Li * K0)) + -((ic * (Li * (Li * Kp))) * h)) ((ic * Li) * (K1 + -K0 + -(Kp * (Li * h)))) := by
  have e : Eqv (gqw_algL.toC [ic, Li, K1, K0, Kp, h]) (gqw_algR.toC [ic, Li, K1, K0, Kp, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gl_algL : CE := (.add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 0) (.mul (.var 1) (.var 3)))))
def gl_algR : CE := (.mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.neg (.var 3))))

theorem gl_alg (ic Li K1 K0 : C) : Eqv (ic * (Li * K1) + -(ic * (Li * K0))) ((ic * Li) * (K1 + -K0)) := by
  have e : Eqv (gl_algL.toC [ic, Li, K1, K0]) (gl_algR.toC [ic, Li, K1, K0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gl2_algL : CE := (.add (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.var 2)))) (.neg (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.var 3))))))
def gl2_algR : CE := (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.add (.var 2) (.neg (.var 3))))

theorem gl2_alg (ic Li K1 K0 : C) : Eqv (ic * (Li * (Li * K1)) + -(ic * (Li * (Li * K0)))) ((ic * (Li * Li)) * (K1 + -K0)) := by
  have e : Eqv (gl2_algL.toC [ic, Li, K1, K0]) (gl2_algR.toC [ic, Li, K1, K0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gew_algL : CE := (.mul (.add (.var 0) (.neg (.var 1))) (.mul (.var 2) (.mul (.var 3) (.var 4))))
def gew_algR : CE := (.mul (.var 2) (.mul (.add (.mul (.var 3) (.add (.var 0) (.neg (.var 5)))) (.neg (.mul (.var 3) (.add (.var 1) (.neg (.var 5)))))) (.var 4)))

theorem gew_alg (z zs ic Li K z0 : C) : Eqv ((z + -zs) * (ic * (Li * K))) (ic * ((Li * (z + -z0) + -(Li * (zs + -z0))) * K)) := by
  have e : Eqv (gew_algL.toC [z, zs, ic, Li, K, z0]) (gew_algR.toC [z, zs, ic, Li, K, z0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def um_algL : CE := (.mul (.var 0) (.add (.add (.var 1) (.var 2)) (.neg (.var 3))))
def um_algR : CE := (.add (.mul (.var 0) (.add (.var 1) (.neg (.var 3)))) (.mul (.var 0) (.var 2)))

theorem um_alg (Li z h z0 : C) : Eqv (Li * ((z + h) + -z0)) (Li * (z + -z0) + Li * h) := by
  have e : Eqv (um_algL.toC [Li, z, h, z0]) (um_algR.toC [Li, z, h, z0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def umsub_algL : CE := (.add (.mul (.var 0) (.add (.var 1) (.neg (.var 3)))) (.neg (.mul (.var 0) (.add (.var 2) (.neg (.var 3))))))
def umsub_algR : CE := (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))

theorem umsub_alg (Li z w z0 : C) : Eqv (Li * (z + -z0) + -(Li * (w + -z0))) (Li * (z + -w)) := by
  have e : Eqv (umsub_algL.toC [Li, z, w, z0]) (umsub_algR.toC [Li, z, w, z0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def icc_algL : CE := (.mul (.var 0) (.mul (.var 1) (.var 2)))
def icc_algR : CE := (.mul (.mul (.var 1) (.var 0)) (.var 2))

theorem icc_alg (ic C_ F : C) : Eqv (ic * (C_ * F)) ((C_ * ic) * F) := by
  have e : Eqv (icc_algL.toC [ic, C_, F]) (icc_algR.toC [ic, C_, F]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def czero_algL : CE := (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.ofQ 0))))
def czero_algR : CE := (.mul (.var 0) (.var 1))

theorem czero_alg (C_ F : C) : Eqv (C_ * F + -(C_ * ofR (R.ofQ 0))) (C_ * F) := by
  have e : Eqv (czero_algL.toC [C_, F]) (czero_algR.toC [C_, F]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def dsubw_algL : CE := (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
def dsubw_algR : CE := (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))

theorem dsubw_alg (D h1 h2 : C) : Eqv (D * h1 + -(D * h2)) (D * (h1 + -h2)) := by
  have e : Eqv (dsubw_algL.toC [D, h1, h2]) (dsubw_algR.toC [D, h1, h2]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gqb_algL : CE := (.mul (.var 0) (.mul (.var 1) (.var 2)))
def gqb_algR : CE := (.mul (.mul (.var 0) (.var 1)) (.var 2))

theorem gqb_alg (ic Li K : C) : Eqv (ic * (Li * K)) ((ic * Li) * K) := by
  have e : Eqv (gqb_algL.toC [ic, Li, K]) (gqb_algR.toC [ic, Li, K]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def gqb2_algL : CE := (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.var 2))))
def gqb2_algR : CE := (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 2))

theorem gqb2_alg (ic Li K : C) : Eqv (ic * (Li * (Li * K))) ((ic * (Li * Li)) * K) := by
  have e : Eqv (gqb2_algL.toC [ic, Li, K]) (gqb2_algR.toC [ic, Li, K]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e




/-! ## Algebra -/

theorem one_mq : Q.Eqv 1 (qn 1) := by decide

theorem invSucc_double_mq (m : Nat) : Q.Le (invSucc (2 * m + 1) + invSucc (2 * m + 1)) (qn 1) :=
  Q.le_trans (Q.le_of_eqv (Q.invSucc_double m)) (Q.le_trans (Q.invSucc_le_one m) (Q.le_of_eqv one_mq))

theorem mq_addQ (a b : Nat) : Q.Eqv (qn a + qn b) (qn (a + b)) := by pring

theorem nmul_mq {u v : C} {a b : Nat} (hu : R.Le (n1 u) (R.ofQ (qn a))) (hv : R.Le (n1 v) (R.ofQ (qn b))) :
    R.Le (n1 (u * v)) (R.ofQ (qn (a * b))) :=
  R.le_trans (n1_mul_le_ofQ hu) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hv) (R.le_of_eqv (mq_mul a b)))

theorem nadd_mq {u v : C} {a b : Nat} (hu : R.Le (n1 u) (R.ofQ (qn a))) (hv : R.Le (n1 v) (R.ofQ (qn b))) :
    R.Le (n1 (u + v)) (R.ofQ (qn (a + b))) :=
  R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hu hv) (R.le_of_eqv (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (mq_addQ a b)))))

/-! ## The circle integrals -/

/-- The circle `γ(t) = z₀ + ρ e(t)`, its derivative, and the bound `2(2m+2)` for `1/(γ − u)`. -/
abbrev γp (z0 : C) (m : Nat) (t : R) : C := cpath z0 (R.ofQ (rho m)) t
abbrev dp (m : Nat) (t : R) : C := dpath (R.ofQ (rho m)) t
abbrev cvB (m : Nat) : Nat := 2 * (2 * m + 1 + 1)

/-- The half disc `‖u − z₀‖ ≤ ρ/2` and the quarter disc `‖u − z₀‖ ≤ ρ/4`. -/
abbrev DH (z0 : C) (m : Nat) (u : C) : Prop := R.Le (n1 (u + -z0)) (R.ofQ (invSucc (2 * m + 1)))
abbrev DQ (z0 : C) (m : Nat) (u : C) : Prop := R.Le (n1 (u + -z0)) (R.ofQ (invSucc (4 * m + 3)))

theorem DH_diff {z0 : C} {m : Nat} {u s : C} (hu : DH z0 m u) (hs : DH z0 m s) :
    R.Le (n1 (u + -s)) (R.ofQ (qn 1)) :=
  R.le_trans (R.le_of_eqv (n1_respects (dhw_alg u s z0))) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add hu (R.le_of_eqv_of_le (n1_neg _) hs)) (R.le_of_eqv_of_le R.ofQ_add
      (R.ofQ_le (invSucc_double_mq m)))))

theorem civ_resp {z0 : C} {m : Nat} {u u' : C} (e : Eqv u u') (hu : DH z0 m u) (hu' : DH z0 m u') (t : R) :
    Eqv (civ z0 m u hu t) (civ z0 m u' hu' t) :=
  inv_resp (add_respects (eqv_refl _) (neg_respects e)) _ _

/-- `(γ − u) · (1/(γ − u)) = 1`. -/
theorem civ_mul {z0 : C} {m : Nat} {u : C} (hu : DH z0 m u) (t : R) :
    Eqv ((γp z0 m t + -u) * civ z0 m u hu t) (ofR (R.ofQ 1)) :=
  mul_invA (γp z0 m t + -u) ⟨2 * m + 1, circ_apart hu t⟩

def uc_civ (z0 : C) (m : Nat) {u : C} (hu : DH z0 m u) : {ω : Nat → Nat // UC01 (civ z0 m u hu) ω} :=
  ⟨_, uc_inv_of (lip_W z0 u m) (civ_inv hu) (civ_norm hu)⟩

/-- **`1/(γ−u') − 1/(γ−u) = ((u' − u)/(γ−u)) /(γ−u')`.** -/
theorem civ_diff {z0 : C} {m : Nat} {u u' : C} (hu : DH z0 m u) (hu' : DH z0 m u') (t : R) :
    Eqv (civ z0 m u' hu' t + -civ z0 m u hu t) (((u' + -u) * civ z0 m u hu t) * civ z0 m u' hu' t) :=
  eqv_trans (eqv_symm (add_respects (eqv_trans (mul_respects (eqv_refl _) (civ_mul hu t)) (mul_one_eqv' _))
    (neg_respects (eqv_trans (mul_respects (civ_mul hu' t) (eqv_refl _)) (one_mul_eqv' _)))))
    (eqv_trans (invd_alg _ _ _ _) (mul_respects (mul_respects (gsub2_alg _ u u') (eqv_refl _)) (eqv_refl _)))

section Quot
variable {m : Nat} {z0 : C} {Φ : C → C} {ωΦ : Nat → Nat} {BΦ : Nat}
  (hΦ : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωΦ k))) →
      R.Le (n1 (Φ z + -Φ w)) (R.ofQ (invSucc k)))
  (hB : ∀ w, DS z0 m w → R.Le (n1 (Φ w)) (R.ofQ (qn BΦ)))

/-- The Cauchy integrand `Φ(γ)/(γ − u) · γ'`, the quotient integrand with the extra `1/(γ − s)`, and
  the derivative integrand with a second `1/(γ − u)`. -/
abbrev I0 (Φ : C → C) (z0 : C) (m : Nat) {u : C} (hu : DH z0 m u) (t : R) : C :=
  (Φ (γp z0 m t) * civ z0 m u hu t) * dp m t
abbrev IQ (Φ : C → C) (z0 : C) (m : Nat) {u : C} (hu : DH z0 m u) {s : C} (hs : DH z0 m s) (t : R) : C :=
  I0 Φ z0 m hu t * civ z0 m s hs t
abbrev ID (Φ : C → C) (z0 : C) (m : Nat) {u : C} (hu : DH z0 m u) {s : C} (hs : DH z0 m s) (t : R) : C :=
  IQ Φ z0 m hu hs t * civ z0 m u hu t

/-- The bounds `B·2(2m+2)·16`, times `2(2m+2)` for each further kernel. -/
abbrev Bq0 (BΦ m : Nat) : Nat := BΦ * cvB m * (16 * 1)
abbrev BqQ (BΦ m : Nat) : Nat := Bq0 BΦ m * cvB m
abbrev BqD (BΦ m : Nat) : Nat := BqQ BΦ m * cvB m

include hB in
theorem I0_bd {u : C} (hu : DH z0 m u) (t : R) : R.Le (n1 (I0 Φ z0 m hu t)) (R.ofQ (qn (Bq0 BΦ m))) :=
  nmul_mq (nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (n1_dpath_le (abs_rho_le m) t)

include hB in
theorem IQ_bd {u : C} (hu : DH z0 m u) {s : C} (hs : DH z0 m s) (t : R) :
    R.Le (n1 (IQ Φ z0 m hu hs t)) (R.ofQ (qn (BqQ BΦ m))) :=
  nmul_mq (I0_bd hB hu t) (civ_norm hs t)

include hB in
theorem ID_bd {u : C} (hu : DH z0 m u) {s : C} (hs : DH z0 m s) (t : R) :
    R.Le (n1 (ID Φ z0 m hu hs t)) (R.ofQ (qn (BqD BΦ m))) :=
  nmul_mq (IQ_bd hB hu hs t) (civ_norm hu t)

def uc_I0 {u : C} (hu : DH z0 m u) : {ω : Nat → Nat // UC01 (I0 Φ z0 m hu) ω} :=
  ⟨_, uc_mul (uc_mul (uc_comp hΦ (lip_cpath z0 m) (circ_mem z0 m)) (uc_civ z0 m hu).2
    (fun t _ => hB _ (circ_mem z0 m t)) (fun t _ => civ_norm hu t)) (uc_of_lip (lip_dpath m))
    (fun t _ => nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (fun t _ => n1_dpath_le (abs_rho_le m) t)⟩

def uc_IQ {u : C} (hu : DH z0 m u) {s : C} (hs : DH z0 m s) : {ω : Nat → Nat // UC01 (IQ Φ z0 m hu hs) ω} :=
  ⟨_, uc_mul (uc_I0 hΦ hB hu).2 (uc_civ z0 m hs).2 (fun t _ => I0_bd hB hu t) (fun t _ => civ_norm hs t)⟩

def uc_ID {u : C} (hu : DH z0 m u) {s : C} (hs : DH z0 m s) : {ω : Nat → Nat // UC01 (ID Φ z0 m hu hs) ω} :=
  ⟨_, uc_mul (uc_IQ hΦ hB hu hs).2 (uc_civ z0 m hu).2 (fun t _ => IQ_bd hB hu hs t) (fun t _ => civ_norm hu t)⟩

/-- **The quotient integral** `K(u) = ∫₀¹ Φ(γ) γ' /((γ − u)(γ − s)) dt` and its derivative integral. -/
def qKq {u : C} (hu : DH z0 m u) {s : C} (hs : DH z0 m s) : C := int01 _ (uc_IQ hΦ hB hu hs).2
def qKq' {u : C} (hu : DH z0 m u) {s : C} (hs : DH z0 m s) : C := int01 _ (uc_ID hΦ hB hu hs).2

theorem qK_bd {u : C} (hu : DH z0 m u) {s : C} (hs : DH z0 m s) :
    R.Le (n1 (qKq hΦ hB hu hs)) (R.ofQ (qn (2 * BqQ BΦ m))) :=
  int01_bound _ (fun t _ => IQ_bd hB hu hs t)

theorem qKq'_bd {u : C} (hu : DH z0 m u) {s : C} (hs : DH z0 m s) :
    R.Le (n1 (qKq' hΦ hB hu hs)) (R.ofQ (qn (2 * BqD BΦ m))) :=
  int01_bound _ (fun t _ => ID_bd hB hu hs t)

theorem qK_resp {u u' : C} (e : Eqv u u') (hu : DH z0 m u) (hu' : DH z0 m u') {s : C} (hs : DH z0 m s) :
    Eqv (qKq hΦ hB hu hs) (qKq hΦ hB hu' hs) :=
  int01_congr _ _ fun t => mul_respects (mul_respects (mul_respects (eqv_refl _) (civ_resp e hu hu' t)) (eqv_refl _))
    (eqv_refl _)

theorem qKq'_resp {u u' : C} (e : Eqv u u') (hu : DH z0 m u) (hu' : DH z0 m u') {s : C} (hs : DH z0 m s) :
    Eqv (qKq' hΦ hB hu hs) (qKq' hΦ hB hu' hs) :=
  int01_congr _ _ fun t => mul_respects (mul_respects (mul_respects (mul_respects (eqv_refl _) (civ_resp e hu hu' t))
    (eqv_refl _)) (eqv_refl _)) (civ_resp e hu hu' t)

/-- **`(u − s) K(u) = ∮ Φ/(γ−u) − ∮ Φ/(γ−s)`.** -/
theorem qK_split {u : C} (hu : DH z0 m u) {s : C} (hs : DH z0 m s) :
    Eqv ((u + -s) * qKq hΦ hB hu hs) (int01 _ (uc_I0 hΦ hB hu).2 + -int01 _ (uc_I0 hΦ hB hs).2) := by
  have u1 := uc_mul (uc_const (u + -s)) (uc_IQ hΦ hB hu hs).2 (fun _ _ => DH_diff hu hs) (fun t _ => IQ_bd hB hu hs t)
  have u2 := uc_add (uc_I0 hΦ hB hu).2 (uc_neg (uc_I0 hΦ hB hs).2)
  refine eqv_trans (eqv_symm (int01_cmul _ _ u1)) (eqv_trans (int01_congr u1 u2 fun t => ?_)
    (eqv_trans (int01_add (uc_I0 hΦ hB hu).2 (uc_neg (uc_I0 hΦ hB hs).2) u2)
      (add_respects (eqv_refl _) (int01_neg (uc_I0 hΦ hB hs).2 (uc_neg (uc_I0 hΦ hB hs).2)))))
  exact eqv_trans (qd_split_alg _ _ _ _ (γp z0 m t) u s) (add_respects
    (eqv_trans (mul_respects (eqv_refl _) (civ_mul hs t)) (mul_one_eqv' _))
    (neg_respects (eqv_trans (mul_respects (eqv_refl _) (civ_mul hu t)) (mul_one_eqv' _))))

/-- **`K` is Lipschitz**: `‖K(u') − K(u)‖ ≤ 2 B_D ‖u' − u‖`. -/
theorem qK_lip {u u' : C} (hu : DH z0 m u) (hu' : DH z0 m u') {s : C} (hs : DH z0 m s) :
    R.Le (n1 (qKq hΦ hB hu' hs + -qKq hΦ hB hu hs)) (R.ofQ (qn (2 * BqD BΦ m)) * n1 (u' + -u)) := by
  have uS := uc_mul (uc_mul (uc_mul (uc_mul (uc_comp hΦ (lip_cpath z0 m) (circ_mem z0 m)) (uc_civ z0 m hu).2
    (fun t _ => hB _ (circ_mem z0 m t)) (fun t _ => civ_norm hu t)) (uc_civ z0 m hu').2
    (fun t _ => nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (fun t _ => civ_norm hu' t))
    (uc_of_lip (lip_dpath m)) (fun t _ => nmul_mq (nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (civ_norm hu' t))
    (fun t _ => n1_dpath_le (abs_rho_le m) t)) (uc_civ z0 m hs).2
    (fun t _ => nmul_mq (nmul_mq (nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (civ_norm hu' t))
      (n1_dpath_le (abs_rho_le m) t)) (fun t _ => civ_norm hs t)
  have uC := uc_mul (uc_const (u' + -u)) uS (fun _ _ => DH_diff hu' hu) (fun t _ => nmul_mq (nmul_mq (nmul_mq
    (nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (civ_norm hu' t)) (n1_dpath_le (abs_rho_le m) t)) (civ_norm hs t))
  have uA := uc_add (uc_IQ hΦ hB hu' hs).2 (uc_neg (uc_IQ hΦ hB hu hs).2)
  have e : Eqv (qKq hΦ hB hu' hs + -qKq hΦ hB hu hs) ((u' + -u) * int01 _ uS) := by
    refine eqv_trans (eqv_symm (eqv_trans (int01_add (uc_IQ hΦ hB hu' hs).2 (uc_neg (uc_IQ hΦ hB hu hs).2) uA)
      (add_respects (eqv_refl _) (int01_neg (uc_IQ hΦ hB hu hs).2 (uc_neg (uc_IQ hΦ hB hu hs).2)))))
      (eqv_trans (int01_congr uA uC fun t => ?_) (int01_cmul _ _ uC))
    exact eqv_trans (ql1_alg _ _ _ _ _) (eqv_trans (mul_respects (mul_respects (mul_respects (eqv_refl _)
      (civ_diff hu hu' t)) (eqv_refl _)) (eqv_refl _)) (ql2_alg _ _ _ _ _ _))
  refine R.le_trans (R.le_of_eqv (n1_respects e)) (R.le_trans (n1_mul_le _ _) ?_)
  refine R.le_of_le_of_eqv (R.mul_le_mul_left (n1_nonneg _) (int01_bound uS fun t _ => ?_)) (R.mul_comm _ _)
  have h1 := nmul_mq (nmul_mq (nmul_mq (nmul_mq (hB _ (circ_mem z0 m t)) (civ_norm hu t)) (civ_norm hu' t))
    (n1_dpath_le (abs_rho_le m) t)) (civ_norm hs t)
  exact R.le_trans h1 (R.ofQ_le (Q.le_of_eqv (by unfold BqD BqQ Bq0 cvB; generalize 2 * (2 * m + 1 + 1) = c; generalize BΦ = b; pring)))

/-- **`K'` is Lipschitz**: `‖K'(u') − K'(u)‖ ≤ 2·2 B_D (2m+2)·2 ‖u' − u‖`. -/
theorem qKq'_lip {u u' : C} (hu : DH z0 m u) (hu' : DH z0 m u') {s : C} (hs : DH z0 m s) :
    R.Le (n1 (qKq' hΦ hB hu' hs + -qKq' hΦ hB hu hs)) (R.ofQ (qn (2 * (BqD BΦ m * (cvB m + cvB m)))) * n1 (u' + -u)) := by
  have uPD := uc_mul (uc_comp hΦ (lip_cpath z0 m) (circ_mem z0 m)) (uc_of_lip (lip_dpath m))
    (fun t _ => hB _ (circ_mem z0 m t)) (fun t _ => n1_dpath_le (abs_rho_le m) t)
  have bPD : ∀ t, R.Le (n1 (Φ (γp z0 m t) * dp m t)) (R.ofQ (qn (BΦ * (16 * 1)))) :=
    fun t => nmul_mq (hB _ (circ_mem z0 m t)) (n1_dpath_le (abs_rho_le m) t)
  have uPDs := uc_mul uPD (uc_civ z0 m hs).2 (fun t _ => bPD t) (fun t _ => civ_norm hs t)
  have bPDs : ∀ t, R.Le (n1 ((Φ (γp z0 m t) * dp m t) * civ z0 m s hs t)) (R.ofQ (qn (BΦ * (16 * 1) * cvB m))) :=
    fun t => nmul_mq (bPD t) (civ_norm hs t)
  have uAA := uc_mul (uc_civ z0 m hu).2 (uc_civ z0 m hu').2 (fun t _ => civ_norm hu t) (fun t _ => civ_norm hu' t)
  have bAA : ∀ t, R.Le (n1 (civ z0 m u hu t * civ z0 m u' hu' t)) (R.ofQ (qn (cvB m * cvB m))) :=
    fun t => nmul_mq (civ_norm hu t) (civ_norm hu' t)
  have uSum := uc_add (uc_civ z0 m hu').2 (uc_civ z0 m hu).2
  have bSum : ∀ t, R.Le (n1 (civ z0 m u' hu' t + civ z0 m u hu t)) (R.ofQ (qn (cvB m + cvB m))) :=
    fun t => nadd_mq (civ_norm hu' t) (civ_norm hu t)
  have uS := uc_mul (uc_mul uPDs uAA (fun t _ => bPDs t) (fun t _ => bAA t)) uSum
    (fun t _ => nmul_mq (bPDs t) (bAA t)) (fun t _ => bSum t)
  have bS : ∀ t, R.Le (n1 ((((Φ (γp z0 m t) * dp m t) * civ z0 m s hs t) * (civ z0 m u hu t * civ z0 m u' hu' t)) *
      (civ z0 m u' hu' t + civ z0 m u hu t))) (R.ofQ (qn (BΦ * (16 * 1) * cvB m * (cvB m * cvB m) * (cvB m + cvB m)))) :=
    fun t => nmul_mq (nmul_mq (bPDs t) (bAA t)) (bSum t)
  have uC := uc_mul (uc_const (u' + -u)) uS (fun _ _ => DH_diff hu' hu) (fun t _ => bS t)
  have uA := uc_add (uc_ID hΦ hB hu' hs).2 (uc_neg (uc_ID hΦ hB hu hs).2)
  have e : Eqv (qKq' hΦ hB hu' hs + -qKq' hΦ hB hu hs) ((u' + -u) * int01 _ uS) := by
    refine eqv_trans (eqv_symm (eqv_trans (int01_add (uc_ID hΦ hB hu' hs).2 (uc_neg (uc_ID hΦ hB hu hs).2) uA)
      (add_respects (eqv_refl _) (int01_neg (uc_ID hΦ hB hu hs).2 (uc_neg (uc_ID hΦ hB hu hs).2)))))
      (eqv_trans (int01_congr uA uC fun t => ?_) (int01_cmul _ _ uC))
    exact eqv_trans (qm1_alg _ _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_respects (civ_diff hu hu' t)
      (eqv_refl _))) (qm2_alg _ _ _ _ _ _))
  refine R.le_trans (R.le_of_eqv (n1_respects e)) (R.le_trans (n1_mul_le _ _) ?_)
  refine R.le_of_le_of_eqv (R.mul_le_mul_left (n1_nonneg _) (int01_bound uS fun t _ => ?_)) (R.mul_comm _ _)
  exact R.le_trans (bS t) (R.ofQ_le (Q.le_of_eqv (by unfold BqD BqQ Bq0 cvB; generalize 2 * (2 * m + 1 + 1) = c; generalize BΦ = b; pring)))

/-- **`K` has the derivative `K'`** on the quarter disc, with the modulus `k ↦ 2 B_D (2m+2)(k+1)`. -/
theorem qK_der {s : C} (hs : DH z0 m s) :
    HasDerivOnD (DQ z0 m) (fun u hu => qKq hΦ hB (hz_half hu) hs) (fun u hu => qKq' hΦ hB (hz_half hu) hs)
      (fun k => 2 * (BqD BΦ m * cvB m) * (k + 1)) := by
  intro k u h hu huh hle
  have hh1 : R.Le (n1 h) (R.ofQ (qn 1)) := R.le_trans hle (R.ofQ_le (Q.invSucc_le_one _))
  have hhh : R.Le (n1 (h * h)) (R.ofQ (qn 1)) := R.le_trans (nmul_mq hh1 hh1) (R.le_refl _)
  have uR := uc_mul (uc_ID hΦ hB (hz_half hu) hs).2 (uc_civ z0 m (hz_half huh)).2
    (fun t _ => ID_bd hB (hz_half hu) hs t) (fun t _ => civ_norm (hz_half huh) t)
  have bR : ∀ t, R.Le (n1 (ID Φ z0 m (hz_half hu) hs t * civ z0 m (u + h) (hz_half huh) t)) (R.ofQ (qn (BqD BΦ m * cvB m))) :=
    fun t => nmul_mq (ID_bd hB (hz_half hu) hs t) (civ_norm (hz_half huh) t)
  have uhR := uc_mul (uc_const (h * h)) uR (fun _ _ => hhh) (fun t _ => bR t)
  have u1 := uc_add (uc_IQ hΦ hB (hz_half huh) hs).2 (uc_neg (uc_IQ hΦ hB (hz_half hu) hs).2)
  have u2 := uc_mul (uc_const h) (uc_ID hΦ hB (hz_half hu) hs).2 (fun _ _ => hh1) (fun t _ => ID_bd hB (hz_half hu) hs t)
  have u3 := uc_add u1 (uc_neg u2)
  have e1 : Eqv (qKq hΦ hB (hz_half huh) hs + -qKq hΦ hB (hz_half hu) hs + -(qKq' hΦ hB (hz_half hu) hs * h))
      (int01 _ u3) := by
    refine eqv_symm (eqv_trans (int01_add u1 (uc_neg u2) u3) (add_respects (eqv_trans
      (int01_add (uc_IQ hΦ hB (hz_half huh) hs).2 (uc_neg (uc_IQ hΦ hB (hz_half hu) hs).2) u1)
      (add_respects (eqv_refl _) (int01_neg (uc_IQ hΦ hB (hz_half hu) hs).2 (uc_neg (uc_IQ hΦ hB (hz_half hu) hs).2))))
      (eqv_trans (int01_neg u2 (uc_neg u2)) (neg_respects
        (eqv_trans (int01_cmul _ (uc_ID hΦ hB (hz_half hu) hs).2 u2) (mul_comm' _ _))))))
  have e2 : Eqv (int01 _ u3) ((h * h) * int01 _ uR) := by
    refine eqv_trans (int01_congr u3 uhR fun t => ?_) (int01_cmul _ _ uhR)
    have hd : Eqv (civ z0 m (u + h) (hz_half huh) t + -civ z0 m u (hz_half hu) t)
        ((h * civ z0 m u (hz_half hu) t) * civ z0 m (u + h) (hz_half huh) t) :=
      eqv_trans (civ_diff (hz_half hu) (hz_half huh) t) (mul_respects (mul_respects (uh_alg u h) (eqv_refl _)) (eqv_refl _))
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_comm' _ _))) ?_
    refine eqv_trans (qd1_alg _ _ _ _ _ _) ?_
    refine eqv_trans (add_respects (mul_respects (mul_respects (mul_respects (eqv_refl _) hd) (eqv_refl _)) (eqv_refl _))
      (eqv_refl _)) ?_
    refine eqv_trans (qd2_alg _ _ _ _ _ _) ?_
    exact eqv_trans (mul_respects (eqv_refl _) hd) (qd3_alg _ _ _ _ _ _)
  refine R.le_trans (R.le_of_eqv (n1_respects (eqv_trans e1 e2))) ?_
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (n1_mul_le h h) (int01_bound uR fun t _ => bR t)
    (R.mul_nonneg (n1_nonneg _) (n1_nonneg _)) (n1_nonneg _)) ?_)
  refine R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (R.mul_assoc _ _ _)) (R.mul_le_mul_left (n1_nonneg _)
    (R.le_of_eqv_of_le (R.mul_comm _ _) (small_mul hle)))) (R.mul_comm _ _)

end Quot

theorem dh12_alg (s : R) (c1 c2 z : C) :
    Eqv (ofR s * (c1 + -z) + -(ofR s * (c2 + -z))) (ofR s * (c1 + -c2)) :=
  ⟨RE.eqvQ [s, (c1).re, (c1).im, (c2).re, (c2).im, (z).re, (z).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 1) (.neg (.var 5)))) (.neg (.mul (.const 0) (.add (.var 2) (.neg (.var 6)))))) (.neg (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.neg (.mul (.const 0) (.add (.var 4) (.neg (.var 6)))))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 1) (.neg (.var 3)))) (.neg (.mul (.const 0) (.add (.var 2) (.neg (.var 4))))))) (by decide +kernel),
    RE.eqvQ [s, (c1).re, (c1).im, (c2).re, (c2).im, (z).re, (z).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 6)))) (.mul (.const 0) (.add (.var 1) (.neg (.var 5))))) (.neg (.add (.mul (.var 0) (.add (.var 4) (.neg (.var 6)))) (.mul (.const 0) (.add (.var 3) (.neg (.var 5))))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.mul (.const 0) (.add (.var 1) (.neg (.var 3)))))) (by decide +kernel)⟩

theorem c12_alg (q : R) (c1 : C) :
    Eqv (c1 + -(c1 + ofR q)) (-ofR q) :=
  ⟨RE.eqvQ [q, (c1).re, (c1).im]
      (e1 := (.add (.var 1) (.neg (.add (.var 1) (.var 0)))))
      (e2 := (.neg (.var 0))) (by decide +kernel),
    RE.eqvQ [q, (c1).re, (c1).im]
      (e1 := (.add (.var 2) (.neg (.add (.var 2) (.const 0)))))
      (e2 := (.neg (.const 0))) (by decide +kernel)⟩

theorem sq_alg (s q : R) :
    Eqv (ofR s * -ofR q) (-ofR (s * q)) :=
  ⟨RE.eqvQ [s, q]
      (e1 := (.add (.mul (.var 0) (.neg (.var 1))) (.neg (.mul (.const 0) (.neg (.const 0))))))
      (e2 := (.neg (.mul (.var 0) (.var 1)))) (by decide +kernel),
    RE.eqvQ [s, q]
      (e1 := (.add (.mul (.var 0) (.neg (.const 0))) (.mul (.const 0) (.neg (.var 1)))))
      (e2 := (.neg (.const 0))) (by decide +kernel)⟩


theorem dnegw_alg (x : R) (D : C) :
    Eqv (D * -ofR x) (-(ofR x * D)) :=
  ⟨RE.eqvQ [x, (D).re, (D).im]
      (e1 := (.add (.mul (.var 1) (.neg (.var 0))) (.neg (.mul (.var 2) (.neg (.const 0))))))
      (e2 := (.neg (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))) (by decide +kernel),
    RE.eqvQ [x, (D).re, (D).im]
      (e1 := (.add (.mul (.var 1) (.neg (.const 0))) (.mul (.var 2) (.neg (.var 0)))))
      (e2 := (.neg (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))))) (by decide +kernel)⟩

theorem R.add_mulW (a b c : R) : R.Eqv ((a + b) * c) (a * c + b * c) :=
  RE.eqvQ [a, b, c] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
    (by decide +kernel)

/-! ## The clamp to the quarter square -/

abbrev q4 : Q := invSucc 3

theorem neg_q4_le : Q.Le (-q4) q4 := by decide

theorem dz_re1  :
    Q.Eqv (-(-q4)) (q4) := by pring

theorem negneg_q4 : R.Eqv (-R.ofQ (-q4)) (R.ofQ q4) :=
  RE.eqv [] (e1 := .neg (.const (-q4))) (e2 := .const q4) fun v => dz_re1 


/-- Componentwise clamp of `v` to `[−1/4, 1/4]²`, which lies in the half disc `‖·‖ ≤ 1/2`. -/
def csq (v : C) : C := ⟨R.clampQ (-q4) q4 v.re, R.clampQ (-q4) q4 v.im⟩

theorem abs_clampq4 (x : R) : R.Le (R.abs (R.clampQ (-q4) q4 x)) (R.ofQ q4) :=
  R.abs_le_of_two (R.clampQ_lo (-q4) q4 x) (R.clampQ_hi neg_q4_le x)

theorem norm_sub_zero (v : C) : R.Eqv (n1 (v + -ofR (R.ofQ 0))) (n1 v) := n1_respects (subzero_alg v)

theorem csq_DH (v : C) : DH (ofR (R.ofQ 0)) 0 (csq v) :=
  R.le_of_eqv_of_le (norm_sub_zero _) (R.le_trans (R.add_le_add (abs_clampq4 v.re) (abs_clampq4 v.im))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double 1)))))

theorem csq_eqv {v : C} (hv : DQ (ofR (R.ofQ 0)) 0 v) : Eqv (csq v) v :=
  have hr : R.Le (R.abs v.re) (R.ofQ q4) := R.le_trans (abs_re_le v) (R.le_of_eqv_of_le (R.eqv_symm (norm_sub_zero v)) hv)
  have hi : R.Le (R.abs v.im) (R.ofQ q4) := R.le_trans (abs_im_le v) (R.le_of_eqv_of_le (R.eqv_symm (norm_sub_zero v)) hv)
  ⟨R.clampQ_eqv (R.neg_le_of_abs_le hr) (R.le_trans (R.le_abs_self' _) hr),
   R.clampQ_eqv (R.neg_le_of_abs_le hi) (R.le_trans (R.le_abs_self' _) hi)⟩

theorem csq_lip (v v' : C) : R.Le (n1 (csq v + -csq v')) (n1 (v + -v')) :=
  R.add_le_add (R.clampQ_lip _ _ _ _) (R.clampQ_lip _ _ _ _)

theorem csq_resp {v v' : C} (e : Eqv v v') : Eqv (csq v) (csq v') :=
  ⟨R.clampQ_respects _ _ e.1, R.clampQ_respects _ _ e.2⟩

/-! ## `1/(2πi)` -/

theorem c2pi_low : R.Le (R.ofQ (invSucc 0)) (n1 c2pi) :=
  R.le_trans (R.ofQ_le (by decide)) (R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans
    (R.mul_respects (R.eqv_refl _) n1_ofR_one) (RE.eqvQ [] (e1 := .mul (.const 4) (.const 1)) (e2 := .const 4)
      (by decide +kernel)))) (R.le_of_le_of_eqv (norm_c2pi (ofR (R.ofQ 1))) (n1_respects (mul_one_eqv' _))))

/-- `1/(2πi)`, with `‖1/(2πi)‖ ≤ 2`. -/
def ic2pi : C := invA c2pi ⟨0, c2pi_low⟩

theorem ic2pi_norm : R.Le (n1 ic2pi) (R.ofQ (qn 2)) := n1_invA_le _ _

theorem ic2pi_mul : Eqv (c2pi * ic2pi) (ofR (R.ofQ 1)) := mul_invA _ _

/-! ## The rescaling `u = (z − z₀)/L` -/

/-- `u(z) = (z − z₀)/L`. -/
abbrev um (z0 : C) (L' : Nat) (z : C) : C := LiW L' * (z + -z0)

theorem norm_LiW_mul_le (L' : Nat) (w : C) : R.Le (n1 (LiW L' * w)) (n1 w) :=
  R.le_of_eqv_of_le (norm_LiW L' w) (R.le_trans (R.mul_le_mul_right_r (R.ofQ_le (Q.invSucc_le_one L')) (n1_nonneg w))
    (R.le_of_eqv (one_mul_norm w)))

theorem um_lip (z0 : C) (L' : Nat) (z w : C) : R.Le (n1 (um z0 L' z + -um z0 L' w)) (n1 (z + -w)) :=
  R.le_of_eqv_of_le (n1_respects (umsub_alg _ z w z0)) (norm_LiW_mul_le L' _)

theorem um_resp (z0 : C) (L' : Nat) {z w : C} (e : Eqv z w) : Eqv (um z0 L' z) (um z0 L' w) :=
  mul_respects (eqv_refl _) (add_respects e (eqv_refl _))

/-- `‖z − z₀‖ ≤ L/4` puts `u(z)` in the quarter disc. -/
theorem um_DQ {z0 : C} {L' : Nat} {z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (qn (L' + 1) * invSucc 3))) :
    DQ (ofR (R.ofQ 0)) 0 (um z0 L' z) :=
  R.le_of_eqv_of_le (norm_sub_zero _) (R.le_of_eqv_of_le (norm_LiW L' _)
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hz)
      (R.le_of_eqv (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (q_L3 L'))))))

theorem sclF_um {rB : Rct} {F F' : C → C} (hB : HoloR rB F F') (z0 : C) (L' : Nat) (z : C) :
    Eqv (sclF F z0 L' (um z0 L' z)) (F z) :=
  hB.eF (eqv_trans (sclback_alg z0 _ _ z) (eqv_trans (add_respects (eqv_refl _)
    (mul_respects (LcW_LiW L') (eqv_refl _))) (one_sub_alg z0 z)))

/-! ## The quotient `G = F/(z − z*)` -/

section Div
variable {rB : Rct} {F F' : C → C} (hB : HoloR rB F F') (z0 : C) (L' : Nat)
  (hsub : ∀ z, R.Le (n1 (z + -z0)) (R.ofQ (qn (4 * (L' + 1)))) → rB.In z)
  {zs : C} (hzq : R.Le (n1 (zs + -z0)) (R.ofQ (qn (L' + 1) * invSucc 3)))

/-- **The quotient** `G(z) = (1/2πi)(1/L) K(u(z))` and its derivative `G'(z) = (1/2πi)(1/L²) K'(u(z))`. -/
def Gq (z : C) : C :=
  ic2pi * (LiW L' * qKq (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (csq_DH (um z0 L' z)) (hz_half (um_DQ hzq)))
def Gq' (z : C) : C :=
  ic2pi * (LiW L' * (LiW L' * qKq' (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (csq_DH (um z0 L' z)) (hz_half (um_DQ hzq))))

/-- The constants of `G`: `2 · 2 B_Q`, `2 · 2 B_D`, and the Lipschitz/derivative moduli. -/
abbrev GqB (B : Nat) : Nat := 2 * (2 * BqQ B 0)
abbrev GqB' (B : Nat) : Nat := 2 * (2 * BqD B 0)
abbrev GqL' (B : Nat) : Nat := 2 * (2 * (BqD B 0 * (cvB 0 + cvB 0)))

theorem icLi_norm : R.Le (n1 (ic2pi * LiW L')) (R.ofQ (qn 2)) :=
  R.le_trans (nmul_mq ic2pi_norm (R.le_trans (norm_LiW_le L') (R.ofQ_le (Q.le_of_eqv one_mq)))) (R.le_refl _)

theorem icLi2_norm : R.Le (n1 (ic2pi * (LiW L' * LiW L'))) (R.ofQ (qn 2)) :=
  R.le_trans (nmul_mq ic2pi_norm (nmul_mq (R.le_trans (norm_LiW_le L') (R.ofQ_le (Q.le_of_eqv one_mq)))
    (R.le_trans (norm_LiW_le L') (R.ofQ_le (Q.le_of_eqv one_mq))))) (R.le_refl _)

theorem two_invSucc (k : Nat) : Q.Eqv (qn 2 * invSucc (2 * k + 1)) (invSucc k) := by
  pring

/-- `2 · (ε X) ≤ invSucc k · X` for `ε = 1/(2k+2)`, `X ≥ 0`. -/
theorem two_halfW_le {X : R} (hX : R.Le (R.ofQ 0) X) (k : Nat) :
    R.Le (R.ofQ (qn 2) * (R.ofQ (invSucc (2 * k + 1)) * X)) (R.ofQ (invSucc k) * X) :=
  R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.mul_respects (R.eqv_trans (ofQ_mulW _ _)
    (R.ofQ_eqv (two_invSucc k))) (R.eqv_refl _)))

theorem Gq_resp {z w : C} (e : Eqv z w) : Eqv (Gq hB z0 L' hsub hzq z) (Gq hB z0 L' hsub hzq w) :=
  mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (qK_resp _ _ (csq_resp (um_resp z0 L' e)) _ _ _))

theorem Gq'_resp {z w : C} (e : Eqv z w) : Eqv (Gq' hB z0 L' hsub hzq z) (Gq' hB z0 L' hsub hzq w) :=
  mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (qKq'_resp _ _ (csq_resp (um_resp z0 L' e)) _ _ _)))

theorem Gq_bd (z : C) : R.Le (n1 (Gq hB z0 L' hsub hzq z)) (R.ofQ (qn (GqB hB.B))) :=
  R.le_of_eqv_of_le (n1_respects (gqb_alg _ _ _)) (nmul_mq (icLi_norm L') (qK_bd _ _ _ _))

theorem Gq'_bd (z : C) : R.Le (n1 (Gq' hB z0 L' hsub hzq z)) (R.ofQ (qn (GqB' hB.B))) :=
  R.le_of_eqv_of_le (n1_respects (gqb2_alg _ _ _)) (nmul_mq (icLi2_norm L') (qKq'_bd _ _ _ _))

theorem Gq_lip (z w : C) :
    R.Le (n1 (Gq hB z0 L' hsub hzq z + -Gq hB z0 L' hsub hzq w)) (R.ofQ (qn (GqB' hB.B)) * n1 (z + -w)) :=
  R.le_of_eqv_of_le (n1_respects (gl_alg _ _ _ _)) (R.le_trans (n1_mul_le_ofQ (icLi_norm L'))
    (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.le_trans (qK_lip _ _ _ _ _) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _)
      (R.le_trans (csq_lip _ _) (um_lip z0 L' z w))))) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _))
        (R.mul_respects (mq_mul _ _) (R.eqv_refl _))))))

theorem Gq'_lip (z w : C) :
    R.Le (n1 (Gq' hB z0 L' hsub hzq z + -Gq' hB z0 L' hsub hzq w)) (R.ofQ (qn (GqL' hB.B)) * n1 (z + -w)) :=
  R.le_of_eqv_of_le (n1_respects (gl2_alg _ _ _ _)) (R.le_trans (n1_mul_le_ofQ (icLi2_norm L'))
    (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.le_trans (qKq'_lip _ _ _ _ _) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _)
      (R.le_trans (csq_lip _ _) (um_lip z0 L' z w))))) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _))
        (R.mul_respects (mq_mul _ _) (R.eqv_refl _))))))

/-- **`G` has the derivative `G'`** on any rectangle inside the disc `‖z − z₀‖ ≤ L/4`. -/
theorem Gq_der {r : Rct} (hin : ∀ z, r.In z → R.Le (n1 (z + -z0)) (R.ofQ (qn (L' + 1) * invSucc 3))) :
    HasDerivOnD r.In (fun z _ => Gq hB z0 L' hsub hzq z) (fun z _ => Gq' hB z0 L' hsub hzq z)
      (fun k => 2 * (BqD hB.B 0 * cvB 0) * (2 * k + 1 + 1)) := by
  intro k z h hz hzh hle
  have hu4 := um_DQ (hin z hz)
  have huh4 := um_DQ (hin _ hzh)
  have euh : Eqv (um z0 L' (z + h)) (um z0 L' z + LiW L' * h) := um_alg _ z h z0
  have huLh : DQ (ofR (R.ofQ 0)) 0 (um z0 L' z + LiW L' * h) :=
    R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm euh) (eqv_refl _))) huh4
  have hle' : R.Le (n1 (LiW L' * h)) (R.ofQ (invSucc (2 * (BqD hB.B 0 * cvB 0) * (2 * k + 1 + 1)))) :=
    R.le_trans (norm_LiW_mul_le L' h) hle
  have d := qK_der (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half (um_DQ hzq)) (2 * k + 1) _ _ hu4 huLh hle'
  have e1 : Eqv (Gq hB z0 L' hsub hzq (z + h) + -Gq hB z0 L' hsub hzq z + -(Gq' hB z0 L' hsub hzq z * h))
      ((ic2pi * LiW L') * (qKq (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half huLh) (hz_half (um_DQ hzq)) + -qKq (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half hu4) (hz_half (um_DQ hzq))
        + -(qKq' (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half hu4) (hz_half (um_DQ hzq)) * (LiW L' * h)))) := by
    refine eqv_trans (add_respects (add_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (qK_resp _ _ (eqv_trans (csq_eqv huh4) euh) _ _ _))) (neg_respects (mul_respects (eqv_refl _)
        (mul_respects (eqv_refl _) (qK_resp _ _ (csq_eqv hu4) _ _ _))))) (neg_respects (mul_respects
          (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
            (qKq'_resp _ _ (csq_eqv hu4) _ _ _)))) (eqv_refl _)))) (gqw_alg _ _ _ _ _ _)
  refine R.le_trans (R.le_of_eqv (n1_respects e1)) (R.le_trans (n1_mul_le_ofQ (icLi_norm L')) ?_)
  refine R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.le_trans d (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _))
    (norm_LiW_mul_le L' h)))) (two_halfW_le (n1_nonneg h) k)

/-- **`G` as `HoloR`** on any rectangle inside the disc `‖z − z₀‖ ≤ L/4`. -/
def Gq_holo {r : Rct} (hin : ∀ z, r.In z → R.Le (n1 (z + -z0)) (R.ofQ (qn (L' + 1) * invSucc 3))) :
    HoloR r (Gq hB z0 L' hsub hzq) (Gq' hB z0 L' hsub hzq) :=
  ⟨_, fun k => GqB' hB.B * (k + 1), fun k => GqL' hB.B * (k + 1), GqB hB.B, GqB' hB.B, Gq_der hB z0 L' hsub hzq hin,
    fun k z w _ _ hle => R.le_trans (Gq_lip hB z0 L' hsub hzq z w) (small_mul hle),
    fun k z w _ _ hle => R.le_trans (Gq'_lip hB z0 L' hsub hzq z w) (small_mul hle),
    fun z _ => Gq_bd hB z0 L' hsub hzq z, fun z _ => Gq'_bd hB z0 L' hsub hzq z,
    fun e => Gq_resp hB z0 L' hsub hzq e, fun e => Gq'_resp hB z0 L' hsub hzq e⟩

/-- **The factorisation `F(z) = (z − z*) G(z)`** where `F(z*) = 0`, on `‖z − z₀‖ ≤ L/4`. -/
theorem Gq_eq (h0 : Eqv (F zs) (ofR (R.ofQ 0))) {z : C}
    (hz : R.Le (n1 (z + -z0)) (R.ofQ (qn (L' + 1) * invSucc 3))) :
    Eqv (F z) ((z + -zs) * Gq hB z0 L' hsub hzq z) := by
  have hu4 := um_DQ hz
  have sp := qK_split (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half hu4) (hz_half (um_DQ hzq))
  have c1 := cauchy_formula hu4 (scl_der hB z0 L' hsub) (scl_resp hB z0 L') (sclD_resp hB z0 L') (scl_bd hB z0 L' hsub)
    (sclD_bd hB z0 L' hsub) (uc_I0 (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half hu4)).2
  have c2 := cauchy_formula (um_DQ hzq) (scl_der hB z0 L' hsub) (scl_resp hB z0 L') (sclD_resp hB z0 L')
    (scl_bd hB z0 L' hsub) (sclD_bd hB z0 L' hsub)
    (uc_I0 (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half (um_DQ hzq))).2
  have key : Eqv ((um z0 L' z + -um z0 L' zs) * qKq (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (hz_half hu4) (hz_half (um_DQ hzq))) (c2pi * F z) :=
    eqv_trans sp (eqv_trans (add_respects (eqv_trans c1 (mul_respects (eqv_refl _) (sclF_um hB z0 L' z)))
      (neg_respects (eqv_trans c2 (mul_respects (eqv_refl _) (eqv_trans (sclF_um hB z0 L' zs) h0))))) (czero_alg _ _))
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (qK_resp (scl_uc hB z0 L' hsub) (scl_bdS hB z0 L' hsub) (csq_eqv hu4) (csq_DH _) (hz_half hu4) (hz_half (um_DQ hzq))))))
    (eqv_trans (gew_alg z zs ic2pi (LiW L') _ z0) ?_))
  exact eqv_trans (mul_respects (eqv_refl _) key) (eqv_trans (icc_alg _ _ _) (eqv_trans (mul_respects ic2pi_mul
    (eqv_refl _)) (one_mul_eqv' _)))

end Div

/-! ## The product rule for `(z − z*) G`, and uniqueness of derivatives on a rectangle -/

theorem norm_sub_ball {r : Rct} {M : Nat} (hM : r.Bd M) {z w : C} (hz : r.In z) (hw : r.In w) :
    R.Le (n1 (z + -w)) (R.ofQ (qn (2 * M + 2 * M))) :=
  R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (in_ballR hM hz) (R.le_of_eqv_of_le (n1_neg _) (in_ballR hM hw)))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (mq_addQ _ _)))))

/-- **Product rule** for `(z − z*) G(z)`. -/
theorem derivD_linmul {r : Rct} {M : Nat} (hM : r.Bd M) {G G' : C → C} {ωd ωG : Nat → Nat}
    (hd : HasDerivOnD r.In (fun z _ => G z) (fun z _ => G' z) ωd) (hu : UCS r.In G ωG) {zs : C} (hzs : r.In zs) :
    HasDerivOnD r.In (fun z _ => (z + -zs) * G z) (fun z _ => ofR (R.ofQ 1) * G z + (z + -zs) * G' z)
      (fun k => ωd ((2 * M + 2 * M) * (2 * k + 1 + 1) + (2 * k + 1)) + ωG (2 * k + 1)) := by
  intro k z h hz hzh hle
  have hle1 : R.Le (n1 h) (R.ofQ (invSucc (ωd ((2 * M + 2 * M) * (2 * k + 1 + 1) + (2 * k + 1))))) :=
    R.le_trans hle (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))
  have hle2 : R.Le (n1 ((z + h) + -z)) (R.ofQ (invSucc (ωG (2 * k + 1)))) :=
    R.le_of_eqv_of_le (n1_respects (uh_alg z h)) (R.le_trans hle (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
  have d := hd _ z h hz hzh hle1
  have c := hu (2 * k + 1) (z + h) z hzh hz hle2
  have hA : R.Le (n1 (z + -zs)) (R.ofQ (qn (2 * M + 2 * M))) := norm_sub_ball hM hz hzs
  have hk : Q.Le (qn (2 * M + 2 * M) * invSucc ((2 * M + 2 * M) * (2 * k + 1 + 1) + (2 * k + 1))) (invSucc (2 * k + 1)) :=
    fracW_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
  refine R.le_trans (R.le_of_eqv (n1_respects (lm_alg z h zs _ _ _))) (R.le_trans (n1_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_trans (n1_mul_le_ofQ hA) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) d))
    (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left (n1_nonneg _) c))) ?_
  refine R.le_of_le_of_eqv (R.add_le_add (R.le_of_le_of_eqv (R.le_of_eqv_of_le (R.eqv_symm (R.mul_assoc _ _ _))
    (R.mul_le_mul_right_r (R.le_of_eqv_of_le (ofQ_mulW _ _) (R.ofQ_le hk)) (n1_nonneg h))) (R.eqv_refl _))
    (R.le_of_eqv (R.mul_comm _ _))) ?_
  exact R.eqv_trans (R.eqv_symm (R.add_mulW _ _ _)) (R.mul_respects (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (Q.invSucc_double k))) (R.eqv_refl _))

/-- The segment from `z` to `c` stays in the rectangle. -/
theorem Rct.In_seg {r : Rct} {z c : C} (hz : r.In z) (hc : r.In c) {s : R} (h0 : R.Le (R.ofQ 0) s)
    (h1 : R.Le s (R.ofQ 1)) : r.In (z + ofR s * (c + -z)) := by
  have h1s : R.Le (R.ofQ 0) (R.ofQ 1 + -s) :=
    R.le_of_eqv_of_le (RE.eqvQ [s] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) (by decide +kernel))
      (R.add_le_add h1 (R.le_refl _))
  have cv : ∀ (a b : R) (q : Q), R.Le (R.ofQ q) a → R.Le (R.ofQ q) b → R.Le (R.ofQ q) (a + s * (b + -a)) := fun a b q ha hb =>
    R.le_of_eqv_of_le (RE.eqvQ [s, R.ofQ q]
      (e1 := .var 1)
      (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1))
      (.mul (.var 0) (.var 1)))
      (by decide +kernel)) (R.le_of_le_of_eqv (R.add_le_add (R.mul_le_mul_left h1s ha)
        (R.mul_le_mul_left h0 hb)) (RE.eqvQ [s, a, b] (e1 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1))
          (.mul (.var 0) (.var 2))) (e2 := .add (.var 1) (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))) (by decide +kernel)))
  have cv' : ∀ (a b : R) (q : Q), R.Le a (R.ofQ q) → R.Le b (R.ofQ q) → R.Le (a + s * (b + -a)) (R.ofQ q) := fun a b q ha hb =>
    R.le_of_eqv_of_le (RE.eqvQ [s, a, b] (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1))
      (.mul (.var 0) (.var 2))) (e1 := .add (.var 1) (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))) (by decide +kernel))
      (R.le_of_le_of_eqv (R.add_le_add (R.mul_le_mul_left h1s ha) (R.mul_le_mul_left h0 hb))
        (RE.eqvQ [s, R.ofQ q] (e2 := .var 1) (e1 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1))
          (.mul (.var 0) (.var 1))) (by decide +kernel)))
  have er : R.Eqv (z + ofR s * (c + -z)).re (z.re + s * (c.re + -z.re)) :=
    RE.eqvQ [s, z.re, c.re, z.im, c.im] (e1 := .add (.var 1) (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))
      (.neg (.mul (.const 0) (.add (.var 4) (.neg (.var 3))))))) (e2 := .add (.var 1) (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))))
      (by decide +kernel)
  have ei : R.Eqv (z + ofR s * (c + -z)).im (z.im + s * (c.im + -z.im)) :=
    RE.eqvQ [s, z.re, c.re, z.im, c.im] (e1 := .add (.var 3) (.add (.mul (.var 0) (.add (.var 4) (.neg (.var 3))))
      (.mul (.const 0) (.add (.var 2) (.neg (.var 1)))))) (e2 := .add (.var 3) (.mul (.var 0) (.add (.var 4) (.neg (.var 3)))))
      (by decide +kernel)
  exact ⟨⟨R.le_of_le_of_eqv (cv _ _ _ hz.1.1 hc.1.1) (R.eqv_symm er), R.le_of_eqv_of_le er (cv' _ _ _ hz.1.2 hc.1.2)⟩,
    ⟨R.le_of_le_of_eqv (cv _ _ _ hz.2.1 hc.2.1) (R.eqv_symm ei), R.le_of_eqv_of_le ei (cv' _ _ _ hz.2.2 hc.2.2)⟩⟩

theorem Q.sub_pos {a b : Q} (h : Q.Lt a b) : Q.Lt 0 (b + -a) := Z.lt_of_sum h (by pring)

theorem zero_addW (x : R) : R.Eqv (R.ofQ 0 + x) x :=
  RE.eqvQ [x] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (by decide +kernel)

theorem one_mulW (x : R) : R.Eqv (R.ofQ 1 * x) x :=
  RE.eqvQ [x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel)

/-- Cancelling a factor bounded below: `X Q ≤ X P ⇒ Q ≤ P` for `X ≥ 1/(c+1)`. -/
theorem R.le_cancelW {c : Nat} {X P Q : R} (hX : R.Le (R.ofQ (invSucc c)) X) (h : R.Le (X * Q) (X * P)) : R.Le Q P := by
  have pb : R.PosBound X := R.posBound_of_ge c hX
  have hm := R.mul_inv X pb
  have hi := R.inv_nonneg pb
  have e : ∀ Y : R, R.Eqv Y (R.inv X pb * (X * Y)) := fun Y =>
    R.eqv_trans (RE.eqvQ [Y] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) (by decide +kernel))
      (R.eqv_trans (R.mul_respects (R.eqv_symm hm) (R.eqv_refl _)) (RE.eqvQ [X, R.inv X pb, Y]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (by decide +kernel)))
  exact R.le_of_eqv_of_le (e Q) (R.le_of_le_of_eqv (R.mul_le_mul_left hi h) (R.eqv_symm (e P)))

/-- **Derivatives are unique on a rectangle.** -/
theorem dz_re2 (v0 v1 : Q) (M : Nat) :
    Q.Eqv ((((v0) + (v0)) * ((qn (2 * M + 2 * M)) * (v1))) + (((v0) + (v0)) * ((qn (2 * M + 2 * M)) * (v1)))) ((v1) * (((v0) + (v0)) * ((qn (2 * M + 2 * M)) + (qn (2 * M + 2 * M))))) := by pring

theorem deriv_unique_rect {r : Rct} {M : Nat} (hM : r.Bd M) {F F1 F2 : C → C} {ω1 ω2 : Nat → Nat}
    (h1 : HasDerivOnD r.In (fun z _ => F z) (fun z _ => F1 z) ω1)
    (h2 : HasDerivOnD r.In (fun z _ => F z) (fun z _ => F2 z) ω2) {z : C} (hz : r.In z) : Eqv (F1 z) (F2 z) := by
  -- the two corners `c₁ = (x₁, y₁)` and `c₂ = c₁ + q`, `q = x₂ − x₁ > 0`
  have hq : Q.Lt 0 (r.x2 + -r.x1) := Q.sub_pos r.hx
  have hqd : Q.Le (invSucc (Z.natAbs (r.x2 + -r.x1).den)) (r.x2 + -r.x1) := Q.invSucc_le_of_pos hq
  have hc1 : r.In ⟨R.ofQ r.x1, R.ofQ r.y1⟩ :=
    ⟨⟨R.le_refl _, R.ofQ_le (Q.le_of_lt' r.hx)⟩, ⟨R.le_refl _, R.ofQ_le (Q.le_of_lt' r.hy)⟩⟩
  have e2 : R.Eqv (R.ofQ r.x1 + R.ofQ (r.x2 + -r.x1)) (R.ofQ r.x2) :=
    R.eqv_trans R.ofQ_add (R.ofQ_eqv (by pring))
  have hc2 : r.In (⟨R.ofQ r.x1, R.ofQ r.y1⟩ + ofR (R.ofQ (r.x2 + -r.x1))) :=
    ⟨⟨R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.le_of_lt' hq))),
      R.le_of_eqv e2⟩, ⟨R.le_of_eqv (R.eqv_symm (R.add_zero0 _)), R.le_of_eqv_of_le (R.add_zero0 _) (R.ofQ_le (Q.le_of_lt' r.hy))⟩⟩
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 16 * M * (Z.natAbs (r.x2 + -r.x1).den + 1)) (Y := R.ofQ 0) fun k => ?_)
  -- the step `s = 1/((4M)(W+1))`, `W = ω₁ k + ω₂ k`, along the two corners
  have hsW : Q.Le (qn (2 * M + 2 * M) * invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))) (invSucc (ω1 k + ω2 k)) :=
    R.le_of_ofQ_le (R.le_of_eqv_of_le (R.eqv_symm (ofQ_mulW _ _)) (small_mul (R.le_refl _)))
  have hs0 : R.Le (R.ofQ 0) (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) := R.ofQ_le (Q.invSucc_nonneg _)
  have hs1 : R.Le (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) (R.ofQ 1) := R.ofQ_le (Q.invSucc_le_one _)
  have hnorm : ∀ c, r.In c → R.Le (n1 (ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) * (c + -z)))
      (R.ofQ (qn (2 * M + 2 * M) * invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) := fun c hc =>
    R.le_of_eqv_of_le (R.eqv_trans (n1_ofR_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' hs0) (R.eqv_refl _)))
      (R.le_trans (R.mul_le_mul_left hs0 (norm_sub_ball hM hc hz)) (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (ofQ_mulW _ _))))
  have hsmall : ∀ c, r.In c → R.Le (n1 (ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) * (c + -z)))
      (R.ofQ (invSucc (ω1 k + ω2 k))) := fun c hc => R.le_trans (hnorm c hc) (R.ofQ_le hsW)
  -- the derivative inequalities along both steps give `‖(F₁ − F₂) h‖ ≤ 2ε‖h‖`
  have step : ∀ c, r.In c → R.Le (n1 ((F1 z + -F2 z) * (ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) * (c + -z))))
      ((R.ofQ (invSucc k) + R.ofQ (invSucc k)) * (R.ofQ (qn (2 * M + 2 * M) * invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))))) := by
    intro c hc
    have hmem := Rct.In_seg hz hc hs0 hs1
    have d1 := h1 k z _ hz hmem (R.le_trans (hsmall c hc) (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))))
    have d2 := h2 k z _ hz hmem (R.le_trans (hsmall c hc) (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
    refine R.le_trans (R.le_of_eqv (n1_respects (eqv_symm (dq_alg (F (z + ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) * (c + -z))) (F z) _ _ _)))) (R.le_trans (n1_add_le _ _) ?_)
    refine R.le_trans (R.add_le_add d2 (R.le_of_eqv_of_le (n1_neg _) d1)) ?_
    exact R.le_of_le_of_eqv (R.add_le_add (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) (hnorm c hc))
      (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) (hnorm c hc))) (R.eqv_symm (R.add_mulW _ _ _))
  have s1 := step _ hc1
  have s2 := step _ hc2
  -- the difference of the two steps is `−s q`
  have ediff : Eqv ((F1 z + -F2 z) * (ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) * (⟨R.ofQ r.x1, R.ofQ r.y1⟩ + -z))
      + -((F1 z + -F2 z) * (ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))) * ((⟨R.ofQ r.x1, R.ofQ r.y1⟩ + ofR (R.ofQ (r.x2 + -r.x1))) + -z))))
      (-(ofR (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))) * R.ofQ (r.x2 + -r.x1)) * (F1 z + -F2 z))) :=
    eqv_trans (dsubw_alg _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (dh12_alg _ _ _ _)
      (eqv_trans (mul_respects (eqv_refl _) (c12_alg _ _)) (sq_alg _ _)))) (dnegw_alg _ _))
  have hsq0 : R.Le (R.ofQ 0) (R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))) * R.ofQ (r.x2 + -r.x1)) :=
    R.mul_nonneg hs0 (R.ofQ_le (Q.le_of_lt' hq))
  have main : R.Le ((R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))) * R.ofQ (r.x2 + -r.x1)) * n1 (F1 z + -F2 z))
      ((R.ofQ (invSucc k) + R.ofQ (invSucc k)) * (R.ofQ (qn (2 * M + 2 * M) * invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))))
        + (R.ofQ (invSucc k) + R.ofQ (invSucc k)) * (R.ofQ (qn (2 * M + 2 * M) * invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1))))) :=
    R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (n1_respects ediff) (R.eqv_trans (n1_neg _) (R.eqv_trans (n1_ofR_mul_eqv _ _)
      (R.mul_respects (R.abs_of_nonneg' hsq0) (R.eqv_refl _)))))) (R.le_trans (n1_add_le _ _)
        (R.add_le_add s1 (R.le_of_eqv_of_le (n1_neg _) s2)))
  -- cancel `s`, then bound `q` below by `1/den`
  have cancel : R.Le (R.ofQ (r.x2 + -r.x1) * n1 (F1 z + -F2 z))
      (R.ofQ ((invSucc k + invSucc k) * (qn (2 * M + 2 * M) + qn (2 * M + 2 * M)))) := by
    refine R.le_cancelW (c := (2 * M + 2 * M) * (ω1 k + ω2 k + 1)) (R.le_refl _) ?_
    refine R.le_of_eqv_of_le (R.eqv_symm (R.mul_assoc _ _ _)) (R.le_trans main (R.le_of_eqv ?_))
    exact RE.eqv [R.ofQ (invSucc k), R.ofQ (invSucc ((2 * M + 2 * M) * (ω1 k + ω2 k + 1)))]
      (e1 := .add (.mul (.add (.var 0) (.var 0)) (.mul (.const (qn (2 * M + 2 * M))) (.var 1)))
        (.mul (.add (.var 0) (.var 0)) (.mul (.const (qn (2 * M + 2 * M))) (.var 1))))
      (e2 := .mul (.var 1) (.mul (.add (.var 0) (.var 0)) (.add (.const (qn (2 * M + 2 * M))) (.const (qn (2 * M + 2 * M))))))
      fun v => dz_re2 (v 0) (v 1) M
  have hden : R.Le (R.ofQ (invSucc (Z.natAbs (r.x2 + -r.x1).den)) * n1 (F1 z + -F2 z))
      (R.ofQ (invSucc (Z.natAbs (r.x2 + -r.x1).den)) * R.ofQ (qn (Z.natAbs (r.x2 + -r.x1).den + 1) *
        ((invSucc k + invSucc k) * (qn (2 * M + 2 * M) + qn (2 * M + 2 * M))))) := by
    refine R.le_trans (R.mul_le_mul_right_r (R.ofQ_le hqd) (n1_nonneg _)) (R.le_trans cancel (R.le_of_eqv ?_))
    refine R.eqv_trans (R.eqv_symm (one_mulW _)) (R.eqv_trans (R.mul_respects (R.eqv_symm (R.eqv_trans (ofQ_mulW _ _)
      (R.ofQ_eqv (Q.eqv_trans' (Q.mul_comm _ _) (me_one _))))) (R.eqv_refl _)) (R.eqv_trans (R.mul_assoc _ _ _)
        (R.mul_respects (R.eqv_refl _) (ofQ_mulW _ _))))
  have fin := R.le_cancelW (c := Z.natAbs (r.x2 + -r.x1).den) (R.le_refl _) hden
  refine R.le_trans fin (R.le_of_eqv (R.eqv_trans (R.eqv_symm (zero_addW _)) (R.add_respects (R.eqv_refl _) (R.ofQ_eqv ?_))))
  pring

/-! ## The derivative identity and the boundary lower bound -/

section DivEnd
variable {rB : Rct} {F F' : C → C} (hB : HoloR rB F F') (z0 : C) (L' : Nat)
  (hsub : ∀ z, R.Le (n1 (z + -z0)) (R.ofQ (qn (4 * (L' + 1)))) → rB.In z)
  {zs : C} (hzq : R.Le (n1 (zs + -z0)) (R.ofQ (qn (L' + 1) * invSucc 3)))
  {r : Rct} (hin : ∀ z, r.In z → R.Le (n1 (z + -z0)) (R.ofQ (qn (L' + 1) * invSucc 3)))
  {M : Nat} (hM : r.Bd M) (hzs : r.In zs) (h0 : Eqv (F zs) (ofR (R.ofQ 0)))

include hin hM hzs h0 in
/-- **`F' = G + (z − z*) G'`** on the rectangle, by the product rule and uniqueness of derivatives. -/
theorem Gq_eq' (hF : HoloR r F F') {z : C} (hz : r.In z) :
    Eqv (F' z) (ofR (R.ofQ 1) * Gq hB z0 L' hsub hzq z + (z + -zs) * Gq' hB z0 L' hsub hzq z) := by
  have hd := derivD_linmul hM (Gq_holo hB z0 L' hsub hzq hin).der (Gq_holo hB z0 L' hsub hzq hin).uF hzs
  have hd' : HasDerivOnD r.In (fun z _ => F z)
      (fun z _ => ofR (R.ofQ 1) * Gq hB z0 L' hsub hzq z + (z + -zs) * Gq' hB z0 L' hsub hzq z)
      (fun k => (Gq_holo hB z0 L' hsub hzq hin).ωd ((2 * M + 2 * M) * (2 * k + 1 + 1) + (2 * k + 1)) +
        (Gq_holo hB z0 L' hsub hzq hin).ωF (2 * k + 1)) := by
    intro k w h hw hwh hle
    refine R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (Gq_eq hB z0 L' hsub hzq h0 (hin _ hwh))
      (neg_respects (Gq_eq hB z0 L' hsub hzq h0 (hin _ hw)))) (eqv_refl _))) (hd k w h hw hwh hle)
  exact deriv_unique_rect hM hF.der hd' hz

include hin hM hzs h0 in
/-- **`|G| ≥ 1/((4M)(c+1))` where `|F| ≥ 1/(c+1)`**, since `|z − z*| ≤ 4M`. -/
theorem Gq_low_pt (hM1 : 1 ≤ M) {c : Nat} {z : C} (hz : r.In z) (hl : R.Le (R.ofQ (invSucc c)) (n1 (F z))) :
    R.Le (R.ofQ (invSucc ((2 * M + 2 * M) * (c + 1) + c))) (n1 (Gq hB z0 L' hsub hzq z)) := by
  have hX : R.Le (R.ofQ (invSucc 0)) (R.ofQ (qn (2 * M + 2 * M))) :=
    R.ofQ_le (Q.le_trans (Q.invSucc_le_one 0) (qn_le_of (Nat.le_trans hM1 (Nat.le_trans (Nat.le_mul_of_pos_left M (by decide : 0 < 2)) (Nat.le_add_right _ _)))))
  refine R.le_cancelW hX ?_
  refine R.le_trans (R.le_of_eqv_of_le (ofQ_mulW _ _) (R.ofQ_le (fracW_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))))) ?_
  refine R.le_trans hl (R.le_of_eqv_of_le (n1_respects (Gq_eq hB z0 L' hsub hzq h0 (hin z hz))) ?_)
  exact R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r (norm_sub_ball hM hz hzs) (n1_nonneg _))

include hin hM hzs h0 in
theorem Gq_low (hM1 : 1 ≤ M) {c : Nat} (hlow : BdLowF r F c) :
    BdLowF r (Gq hB z0 L' hsub hzq) ((2 * M + 2 * M) * (c + 1) + c) := fun t =>
  ⟨Gq_low_pt hB z0 L' hsub hzq hin hM hzs h0 hM1 (hp_in r (Q.le_refl _) (Q.le_of_lt' r.hy) t) (hlow t).1,
   Gq_low_pt hB z0 L' hsub hzq hin hM hzs h0 hM1 (hp_in r (Q.le_of_lt' r.hy) (Q.le_refl _) t) (hlow t).2.1,
   Gq_low_pt hB z0 L' hsub hzq hin hM hzs h0 hM1 (vp_in r (Q.le_refl _) (Q.le_of_lt' r.hx) t) (hlow t).2.2.1,
   Gq_low_pt hB z0 L' hsub hzq hin hM hzs h0 hM1 (vp_in r (Q.le_of_lt' r.hx) (Q.le_refl _) t) (hlow t).2.2.2⟩

end DivEnd

end C

end TDLean.PureReal
