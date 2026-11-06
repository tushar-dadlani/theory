/-
  TDLean.PureReal.CEtaDeriv -- **H42: `η = ζ − 1/(s−1)` is differentiable on `Re s ≥ 1/(j+1)`, including at `s = 1`,
  with no axioms at all** (the port of `TDLean.Constructive.CxEtaDeriv`).

  * `cₙ = E β` with `E = (n+1)^{−s}`, `β = 1 − X φ(L(s−1))`; the product rule
    `c(s+h) − c(s) − c'(s)h = R_E β(s+h) + E R_β + E' h (β(s+h) − β(s))` (`C.prod_alg`), with `c' = E' β + E β'`,
    `E' = −log(n+1) E`, `β' = −X φ'(w) L`.
  * `R_E` is bounded by the sharp `exp` remainder (`C.zterm_rem_gen`); `R_β` by the power series remainder of `φ`
    (`C.psum_rem`); `β(s+h) − β(s)` by a Lipschitz bound on `φ` (`C.phi_lip`). The extra factor `β = O(1/(n+1))` makes
    each piece `≤ C (n1 h)² (n+1)^{−1−δ/2}` on the strip `Re s ≥ δ` (`C.cterm_rem`).
  * **`η` is differentiable** on `Re s ≥ 1/(j+1)`, `n1 s ≤ S` (`C.eta_hasDeriv`), with `η' = Σ cₙ'` (`C.etaD`) and an
    explicit modulus: the regular part of `ζ` at its pole.

  Guards: `TDLean/Audit/PureRealWave82.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaDeriv

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ### Exponents on the strip -/

/-- `−σ a + c a − a ≤ −(1 + δ/2) a` for `σ ≥ δ`, `δ − c − δ/2 = d ≥ 0`, `a ≥ 0`. -/
theorem expo_strip {j : Nat} {σ a : R} (c d : Q) (hd : Q.Le 0 d)
    (hc : Q.Eqv (invSucc j + -c + -invSucc (2 * j + 1)) d) (hs : R.Le (R.ofQ (invSucc j)) σ) (ha : R.Le (R.ofQ 0) a) :
    R.Le (-(σ * a) + (R.ofQ c * a + -a)) (-((R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) * a)) := by
  refine R.le_trans (R.add_le_add (R.neg_le_neg (R.mul_le_mul_right_r hs ha)) (R.le_refl _)) ?_
  refine R.le_of_eqv_of_le (RE.eqv [a]
    (e1 := .add (.neg (.mul (.const (invSucc j)) (.var 0))) (.add (.mul (.const c) (.var 0)) (.neg (.var 0))))
    (e2 := .add (.neg (.mul (.add (.const 1) (.const (invSucc (2 * j + 1)))) (.var 0)))
      (.neg (.mul (.const (invSucc j + -c + -invSucc (2 * j + 1))) (.var 0)))) fun v => by
      show Q.Eqv (-(invSucc j * v 0) + (c * v 0 + -v 0))
        (-((1 + invSucc (2 * j + 1)) * v 0) + -((invSucc j + -c + -invSucc (2 * j + 1)) * v 0))
      generalize v 0 = y; generalize invSucc j = A; generalize c = Cc; generalize invSucc (2 * j + 1) = B; pring) ?_
  refine R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.le_of_le_of_eqv (R.neg_le_neg
    (R.ofQ_mul_nonneg (Q.le_of_le_of_eqv hd (Q.eqv_symm' hc)) ha)) R.neg_zero_eqv')) (RE.eqv
    [(R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) * a] (e1 := .add (.neg (.var 0)) (.const 0)) (e2 := .neg (.var 0)) fun v => by
      show Q.Eqv (-v 0 + 0) (-v 0)
      generalize v 0 = y; pring)

/-- `(n+1)^{−σ} e^{c log(n+1)} / (n+1) ≤ (n+1)^{−1−δ/2}` on the strip. -/
theorem comb_strip {j : Nat} {σ : R} (hs : R.Le (R.ofQ (invSucc j)) σ) (c d : Q) (hd : Q.Le 0 d)
    (hc : Q.Eqv (invSucc j + -c + -invSucc (2 * j + 1)) d) (n : Nat) :
    R.Le (R.exp (-(σ * R.lnat n)) * (R.exp (R.ofQ c * R.lnat n) * R.ofQ (invSucc n)))
      (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n) :=
  R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.eqv_symm (R.exp_neg_lnat n))) (R.eqv_symm (R.exp_add _ _))))
    (R.le_of_eqv_of_le (R.eqv_symm (R.exp_add _ _)) (R.exp_mono (expo_strip c d hd hc hs (R.lnat_nonneg n))))

theorem hc_half (j : Nat) : Q.Eqv (invSucc j + -invSucc (2 * j + 1) + -invSucc (2 * j + 1)) 0 := by pring

theorem hc_eighth (j : Nat) : Q.Eqv (invSucc j + -invSucc (8 * j + 7) + -invSucc (2 * j + 1)) (qn 3 * invSucc (8 * j + 7)) := by
  pring

theorem d8_nonneg (j : Nat) : Q.Le 0 (qn 3 * invSucc (8 * j + 7)) := Q.mul_nonneg (Q.ofNat_nonneg 3) (Q.invSucc_nonneg _)

/-! ### The `exp` factor on the strip -/

/-- `n1 ((n+1)^{−s−h} − (n+1)^{−s} + log(n+1)(n+1)^{−s} h) ≤ C₀ (n1 h)² (n+1)^{−σ} e^{(δ/2) log(n+1)}`. -/
theorem zterm_rem_gen {j : Nat} {s h : C} (hh : R.Le (n1 h) (R.ofQ (invSucc (4 * j + 3)))) (n : Nat) :
    R.Le (n1 (npowN (s + h) n + -npowN s n + -(gterm s n * h)))
      (R.ofQ (qn (zC0 j)) * (n1 h * n1 h) * (R.exp (-(s.re * R.lnat n)) * R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n))) := by
  have ha := R.lnat_nonneg n
  have hid : Eqv (npowN (s + h) n + -npowN s n + -(gterm s n * h))
      (npowN s n * (cexp (-(h * ofR (R.lnat n))) + -(ofR (R.ofQ 1) + -(h * ofR (R.lnat n))))) :=
    eqv_trans (add_respects (add_respects (eqv_trans (cexp_respects (neg_dist_alg _ _ _)) (cexp_add _ _)) (eqv_refl _)) (eqv_refl _))
      (term_id_alg _ _ _ _)
  have hw : R.Le (n1 (-(h * ofR (R.lnat n)))) (n1 h * R.lnat n) := R.le_of_eqv_of_le (n1_neg _) (n1_mul_ofR_le h ha)
  have hrem := exp_rem_sharp (-(h * ofR (R.lnat n)))
  have hE := n1_npowN_le s n
  have hlog := R.lnat_le_exp (8 * j + 7) n
  have hx0 := n1_nonneg (-(h * ofR (R.lnat n)))
  have hh0 := n1_nonneg h
  have hP0 := R.ofQ_mul_nonneg (Q.ofNat_nonneg 2) (R.rpow_nonneg s.re n)
  refine R.le_of_eqv_of_le (n1_respects hid) (R.le_trans (n1_mul_le _ _) (R.le_trans
    (R.mul_le_mul_right_r hE (n1_nonneg _)) (R.le_trans (R.mul_le_mul_left hP0 hrem) ?_)))
  have hy : R.Le (n1 h * R.lnat n) (R.ofQ (invSucc (4 * j + 3)) * R.lnat n) := R.mul_le_mul_right_r hh ha
  unfold R.rpowNeg at hP0 ⊢
  generalize n1 (-(h * ofR (R.lnat n))) = x at hw hx0 ⊢
  have s1 : R.Le (x * x * R.exp x) ((n1 h * R.lnat n) * (n1 h * R.lnat n) * R.exp (R.ofQ (invSucc (4 * j + 3)) * R.lnat n)) :=
    R.le_trans (R.mul_le_mul_right_r (R.sq_le hx0 hw) (R.exp_nonneg _))
      (R.mul_le_mul_left (R.sq_nonneg _) (R.exp_mono (R.le_trans hw hy)))
  have s2 := R.sq_le ha hlog
  have hEx2 := R.exp_add (R.ofQ (invSucc (8 * j + 7)) * R.lnat n)
    (R.ofQ (invSucc (8 * j + 7)) * R.lnat n + R.ofQ (invSucc (4 * j + 3)) * R.lnat n)
  have hEx3 := R.exp_add (R.ofQ (invSucc (8 * j + 7)) * R.lnat n) (R.ofQ (invSucc (4 * j + 3)) * R.lnat n)
  have hsum := R.exp_respects (RE.eqv [R.lnat n]
    (e1 := .add (.mul (.const (invSucc (8 * j + 7))) (.var 0)) (.add (.mul (.const (invSucc (8 * j + 7))) (.var 0))
      (.mul (.const (invSucc (4 * j + 3))) (.var 0))))
    (e2 := .mul (.const (invSucc (2 * j + 1))) (.var 0)) fun v => by
      show Q.Eqv (invSucc (8 * j + 7) * v 0 + (invSucc (8 * j + 7) * v 0 + invSucc (4 * j + 3) * v 0)) (invSucc (2 * j + 1) * v 0)
      generalize v 0 = y; pring)
  have hr0 := R.exp_nonneg (R.ofQ (invSucc (4 * j + 3)) * R.lnat n)
  generalize R.exp (R.ofQ (invSucc (8 * j + 7)) * R.lnat n) = e at s2 hEx2 hEx3
  generalize R.exp (R.ofQ (invSucc (4 * j + 3)) * R.lnat n) = Er at s1 hEx3 hr0
  generalize R.exp (-(s.re * R.lnat n)) = P at hP0 ⊢
  generalize n1 h = H at hh0 s1 ⊢
  generalize R.lnat n = a at ha s1 s2 hEx2 hEx3 hsum ⊢
  refine R.le_trans (R.mul_le_mul_left hP0 s1) (R.le_trans (R.mul_le_mul_left hP0
    (R.mul_le_mul_right_r (R.le_of_eqv_of_le (RE.eqv [H, a] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by
        show Q.Eqv (v 0 * v 1 * (v 0 * v 1)) (v 0 * v 0 * (v 1 * v 1))
        generalize v 0 = p; generalize v 1 = q; pring) (R.mul_le_mul_left (R.sq_nonneg H) s2)) hr0)) ?_)
  have hee : R.Eqv (e * (e * Er)) (R.exp (R.ofQ (invSucc (2 * j + 1)) * a)) :=
    R.eqv_trans (R.eqv_symm (R.eqv_trans hEx2 (R.mul_respects (R.eqv_refl e) hEx3))) hsum
  refine R.le_of_eqv (R.eqv_trans (RE.eqv [P, H, e, Er]
    (e1 := .mul (.mul (.const (qn 2)) (.var 0)) (.mul (.mul (.mul (.var 1) (.var 1))
      (.mul (.mul (.const (qn (8 * j + 7 + 1))) (.var 2)) (.mul (.const (qn (8 * j + 7 + 1))) (.var 2)))) (.var 3)))
    (e2 := .mul (.mul (.const (qn (zC0 j))) (.mul (.var 1) (.var 1))) (.mul (.var 0) (.mul (.var 2) (.mul (.var 2) (.var 3))))) fun v => by
      show Q.Eqv (qn 2 * v 0 * (v 1 * v 1 * (qn (8 * j + 7 + 1) * v 2 * (qn (8 * j + 7 + 1) * v 2)) * v 3))
        (qn (2 * (8 * j + 8) * (8 * j + 8)) * (v 1 * v 1) * (v 0 * (v 2 * (v 2 * v 3))))
      have e8 : Q.Eqv (qn (2 * (8 * j + 8) * (8 * j + 8))) (qn 2 * qn (8 * j + 7 + 1) * qn (8 * j + 7 + 1)) := by
        generalize 8 * j + 7 + 1 = c8; pring
      refine Q.eqv_trans' ?_ (Q.mul_respects (Q.mul_respects (Q.eqv_symm' e8) (Q.eqv_refl' _)) (Q.eqv_refl' _))
      generalize qn (8 * j + 7 + 1) = c; generalize qn 2 = t
      generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; pring)
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl P) hee)))

def lip_splitL : CE := (.add (.var 0) (.neg (.var 1)))
def lip_splitR : CE := (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 2) (.var 3)))

theorem lip_split (P1 P0 D k : C) : Eqv (P1 + (-P0)) (((P1 + (-P0)) + (-((D * k)))) + (D * k)) := by
  have e : Eqv (lip_splitL.toC [P1, P0, D, k]) (lip_splitR.toC [P1, P0, D, k]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def w_step_algL : CE := (.mul (.var 0) (.add (.add (.var 1) (.var 2)) (.neg (.ofQ 1))))
def w_step_algR : CE := (.add (.mul (.var 0) (.add (.var 1) (.neg (.ofQ 1)))) (.mul (.var 0) (.var 2)))

theorem w_step_alg (Lr s h : C) : Eqv (Lr * ((s + h) + (-(ofR (R.ofQ 1))))) ((Lr * (s + (-(ofR (R.ofQ 1))))) + (Lr * h)) := by
  have e : Eqv (w_step_algL.toC [Lr, s, h]) (w_step_algR.toC [Lr, s, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def bdiff_algL : CE := (.add (.add (.ofQ 1) (.neg (.mul (.var 0) (.var 1)))) (.neg (.add (.ofQ 1) (.neg (.mul (.var 0) (.var 2))))))
def bdiff_algR : CE := (.neg (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))))

theorem bdiff_alg (X P1 P0 : C) : Eqv (((ofR (R.ofQ 1)) + (-((X * P1)))) + (-(((ofR (R.ofQ 1)) + (-((X * P0))))))) (-((X * (P1 + (-P0))))) := by
  have e : Eqv (bdiff_algL.toC [X, P1, P0]) (bdiff_algR.toC [X, P1, P0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def rbeta_algL : CE := (.add (.add (.add (.ofQ 1) (.neg (.mul (.var 0) (.var 1)))) (.neg (.add (.ofQ 1) (.neg (.mul (.var 0) (.var 2)))))) (.neg (.mul (.neg (.mul (.var 0) (.mul (.var 3) (.var 4)))) (.var 5))))
def rbeta_algR : CE := (.neg (.mul (.var 0) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.mul (.var 3) (.mul (.var 4) (.var 5)))))))

theorem rbeta_alg (X P1 P0 D Lr h : C) : Eqv ((((ofR (R.ofQ 1)) + (-((X * P1)))) + (-(((ofR (R.ofQ 1)) + (-((X * P0))))))) + (-(((-((X * (D * Lr)))) * h)))) (-((X * ((P1 + (-P0)) + (-((D * (Lr * h)))))))) := by
  have e : Eqv (rbeta_algL.toC [X, P1, P0, D, Lr, h]) (rbeta_algR.toC [X, P1, P0, D, Lr, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def prod_algL : CE := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 1) (.var 5))) (.var 6))))
def prod_algR : CE := (.add (.mul (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 4) (.var 6)))) (.var 2)) (.add (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.var 5) (.var 6))))) (.mul (.mul (.var 4) (.var 6)) (.add (.var 2) (.neg (.var 3))))))

theorem prod_alg (E1 E b1 b g d h : C) : Eqv (((E1 * b1) + (-((E * b)))) + (-((((g * b) + (E * d)) * h)))) ((((E1 + (-E)) + (-((g * h)))) * b1) + ((E * ((b1 + (-b)) + (-((d * h))))) + ((g * h) * (b1 + (-b))))) := by
  have e : Eqv (prod_algL.toC [E1, E, b1, b, g, d, h]) (prod_algR.toC [E1, E, b1, b, g, d, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-! ### `φ'` -/

/-- `φ'(w) = Σ (k+1) (−1)^{k+1}/(k+2)! wᵏ`. -/
def phiD (w : C) : C := psum (dCoeffs phiCoef) 1 (dCoeffs_exp phi_exp) w

theorem phiD_respects {w w' : C} (h : Eqv w w') : Eqv (phiD w) (phiD w') := psum_respects _ h

/-- The constants of `φ` on `n1 w ≤ M`: `Cd = Cbd M + 2` (for `φ'`), `Cr = Cbd (4M)` (remainder). -/
def phCd (M : Nat) : Nat := Cbd M + 2
def phCr (M : Nat) : Nat := Cbd (2 * (2 * M))

theorem phiD_le {M : Nat} {w : C} (hw : R.Le (n1 w) (R.ofQ (qn M))) : R.Le (n1 (phiD w)) (R.ofQ (qn (phCd M))) :=
  R.le_of_le_of_eqv (psum_n1 (dCoeffs_exp phi_exp) hw) (R.ofQ_eqv (show Q.Eqv (qn (1 * Cbd M + 2)) (qn (Cbd M + 2)) by
    generalize Cbd M = c; pring))

theorem phi_rem {M : Nat} (hM : 1 ≤ M) {w k : C} (hw : R.Le (n1 w) (R.ofQ (qn M))) (hk : R.Le (n1 k) (R.ofQ (qn M))) :
    R.Le (n1 (phi (w + k) + -phi w + -(phiD w * k))) (R.ofQ (qn (phCr M)) * (n1 k * n1 k)) :=
  R.le_of_le_of_eqv (psum_rem phi_exp hM hw hk) (R.mul_respects (R.ofQ_eqv (show Q.Eqv (qn 1 * qn (Cbd (2 * (2 * M)))) (qn (Cbd (2 * (2 * M)))) by
    generalize Cbd (2 * (2 * M)) = c; pring)) (R.eqv_refl _))

/-- **`φ` is Lipschitz**: `n1 (φ(w+k) − φ(w)) ≤ (Cd + Cr) n1 k` for `n1 w ≤ M`, `n1 k ≤ 1`. -/
theorem phi_lip {M : Nat} (hM : 1 ≤ M) {w k : C} (hw : R.Le (n1 w) (R.ofQ (qn M))) (hk : R.Le (n1 k) (R.ofQ (qn 1))) :
    R.Le (n1 (phi (w + k) + -phi w)) (R.ofQ (qn (phCd M + phCr M)) * n1 k) := by
  have hkM := R.le_mq hk hM
  have hk0 := n1_nonneg k
  refine R.le_of_eqv_of_le (n1_respects (lip_split _ _ (phiD w) k)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (phi_rem hM hw hkM) (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r (phiD_le hw) hk0))) ?_))
  have hkk : R.Le (n1 k * n1 k) (R.ofQ (qn 1) * n1 k) := R.mul_le_mul_right_r hk hk0
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hkk) (R.le_refl _)) ?_
  generalize n1 k = κ
  exact R.le_of_eqv (RE.eqv [κ] (e1 := .add (.mul (.const (qn (phCr M))) (.mul (.const (qn 1)) (.var 0))) (.mul (.const (qn (phCd M))) (.var 0)))
    (e2 := .mul (.const (qn (phCd M + phCr M))) (.var 0)) fun v => by
      show Q.Eqv (qn (phCr M) * (qn 1 * v 0) + qn (phCd M) * v 0) (qn (phCd M + phCr M) * v 0)
      generalize v 0 = u; generalize phCd M = a; generalize phCr M = b; pring)

/-! ### The bracket factor -/

theorem n1_xgap_le (n : Nat) : R.Le (n1 (ofR (xgap n))) (R.ofQ 1) :=
  R.le_of_eqv_of_le (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (xgap_nonneg n))) (xgap_le_one n)

theorem n1_ofR_lgap (n : Nat) : R.Le (n1 (ofR (lgap n))) (R.ofQ (invSucc n)) :=
  R.le_of_eqv_of_le (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (lgap_nonneg n))) (R.lnat_gap_up n)

/-- `k = L(n) h`. -/
def kgap (h : C) (n : Nat) : C := ofR (lgap n) * h

theorem kgap_le (h : C) (n : Nat) : R.Le (n1 (kgap h n)) (R.ofQ (invSucc n) * n1 h) :=
  R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r (n1_ofR_lgap n) (n1_nonneg h))

/-- `c b ≤ c d` from `b ≤ d`, `c ≥ 0`, with the right factor varying (an argument-order variant). -/
theorem R.mul_left_le_of {c b d : R} (hc : R.Le (R.ofQ 0) c) (h : R.Le b d) : R.Le (c * b) (c * d) := R.mul_le_mul_left hc h

theorem one_mul_r1 (u : R) : R.Eqv (R.ofQ 1 * u) u :=
  RE.eqv [u] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
    show Q.Eqv (1 * v 0) (v 0)
    generalize v 0 = a; pring

theorem kgap_le_one {h : C} (hh : R.Le (n1 h) (R.ofQ 1)) (n : Nat) : R.Le (n1 (kgap h n)) (R.ofQ (qn 1)) :=
  R.le_trans (kgap_le h n) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg n)) hh)
    (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc n * 1) (invSucc n) by pring))
      (Q.le_trans (Q.invSucc_le_one n) (by decide))))))

theorem wgap_step (s h : C) (n : Nat) : Eqv (wgap (s + h) n) (wgap s n + kgap h n) := w_step_alg _ _ _

/-- `β'(s) = −X φ'(w) L`. -/
def bD (s : C) (n : Nat) : C := -(ofR (xgap n) * (phiD (wgap s n) * ofR (lgap n)))

theorem bD_le {S : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) (n : Nat) :
    R.Le (n1 (bD s n)) (R.ofQ (qn (phCd (S + 1))) * R.ofQ (invSucc n)) :=
  R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r (n1_xgap_le n) (n1_nonneg _))
    (R.le_of_eqv_of_le (one_mul_r1 _) (R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r (phiD_le (wgap_le' hS n)) (n1_nonneg _))
      (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (n1_ofR_lgap n)))))))

theorem bracket_step (s h : C) (n : Nat) :
    Eqv (bracket (s + h) n) (ofR (R.ofQ 1) + -(ofR (xgap n) * phi (wgap s n + kgap h n))) :=
  add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) (phi_respects (wgap_step s h n))))

/-- `n1 (β(s+h) − β(s)) ≤ Lip n1 h/(n+1)`. -/
theorem bracket_diff {S : Nat} {s h : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) (hh : R.Le (n1 h) (R.ofQ 1)) (n : Nat) :
    R.Le (n1 (bracket (s + h) n + -bracket s n)) (R.ofQ (qn (phCd (S + 1) + phCr (S + 1))) * (R.ofQ (invSucc n) * n1 h)) :=
  R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (bracket_step s h n) (eqv_refl _)) (bdiff_alg _ _ _)))
    (R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r (n1_xgap_le n) (n1_nonneg _))
      (R.le_of_eqv_of_le (one_mul_r1 _) (R.le_trans (phi_lip (Nat.le_add_left 1 S) (wgap_le' hS n) (kgap_le_one hh n))
        (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (kgap_le h n)))))))

/-- `n1 (β(s+h) − β(s) − β'(s) h) ≤ Cr (n1 h)²/(n+1)`. -/
theorem bracket_rem {S : Nat} {s h : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) (hh : R.Le (n1 h) (R.ofQ 1)) (n : Nat) :
    R.Le (n1 (bracket (s + h) n + -bracket s n + -(bD s n * h))) (R.ofQ (qn (phCr (S + 1))) * (R.ofQ (invSucc n) * (n1 h * n1 h))) := by
  have hk := kgap_le h n
  have hk0 := n1_nonneg (kgap h n)
  have hh0 := n1_nonneg h
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (add_respects (bracket_step s h n) (eqv_refl _)) (eqv_refl _))
    (rbeta_alg _ _ _ _ _ _))) (R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le _ _) (R.le_trans
      (R.mul_le_mul_right_r (n1_xgap_le n) (n1_nonneg _)) (R.le_of_eqv_of_le (one_mul_r1 _)
        (R.le_trans (phi_rem (Nat.le_add_left 1 S) (wgap_le' hS n) (R.le_mq (kgap_le_one hh n) (Nat.le_add_left 1 S))) ?_)))))
  refine R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans (R.sq_le hk0 hk) ?_)
  generalize n1 h = H at hh hh0 ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [H] (e1 := .mul (.mul (.const (invSucc n)) (.var 0)) (.mul (.const (invSucc n)) (.var 0)))
    (e2 := .mul (.const (invSucc n)) (.mul (.var 0) (.mul (.const (invSucc n)) (.var 0)))) fun v => by
      show Q.Eqv (invSucc n * v 0 * (invSucc n * v 0)) (invSucc n * (v 0 * (invSucc n * v 0)))
      generalize v 0 = u; generalize invSucc n = i; pring))
    (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg n)) (R.mul_le_mul_left hh0
      (R.le_trans (R.mul_le_mul_right_r (R.ofQ_le (Q.invSucc_le_one n)) hh0) (R.le_of_eqv (one_mul_r1 _)))))

/-! ### The terms of `η'` and the per-term remainder -/

/-- `c'ₙ(s) = E' β + E β'`. -/
def cD (s : C) (n : Nat) : C := gterm s n * bracket s n + npowN s n * bD s n

theorem cD_respects {s s' : C} (h : Eqv s s') (n : Nat) : Eqv (cD s n) (cD s' n) :=
  add_respects (mul_respects (gterm_respects h n) (add_respects (eqv_refl _) (neg_respects
    (mul_respects (eqv_refl _) (phi_respects (mul_respects (eqv_refl _) (add_respects h (eqv_refl _))))))))
    (mul_respects (npowN_respects h n) (neg_respects (mul_respects (eqv_refl _) (mul_respects (phiD_respects
      (mul_respects (eqv_refl _) (add_respects h (eqv_refl _)))) (eqv_refl _)))))

theorem gterm_le' (j : Nat) (s : C) (n : Nat) :
    R.Le (n1 (gterm s n)) ((R.ofQ (qn (8 * j + 7 + 1)) * R.exp (R.ofQ (invSucc (8 * j + 7)) * R.lnat n)) *
      (R.ofQ (qn 2) * R.exp (-(s.re * R.lnat n)))) :=
  R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le _ _) (R.le_trans
    (R.mul_le_mul_right_r (R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.lnat_nonneg n)))) (n1_nonneg _))
    (R.le_trans (R.mul_le_mul_left (R.lnat_nonneg n) (n1_npowN_le s n)) (R.mul_le_mul_right_r (R.lnat_le_exp (8 * j + 7) n)
      (R.ofQ_mul_nonneg (Q.ofNat_nonneg 2) (R.exp_nonneg _))))))

/-- The per-term constant `C₀ Kb + 2 Cr + 2 (8j+8) Lip`. -/
def eK (j S : Nat) : Nat := zC0 j * Kb S + 2 * phCr (S + 1) + 2 * (8 * j + 8) * (phCd (S + 1) + phCr (S + 1))

theorem comb_t1 {j S n : Nat} {nRE nb1 H P e' Q1 : R} (hP0 : R.Le (R.ofQ 0) P) (he0 : R.Le (R.ofQ 0) e')
    (r1 : R.Le nRE (R.ofQ (qn (zC0 j)) * (H * H) * (P * e'))) (b1 : R.Le nb1 (R.ofQ (qn (Kb S) * invSucc n)))
    (hb1 : R.Le (R.ofQ 0) nb1) (c1 : R.Le (P * (e' * R.ofQ (invSucc n))) Q1) :
    R.Le (nRE * nb1) (R.ofQ (qn (zC0 j * Kb S)) * (H * H) * Q1) := by
  have hH := R.sq_nonneg H
  refine R.le_trans (R.mul_le_mul_right_r r1 hb1) (R.le_trans (R.mul_le_mul_left (R.mul_nonneg
    (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) hH) (R.mul_nonneg hP0 he0)) b1) (R.le_of_eqv_of_le ?_
      (R.mul_left_le_of (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) hH) c1)))
  exact RE.eqv [H, P, e'] (e1 := .mul (.mul (.mul (.const (qn (zC0 j))) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 2)))
    (.const (qn (Kb S) * invSucc n)))
    (e2 := .mul (.mul (.const (qn (zC0 j * Kb S))) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.mul (.var 2) (.const (invSucc n))))) fun v => by
      show Q.Eqv (qn (zC0 j) * (v 0 * v 0) * (v 1 * v 2) * (qn (Kb S) * invSucc n))
        (qn (zC0 j * Kb S) * (v 0 * v 0) * (v 1 * (v 2 * invSucc n)))
      generalize zC0 j = A; generalize Kb S = B; generalize invSucc n = I
      generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring

theorem comb_t2 {S n : Nat} {nE nRb H P Q1 : R} (hP0 : R.Le (R.ofQ 0) P) (hE : R.Le nE (R.ofQ (qn 2) * P))
    (rb : R.Le nRb (R.ofQ (qn (phCr (S + 1))) * (R.ofQ (invSucc n) * (H * H)))) (hRb : R.Le (R.ofQ 0) nRb)
    (c2' : R.Le (P * R.ofQ (invSucc n)) Q1) : R.Le (nE * nRb) (R.ofQ (qn (2 * phCr (S + 1))) * (H * H) * Q1) := by
  have hH := R.sq_nonneg H
  refine R.le_trans (R.mul_le_mul_right_r hE hRb) (R.le_trans (R.mul_le_mul_left (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) hP0) rb)
    (R.le_of_eqv_of_le ?_ (R.mul_left_le_of (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) hH) c2')))
  exact RE.eqv [H, P] (e1 := .mul (.mul (.const (qn 2)) (.var 1)) (.mul (.const (qn (phCr (S + 1)))) (.mul (.const (invSucc n)) (.mul (.var 0) (.var 0)))))
    (e2 := .mul (.mul (.const (qn (2 * phCr (S + 1)))) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.const (invSucc n)))) fun v => by
      show Q.Eqv (qn 2 * v 1 * (qn (phCr (S + 1)) * (invSucc n * (v 0 * v 0)))) (qn (2 * phCr (S + 1)) * (v 0 * v 0) * (v 1 * invSucc n))
      generalize phCr (S + 1) = A; generalize invSucc n = I; generalize v 0 = x; generalize v 1 = y; pring

theorem comb_t3 {j S n : Nat} {ng nbd H P e8 Q1 : R} (hP0 : R.Le (R.ofQ 0) P) (he8 : R.Le (R.ofQ 0) e8) (hh0 : R.Le (R.ofQ 0) H)
    (hg : R.Le ng ((R.ofQ (qn (8 * j + 8)) * e8) * (R.ofQ (qn 2) * P)))
    (bd : R.Le nbd (R.ofQ (qn (phCd (S + 1) + phCr (S + 1))) * (R.ofQ (invSucc n) * H))) (hbd : R.Le (R.ofQ 0) nbd)
    (c2 : R.Le (P * (e8 * R.ofQ (invSucc n))) Q1) :
    R.Le ((ng * H) * nbd) (R.ofQ (qn (2 * (8 * j + 8) * (phCd (S + 1) + phCr (S + 1)))) * (H * H) * Q1) := by
  have hH := R.sq_nonneg H
  refine R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_right_r hg hh0) hbd) (R.le_trans
    (R.mul_le_mul_left (R.mul_nonneg (R.mul_nonneg (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) he8)
      (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) hP0)) hh0) bd) (R.le_of_eqv_of_le ?_
        (R.mul_left_le_of (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) hH) c2)))
  exact RE.eqv [H, P, e8]
    (e1 := .mul (.mul (.mul (.mul (.const (qn (8 * j + 8))) (.var 2)) (.mul (.const (qn 2)) (.var 1))) (.var 0))
      (.mul (.const (qn (phCd (S + 1) + phCr (S + 1)))) (.mul (.const (invSucc n)) (.var 0))))
    (e2 := .mul (.mul (.const (qn (2 * (8 * j + 8) * (phCd (S + 1) + phCr (S + 1))))) (.mul (.var 0) (.var 0)))
      (.mul (.var 1) (.mul (.var 2) (.const (invSucc n))))) fun v => by
      show Q.Eqv (qn (8 * j + 8) * v 2 * (qn 2 * v 1) * v 0 * (qn (phCd (S + 1) + phCr (S + 1)) * (invSucc n * v 0)))
        (qn (2 * (8 * j + 8) * (phCd (S + 1) + phCr (S + 1))) * (v 0 * v 0) * (v 1 * (v 2 * invSucc n)))
      generalize 8 * j + 8 = c; generalize phCd (S + 1) = A; generalize phCr (S + 1) = B; generalize invSucc n = I
      generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring

theorem comb_sum (j S : Nat) (H Q1 : R) :
    R.Eqv (R.ofQ (qn (zC0 j * Kb S)) * (H * H) * Q1 + (R.ofQ (qn (2 * phCr (S + 1))) * (H * H) * Q1 +
        R.ofQ (qn (2 * (8 * j + 8) * (phCd (S + 1) + phCr (S + 1)))) * (H * H) * Q1))
      (R.ofQ (qn (eK j S)) * (H * H) * Q1) :=
  RE.eqv [H, Q1] (e1 := .add (.mul (.mul (.const (qn (zC0 j * Kb S))) (.mul (.var 0) (.var 0))) (.var 1))
      (.add (.mul (.mul (.const (qn (2 * phCr (S + 1)))) (.mul (.var 0) (.var 0))) (.var 1))
        (.mul (.mul (.const (qn (2 * (8 * j + 8) * (phCd (S + 1) + phCr (S + 1))))) (.mul (.var 0) (.var 0))) (.var 1))))
    (e2 := .mul (.mul (.const (qn (eK j S))) (.mul (.var 0) (.var 0))) (.var 1)) fun v => by
      show Q.Eqv (qn (zC0 j * Kb S) * (v 0 * v 0) * v 1 + (qn (2 * phCr (S + 1)) * (v 0 * v 0) * v 1 +
          qn (2 * (8 * j + 8) * (phCd (S + 1) + phCr (S + 1))) * (v 0 * v 0) * v 1))
        (qn (zC0 j * Kb S + 2 * phCr (S + 1) + 2 * (8 * j + 8) * (phCd (S + 1) + phCr (S + 1))) * (v 0 * v 0) * v 1)
      generalize zC0 j = A; generalize Kb S = B; generalize phCr (S + 1) = Cr; generalize phCd (S + 1) = D
      generalize 8 * j + 8 = c; generalize v 0 = x; generalize v 1 = y; pring

theorem le_e8_inv {e8 : R} (he1 : R.Le (R.ofQ 1) e8) (n : Nat) : R.Le (R.ofQ (invSucc n)) (e8 * R.ofQ (invSucc n)) :=
  R.le_of_eqv_of_le (R.eqv_symm (one_mul_r1 _)) (R.mul_le_mul_right_r he1 (R.ofQ_le (Q.invSucc_nonneg n)))

/-- **The per-term remainder of `η`**: `≤ eK (n1 h)² (n+1)^{−1−δ/2}` on the strip. -/
theorem cterm_rem {j S : Nat} {s h : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (hSh : R.Le (n1 (s + h)) (R.ofQ (qn S)))
    (hh : R.Le (n1 h) (R.ofQ (invSucc (4 * j + 3)))) (n : Nat) :
    R.Le (n1 (cterm (s + h) n + -cterm s n + -(cD s n * h)))
      (R.ofQ (qn (eK j S)) * (n1 h * n1 h) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n) := by
  have hh1 : R.Le (n1 h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (Q.invSucc_le_one _))
  have hP0 := R.exp_nonneg (-(s.re * R.lnat n))
  have he1 := R.one_le_exp (R.ofQ_mul_nonneg (Q.invSucc_nonneg (8 * j + 7)) (R.lnat_nonneg n))
  have c2 := comb_strip hs (invSucc (8 * j + 7)) _ (d8_nonneg j) (hc_eighth j) n
  have hE := n1_npowN_le s n
  unfold R.rpowNeg at hE c2 ⊢
  have t1 := comb_t1 (S := S) hP0 (R.exp_nonneg (R.ofQ (invSucc (2 * j + 1)) * R.lnat n))
    (zterm_rem_gen (s := s) hh n) (bracket_le hSh n) (n1_nonneg _)
    (comb_strip hs (invSucc (2 * j + 1)) 0 (Q.le_refl 0) (hc_half j) n)
  have t2 := comb_t2 (S := S) hP0 hE (bracket_rem hS hh1 n) (n1_nonneg _) (R.le_trans (R.mul_le_mul_left hP0 (le_e8_inv he1 n)) c2)
  have t3 := comb_t3 (S := S) hP0 (R.le_trans (R.ofQ_le (by decide)) he1) (n1_nonneg h) (gterm_le' j s n) (bracket_diff hS hh1 n)
    (n1_nonneg _) c2
  have Cb := R.le_of_le_of_eqv (R.add_le_add t1 (R.add_le_add t2 t3)) (comb_sum j S _ _)
  refine R.le_of_eqv_of_le (n1_respects (prod_alg _ _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (n1_mul_le _ _) (R.le_trans (n1_add_le _ _) (R.add_le_add
      (n1_mul_le _ _) (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r (n1_mul_le _ _) (n1_nonneg _)))))) Cb))

/-! ### `η'` and the remainder of `η` -/

/-- The derivative-term constant `2(8j+8) Kb + 2 Cd`. -/
def eKd (j S : Nat) : Nat := 2 * (8 * j + 8) * Kb S + 2 * phCd (S + 1)

theorem comb_d {j S n : Nat} {ng nb nE nd P e8 Q1 : R} (hP0 : R.Le (R.ofQ 0) P) (he1 : R.Le (R.ofQ 1) e8)
    (hg : R.Le ng ((R.ofQ (qn (8 * j + 8)) * e8) * (R.ofQ (qn 2) * P)))
    (hb : R.Le nb (R.ofQ (qn (Kb S) * invSucc n))) (hb0 : R.Le (R.ofQ 0) nb) (hE : R.Le nE (R.ofQ (qn 2) * P))
    (hd : R.Le nd (R.ofQ (qn (phCd (S + 1))) * R.ofQ (invSucc n))) (hd0 : R.Le (R.ofQ 0) nd)
    (c2 : R.Le (P * (e8 * R.ofQ (invSucc n))) Q1) : R.Le (ng * nb + nE * nd) (R.ofQ (qn (eKd j S)) * Q1) := by
  have he8 : R.Le (R.ofQ 0) e8 := R.le_trans (R.ofQ_le (by decide)) he1
  have c2' : R.Le (P * R.ofQ (invSucc n)) Q1 := R.le_trans (R.mul_le_mul_left hP0 (le_e8_inv he1 n)) c2
  have a1 : R.Le (ng * nb) (R.ofQ (qn (2 * (8 * j + 8) * Kb S)) * Q1) :=
    R.le_trans (R.mul_le_mul_right_r hg hb0) (R.le_trans (R.mul_le_mul_left (R.mul_nonneg
      (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) he8) (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) hP0)) hb)
      (R.le_of_eqv_of_le (RE.eqv [P, e8] (e1 := .mul (.mul (.mul (.const (qn (8 * j + 8))) (.var 1)) (.mul (.const (qn 2)) (.var 0)))
        (.const (qn (Kb S) * invSucc n)))
        (e2 := .mul (.const (qn (2 * (8 * j + 8) * Kb S))) (.mul (.var 0) (.mul (.var 1) (.const (invSucc n))))) fun v => by
          show Q.Eqv (qn (8 * j + 8) * v 1 * (qn 2 * v 0) * (qn (Kb S) * invSucc n)) (qn (2 * (8 * j + 8) * Kb S) * (v 0 * (v 1 * invSucc n)))
          generalize 8 * j + 8 = c; generalize Kb S = B; generalize invSucc n = I; generalize v 0 = x; generalize v 1 = y; pring)
        (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) c2)))
  have a2 : R.Le (nE * nd) (R.ofQ (qn (2 * phCd (S + 1))) * Q1) :=
    R.le_trans (R.mul_le_mul_right_r hE hd0) (R.le_trans (R.mul_le_mul_left (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) hP0) hd)
      (R.le_of_eqv_of_le (RE.eqv [P] (e1 := .mul (.mul (.const (qn 2)) (.var 0)) (.mul (.const (qn (phCd (S + 1)))) (.const (invSucc n))))
        (e2 := .mul (.const (qn (2 * phCd (S + 1)))) (.mul (.var 0) (.const (invSucc n)))) fun v => by
          show Q.Eqv (qn 2 * v 0 * (qn (phCd (S + 1)) * invSucc n)) (qn (2 * phCd (S + 1)) * (v 0 * invSucc n))
          generalize phCd (S + 1) = B; generalize invSucc n = I; generalize v 0 = x; pring)
        (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) c2')))
  refine R.le_trans (R.add_le_add a1 a2) (R.le_of_eqv ?_)
  exact RE.eqv [Q1] (e1 := .add (.mul (.const (qn (2 * (8 * j + 8) * Kb S))) (.var 0)) (.mul (.const (qn (2 * phCd (S + 1)))) (.var 0)))
    (e2 := .mul (.const (qn (eKd j S))) (.var 0)) fun v => by
      show Q.Eqv (qn (2 * (8 * j + 8) * Kb S) * v 0 + qn (2 * phCd (S + 1)) * v 0) (qn (2 * (8 * j + 8) * Kb S + 2 * phCd (S + 1)) * v 0)
      generalize Kb S = B; generalize phCd (S + 1) = Cc; generalize 8 * j + 8 = c; generalize v 0 = x; pring

/-- `n1 c'ₙ(s) ≤ eKd (n+1)^{−1−δ/2}` on the strip. -/
theorem cD_bound {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) : DBound (cD s) (eKd j S) (2 * j + 1) := by
  intro n
  have hP0 := R.exp_nonneg (-(s.re * R.lnat n))
  have he1 := R.one_le_exp (R.ofQ_mul_nonneg (Q.invSucc_nonneg (8 * j + 7)) (R.lnat_nonneg n))
  have c2 := comb_strip hs (invSucc (8 * j + 7)) _ (d8_nonneg j) (hc_eighth j) n
  have hE := n1_npowN_le s n
  unfold R.rpowNeg at hE c2 ⊢
  exact R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (n1_mul_le _ _) (n1_mul_le _ _))
    (comb_d (S := S) hP0 he1 (gterm_le' j s n) (bracket_le hS n) (n1_nonneg _) hE (bD_le hS n) (n1_nonneg _) c2))

/-- **`η'(s) = Σ c'ₙ(s)`** on `Re s ≥ 1/(j+1)`, `n1 s ≤ S`. -/
def etaD (j S : Nat) (s : C) (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) : C :=
  (dSeq (cD s) (eKd j S) (2 * j + 1) (cD_bound hs hS)).lim

theorem etaD_spec {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (k N : Nat)
    (hN : dμ (eKd j S) (2 * j + 1) k ≤ N) : R.Le (n1 (dsum (cD s) N + -etaD j S s hs hS)) (R.ofQ (invSucc k + invSucc k)) :=
  (dSeq (cD s) (eKd j S) (2 * j + 1) (cD_bound hs hS)).lim_spec k N hN

theorem etaD_eqv {j j' S S' : Nat} {s s' : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (hs' : ZStrip j' s')
    (hS' : R.Le (n1 s') (R.ofQ (qn S'))) (h : Eqv s s') : Eqv (etaD j S s hs hS) (etaD j' S' s' hs' hS') :=
  CauchySeq.lim_eqv _ _ (dsum_respects (fun n => cD_respects h n))

/-- The partial sums' remainder: `≤ eK (n1 h)² Σ_{n ≤ N} (n+1)^{−1−δ/2}`. -/
theorem dsum_rem {j S : Nat} {s h : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (hSh : R.Le (n1 (s + h)) (R.ofQ (qn S)))
    (hh : R.Le (n1 h) (R.ofQ (invSucc (4 * j + 3)))) : ∀ N,
    R.Le (n1 (dsum (cterm (s + h)) N + -dsum (cterm s) N + -(dsum (cD s) N * h)))
      (R.ofQ (qn (eK j S)) * (n1 h * n1 h) * R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1)))) N)
  | 0 => cterm_rem hs hS hSh hh 0
  | N + 1 => by
    refine R.le_of_eqv_of_le (n1_respects (sum_id_alg _ _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add (dsum_rem hs hS hSh hh N) (cterm_rem hs hS hSh hh (N + 1))) (R.le_of_eqv ?_)))
    exact RE.eqv [n1 h * n1 h, R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1)))) N,
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) (N + 1)]
      (e1 := .add (.mul (.mul (.const (qn (eK j S))) (.var 0)) (.var 1)) (.mul (.mul (.const (qn (eK j S))) (.var 0)) (.var 2)))
      (e2 := .mul (.mul (.const (qn (eK j S))) (.var 0)) (.add (.var 1) (.var 2))) fun v => by
        show Q.Eqv (qn (eK j S) * v 0 * v 1 + qn (eK j S) * v 0 * v 2) (qn (eK j S) * v 0 * (v 1 + v 2))
        generalize qn (eK j S) = c; generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring

/-- The remainder constant of `η`: `eK (2j+3)`. -/
def eC (j S : Nat) : Nat := eK j S * (2 * j + 3)

/-- **The remainder of `η`**: `n1 (η(s+h) − η(s) − η'(s) h) ≤ eC (n1 h)²` on the strip, `n1 s, n1 (s+h) ≤ S`,
`n1 h ≤ δ/4`. -/
theorem eta_rem {j S : Nat} {s h : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (hsh : ZStrip j (s + h))
    (hSh : R.Le (n1 (s + h)) (R.ofQ (qn S))) (hh : R.Le (n1 h) (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le (n1 (eta j S (s + h) hsh hSh + -eta j S s hs hS + -(etaD j S s hs hS * h))) (R.ofQ (qn (eC j S)) * (n1 h * n1 h)) := by
  have hh1 : R.Le (n1 h) (R.ofQ (qn 1)) := R.le_trans hh (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (by decide)))
  refine R.le_of_le_add_small (c := 6) fun k => ?_
  generalize hN : dμ (2 * Kb S) j k + dμ (eKd j S) (2 * j + 1) k = N
  have e1 := eta_spec hsh hSh k N (hN ▸ Nat.le_add_right _ _)
  have e2 := eta_spec hs hS k N (hN ▸ Nat.le_add_right _ _)
  have e3 := etaD_spec hs hS k N (hN ▸ Nat.le_add_left _ _)
  have D := R.le_trans (dsum_rem hs hS hSh hh N) (R.mul_le_mul_left (R.ofQ_mul_nonneg (Q.ofNat_nonneg _) (R.sq_nonneg _))
    (rsum_rpow_le' (2 * j + 1) N))
  have t3 := R.le_trans (n1_mul_le_ofQ (R.le_of_eqv_of_le (n1_sub_comm _ _) e3))
    (R.mul_le_mul_left (R.ofQ_le (Q.two_inv_nonneg _)) hh1)
  refine R.le_of_eqv_of_le (n1_respects (rem_split_alg _ _ _ _ _ _ _)) (R.le_trans
    (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add
      (R.le_trans (n1_add_le _ _) (R.add_le_add D (R.le_of_eqv_of_le (n1_sub_comm _ _) e1)))
      (R.le_of_eqv_of_le (n1_neg _) (R.le_of_eqv_of_le (n1_sub_comm _ _) e2))))
      (R.le_of_eqv_of_le (n1_neg _) t3)) ?_))
  have hn := R.sq_nonneg (n1 h)
  generalize n1 h * n1 h = η at hn D ⊢
  exact R.le_of_eqv (RE.eqv [η]
    (e1 := .add (.add (.add (.mul (.mul (.const (qn (eK j S))) (.var 0)) (.const (qn (2 * j + 1 + 2)))) (.const (invSucc k + invSucc k)))
      (.const (invSucc k + invSucc k))) (.mul (.const (invSucc k + invSucc k)) (.const (qn 1))))
    (e2 := .add (.mul (.const (qn (eC j S))) (.var 0)) (.const (qn 6 * invSucc k))) fun v => by
      show Q.Eqv (qn (eK j S) * v 0 * qn (2 * j + 1 + 2) + (invSucc k + invSucc k) + (invSucc k + invSucc k) + (invSucc k + invSucc k) * qn 1)
        (qn (eK j S * (2 * j + 3)) * v 0 + qn 6 * invSucc k)
      generalize eK j S = A; generalize v 0 = x; generalize invSucc k = i; pring)

/-- The domain of `η`: the strip `Re s ≥ 1/(j+1)` and the disk `n1 s ≤ S`. -/
abbrev EDom (j S : Nat) (s : C) : Prop := ZStrip j s ∧ R.Le (n1 s) (R.ofQ (qn S))

/-- **`η = ζ − 1/(s−1)` is differentiable** on `Re s ≥ 1/(j+1)`, `n1 s ≤ S` (a region containing `s = 1`), with
`η' = Σ c'ₙ` and the modulus `ω k = eC (k+1) + 4j + 3`. -/
theorem eta_hasDeriv (j S : Nat) :
    HasDerivOnD (EDom j S) (fun s hs => eta j S s hs.1 hs.2) (fun s hs => etaD j S s hs.1 hs.2)
      (fun k => eC j S * (k + 1) + (4 * j + 3)) := by
  intro k s h hs hsh hsm
  have hn := n1_nonneg h
  have hh : R.Le (n1 h) (R.ofQ (invSucc (4 * j + 3))) := R.le_trans hsm (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _)))
  have hs2 : R.Le (n1 h) (R.ofQ (invSucc (eC j S * (k + 1)))) := R.le_trans hsm (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))
  have hsq : R.Le (n1 h * n1 h) (R.ofQ (invSucc (eC j S * (k + 1))) * n1 h) := R.mul_le_mul_right_r hs2 hn
  refine R.le_trans (eta_rem hs.1 hs.2 hsh.1 hsh.2 hh) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hsq) ?_)
  generalize n1 h = η at hn ⊢
  exact R.le_trans (R.le_of_eqv (RE.eqv [η] (e1 := .mul (.const (qn (eC j S))) (.mul (.const (invSucc (eC j S * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (qn (eC j S) * invSucc (eC j S * (k + 1)))) (.var 0)) fun v => by
      show Q.Eqv (qn (eC j S) * (invSucc (eC j S * (k + 1)) * v 0)) (qn (eC j S) * invSucc (eC j S * (k + 1)) * v 0)
      generalize v 0 = x; generalize qn (eC j S) = c; generalize invSucc (eC j S * (k + 1)) = i; pring))
    (R.mul_le_mul_right_r (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _))) hn)

end C

end TDLean.PureReal
