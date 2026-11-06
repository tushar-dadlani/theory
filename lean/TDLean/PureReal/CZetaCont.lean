/-
  TDLean.PureReal.CZetaCont -- **H40: `ζ` continued to `Re s > 0`, with the pole at `1` explicit, with no axioms at all**
  (the parts of `TDLean.Constructive.CxZetaCont` the RH chain uses).

  * **The head of a power series** (`C.psum_head`): `Σ aₖ wᵏ = a₀ + w · Σ aₖ₊₁ wᵏ`, so
    `n1 (Σ aₖ wᵏ − a₀) ≤ (B C + 2) n1 w` on `n1 w ≤ M` (`C.psum_head_le`).
  * **`φ(w) = (1 − e^{−w})/w = Σ (−1)ᵏ wᵏ/(k+1)!`** (`C.phi`), entire, with `n1 (φ(w) − 1) ≤ (C + 2) n1 w`.
  * With `L = log (n+2) − log (n+1) ∈ [1/(n+2), 1/(n+1)]` (`R.lnat_gap`, `R.lnat_gap_up`), the terms
    `cₙ(s) = (n+1)^{−s} (1 − (n+1) L φ((s−1) L))` (`C.cterm`) have `n1 cₙ(s) ≤ K (n+1)^{−1−Re s}` on `n1 s ≤ S`
    (`C.cterm_le`). No division by `s − 1`: the terms are defined at `s = 1` too.
  * **`η(s) = Σ cₙ(s)`** on `Re s ≥ 1/(j+1)`, `n1 s ≤ S` (`C.eta`), via a generic Dirichlet-type summation (`C.dSeq`),
    and **`ζ(s) = 1/(s−1) + η(s)`** for `s` apart from `1` (`C.zetaC`); `η(1)` is Euler's constant (`C.eulerGamma`).
  * **Agreement** (`C.zeta_eqv_zetaC`): on `Re s ≥ 1 + 1/(j+1)`, `Σ n^{−s} = 1/(s−1) + η(s)`, since
    `w φ(w) = 1 − e^{−w}` (`C.phi_identity`) makes the terms telescope (`C.cterm_identity`).

  Guards: `TDLean/Audit/PureRealWave80.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZeta

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ### Complex identities -/

def head_baseL : CE := (.add (.mul (.var 0) (.ofQ 1)) (.mul (.var 1) (.mul (.ofQ 1) (.var 2))))
def head_baseR : CE := (.add (.mul (.var 0) (.ofQ 1)) (.mul (.var 2) (.mul (.var 1) (.ofQ 1))))

theorem head_base (a0 a1 w : C) : Eqv ((a0 * (ofR (R.ofQ 1))) + (a1 * ((ofR (R.ofQ 1)) * w))) ((a0 * (ofR (R.ofQ 1))) + (w * (a1 * (ofR (R.ofQ 1))))) := by
  have e : Eqv (head_baseL.toC [a0, a1, w]) (head_baseR.toC [a0, a1, w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def psh_stepL : CE := (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.mul (.var 4) (.var 1))))
def psh_stepR : CE := (.add (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.var 3) (.var 4)))))

theorem psh_step (A w T c P : C) : Eqv ((A + (w * T)) + (c * (P * w))) (A + (w * (T + (c * P)))) := by
  have e : Eqv (psh_stepL.toC [A, w, T, c, P]) (psh_stepR.toC [A, w, T, c, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def head_limL : CE := (.add (.var 0) (.neg (.add (.var 1) (.mul (.var 3) (.var 4)))))
def head_limR : CE := (.add (.neg (.add (.add (.var 2) (.mul (.var 3) (.var 5))) (.neg (.var 0)))) (.add (.add (.var 2) (.neg (.var 1))) (.mul (.var 3) (.add (.var 5) (.neg (.var 4))))))

theorem head_lim (F A A2 w G T : C) : Eqv (F + -((A + (w * G)))) (-(((A2 + (w * T)) + -F)) + ((A2 + -A) + (w * (T + -G)))) := by
  have e : Eqv (head_limL.toC [F, A, A2, w, G, T]) (head_limR.toC [F, A, A2, w, G, T]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def add_sub_cancel_leftL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.var 0)))
def add_sub_cancel_leftR : CE := (.var 1)

theorem add_sub_cancel_left (A X : C) : Eqv ((A + X) + -A) X := by
  have e : Eqv (add_sub_cancel_leftL.toC [A, X]) (add_sub_cancel_leftR.toC [A, X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def bracket_algL : CE := (.add (.ofQ 1) (.neg (.mul (.var 0) (.var 1))))
def bracket_algR : CE := (.add (.add (.ofQ 1) (.neg (.var 0))) (.neg (.mul (.var 0) (.add (.var 1) (.neg (.ofQ 1))))))

theorem bracket_alg (X P : C) : Eqv ((ofR (R.ofQ 1)) + -((X * P))) (((ofR (R.ofQ 1)) + -X) + -((X * (P + -(ofR (R.ofQ 1)))))) := by
  have e : Eqv (bracket_algL.toC [X, P]) (bracket_algR.toC [X, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def neg_step_algL : CE := (.mul (.mul (.var 0) (.var 1)) (.neg (.var 2)))
def neg_step_algR : CE := (.mul (.neg (.var 0)) (.mul (.var 1) (.var 2)))

theorem neg_step_alg (A P w : C) : Eqv ((A * P) * -w) (-A * (P * w)) := by
  have e : Eqv (neg_step_algL.toC [A, P, w]) (neg_step_algR.toC [A, P, w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def assoc3L : CE := (.mul (.var 0) (.mul (.var 1) (.var 2)))
def assoc3R : CE := (.mul (.mul (.var 0) (.var 1)) (.var 2))

theorem assoc3 (E A P : C) : Eqv (E * (A * P)) ((E * A) * P) := by
  have e : Eqv (assoc3L.toC [E, A, P]) (assoc3R.toC [E, A, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def neg_mul_algL : CE := (.mul (.neg (.var 0)) (.var 1))
def neg_mul_algR : CE := (.neg (.mul (.var 0) (.var 1)))

theorem neg_mul_alg (a p : C) : Eqv (-a * p) (-((a * p))) := by
  have e : Eqv (neg_mul_algL.toC [a, p]) (neg_mul_algR.toC [a, p]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def neg_add_algL : CE := (.add (.neg (.var 0)) (.neg (.var 1)))
def neg_add_algR : CE := (.neg (.add (.var 0) (.var 1)))

theorem neg_add_alg (S t : C) : Eqv (-S + -t) (-((S + t))) := by
  have e : Eqv (neg_add_algL.toC [S, t]) (neg_add_algR.toC [S, t]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def neg_lim_algL : CE := (.add (.var 0) (.neg (.neg (.var 1))))
def neg_lim_algR : CE := (.add (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.var 3))) (.neg (.add (.var 3) (.neg (.var 1)))))

theorem neg_lim_alg (Fp F Sp S : C) : Eqv (Fp + -(-F)) ((-((Sp + -Fp)) + (Sp + S)) + -((S + -F))) := by
  have e : Eqv (neg_lim_algL.toC [Fp, F, Sp, S]) (neg_lim_algR.toC [Fp, F, Sp, S]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def phi_id_algL : CE := (.add (.ofQ 1) (.neg (.add (.ofQ 1) (.mul (.var 0) (.neg (.var 1))))))
def phi_id_algR : CE := (.mul (.var 0) (.var 1))

theorem phi_id_alg (w P : C) : Eqv ((ofR (R.ofQ 1)) + -(((ofR (R.ofQ 1)) + (w * -P)))) (w * P) := by
  have e : Eqv (phi_id_algL.toC [w, P]) (phi_id_algR.toC [w, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def exp_a_algL : CE := (.add (.neg (.mul (.var 0) (.var 1))) (.var 1))
def exp_a_algR : CE := (.neg (.mul (.add (.var 0) (.neg (.ofQ 1))) (.var 1)))

theorem exp_a_alg (s A : C) : Eqv (-((s * A)) + A) (-(((s + -(ofR (R.ofQ 1))) * A))) := by
  have e : Eqv (exp_a_algL.toC [s, A]) (exp_a_algR.toC [s, A]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def exp_b_algL : CE := (.add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 2) (.var 0))))
def exp_b_algR : CE := (.neg (.mul (.var 0) (.add (.var 1) (.var 2))))

theorem exp_b_alg (u A B : C) : Eqv (-((u * A)) + -((B * u))) (-((u * (A + B)))) := by
  have e : Eqv (exp_b_algL.toC [u, A, B]) (exp_b_algR.toC [u, A, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def term1_algL : CE := (.mul (.var 0) (.add (.ofQ 1) (.neg (.mul (.mul (.var 1) (.var 2)) (.var 3)))))
def term1_algR : CE := (.add (.var 0) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))))

theorem term1_alg (N Cc Lr P : C) : Eqv (N * ((ofR (R.ofQ 1)) + -(((Cc * Lr) * P)))) (N + -(((N * Cc) * (Lr * P)))) := by
  have e : Eqv (term1_algL.toC [N, Cc, Lr, P]) (term1_algR.toC [N, Cc, Lr, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def lphi_algL : CE := (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
def lphi_algR : CE := (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))

theorem lphi_alg (Lr u P Iv : C) : Eqv (((Lr * u) * P) * Iv) ((Lr * P) * (u * Iv)) := by
  have e : Eqv (lphi_algL.toC [Lr, u, P, Iv]) (lphi_algR.toC [Lr, u, P, Iv]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def term2_algL : CE := (.mul (.var 0) (.mul (.add (.ofQ 1) (.neg (.var 1))) (.var 2)))
def term2_algR : CE := (.mul (.add (.var 0) (.neg (.mul (.var 0) (.var 1)))) (.var 2))

theorem term2_alg (U E Iv : C) : Eqv (U * (((ofR (R.ofQ 1)) + -E) * Iv)) ((U + -((U * E))) * Iv) := by
  have e : Eqv (term2_algL.toC [U, E, Iv]) (term2_algR.toC [U, E, Iv]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def sum_step_algL : CE := (.add (.add (.var 0) (.neg (.mul (.add (.var 1) (.neg (.var 2))) (.var 3)))) (.add (.var 4) (.neg (.mul (.add (.var 2) (.neg (.var 5))) (.var 3)))))
def sum_step_algR : CE := (.add (.add (.var 0) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.var 3))))

theorem sum_step_alg (Z O Qn Iv t Qn1 : C) : Eqv ((Z + -(((O + -Qn) * Iv))) + (t + -(((Qn + -Qn1) * Iv)))) ((Z + t) + -(((O + -Qn1) * Iv))) := by
  have e : Eqv (sum_step_algL.toC [Z, O, Qn, Iv, t, Qn1]) (sum_step_algR.toC [Z, O, Qn, Iv, t, Qn1]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def final_algL : CE := (.add (.var 0) (.neg (.add (.var 1) (.var 2))))
def final_algR : CE := (.add (.neg (.add (.var 3) (.neg (.var 0)))) (.add (.add (.add (.var 3) (.neg (.mul (.add (.var 4) (.neg (.var 5))) (.var 1)))) (.neg (.var 2))) (.add (.mul (.add (.var 4) (.neg (.ofQ 1))) (.var 1)) (.neg (.mul (.var 5) (.var 1))))))

theorem final_alg (Ze Iv Et Z O Qn : C) : Eqv (Ze + -((Iv + Et))) (-((Z + -Ze)) + (((Z + -(((O + -Qn) * Iv))) + -Et) + (((O + -(ofR (R.ofQ 1))) * Iv) + -((Qn * Iv))))) := by
  have e : Eqv (final_algL.toC [Ze, Iv, Et, Z, O, Qn]) (final_algR.toC [Ze, Iv, Et, Z, O, Qn]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def neg_add_selfL : CE := (.add (.neg (.var 0)) (.var 0))
def neg_add_selfR : CE := (.ofQ 0)

theorem neg_add_self (S : C) : Eqv (-S + S) (ofR (R.ofQ 0)) := by
  have e : Eqv (neg_add_selfL.toC [S]) (neg_add_selfR.toC [S]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-! ### The head of a power series -/

/-- The shifted coefficients `aₖ₊₁`. -/
def shiftCx (a : Nat → C) (k : Nat) : C := a (k + 1)

theorem tm_succ_le (k : Nat) : Q.Le (tm (qn 1) (k + 1)) (tm (qn 1) k) := by
  show Q.Le (tm (qn 1) k * qn 1 * invSucc k) _
  have h1 : Q.Le (qn 1 * invSucc k) 1 :=
    Q.le_trans (Q.ofNat_mul_invSucc_le (S := 1) (p := k) (m := 0) (Nat.le_add_left 1 k)) (by decide)
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (tm (qn 1) k * qn 1 * invSucc k) (tm (qn 1) k * (qn 1 * invSucc k)) by
    generalize tm (qn 1) k = t; generalize invSucc k = i; pring)) (Q.le_trans (Q.mul_le_mul_left' (tm_nonneg 1 k) h1)
      (Q.le_of_eqv (by generalize tm (qn 1) k = t; pring)))

theorem shift_exp {a : Nat → C} {B : Nat} (hA : ExpCoeffs a B) : ExpCoeffs (shiftCx a) B :=
  fun k => R.le_trans (hA (k + 1)) (R.ofQ_le (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (tm_succ_le k)))

theorem psumN_head (a : Nat → C) (w : C) : ∀ N, Eqv (psumN a w (N + 1)) (a 0 * pow w 0 + w * psumN (shiftCx a) w N)
  | 0 => head_base _ _ _
  | N + 1 => eqv_trans (add_respects (psumN_head a w N) (eqv_refl _)) (psh_step _ _ _ _ _)

/-- **The head**: `Σ aₖ wᵏ = a₀ + w · Σ aₖ₊₁ wᵏ`. -/
theorem psum_head {a : Nat → C} {B : Nat} (hA : ExpCoeffs a B) (w : C) :
    Eqv (psum a B hA w) (a 0 + w * psum (shiftCx a) B (shift_exp hA) w) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 2 + 2 * cxM w) fun k => ?_)
  have e1 := psum_spec hA w k (psumμ B (cxM w) k + 1) (Nat.le_succ _)
  have e2 := psum_spec (shift_exp hA) w k (psumμ B (cxM w) k) (Nat.le_refl _)
  have hd := psumN_head a w (psumμ B (cxM w) k)
  have h0 : R.Le (n1 (a 0 * pow w 0 + -a 0)) (R.ofQ 0) :=
    R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects (mul_one_eqv _) (eqv_refl _)) (sub_self_zero _)))
  have hw := n1_le_cxM w
  generalize psumN a w (psumμ B (cxM w) k + 1) = S at e1 hd
  generalize psumN (shiftCx a) w (psumμ B (cxM w) k) = T at e2 hd
  generalize psum a B hA w = Fv at e1 ⊢
  generalize psum (shiftCx a) B (shift_exp hA) w = G at e2 ⊢
  generalize a 0 * pow w 0 = A2 at hd h0
  generalize cxM w = MW at hw ⊢
  have hS : R.Le (n1 ((A2 + w * T) + -Fv)) (R.ofQ (invSucc k + invSucc k)) :=
    R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm hd) (eqv_refl _))) e1
  have hwT : R.Le (n1 (w * (T + -G))) (R.ofQ (qn MW) * R.ofQ (invSucc k + invSucc k)) :=
    R.le_trans (n1_mul_le_ofQ hw) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) e2)
  refine R.le_of_eqv_of_le (n1_respects (head_lim Fv (a 0) A2 w G T)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) hS) (R.le_trans (n1_add_le _ _) (R.add_le_add h0 hwT)))
      (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.add (.const 0) (.mul (.const (qn MW)) (.const (invSucc k + invSucc k)))))
    (e2 := .add (.const 0) (.const (qn (2 + 2 * MW) * invSucc k))) fun _ => by
      show Q.Eqv (invSucc k + invSucc k + (0 + qn MW * (invSucc k + invSucc k))) (0 + qn (2 + 2 * MW) * invSucc k)
      generalize invSucc k = i; pring

/-- **`n1 (Σ aₖ wᵏ − a₀) ≤ (B C + 2) n1 w`** on `n1 w ≤ M`, `C = Cbd M`. -/
theorem psum_head_le {a : Nat → C} {B : Nat} (hA : ExpCoeffs a B) {M : Nat} {w : C} (hw : R.Le (n1 w) (R.ofQ (qn M))) :
    R.Le (n1 (psum a B hA w + -a 0)) (R.ofQ (qn (B * Cbd M + 2)) * n1 w) :=
  R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (psum_head hA w) (eqv_refl _)) (add_sub_cancel_left _ _)))
    (R.le_trans (n1_mul_le _ _) (R.le_of_eqv_of_le (R.mul_comm _ _) (R.mul_le_mul_right_r (psum_n1 (shift_exp hA) hw) (n1_nonneg w))))

/-! ### `φ(w) = (1 − e^{−w})/w` -/

/-- `(−1)ᵏ`. -/
def alt : Nat → Q
  | 0 => 1
  | k + 1 => -alt k

theorem abs_alt : ∀ k, Q.Eqv (Q.abs (alt k)) 1
  | 0 => by decide
  | k + 1 => Q.eqv_trans' (Q.abs_neg _) (abs_alt k)

/-- The coefficients `(−1)ᵏ/(k+1)!`. -/
def phiCoef (k : Nat) : C := ofR (R.ofQ (alt k * tm (qn 1) (k + 1)))

theorem abs_alt_tm (k j : Nat) : Q.Eqv (Q.abs (alt k * tm (qn 1) j)) (tm (qn 1) j) :=
  Q.eqv_trans' (Q.abs_mul _ _) (Q.eqv_trans' (Q.mul_respects (abs_alt k) (Q.abs_of_nonneg (tm_nonneg 1 _)))
    (by generalize tm (qn 1) j = t; pring))

theorem phi_exp : ExpCoeffs phiCoef 1 := fun k =>
  R.le_of_eqv_of_le (n1_ofR _) (R.abs_ofQ_le (Q.le_of_eqv_of_le (Q.eqv_symm' (abs_alt_tm k (k + 1)))
    (Q.le_trans (tm_succ_le k) (Q.le_of_eqv (by generalize tm (qn 1) k = t; pring)))))

/-- **`φ(w) = Σ (−1)ᵏ wᵏ/(k+1)!`**. -/
def phi (w : C) : C := psum phiCoef 1 phi_exp w

theorem phi_respects {w w' : C} (h : Eqv w w') : Eqv (phi w) (phi w') := psum_respects _ h

/-- **`n1 (φ(w) − 1) ≤ (C + 2) n1 w`** on `n1 w ≤ M`. -/
theorem phi_sub_one_le {M : Nat} {w : C} (hw : R.Le (n1 w) (R.ofQ (qn M))) :
    R.Le (n1 (phi w + -ofR (R.ofQ 1))) (R.ofQ (qn (Cbd M + 2)) * n1 w) := by
  have h := psum_head_le phi_exp hw
  have e0 : Eqv (ofR (R.ofQ 1)) (phiCoef 0) := ofR_respects (R.ofQ_eqv (show Q.Eqv 1 (1 * (1 * qn 1 * invSucc 0)) by decide))
  exact R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects e0)))
    (R.le_of_le_of_eqv h (R.mul_respects (R.ofQ_eqv (show Q.Eqv (qn (1 * Cbd M + 2)) (qn (Cbd M + 2)) by
      generalize Cbd M = c; pring)) (R.eqv_refl _)))

/-! ### `L = log (n+2) − log (n+1)` -/

end C

/-- **`log (n+2) − log (n+1) ≤ 1/(n+1)`**, from `1 + L ≤ e^L = (n+2)/(n+1)`. -/
theorem R.lnat_gap_up (n : Nat) : R.Le (R.lnat (n + 1) + -R.lnat n) (R.ofQ (invSucc n)) := by
  have hL0 := R.sub_nonneg (R.lnat_le (Nat.le_succ n))
  have h := R.le_of_le_of_eqv (R.one_add_le_exp hL0) (R.eqv_trans (R.exp_add _ _)
    (R.eqv_trans (R.mul_respects (R.exp_lnat (n + 1)) (R.exp_neg_lnat n)) (R.ofQ_mulE _ _)))
  generalize R.lnat (n + 1) + -R.lnat n = L at h ⊢
  exact R.le_of_eqv_of_le (RE.eqv [L] (e1 := .var 0) (e2 := .add (.add (.const 1) (.var 0)) (.neg (.const 1))) fun v => by
      show Q.Eqv (v 0) (1 + v 0 + -1)
      generalize v 0 = u; pring)
    (R.le_of_le_of_eqv (R.add_le_add h (R.le_refl _)) (RE.eqv [] (e1 := .add (.const (qn (n + 1 + 1) * invSucc n)) (.neg (.const 1)))
      (e2 := .const (invSucc n)) fun _ => by
        show Q.Eqv (qn (n + 1 + 1) * invSucc n + -1) (invSucc n)
        pring))

namespace C

/-- `L(n) = log (n+2) − log (n+1)`. -/
def lgap (n : Nat) : R := R.lnat (n + 1) + -R.lnat n

/-- `X(n) = (n+1) L(n) ∈ [(n+1)/(n+2), 1]`. -/
def xgap (n : Nat) : R := R.ofQ (qn (n + 1)) * lgap n

theorem lgap_nonneg (n : Nat) : R.Le (R.ofQ 0) (lgap n) := R.sub_nonneg (R.lnat_le (Nat.le_succ n))

theorem xgap_le_one (n : Nat) : R.Le (xgap n) (R.ofQ 1) :=
  R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.lnat_gap_up n)) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _)
    (R.ofQ_eqv (show Q.Eqv (qn (n + 1) * invSucc n) 1 by pring))))

theorem xgap_nonneg (n : Nat) : R.Le (R.ofQ 0) (xgap n) := R.ofQ_mul_nonneg (Q.ofNat_nonneg _) (lgap_nonneg n)

/-- `|1 − X(n)| ≤ 1/(n+1)`. -/
theorem one_sub_xgap_le (n : Nat) : R.Le (R.abs (R.ofQ 1 + -xgap n)) (R.ofQ (invSucc n)) := by
  have hX : R.Le (R.ofQ (qn (n + 1) * invSucc (n + 1))) (xgap n) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.lnat_gap n))
  refine R.le_of_eqv_of_le (R.abs_of_nonneg' (R.sub_nonneg (xgap_le_one n))) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hX))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const (qn (n + 1) * invSucc (n + 1)))))
      (e2 := .const (invSucc (n + 1))) fun _ => by
        show Q.Eqv (1 + -(qn (n + 1) * invSucc (n + 1))) (invSucc (n + 1))
        pring)) (R.ofQ_le (Q.invSucc_anti (Nat.le_succ n)))))

/-! ### The terms `cₙ(s)` -/

/-- `L(n) u`. -/
def wgapU (u : C) (n : Nat) : C := ofR (lgap n) * u

/-- `w(s, n) = L(n) (s − 1)`. -/
def wgap (s : C) (n : Nat) : C := wgapU (s + -ofR (R.ofQ 1)) n

/-- The bracket `1 − X(n) φ(w(s, n))`. -/
def bracket (s : C) (n : Nat) : C := ofR (R.ofQ 1) + -(ofR (xgap n) * phi (wgap s n))

/-- **The term** `cₙ(s) = (n+1)^{−s} (1 − (n+1) L φ((s−1) L))`. -/
def cterm (s : C) (n : Nat) : C := npowN s n * bracket s n

theorem cterm_respects {s s' : C} (h : Eqv s s') (n : Nat) : Eqv (cterm s n) (cterm s' n) :=
  mul_respects (npowN_respects h n) (add_respects (eqv_refl _) (neg_respects (mul_respects
    (eqv_refl _) (phi_respects (mul_respects (eqv_refl _) (add_respects h (eqv_refl _)))))))

theorem n1_sub_one_le {S : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) : R.Le (n1 (s + -ofR (R.ofQ 1))) (R.ofQ (qn (S + 1))) :=
  R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hS (R.le_of_eqv_of_le (n1_neg _) n1_one_le))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn S + qn 1) (qn (S + 1)) by pring)))))

theorem wgap_le {S : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) (n : Nat) :
    R.Le (n1 (wgap s n)) (R.ofQ (qn (S + 1)) * R.ofQ (invSucc n)) :=
  R.le_trans (n1_ofR_mul_le (n1_sub_one_le hS)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_of_eqv_of_le (R.abs_of_nonneg' (lgap_nonneg n)) (R.lnat_gap_up n)))

theorem wgap_le' {S : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) (n : Nat) : R.Le (n1 (wgap s n)) (R.ofQ (qn (S + 1))) :=
  R.le_trans (wgap_le hS n) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.invSucc_le_one n)))
    (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (qn (S + 1) * 1) (qn (S + 1)) by pring)))))

/-- The bracket constant `1 + (C + 2)(S+1)`, `C = Cbd (S+1)`. -/
def Kb (S : Nat) : Nat := 1 + (Cbd (S + 1) + 2) * (S + 1)

theorem one_sub_ofR (x : R) : Eqv (ofR (R.ofQ 1) + -ofR x) (ofR (R.ofQ 1 + -x)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => show Q.Eqv (0 + -0) 0 by decide⟩

/-- **`n1 (1 − X φ(w)) ≤ (1 + (C+2)(S+1))/(n+1)`.** -/
theorem bracket_le {S : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S))) (n : Nat) :
    R.Le (n1 (bracket s n)) (R.ofQ (qn (Kb S) * invSucc n)) := by
  have hX : R.Le (n1 (ofR (xgap n))) (R.ofQ 1) :=
    R.le_of_eqv_of_le (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (xgap_nonneg n))) (xgap_le_one n)
  have hP := R.le_trans (phi_sub_one_le (wgap_le' hS n)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (wgap_le hS n))
  have h2 : R.Le (n1 (ofR (xgap n) * (phi (wgap s n) + -ofR (R.ofQ 1))))
      (R.ofQ (qn (Cbd (S + 1) + 2)) * (R.ofQ (qn (S + 1)) * R.ofQ (invSucc n))) :=
    R.le_trans (n1_mul_le_ofQ hX) (R.le_of_eqv_of_le (RE.eqv [n1 (phi (wgap s n) + -ofR (R.ofQ 1))]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
        show Q.Eqv (1 * v 0) (v 0)
        generalize v 0 = u; pring) hP)
  have h1 : R.Le (n1 (ofR (R.ofQ 1) + -ofR (xgap n))) (R.ofQ (invSucc n)) :=
    R.le_of_eqv_of_le (R.eqv_trans (n1_respects (one_sub_ofR _)) (n1_ofR _)) (one_sub_xgap_le n)
  refine R.le_of_eqv_of_le (n1_respects (bracket_alg _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add h1 (R.le_of_eqv_of_le (n1_neg _) h2)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc n)) (.mul (.const (qn (Cbd (S + 1) + 2))) (.mul (.const (qn (S + 1))) (.const (invSucc n)))))
    (e2 := .const (qn (Kb S) * invSucc n)) fun _ => by
      show Q.Eqv (invSucc n + qn (Cbd (S + 1) + 2) * (qn (S + 1) * invSucc n)) (qn (1 + (Cbd (S + 1) + 2) * (S + 1)) * invSucc n)
      generalize Cbd (S + 1) = c; generalize invSucc n = i; pring

/-- `(n+1)^{−σ} / (n+1) = (n+1)^{−1−σ}`. -/
theorem rpow_div_succ (σ : R) (n : Nat) : R.Eqv (R.rpowNeg σ n * R.ofQ (invSucc n)) (R.rpowNeg (R.ofQ 1 + σ) n) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_neg_lnat n)))
    (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [σ, R.lnat n]
      (e1 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.var 1))) (e2 := .neg (.mul (.add (.const 1) (.var 0)) (.var 1))) fun v => by
        show Q.Eqv (-(v 0 * v 1) + -v 1) (-((1 + v 0) * v 1))
        generalize v 0 = a; generalize v 1 = b; pring)))

/-- The strip witness `1/(j+1) ≤ Re s`. -/
abbrev ZStrip (j : Nat) (s : C) : Prop := R.Le (R.ofQ (invSucc j)) s.re

/-- **`n1 cₙ(s) ≤ 2(1 + (C+2)(S+1)) (n+1)^{−1−δ}`** on `Re s ≥ δ = 1/(j+1)`, `n1 s ≤ S`. -/
theorem cterm_le {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (n : Nat) :
    R.Le (n1 (cterm s n)) (R.ofQ (qn (2 * Kb S)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) := by
  have hn := R.ofQ_mul_nonneg (Q.ofNat_nonneg 2) (R.rpow_nonneg s.re n)
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r (n1_npowN_le s n) (n1_nonneg _))
    (R.le_trans (R.mul_le_mul_left hn (bracket_le hS n)) ?_))
  have ha := R.rpow_anti (R.add_le_add (R.le_refl (R.ofQ 1)) hs) n
  have e := rpow_div_succ s.re n
  generalize R.rpowNeg s.re n = P at e ⊢
  generalize R.rpowNeg (R.ofQ 1 + s.re) n = P1 at e ha
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [P] (e1 := .mul (.mul (.const (qn 2)) (.var 0)) (.const (qn (Kb S) * invSucc n)))
    (e2 := .mul (.const (qn (2 * Kb S))) (.mul (.var 0) (.const (invSucc n)))) fun v => by
      show Q.Eqv (qn 2 * v 0 * (qn (Kb S) * invSucc n)) (qn (2 * Kb S) * (v 0 * invSucc n))
      generalize v 0 = u; generalize Kb S = b; generalize invSucc n = i; pring)
    (R.mul_respects (R.eqv_refl _) e))) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) ha)

/-! ### Generic Dirichlet-type summation -/

/-- `Σ_{n ≤ N} f n`. -/
def dsum (f : Nat → C) : Nat → C
  | 0 => f 0
  | N + 1 => dsum f N + f (N + 1)

theorem dsum_respects {f g : Nat → C} (h : ∀ n, Eqv (f n) (g n)) : ∀ N, Eqv (dsum f N) (dsum g N)
  | 0 => h 0
  | N + 1 => add_respects (dsum_respects h N) (h _)

/-- Terms bounded by `K (n+1)^{−1−δ}`, `δ = 1/(j+1)`. -/
abbrev DBound (f : Nat → C) (K j : Nat) : Prop :=
  ∀ n, R.Le (n1 (f n)) (R.ofQ (qn K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n)

theorem dtail {f : Nat → C} {K j : Nat} (hf : DBound f K j) (N : Nat) : ∀ d,
    R.Le (n1 (dsum f (N + d) + -dsum f N))
      (R.ofQ (qn (K * (j + 1))) * (R.rpowNeg (R.ofQ (invSucc j)) N + -R.rpowNeg (R.ofQ (invSucc j)) (N + d)))
  | 0 => by
    have e : Eqv (subselfL.toC [dsum f N]) ((CE.ofQ 0).toC [dsum f N]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact R.le_of_eqv_of_le (n1_zero_eqv e) (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ (invSucc j)) N] (e1 := .const 0)
      (e2 := .mul (.const (qn (K * (j + 1)))) (.add (.var 0) (.neg (.var 0)))) fun v => by
        show Q.Eqv 0 (qn (K * (j + 1)) * (v 0 + -v 0))
        generalize v 0 = u; generalize qn (K * (j + 1)) = c; pring))
  | d + 1 => by
    refine R.le_of_eqv_of_le (n1_respects (psum_step_eqv _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add (dtail hf N d) (R.le_trans (hf (N + d + 1))
        (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_tele' j (N + d))))) (R.le_of_eqv ?_)))
    exact RE.eqv [R.rpowNeg (R.ofQ (invSucc j)) N, R.rpowNeg (R.ofQ (invSucc j)) (N + d), R.rpowNeg (R.ofQ (invSucc j)) (N + d + 1)]
      (e1 := .add (.mul (.const (qn (K * (j + 1)))) (.add (.var 0) (.neg (.var 1))))
        (.mul (.const (qn K)) (.mul (.const (qn (j + 1))) (.add (.var 1) (.neg (.var 2))))))
      (e2 := .mul (.const (qn (K * (j + 1)))) (.add (.var 0) (.neg (.var 2)))) fun v => by
        show Q.Eqv (qn (K * (j + 1)) * (v 0 + -v 1) + qn K * (qn (j + 1) * (v 1 + -v 2))) (qn (K * (j + 1)) * (v 0 + -v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring

theorem dclose {f : Nat → C} {K j : Nat} (hf : DBound f K j) {N L : Nat} (hNL : N ≤ L) :
    R.Le (n1 (dsum f L + -dsum f N)) (R.ofQ (qn (K * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) N) := by
  obtain ⟨d, rfl⟩ := le_split hNL
  refine R.le_trans (dtail hf N d) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) ?_)
  have hb := R.rpow_nonneg (R.ofQ (invSucc j)) (N + d)
  generalize R.rpowNeg (R.ofQ (invSucc j)) N = a
  generalize R.rpowNeg (R.ofQ (invSucc j)) (N + d) = b at hb
  exact R.le_of_sub_nonneg (R.le_of_le_of_eqv hb (RE.eqv [a, b] (e1 := .var 1)
    (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by
      show Q.Eqv (v 1) (v 0 + -(v 0 + -v 1))
      generalize v 0 = x; generalize v 1 = y; pring))

/-- The modulus `(K(j+1)(k+1) + 1)^{j+1}`. -/
def dμ (K j k : Nat) : Nat := (K * (j + 1) * (k + 1) + 1) ^ (j + 1)

theorem derr {K j k N : Nat} (hN : dμ K j k ≤ N) :
    R.Le (R.ofQ (qn (K * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) N) (R.ofQ (invSucc k)) :=
  R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_small j (K * (j + 1) * (k + 1)) N (Nat.le_succ_of_le hN)))
    (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _))))

/-- **Generic Dirichlet-type sums**: terms `≤ K (n+1)^{−1−δ}` give a Cauchy sequence. -/
def dSeq (f : Nat → C) (K j : Nat) (hf : DBound f K j) : CauchySeq where
  zs := dsum f
  μ := dμ K j
  cauchy k a b ha hb := by
    cases Nat.decLe b a with
    | isTrue h => exact R.le_trans (dclose hf h) (derr hb)
    | isFalse h => exact R.le_of_eqv_of_le (n1_sub_comm _ _) (R.le_trans (dclose hf (Nat.le_of_lt (Nat.lt_of_not_le h))) (derr ha))

/-! ### `w φ(w) = 1 − e^{−w}` -/

theorem ofR_neg_q (q : Q) : Eqv (ofR (R.ofQ (-q))) (-ofR (R.ofQ q)) :=
  ⟨RE.eqv [] (e1 := .const (-q)) (e2 := .neg (.const q)) fun _ => Q.eqv_refl' _,
    RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => show Q.Eqv 0 (-0) by decide⟩

theorem ofR_mul_q (p q : Q) : Eqv (ofR (R.ofQ p) * ofR (R.ofQ q)) (ofR (R.ofQ (p * q))) :=
  eqv_trans (ofR_mul _ _) (ofR_respects (R.ofQ_mulE p q))

theorem ofR_mul_real (x y : R) : Eqv (ofR (x * y)) (ofR x * ofR y) := eqv_symm (ofR_mul x y)

/-- The coefficients `(−1)ᵏ/k!` of `e^{−w}`. -/
def ecoefNeg (k : Nat) : C := ofR (R.ofQ (alt k * tm (qn 1) k))

theorem ecoefNeg_exp : ExpCoeffs ecoefNeg 1 := fun k =>
  R.le_of_eqv_of_le (n1_ofR _) (R.abs_ofQ_le (Q.le_of_eqv (Q.eqv_trans' (abs_alt_tm k k)
    (by generalize tm (qn 1) k = t; pring))))

/-- `(−w)ⁿ = (−1)ⁿ wⁿ`. -/
theorem pow_neg (w : C) : ∀ n, Eqv (pow (-w) n) (ofR (R.ofQ (alt n)) * pow w n)
  | 0 => eqv_symm (mul_one_eqv _)
  | n + 1 => eqv_trans (mul_respects (pow_neg w n) (eqv_refl _)) (eqv_trans (neg_step_alg _ _ _)
      (mul_respects (eqv_symm (ofR_neg_q (alt n))) (eqv_refl _)))

/-- **`e^{−w} = Σ (−1)ᵏ wᵏ/k!`.** -/
theorem exp_neg_series (w : C) : Eqv (cexp (-w)) (psum ecoefNeg 1 ecoefNeg_exp w) :=
  eqv_trans (exp_eqv_expS (-w)) (CauchySeq.lim_eqv _ _ (psumN_terms (fun n =>
    eqv_trans (mul_respects (eqv_refl _) (pow_neg w n)) (eqv_trans (assoc3 _ _ _)
      (mul_respects (eqv_trans (ofR_mul_q _ _) (ofR_respects (R.ofQ_eqv
        (show Q.Eqv (tm (qn 1) n * alt n) (alt n * tm (qn 1) n) by generalize tm (qn 1) n = t; generalize alt n = a; pring))))
        (eqv_refl _))))))

theorem neg_exp {a : Nat → C} {B : Nat} (hA : ExpCoeffs a B) : ExpCoeffs (fun k => -a k) B :=
  fun k => R.le_of_eqv_of_le (n1_neg _) (hA k)

theorem psumN_neg (a : Nat → C) (w : C) : ∀ N, Eqv (psumN (fun k => -a k) w N) (-psumN a w N)
  | 0 => neg_mul_alg _ _
  | N + 1 => eqv_trans (add_respects (psumN_neg a w N) (neg_mul_alg _ _)) (neg_add_alg _ _)

/-- **`Σ (−aₖ) wᵏ = −Σ aₖ wᵏ`.** -/
theorem psum_neg_coef {a : Nat → C} {B : Nat} (hA : ExpCoeffs a B) (w : C) :
    Eqv (psum (fun k => -a k) B (neg_exp hA) w) (-psum a B hA w) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 4) fun k => ?_)
  have e1 := psum_spec (neg_exp hA) w k _ (Nat.le_refl _)
  have e2 := psum_spec hA w k _ (Nat.le_refl _)
  have hn := psumN_neg a w (psumμ B (cxM w) k)
  generalize psumN (fun k => -a k) w (psumμ B (cxM w) k) = S' at e1 hn
  generalize psumN a w (psumμ B (cxM w) k) = S at e2 hn
  generalize psum (fun k => -a k) B (neg_exp hA) w = F' at e1 ⊢
  generalize psum a B hA w = F at e2 ⊢
  have h0 : R.Le (n1 (S' + S)) (R.ofQ 0) := R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects hn (eqv_refl _)) (neg_add_self S)))
  refine R.le_of_eqv_of_le (n1_respects (neg_lim_alg _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) e1) h0))
      (R.le_of_eqv_of_le (n1_neg _) e2)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc k + invSucc k)) (.const 0)) (.const (invSucc k + invSucc k)))
    (e2 := .add (.const 0) (.const (qn 4 * invSucc k))) fun _ => by
      show Q.Eqv (invSucc k + invSucc k + 0 + (invSucc k + invSucc k)) (0 + qn 4 * invSucc k)
      generalize invSucc k = i; pring

theorem shift_ecoefNeg (k : Nat) : Eqv (shiftCx ecoefNeg k) (-phiCoef k) :=
  eqv_trans (ofR_respects (R.ofQ_eqv (show Q.Eqv (-alt k * tm (qn 1) (k + 1)) (-(alt k * tm (qn 1) (k + 1))) by
    generalize alt k = a; generalize tm (qn 1) (k + 1) = t; pring))) (ofR_neg_q _)

/-- **`w φ(w) = 1 − e^{−w}`.** -/
theorem phi_identity (w : C) : Eqv (w * phi w) (ofR (R.ofQ 1) + -cexp (-w)) := by
  have h1 := eqv_trans (exp_neg_series w) (psum_head ecoefNeg_exp w)
  have h2 : Eqv (psum (shiftCx ecoefNeg) 1 (shift_exp ecoefNeg_exp) w) (-phi w) :=
    eqv_trans (psum_coeff _ (neg_exp phi_exp) shift_ecoefNeg w) (psum_neg_coef phi_exp w)
  have h0 : Eqv (ecoefNeg 0) (ofR (R.ofQ 1)) := ofR_respects (R.ofQ_eqv (show Q.Eqv (1 * 1) 1 by decide))
  exact eqv_symm (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans h1
    (add_respects h0 (mul_respects (eqv_refl _) h2))))) (phi_id_alg _ _))

/-! ### The terms telescope -/

/-- `(n+1)^{−s} (n+1) = (n+1)^{1−s}`. -/
theorem npowN_mul_succ (s : C) (n : Nat) : Eqv (npowN s n * ofR (R.ofQ (qn (n + 1)))) (npowN (s + -ofR (R.ofQ 1)) n) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (ofR_respects (R.eqv_symm (R.exp_lnat n))) (eqv_symm (cexp_ofR _))))
    (eqv_trans (eqv_symm (cexp_add _ _)) (cexp_respects (exp_a_alg _ _)))

theorem lnat_succ_eqv (n : Nat) : Eqv (ofR (R.lnat n) + ofR (lgap n)) (ofR (R.lnat (n + 1))) :=
  eqv_trans (eqv_symm (ofR_add _ _)) (ofR_respects (RE.eqv [R.lnat n, R.lnat (n + 1)]
    (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by
      show Q.Eqv (v 0 + (v 1 + -v 0)) (v 1)
      generalize v 0 = a; generalize v 1 = b; pring))

/-- `(n+1)^{1−s} e^{−L(s−1)} = (n+2)^{1−s}`. -/
theorem npowN_step (u : C) (n : Nat) : Eqv (npowN u n * cexp (-wgapU u n)) (npowN u (n + 1)) :=
  eqv_trans (eqv_symm (cexp_add _ _)) (cexp_respects (eqv_trans (exp_b_alg _ _ _)
    (neg_respects (mul_respects (eqv_refl u) (lnat_succ_eqv n)))))

/-! ### `η`, the continuation, and Euler's constant -/

/-- **`η(s) = Σ cₙ(s) = ζ(s) − 1/(s−1)`** on `Re s ≥ 1/(j+1)`, `n1 s ≤ S` -- including `s = 1`. -/
def eta (j S : Nat) (s : C) (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) : C :=
  (dSeq (cterm s) (2 * Kb S) j (cterm_le hs hS)).lim

theorem eta_spec {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (k N : Nat) (hN : dμ (2 * Kb S) j k ≤ N) :
    R.Le (n1 (dsum (cterm s) N + -eta j S s hs hS)) (R.ofQ (invSucc k + invSucc k)) :=
  (dSeq (cterm s) (2 * Kb S) j (cterm_le hs hS)).lim_spec k N hN

/-- **`η` respects equality, and does not depend on the witnesses or on `j`, `S`.** -/
theorem eta_eqv {j j' S S' : Nat} {s s' : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (hs' : ZStrip j' s')
    (hS' : R.Le (n1 s') (R.ofQ (qn S'))) (h : Eqv s s') : Eqv (eta j S s hs hS) (eta j' S' s' hs' hS') :=
  CauchySeq.lim_eqv _ _ (dsum_respects (fun n => cterm_respects h n))

/-- **`ζ(s) = 1/(s−1) + η(s)`**, continued to `Re s > 0`, `s` apart from `1`. -/
def zetaC (j S : Nat) (s : C) (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (a : Apart s (ofR (R.ofQ 1))) : C :=
  invA (s + -ofR (R.ofQ 1)) a + eta j S s hs hS

theorem one_strip : ZStrip 0 (ofR (R.ofQ 1)) := R.ofQ_le (show Q.Le (invSucc 0) 1 by decide)

/-- **Euler's constant** `γ = η(1) = Σ (1/(n+1) − log ((n+2)/(n+1)))`. -/
def eulerGamma : C := eta 0 1 (ofR (R.ofQ 1)) one_strip n1_one_le

/-! ### Agreement with `ζ` on `Re s > 1` -/

/-- **`cₙ(s) = (n+1)^{−s} − ((n+1)^{1−s} − (n+2)^{1−s})/(s−1)`**, for `s` apart from `1`. -/
theorem cterm_identity (s : C) (a : Apart s (ofR (R.ofQ 1))) (n : Nat) :
    Eqv (cterm s n) (npowN s n + -((npowN (s + -ofR (R.ofQ 1)) n + -npowN (s + -ofR (R.ofQ 1)) (n + 1)) *
      invA (s + -ofR (R.ofQ 1)) a)) := by
  have hX : Eqv (ofR (xgap n)) (ofR (R.ofQ (qn (n + 1))) * ofR (lgap n)) := ofR_mul_real _ _
  have hLP : Eqv (ofR (lgap n) * phi (wgap s n)) ((ofR (R.ofQ 1) + -cexp (-wgap s n)) * invA (s + -ofR (R.ofQ 1)) a) :=
    eqv_trans (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (mul_invA _ a)) (mul_one_eqv _)))
      (eqv_trans (eqv_symm (lphi_alg _ _ _ _)) (mul_respects (phi_identity _) (eqv_refl _)))
  have h1 : Eqv (cterm s n) (npowN s n + -((npowN s n * ofR (R.ofQ (qn (n + 1)))) * (ofR (lgap n) * phi (wgap s n)))) :=
    eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects (mul_respects hX (eqv_refl _)))))
      (term1_alg _ _ _ _)
  have h3 := eqv_trans (term2_alg (npowN (s + -ofR (R.ofQ 1)) n) (cexp (-wgap s n)) (invA (s + -ofR (R.ofQ 1)) a))
    (mul_respects (add_respects (eqv_refl _) (neg_respects (npowN_step _ n))) (eqv_refl _))
  exact eqv_trans h1 (add_respects (eqv_refl _) (neg_respects (eqv_trans (mul_respects (npowN_mul_succ s n) hLP) h3)))

/-- **The partial sums**: `Σ_{n ≤ N} cₙ(s) = Z_N(s) − (1 − (N+2)^{1−s})/(s−1)`. -/
theorem dsum_cterm (s : C) (a : Apart s (ofR (R.ofQ 1))) : ∀ N,
    Eqv (dsum (cterm s) N) (zsum s N + -((npowN (s + -ofR (R.ofQ 1)) 0 + -npowN (s + -ofR (R.ofQ 1)) (N + 1)) *
      invA (s + -ofR (R.ofQ 1)) a))
  | 0 => cterm_identity s a 0
  | N + 1 => eqv_trans (add_respects (dsum_cterm s a N) (cterm_identity s a (N + 1))) (sum_step_alg _ _ _ _ _ _)

/-- `1 + 1/(j+1) ≤ Re s` gives `Re (s − 1) ≥ 1/(j+1)`. -/
theorem half_re {j : Nat} {s : C} (hs : ZHalf j s) : R.Le (R.ofQ (invSucc j)) (s + -ofR (R.ofQ 1)).re :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc j)) (e2 := .add (.add (.const 1) (.const (invSucc j))) (.neg (.const 1))) fun _ => by
      show Q.Eqv (invSucc j) (1 + invSucc j + -1)
      generalize invSucc j = i; pring)
    (R.add_le_add hs (R.le_refl _))

/-- On `Re s ≥ 1 + 1/(j+1)`, `s` is apart from `1`, with the rate `1/(j+1)`. -/
def apart_of_half {j : Nat} {s : C} (hs : ZHalf j s) : Apart s (ofR (R.ofQ 1)) :=
  ⟨j, R.le_trans (half_re hs) (R.le_trans (R.le_abs_self' _) (re_le_n1 _))⟩

/-- `1 + 1/(j+1) ≤ Re s` gives `1/(j+1) ≤ Re s`. -/
theorem strip_of_half {j : Nat} {s : C} (hs : ZHalf j s) : ZStrip j s :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc j)) (e2 := .add (.const 0) (.const (invSucc j))) fun _ => by
      show Q.Eqv (invSucc j) (0 + invSucc j)
      generalize invSucc j = i; pring)
    (R.add_le_add (R.ofQ_le (by decide)) (R.le_refl _))) hs

/-- **The continuation agrees with the series**: on `Re s ≥ 1 + 1/(j+1)`, `Σ n^{−s} = 1/(s−1) + η(s)`. -/
theorem zeta_eqv_zetaC {j j' S : Nat} {s : C} (hs : ZHalf j s) (hs' : ZStrip j' s) (hS : R.Le (n1 s) (R.ofQ (qn S)))
    (a : Apart s (ofR (R.ofQ 1))) : Eqv (zeta j s hs) (zetaC j' S s hs' hS a) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 4 + 2 * cxM (invA (s + -ofR (R.ofQ 1)) a)) fun k => ?_)
  generalize hN : zμ j k + dμ (2 * Kb S) j' k + (k + 1) ^ (j + 1) = N
  have e1 := zeta_spec hs k N (hN ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have e2 := eta_spec hs' hS k N (hN ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hd := dsum_cterm s a N
  have hp : (k + 1) ^ (j + 1) ≤ N + 1 + 1 := hN ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
  have hQ : R.Le (n1 (npowN (s + -ofR (R.ofQ 1)) (N + 1))) (R.ofQ (qn 2) * R.ofQ (invSucc k)) :=
    R.le_trans (n1_npowN_le _ (N + 1)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans
      (R.rpow_anti (half_re hs) (N + 1)) (R.rpow_small j k (N + 1) hp)))
  have hO := npowN_zero (s + -ofR (R.ofQ 1))
  have hI := n1_le_cxM (invA (s + -ofR (R.ofQ 1)) a)
  unfold zetaC
  generalize invA (s + -ofR (R.ofQ 1)) a = I at hd hI ⊢
  generalize cxM I = MI at hI ⊢
  generalize zsum s N = Z at e1 hd
  generalize dsum (cterm s) N = D at e2 hd
  generalize zeta j s hs = Ze at e1 ⊢
  generalize eta j' S s hs' hS = Et at e2 ⊢
  generalize npowN (s + -ofR (R.ofQ 1)) (N + 1) = Qn at hd hQ
  generalize npowN (s + -ofR (R.ofQ 1)) 0 = O at hd hO
  have h3 : R.Le (n1 ((O + -ofR (R.ofQ 1)) * I)) (R.ofQ 0) := R.le_of_eqv (n1_zero_eqv
    (eqv_trans (mul_respects (eqv_trans (add_respects hO (eqv_refl _)) (sub_self_zero _)) (eqv_refl _)) (zero_mul_eqv _)))
  have h4 : R.Le (n1 (-(Qn * I))) ((R.ofQ (qn 2) * R.ofQ (invSucc k)) * R.ofQ (qn MI)) :=
    R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r hQ (n1_nonneg _))
      (R.mul_le_mul_left (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.invSucc_nonneg _))) hI)))
  refine R.le_of_eqv_of_le (n1_respects (final_alg Ze I Et Z O Qn)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) e1) (R.le_trans (n1_add_le _ _) (R.add_le_add
      (R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm hd) (eqv_refl _))) e2) (R.le_trans (n1_add_le _ _)
        (R.add_le_add h3 h4))))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.add (.const (invSucc k + invSucc k))
    (.add (.const 0) (.mul (.mul (.const (qn 2)) (.const (invSucc k))) (.const (qn MI))))))
    (e2 := .add (.const 0) (.const (qn (4 + 2 * MI) * invSucc k))) fun _ => by
      show Q.Eqv (invSucc k + invSucc k + (invSucc k + invSucc k + (0 + qn 2 * invSucc k * qn MI))) (0 + qn (4 + 2 * MI) * invSucc k)
      generalize invSucc k = i; pring

end C

end TDLean.PureReal
