/-
  TDLean.PureReal.EMBound -- **F5: the size of the Euler–Maclaurin term, with no axioms at all.**

  For `n1 s ≤ σ_S` (`n1 z = |Re z| + |Im z|`, F1):
  * `|1/z| ≤ n1 z · (c+1)` from the apartness datum `|z|² ≥ 1/(c+1)` (`R.abs_inv_le`, `C.n1_inv_le`);
  * the coefficients `cᵢ` and exponents `βᵢ` of `F` (F4) are bounded by polynomials in `σ_S`
    (`C.n1_ec`, `C.n1_bt`), and each Taylor remainder `cᵢ (e^{βᵢL} − g_K(βᵢL))` by F2 (`C.n1_emRem`);
  * `Σ_{5 ≤ k < J+5} S_k Lᵏ/k!` by bounds of the `S_k` (`C.n1_T5`);
  * **the term**: `n1 e_n(s) ≤ ι · p · (n+1) · (T + R)` from bounds `ι` of `1/(s−1)`, `p` of `(n+1)^{−s}`, `T`, `R` of
    the two parts of `F` (`C.n1_emterm`, by `C.emterm_id`); `n1((n+1)^{−s}) ≤ 2 e^{−σ log(n+1)}` (`C.n1_zt_le`);
  * **a summable bound**: `n1 e_n(s) ≤ K_d/(n+1)²` for `Re s ≥ 0`, `n + 1 ≥ σ_S + 2` (`C.emterm_sq`, with the Taylor
    remainder of order `4`, `(n+1)·(cL)⁵/4! ≤ c⁵/(n+1)²`).

  Guards: `TDLean/Audit/PureRealWave32.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.EMAlg

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- `|1/x| ≤ c + 1` from `x ≥ 1/(c+1)`. -/
theorem R.abs_inv_le {x : R} (hx : R.PosBound x) : R.Le (R.abs (R.inv x hx)) (R.ofQ (qn (hx.c + 1))) := fun n =>
  Q.le_trans (Q.abs_inv_le (hx.bound _ (hx.le_idx n)))
    (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

namespace C

set_option linter.unusedSectionVars false

/-! ### Sizes of sums and constants -/

theorem n1_add_le_of {z w : C} {a b : Q} (hz : R.Le (n1 z) (R.ofQ a)) (hw : R.Le (n1 w) (R.ofQ b)) :
    R.Le (n1 (z + w)) (R.ofQ (a + b)) :=
  R.le_trans (n1_add_le z w) (R.le_of_le_of_eqv (R.add_le_add hz hw)
    (RE.eqv [] (e1 := .add (.const a) (.const b)) (e2 := .const (a + b)) fun _ => Q.eqv_refl' _))

theorem n1_neg_le_of {z : C} {a : Q} (hz : R.Le (n1 z) (R.ofQ a)) : R.Le (n1 (-z)) (R.ofQ a) :=
  R.le_of_eqv_of_le (n1_neg z) hz

theorem n1_le_mono {z : C} {a b : Q} (hz : R.Le (n1 z) (R.ofQ a)) (h : Q.Le a b) : R.Le (n1 z) (R.ofQ b) :=
  R.le_trans hz (R.ofQ_le h)

theorem n1_zero : R.Le (n1 zero) (R.ofQ 0) :=
  RE.le [] (e1 := .add (.abs (.const 0)) (.abs (.const 0))) (e2 := .const 0) fun _ =>
    show Q.Le (Q.abs 0 + Q.abs 0) 0 by decide

theorem nn_of_n1 {z : C} {a : Q} (hz : R.Le (n1 z) (R.ofQ a)) : Q.Le 0 a :=
  R.le_of_ofQ_le (R.le_trans (n1_nonneg z) hz)

/-- **`n1(1/z) ≤ n1 z · (c+1)`.** -/
theorem n1_inv_le (z : C) (h : CApart z) : R.Le (n1 (inv z h)) (n1 z * R.ofQ (qn (h.c + 1))) := by
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_left (n1_nonneg _)
    (R.le_of_eqv_of_le (n1_ofR _) (R.abs_inv_le h))) (R.le_of_eqv ?_))
  exact R.mul_respects (R.add_respects (R.eqv_refl _) (R.abs_neg_eqv _)) (R.eqv_refl _)

theorem n1_inv_le_of {z : C} (h : CApart z) {b : Q} (hz : R.Le (n1 z) (R.ofQ b)) :
    R.Le (n1 (inv z h)) (R.ofQ (b * qn (h.c + 1))) :=
  R.le_trans (n1_inv_le z h) (R.le_of_le_of_eqv (R.le_of_eqv_of_le (R.mul_comm _ _)
    (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hz) (R.mul_comm _ _)))
    (RE.eqv [] (e1 := .mul (.const b) (.const (qn (h.c + 1)))) (e2 := .const (b * qn (h.c + 1))) fun _ => Q.eqv_refl' _))

/-! ### The coefficients and exponents of `F` -/

section Coef
variable {s : C} {σS : Q} (hS : R.Le (n1 s) (R.ofQ σS))
include hS

theorem n1_sm1 : R.Le (n1 (s + -one)) (R.ofQ (σS + 1)) :=
  n1_add_le_of hS (n1_neg_le_of n1_one)

theorem n1_sp1 : R.Le (n1 (s + one)) (R.ofQ (σS + 1)) := n1_add_le_of hS n1_one

theorem n1_emA : R.Le (n1 (emA s)) (R.ofQ ((σS + 1) * invSucc 1)) :=
  n1_mul_le_of (n1_sm1 hS) (n1_ofQ_le (Q.invSucc_nonneg 1))

theorem n1_emB : R.Le (n1 (emB s)) (R.ofQ ((σS * (σS + 1)) * invSucc 11)) :=
  n1_mul_le_of (n1_mul_le_of hS (n1_sm1 hS)) (n1_ofQ_le (Q.invSucc_nonneg 11))

/-- The common bound of the six coefficients. -/
def cB (σS : Q) : Q := (σS + 1) * invSucc 1 + ((σS * (σS + 1)) * invSucc 11 + (σS * (σS + 1)) * invSucc 11) + 1

end Coef

section Coef2
variable {s : C} {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS))
include h0 hS

theorem aB_nn : Q.Le 0 ((σS + 1) * invSucc 1) :=
  Q.mul_nonneg (Q.add_nonneg h0 (by decide)) (Q.invSucc_nonneg 1)
theorem bB_nn : Q.Le 0 ((σS * (σS + 1)) * invSucc 11) :=
  Q.mul_nonneg (Q.mul_nonneg h0 (Q.add_nonneg h0 (by decide))) (Q.invSucc_nonneg 11)

theorem le_cB_A : Q.Le ((σS + 1) * invSucc 1) (cB σS) :=
  Q.le_trans (Q.le_add_of_nonneg_right (Q.add_nonneg (bB_nn h0 hS) (bB_nn h0 hS)))
    (Q.le_add_of_nonneg_right (by decide))
theorem le_cB_B : Q.Le ((σS * (σS + 1)) * invSucc 11) (cB σS) :=
  Q.le_trans (Q.le_trans (Q.le_add_of_nonneg_right (bB_nn h0 hS)) (Q.le_of_le_of_eqv
    (Q.le_add_of_nonneg_right (aB_nn h0 hS)) (Q.add_comm _ _))) (Q.le_add_of_nonneg_right (by decide))

theorem n1_ec0 : R.Le (n1 (ec0 s)) (R.ofQ (cB σS)) :=
  n1_le_mono (n1_add_le_of (n1_add_le_of (n1_neg_le_of (n1_emA hS)) (n1_neg_le_of (n1_emB hS))) (n1_neg_le_of n1_one))
    (Q.add_le_add (Q.add_le_add (Q.le_refl _) (Q.le_add_of_nonneg_right (bB_nn h0 hS))) (Q.le_refl _))
theorem n1_ec1 : R.Le (n1 (ec1 s)) (R.ofQ (cB σS)) :=
  n1_le_mono (n1_add_le_of (n1_emA hS) (n1_add_le_of (n1_emB hS) (n1_emB hS))) (Q.le_add_of_nonneg_right (by decide))
theorem n1_ec2 : R.Le (n1 (ec2 s)) (R.ofQ (cB σS)) := n1_le_mono (n1_neg_le_of (n1_emB hS)) (le_cB_B h0 hS)
theorem n1_ec3 : R.Le (n1 (ec3 s)) (R.ofQ (cB σS)) :=
  n1_le_mono (n1_add_le_of (n1_add_le_of (n1_emA hS) (n1_emB hS)) n1_one)
    (Q.add_le_add (Q.add_le_add (Q.le_refl _) (Q.le_add_of_nonneg_right (bB_nn h0 hS))) (Q.le_refl _))
theorem n1_ec4 : R.Le (n1 (ec4 s)) (R.ofQ (cB σS)) :=
  n1_le_mono (n1_add_le_of (n1_neg_le_of (n1_emA hS)) (n1_neg_le_of (n1_add_le_of (n1_emB hS) (n1_emB hS))))
    (Q.le_add_of_nonneg_right (by decide))
theorem n1_ec5 : R.Le (n1 (ec5 s)) (R.ofQ (cB σS)) := n1_le_mono (n1_emB hS) (le_cB_B h0 hS)

theorem two_le_S2 : Q.Le 2 (σS + 2) :=
  Q.le_trans (Q.le_of_eqv (show Q.Eqv 2 (0 + 2) by decide)) (Q.add_le_add h0 (Q.le_refl 2))
theorem n1_bt1 : R.Le (n1 bt1) (R.ofQ (σS + 2)) :=
  n1_le_mono n1_one (Q.le_trans (by decide : Q.Le 1 2) (two_le_S2 h0 hS))
theorem n1_bt2 : R.Le (n1 bt2) (R.ofQ (σS + 2)) :=
  n1_le_mono (n1_ofQ_le (by decide)) (two_le_S2 h0 hS)
theorem n1_bt3 : R.Le (n1 (bt3 s)) (R.ofQ (σS + 2)) :=
  n1_le_mono (n1_add_le_of n1_one (n1_neg_le_of hS))
    (Q.le_of_eqv_of_le (show Q.Eqv (σS + 1) (1 + σS) by pring) (Q.add_le_add (Q.le_refl _) (by decide)))
theorem n1_bt4 : R.Le (n1 (bt4 s)) (R.ofQ (σS + 2)) :=
  n1_le_mono (n1_neg_le_of hS) (Q.le_add_of_nonneg_right (by decide))
theorem n1_bt5 : R.Le (n1 (bt5 s)) (R.ofQ (σS + 2)) :=
  n1_le_mono (n1_neg_le_of (n1_sp1 hS)) (Q.add_le_add (Q.le_refl _) (by decide))

end Coef2

/-! ### The Taylor remainders -/

theorem Q.neg_nonpos_of {p : Q} (hp : Q.Le 0 p) : Q.Le (-p) 0 :=
  Q.le_of_eqv_of_le (show Q.Eqv (-p + 0) (-p) by generalize p = x; pring)
    (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl (-p)) hp) (show Q.Eqv (-p + p) 0 by generalize p = x; pring))

theorem n1_bL {b : C} {β h : Q} (hb : R.Le (n1 b) (R.ofQ β)) {L : R} (hL0 : R.Le (R.ofQ 0) L) (hLh : R.Le L (R.ofQ h)) :
    R.Le (n1 (b * ofR L)) (R.ofQ (β * h)) :=
  n1_mul_le_of hb (R.le_of_eqv_of_le (n1_ofR L) (R.abs_le_of_two
    (R.le_trans (R.ofQ_le (Q.neg_nonpos_of (R.le_of_ofQ_le (R.le_trans hL0 hLh)))) hL0) hLh))

/-- One remainder: `n1(c (e^{βL} − g_K(βL))) ≤ c̄ · 72 ρ ρᴷ/K!` for `n1(βL) ≤ ρ ≤ 1`. -/
theorem n1_rem1 {c b : C} {cb ρ : Q} (hc : R.Le (n1 c) (R.ofQ cb)) (h0 : Q.Le 0 ρ) (h1 : Q.Le ρ 1)
    (hb : R.Le (n1 b) (R.ofQ ρ)) (K : Nat) :
    R.Le (n1 (c * (cexp b + -gsum b K))) (R.ofQ (cb * ((3 * 2) * ((ρ * (1 * tm ρ K)) * (3 * 2) + (ρ * (1 * tm ρ K)) * (3 * 2))))) :=
  n1_mul_le_of hc (cexp_taylor h0 h1 hb K)

/-- **The five remainders.** -/
theorem n1_emRem {s : C} {σS h ρ : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS)) {L : R}
    (hL0 : R.Le (R.ofQ 0) L) (hLh : R.Le L (R.ofQ h)) (hρ : Q.Le ((σS + 2) * h) ρ) (hρ1 : Q.Le ρ 1) (K : Nat) :
    R.Le (n1 (emRem s L K)) (R.ofQ (let r := cB σS * ((3 * 2) * ((ρ * (1 * tm ρ K)) * (3 * 2) + (ρ * (1 * tm ρ K)) * (3 * 2)))
      (((r + r) + r) + r) + r)) := by
  have hρ0 : Q.Le 0 ρ := Q.le_trans (R.le_of_ofQ_le (R.le_trans (n1_nonneg _) (n1_bL (n1_bt1 h0 hS) hL0 hLh))) hρ
  have w : ∀ {b : C}, R.Le (n1 b) (R.ofQ (σS + 2)) → R.Le (n1 (b * ofR L)) (R.ofQ ρ) := fun hb =>
    R.le_trans (n1_bL hb hL0 hLh) (R.ofQ_le hρ)
  exact n1_add_le_of (n1_add_le_of (n1_add_le_of (n1_add_le_of
    (n1_rem1 (n1_ec1 h0 hS) hρ0 hρ1 (w (n1_bt1 h0 hS)) K) (n1_rem1 (n1_ec2 h0 hS) hρ0 hρ1 (w (n1_bt2 h0 hS)) K))
    (n1_rem1 (n1_ec3 h0 hS) hρ0 hρ1 (w (n1_bt3 h0 hS)) K)) (n1_rem1 (n1_ec4 h0 hS) hρ0 hρ1 (w (n1_bt4 h0 hS)) K))
    (n1_rem1 (n1_ec5 h0 hS) hρ0 hρ1 (w (n1_bt5 h0 hS)) K)

/-! ### The polynomial part -/

/-- `Σ_{j < J} S̄_{j+5} hʲ⁺⁵/(j+5)!`. -/
def T5B (Sb : Nat → Q) (h : Q) : Nat → Q
  | 0 => 0
  | J + 1 => T5B Sb h J + Sb (J + 5) * tm h (J + 5)

theorem n1_T5 {s u : C} {Sb : Nat → Q} {h : Q} (hSb : ∀ k, R.Le (n1 (emS s k)) (R.ofQ (Sb k)))
    (hu : R.Le (n1 u) (R.ofQ h)) : ∀ J, R.Le (n1 (T5 s u J)) (R.ofQ (T5B Sb h J))
  | 0 => n1_zero
  | J + 1 => n1_add_le_of (n1_T5 hSb hu J) (n1_mul_le_of (hSb _) (n1_tc hu _))

/-! ### The term -/

def invL : CE := .mul (.var 2) (.mul (.var 1) (.var 0))
def invR : CE := .mul (.mul (.var 1) (.var 2)) (.var 0)

theorem alg_inv (e S1 Iv : C) (h : Eqv (S1 * Iv) one) : Eqv e (Iv * (S1 * e)) := by
  have k : Eqv (invL.toC [e, S1, Iv]) (invR.toC [e, S1, Iv]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact eqv_symm (eqv_trans k (eqv_trans (mul_respects h (eqv_refl _)) (one_mul' e)))

/-- **`n1((n+1)^{−s}) ≤ 2p`** from `e^{−σ log(n+1)} ≤ p`. -/
theorem n1_zt_le {s : C} {n : Nat} {p : Q} (hp : R.Le (R.exp (-(s.re * R.lnatP n))) (R.ofQ p)) :
    R.Le (n1 (zt s n)) (R.ofQ (p * 2)) :=
  have hp0 : Q.Le 0 p := R.le_of_ofQ_le (R.le_trans (R.exp_nonneg _) hp)
  n1_mul_le_of (R.le_of_eqv_of_le (n1_ofR _) (R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.neg_nonpos_of hp0))
    (R.exp_nonneg _)) hp)) (n1_rot_le _)

/-- `e^{−σ log(n+1)} ≤ 1` for `σ ≥ 0`. -/
theorem exp_le_one_of {s : C} (hσ : R.Le (R.ofQ 0) s.re) (n : Nat) : R.Le (R.exp (-(s.re * R.lnatP n))) (R.ofQ 1) :=
  R.le_trans (R.exp_le_exp (R.le_trans (R.neg_le_neg (R.mul_nonneg hσ (R.lnatP_nonneg n)))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide))))
    (R.le_of_eqv R.exp_zero)

/-- **The size of the Euler–Maclaurin term**: `n1 e_n ≤ ι · (p · ((n+1) · (T + R)))`. -/
theorem n1_emterm {s : C} (a : CApart (s + -one)) (n J : Nat) {ι p T Rr : Q}
    (hι : R.Le (n1 (inv (s + -one) a)) (R.ofQ ι)) (hp : R.Le (n1 (zt s n)) (R.ofQ p))
    (hT : R.Le (n1 (T5 s (ofR (gapL n)) J)) (R.ofQ T)) (hR : R.Le (n1 (emRem s (gapL n) (J + 4))) (R.ofQ Rr)) :
    R.Le (n1 (emterm s a n)) (R.ofQ (ι * (p * (qn (n + 1) * (T + Rr))))) := by
  have e1 := alg_inv (emterm s a n) (s + -one) (inv (s + -one) a) (mul_inv _ a)
  have e2 := mul_respects (eqv_refl (inv (s + -one) a)) (emterm_id s a n)
  have e3 : Eqv (emFr s (chiL s (gapL n)) n) (T5 s (ofR (gapL n)) J + emRem s (gapL n) (J + 4)) :=
    eqv_trans (emFr_cexp s n) (emFx_split s (gapL n) J)
  have e4 := mul_respects (eqv_refl (inv (s + -one) a)) (mul_respects (eqv_refl (zt s n)) (mul_respects
    (eqv_refl (ofR (R.ofQ (qn (n + 1))))) e3))
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans e1 (eqv_trans e2 e4))) ?_
  exact n1_mul_le_of hι (n1_mul_le_of hp (n1_mul_le_of (n1_ofQ_le (Q.ofNat_nonneg _)) (n1_add_le_of hT hR)))

/-! ### A summable bound -/

theorem tm4_eqv (c : Q) (n : Nat) :
    Q.Eqv (qn (n + 1) * ((c * invSucc n) * (1 * tm (c * invSucc n) 4))) (c * c * c * c * c * (invSucc n * invSucc n * invSucc n * invSucc n) * invSucc 23) := by
  show Q.Eqv (qn (n + 1) * ((c * invSucc n) * (1 * ((((1 * (c * invSucc n) * invSucc 0) * (c * invSucc n) * invSucc 1) * (c * invSucc n) * invSucc 2) * (c * invSucc n) * invSucc 3))))
    (c * c * c * c * c * (invSucc n * invSucc n * invSucc n * invSucc n) * invSucc 23)
  generalize c = x; pring

theorem h4_le_h2 {h : Q} (h0 : Q.Le 0 h) (h1 : Q.Le h 1) : Q.Le (h * h * h * h * invSucc 23) (h * h) := by
  have hh : Q.Le 0 (h * h) := Q.mul_nonneg h0 h0
  have hh1 : Q.Le (h * h) 1 := Q.le_of_le_of_eqv (Q.mul_le_mul h0 h1 h0 h1) (show Q.Eqv (1 * 1) 1 by decide)
  have a : Q.Le (h * h * invSucc 23) 1 :=
    Q.le_of_le_of_eqv (Q.mul_le_mul hh hh1 (Q.invSucc_nonneg _) (Q.invSucc_le_one _)) (show Q.Eqv (1 * 1) 1 by decide)
  exact Q.le_of_eqv_of_le (show Q.Eqv (h * h * (h * h * invSucc 23)) (h * h * h * h * invSucc 23) by generalize h = x; pring)
    (Q.le_of_le_of_eqv (Q.mul_le_mul hh (Q.le_refl _) (Q.mul_nonneg hh (Q.invSucc_nonneg _)) a)
      (show Q.Eqv (h * h * 1) (h * h) by generalize h = x; pring))

/-- The constant of the summable bound. -/
def Kd (σS : Q) (c : Nat) : Q :=
  ((σS + 1) * qn (c + 1)) * (2 * (cB σS * (3 * 2 * ((3 * 2) * 2) * 5) * ((σS + 2) * (σS + 2) * (σS + 2) * (σS + 2) * (σS + 2))))

set_option maxHeartbeats 1000000 in
/-- **`n1 e_n(s) ≤ K_d / (n+1)²`** for `Re s ≥ 0`, `n1 s ≤ σ_S`, `n + 1 ≥ σ_S + 2`. -/
theorem emterm_sq {s : C} {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS)) (hσ : R.Le (R.ofQ 0) s.re)
    (a : CApart (s + -one)) {n : Nat} (hn : Q.Le (σS + 2) (qn (n + 1))) :
    R.Le (n1 (emterm s a n)) (R.ofQ (Kd σS a.c * (invSucc n * invSucc n))) := by
  have hρ1 : Q.Le ((σS + 2) * invSucc n) 1 :=
    Q.le_trans (Q.mul_le_mul (Q.le_trans (by decide) (two_le_S2 h0 hS)) hn (Q.invSucc_nonneg n) (Q.le_refl _))
      (Q.le_of_eqv (by pring))
  have hR := n1_emRem h0 hS (gapL_nonneg n) (gapL_le n) (Q.le_refl _) hρ1 4
  have hT : R.Le (n1 (T5 s (ofR (gapL n)) 0)) (R.ofQ 0) := n1_zero
  have hp := n1_zt_le (exp_le_one_of hσ n)
  have hι := n1_inv_le_of a (n1_sm1 hS)
  refine R.le_trans (n1_emterm a n 0 hι hp hT hR) (R.ofQ_le ?_)
  -- the rational inequality
  have hY0 : Q.Le 0 (((σS + 2) * invSucc n) * (1 * tm ((σS + 2) * invSucc n) 4)) :=
    Q.mul_nonneg (Q.mul_nonneg (Q.le_trans (by decide) (two_le_S2 h0 hS)) (Q.invSucc_nonneg n))
      (Q.mul_nonneg (by decide) (tm_nonneg_of (Q.mul_nonneg (Q.le_trans (by decide) (two_le_S2 h0 hS)) (Q.invSucc_nonneg n)) 4))
  unfold Kd
  generalize hc : σS + 2 = c at hρ1 hY0
  have hc0 : Q.Le 0 c := hc ▸ Q.le_trans (by decide) (two_le_S2 h0 hS)
  have hB : Q.Le 0 (cB σS) := Q.le_trans (Q.le_trans (aB_nn h0 hS) (le_cB_A h0 hS)) (Q.le_refl _)
  have hι0 : Q.Le 0 ((σS + 1) * qn (a.c + 1)) := Q.mul_nonneg (Q.add_nonneg h0 (by decide)) (Q.ofNat_nonneg _)
  have key := tm4_eqv c n
  have hh := h4_le_h2 (Q.invSucc_nonneg n) (Q.invSucc_le_one n)
  generalize (σS + 1) * qn (a.c + 1) = ι at hι0 ⊢
  generalize cB σS = B at hB ⊢
  have hX' : Q.Le (qn (n + 1) * ((c * invSucc n) * (1 * tm (c * invSucc n) 4))) (c * c * c * c * c * (invSucc n * invSucc n)) :=
    Q.le_of_eqv_of_le (Q.eqv_symm' key) (Q.le_of_eqv_of_le (show Q.Eqv (c * c * c * c * c * (invSucc n * invSucc n * invSucc n * invSucc n * invSucc 23))
      (c * c * c * c * c * (invSucc n * invSucc n * invSucc n * invSucc n) * invSucc 23) by
        generalize c = x; generalize invSucc n = y; pring)
      (Q.mul_le_mul (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hc0 hc0) hc0) hc0) hc0) (Q.le_refl _)
        (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)) (Q.invSucc_nonneg n))
          (Q.invSucc_nonneg n)) (Q.invSucc_nonneg _)) hh))
  dsimp only
  generalize (c * invSucc n) * (1 * tm (c * invSucc n) 4) = Y at hX' hY0 ⊢
  generalize c * c * c * c * c = C5 at hX' ⊢
  have hr0 : Q.Eqv (B * (3 * 2 * (Y * (3 * 2) + Y * (3 * 2)))) (B * (3 * 2 * ((3 * 2) * 2)) * Y) := by
    generalize B = b; generalize Y = y; pring
  generalize B * (3 * 2 * (Y * (3 * 2) + Y * (3 * 2))) = r at hr0 ⊢
  have hx0 : Q.Le 0 (qn (n + 1)) := Q.ofNat_nonneg (n + 1)
  generalize qn (n + 1) = x at hX' hx0 ⊢
  have e1 : Q.Eqv (ι * (1 * 2 * (x * (0 + (r + r + r + r + r))))) ((ι * (2 * 5)) * (x * r)) := by
    generalize x = x'; generalize ι = i; generalize r = r'; pring
  have e2 : Q.Eqv ((ι * (2 * 5)) * (x * r)) ((ι * (2 * (B * (3 * 2 * ((3 * 2) * 2) * 5)))) * (x * Y)) :=
    Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _) hr0)) (by
      generalize x = x'; generalize ι = i; generalize B = b; generalize Y = y; pring)
  refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' e1 e2)) (Q.le_of_le_of_eqv (Q.mul_le_mul (Q.mul_nonneg hι0 (Q.mul_nonneg (by decide)
    (Q.mul_nonneg hB (by decide)))) (Q.le_refl _) (Q.mul_nonneg hx0 hY0) hX') ?_)
  generalize ι = i; generalize B = b; generalize C5 = z; generalize invSucc n = y; pring

end C

end TDLean.PureReal
