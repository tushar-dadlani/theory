/-
  TDLean.PureReal.CExpSeries -- **H11: `exp z = Σ zⁿ/n!` on `ℂ`, with no axioms at all** (the port of
  `TDLean.Constructive.CxExpSeries`).

  * **A zero derivative gives a constant** on `ℂ` (`C.const_of_deriv_zero`): along the line `t ↦ t c`, the real and
    imaginary parts have real derivative `0` (`R.const_of_deriv_zero`), so `F c = F 0`.
  * `f = Σ zⁿ/n!` has `f' = f` (termwise differentiation: `(n+1)/(n+1)! = 1/n!`) and `f 0 = 1`; `g = f · exp (−z)` has
    `g' = f e − f e = 0`, so `g = g 0 = 1`, and **`f = exp`** (`C.exp_eqv_expS`).

  Guards: `TDLean/Audit/PureRealWave49.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CSeriesDeriv

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ### Constancy -/

def oneMulL : CE := .mul (.ofQ 1) (.var 0)
theorem one_mul_eqv (c : C) : Eqv (ofR (R.ofQ 1) * c) c := by
  have e : Eqv (oneMulL.toC [c]) ((CE.var 0).toC [c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def zeroMulL : CE := .mul (.ofQ 0) (.var 0)
theorem zero_mul_eqv (c : C) : Eqv (ofR (R.ofQ 0) * c) (ofR (R.ofQ 0)) := by
  have e : Eqv (zeroMulL.toC [c]) ((CE.ofQ 0).toC [c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def lineL : CE := .mul (.add (.var 0) (.var 1)) (.var 2)
def lineR : CE := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))
theorem line_alg (X H c : C) : Eqv ((X + H) * c) (X * c + H * c) := by
  have e : Eqv (lineL.toC [X, H, c]) (lineR.toC [X, H, c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem ofR_add (x h : R) : Eqv (ofR (x + h)) (ofR x + ofR h) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by decide⟩

theorem ofR_add_mul (x h : R) (c : C) : Eqv (ofR (x + h) * c) (ofR x * c + ofR h * c) :=
  eqv_trans (mul_respects (ofR_add x h) (eqv_refl c)) (line_alg _ _ _)

theorem n1_ofR_mul_le {x : R} {c : C} {Bc : Nat} (hc : R.Le (n1 c) (R.ofQ (qn Bc))) :
    R.Le (n1 (ofR x * c)) (R.ofQ (qn Bc) * R.abs x) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_left (n1_nonneg (ofR x)) hc)
    (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.mul_respects (R.eqv_refl _) (n1_ofR x)))))

theorem n1_ofR_le_one {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn 1))) {c : C} {M : Nat}
    (hc : R.Le (n1 c) (R.ofQ (qn M))) : R.Le (n1 (ofR x * c)) (R.ofQ (qn M)) :=
  R.le_trans (n1_ofR_mul_le hc) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hx)
    (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (qn M * qn 1) (qn M) by pring)))))

/-- The remainder of `F` along the line `t ↦ t c`, for `F' = 0`. -/
theorem along_zero {F : C → C} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F (fun _ => ofR (R.ofQ 0)) M ω) (hF : ∀ {u v : C}, Eqv u v → Eqv (F u) (F v))
    {c : C} (hc : R.Le (n1 c) (R.ofQ (qn M))) (k : Nat) (x h : R)
    (hx : R.Le (R.abs x) (R.ofQ (qn 1))) (hh : R.Le (R.abs h) (R.ofQ (qn 1)))
    (hs : R.Le (R.abs h) (R.ofQ (invSucc (M * (ω (M * (k + 1)) + 1))))) :
    R.Le (n1 (F (ofR (x + h) * c) + -F (ofR x * c) + -(ofR (R.ofQ 0) * (ofR h * c)))) (R.ofQ (invSucc k) * R.abs h) := by
  have hz := n1_ofR_le_one hx hc
  have hw := n1_ofR_le_one hh hc
  have hws : R.Le (n1 (ofR h * c)) (R.ofQ (invSucc (ω (M * (k + 1))))) :=
    R.le_trans (n1_ofR_mul_le hc) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hs)
      (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))))
  have D := hD (M * (k + 1)) _ _ hz hw hws
  refine R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (hF (ofR_add_mul x h c)) (eqv_refl _)) (eqv_refl _)))
    (R.le_trans D (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) (n1_ofR_mul_le hc)) ?_))
  have ha := R.abs_nonneg h
  generalize R.abs h = η at ha ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [η] (e1 := .mul (.const (invSucc (M * (k + 1)))) (.mul (.const (qn M)) (.var 0)))
    (e2 := .mul (.const (qn M * invSucc (M * (k + 1)))) (.var 0)) fun v => by
      show Q.Eqv (invSucc (M * (k + 1)) * (qn M * v 0)) (qn M * invSucc (M * (k + 1)) * v 0)
      generalize v 0 = x; generalize qn M = m; generalize invSucc (M * (k + 1)) = i; pring))
    (R.mul_le_mul_right_ofQ (Q.ofNat_mul_invSucc_le (Nat.le_succ _)) ha)

theorem ofR_zero_mul_re (w : C) (h : R) : R.Eqv (-((ofR (R.ofQ 0) * w).re)) (-(R.ofQ 0 * h)) :=
  RE.eqv [w.re, w.im, h] (e1 := .neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
    (e2 := .neg (.mul (.const 0) (.var 2))) fun v => by
      show Q.Eqv (-(0 * v 0 + -(0 * v 1))) (-(0 * v 2))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring

theorem ofR_zero_mul_im (w : C) (h : R) : R.Eqv (-((ofR (R.ofQ 0) * w).im)) (-(R.ofQ 0 * h)) :=
  RE.eqv [w.re, w.im, h] (e1 := .neg (.add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0))))
    (e2 := .neg (.mul (.const 0) (.var 2))) fun v => by
      show Q.Eqv (-(0 * v 1 + 0 * v 0)) (-(0 * v 2))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring

theorem line_re_deriv {F : C → C} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F (fun _ => ofR (R.ofQ 0)) M ω) (hF : ∀ {u v : C}, Eqv u v → Eqv (F u) (F v))
    {c : C} (hc : R.Le (n1 c) (R.ofQ (qn M))) :
    R.HasDerivOnR (fun t => (F (ofR t * c)).re) (fun _ => R.ofQ 0) 1 (fun k => M * (ω (M * (k + 1)) + 1)) := by
  intro k x h hx hh hs
  have A := along_zero hD hF hc k x h hx hh hs
  show R.Le (R.abs ((F (ofR (x + h) * c)).re + -(F (ofR x * c)).re + -(R.ofQ 0 * h))) _
  generalize F (ofR (x + h) * c) = P at A ⊢
  generalize F (ofR x * c) = W at A ⊢
  exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm (ofR_zero_mul_re (ofR h * c) h))))
    (R.le_trans (re_le_n1 (P + -W + -(ofR (R.ofQ 0) * (ofR h * c)))) A)

theorem line_im_deriv {F : C → C} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F (fun _ => ofR (R.ofQ 0)) M ω) (hF : ∀ {u v : C}, Eqv u v → Eqv (F u) (F v))
    {c : C} (hc : R.Le (n1 c) (R.ofQ (qn M))) :
    R.HasDerivOnR (fun t => (F (ofR t * c)).im) (fun _ => R.ofQ 0) 1 (fun k => M * (ω (M * (k + 1)) + 1)) := by
  intro k x h hx hh hs
  have A := along_zero hD hF hc k x h hx hh hs
  show R.Le (R.abs ((F (ofR (x + h) * c)).im + -(F (ofR x * c)).im + -(R.ofQ 0 * h))) _
  generalize F (ofR (x + h) * c) = P at A ⊢
  generalize F (ofR x * c) = W at A ⊢
  exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm (ofR_zero_mul_im (ofR h * c) h))))
    (R.le_trans (im_le_n1 (P + -W + -(ofR (R.ofQ 0) * (ofR h * c)))) A)

/-- **A zero derivative gives a constant**: `F' = 0` on `n1 z ≤ M` gives `F c = F 0`. -/
theorem const_of_deriv_zero {F : C → C} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F (fun _ => ofR (R.ofQ 0)) M ω) (hF : ∀ {u v : C}, Eqv u v → Eqv (F u) (F v))
    {c : C} (hc : R.Le (n1 c) (R.ofQ (qn M))) : Eqv (F c) (F (ofR (R.ofQ 0))) := by
  have h1 : R.Le (R.abs (R.ofQ 1)) (R.ofQ (qn 1)) := R.abs_ofQ_le (show Q.Le (Q.abs 1) (qn 1) by decide)
  have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (qn 1)) := R.abs_zero_qn 1
  have er := R.const_of_deriv_zero (line_re_deriv hD hF hc)
    (fun h => (hF (mul_respects (show Eqv (ofR _) (ofR _) from ⟨h, R.eqv_refl _⟩) (eqv_refl c))).1) (Nat.le_refl 1) h0 h1
  have ei := R.const_of_deriv_zero (line_im_deriv hD hF hc)
    (fun h => (hF (mul_respects (show Eqv (ofR _) (ofR _) from ⟨h, R.eqv_refl _⟩) (eqv_refl c))).2) (Nat.le_refl 1) h0 h1
  have e10 : Eqv (F (ofR (R.ofQ 1) * c)) (F (ofR (R.ofQ 0) * c)) := ⟨er, ei⟩
  exact eqv_trans (hF (eqv_symm (one_mul_eqv c))) (eqv_trans e10 (hF (zero_mul_eqv c)))

/-! ### Identities -/

def mulOneL : CE := .mul (.var 0) (.ofQ 1)
theorem mul_one_eqv (X : C) : Eqv (X * ofR (R.ofQ 1)) X := by
  have e : Eqv (mulOneL.toC [X]) ((CE.var 0).toC [X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def mulZeroL : CE := .mul (.var 0) (.ofQ 0)
theorem mul_zero_eqv (X : C) : Eqv (X * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) := by
  have e : Eqv (mulZeroL.toC [X]) ((CE.ofQ 0).toC [X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def azTermL : CE := .add (.var 0) (.mul (.var 1) (.mul (.var 2) (.ofQ 0)))
theorem add_zero_term (X Y P : C) : Eqv (X + Y * (P * ofR (R.ofQ 0))) X := by
  have e : Eqv (azTermL.toC [X, Y, P]) ((CE.var 0).toC [X, Y, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def subBackR : CE := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))
theorem sub_back (s w : C) : Eqv w (s + -(s + -w)) := by
  have e : Eqv ((CE.var 1).toC [s, w]) (subBackR.toC [s, w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def amoneL : CE := .add (.var 0) (.mul (.neg (.ofQ 1)) (.var 0))
theorem add_mone_mul (c : C) : Eqv (c + (-ofR (R.ofQ 1)) * c) (ofR (R.ofQ 0)) := by
  have e : Eqv (amoneL.toC [c]) ((CE.ofQ 0).toC [c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def rearrL : CE := .mul (.var 0) (.mul (.var 1) (.var 2))
def rearrR : CE := .mul (.var 1) (.mul (.var 0) (.var 2))
theorem rearr (X f e : C) : Eqv (X * (f * e)) (f * (X * e)) := by
  have h : Eqv (rearrL.toC [X, f, e]) (rearrR.toC [X, f, e]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

def prodZeroL : CE := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.mul (.var 1) (.mul (.neg (.ofQ 1)) (.ofQ 1))))
theorem prod_zero (f e : C) : Eqv (f * e + f * (e * ((-ofR (R.ofQ 1)) * ofR (R.ofQ 1)))) (ofR (R.ofQ 0)) := by
  have h : Eqv (prodZeroL.toC [f, e]) ((CE.ofQ 0).toC [f, e]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

/-- **A constant sequence converges to its value.** -/
theorem CauchySeq.lim_const (s : CauchySeq) {w : C} (h : ∀ i, Eqv (s.zs i) w) : Eqv s.lim w := by
  have bnd : ∀ k, R.Le (n1 (s.lim + -w)) (R.ofQ (qn 2 * invSucc k)) := fun k =>
    R.le_of_eqv_of_le (n1_sub_comm _ _) (R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm (h (s.μ k))) (eqv_refl _)))
      (R.le_trans (s.lim_spec k _ (Nat.le_refl _)) (R.ofQ_le (Q.le_of_eqv (by generalize invSucc k = i; pring)))))
  generalize s.lim = A at bnd ⊢
  exact ⟨R.eqv_of_small 2 fun k => R.le_trans (re_le_n1 (A + -w)) (bnd k),
    R.eqv_of_small 2 fun k => R.le_trans (im_le_n1 (A + -w)) (bnd k)⟩

theorem psumN_coeff {a b : Nat → C} (h : ∀ n, Eqv (a n) (b n)) (z : C) : ∀ N, Eqv (psumN a z N) (psumN b z N)
  | 0 => mul_respects (h 0) (eqv_refl _)
  | N + 1 => add_respects (psumN_coeff h z N) (mul_respects (h _) (eqv_refl _))

/-- **Equal coefficients give equal sums.** -/
theorem psum_coeff {a b : Nat → C} {A B : Nat} (hA : ExpCoeffs a A) (hB : ExpCoeffs b B)
    (h : ∀ n, Eqv (a n) (b n)) (z : C) : Eqv (psum a A hA z) (psum b B hB z) :=
  CauchySeq.lim_eqv _ _ (psumN_coeff h z)

theorem psumN_at_zero (a : Nat → C) : ∀ N, Eqv (psumN a (ofR (R.ofQ 0)) N) (a 0)
  | 0 => mul_one_eqv (a 0)
  | N + 1 => eqv_trans (add_zero_term (psumN a (ofR (R.ofQ 0)) N) (a (N + 1)) (pow (ofR (R.ofQ 0)) N)) (psumN_at_zero a N)

/-- **`Σ aₙ 0ⁿ = a₀`.** -/
theorem psum_at_zero {a : Nat → C} {B : Nat} (hA : ExpCoeffs a B) : Eqv (psum a B hA (ofR (R.ofQ 0))) (a 0) :=
  CauchySeq.lim_const _ (psumN_at_zero a)

theorem psumN_n1 {a : Nat → C} {B M : Nat} (hA : ExpCoeffs a B) {z : C} (hz : R.Le (n1 z) (R.ofQ (qn M))) :
    ∀ N, R.Le (n1 (psumN a z N)) (R.ofQ (qn B * tay (qn M) N))
  | 0 => R.le_of_le_of_eqv (term_bound hA hz 0) (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl' _) (show Q.Eqv (tm (qn M) 0) (tay (qn M) 0) from Q.eqv_refl' _)))
  | N + 1 => R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (psumN_n1 hA hz N) (term_bound hA hz (N + 1)))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by
        show Q.Eqv (qn B * tay (qn M) N + qn B * tm (qn M) (N + 1)) (qn B * (tay (qn M) N + tm (qn M) (N + 1)))
        generalize tay (qn M) N = T; generalize tm (qn M) (N + 1) = t; generalize qn B = b; pring)))))

/-- **`n1 (Σ aₙ zⁿ) ≤ B C + 2`** for `n1 z ≤ M`, `C = Cbd M`. -/
theorem psum_n1 {a : Nat → C} {B M : Nat} (hA : ExpCoeffs a B) {z : C} (hz : R.Le (n1 z) (R.ofQ (qn M))) :
    R.Le (n1 (psum a B hA z)) (R.ofQ (qn (B * Cbd M + 2))) := by
  have hs := psum_spec hA z 0 _ (Nat.le_refl _)
  have hn := psumN_n1 hA hz (psumμ B (cxM z) 0)
  generalize psumN a z (psumμ B (cxM z) 0) = S at hs hn
  generalize psum a B hA z = W at hs ⊢
  refine R.le_of_eqv_of_le (n1_respects (sub_back S W)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans hn (R.ofQ_le (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (tay_le_Cbd M _))))
      (R.le_of_eqv_of_le (n1_neg _) hs)) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_)))))
  show Q.Eqv (qn B * qn (Cbd M) + (invSucc 0 + invSucc 0)) (qn (B * Cbd M + 2))
  generalize Cbd M = c; pring

theorem n1_mul_le_one {u w : C} {B : Nat} (hu : R.Le (n1 u) (R.ofQ (qn B))) (hw : R.Le (n1 w) (R.ofQ (qn 1))) :
    R.Le (n1 (u * w)) (R.ofQ (qn B)) :=
  R.le_trans (n1_mul_le_ofQ hu) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hw)
    (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (qn B * qn 1) (qn B) by pring)))))

theorem n1_one_le : R.Le (n1 (ofR (R.ofQ 1))) (R.ofQ (qn 1)) :=
  R.le_of_eqv_of_le n1_ofR_one (R.ofQ_le (show Q.Le 1 (qn 1) by decide))

theorem n1_mone_le : R.Le (n1 (-ofR (R.ofQ 1))) (R.ofQ (qn 1)) := R.le_of_eqv_of_le (n1_neg _) n1_one_le

/-! ### The exponential series -/

/-- The coefficients `1/n!`. -/
def ecoef (n : Nat) : C := ofR (R.ofQ (tm (qn 1) n))

theorem ecoef_exp : ExpCoeffs ecoef 1 := fun n =>
  R.le_of_eqv_of_le (n1_ofR _) (R.abs_ofQ_le (Q.le_of_eqv (Q.eqv_trans' (Q.abs_of_nonneg (tm_nonneg 1 n))
    (by generalize tm (qn 1) n = T; pring))))

/-- **`(n+1)/(n+1)! = 1/n!`.** -/
theorem ecoef_d (n : Nat) : Eqv (dCoeffs ecoef n) (ecoef n) :=
  ⟨RE.eqv [] (e1 := .add (.mul (.const (qn (n + 1))) (.const (tm (qn 1) (n + 1)))) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .const (tm (qn 1) n)) fun _ => by
      show Q.Eqv (qn (n + 1) * (tm (qn 1) n * qn 1 * invSucc n) + -(0 * 0)) (tm (qn 1) n)
      generalize tm (qn 1) n = T; pring,
    RE.eqv [] (e1 := .add (.mul (.const (qn (n + 1))) (.const 0)) (.mul (.const 0) (.const (tm (qn 1) (n + 1)))))
      (e2 := .const 0) fun _ => by
      show Q.Eqv (qn (n + 1) * 0 + 0 * tm (qn 1) (n + 1)) 0
      generalize tm (qn 1) (n + 1) = T; pring⟩

/-- **`Σ zⁿ/n!`**, on all of `ℂ`. -/
def expS (z : C) : C := psum ecoef 1 ecoef_exp z

theorem expS_respects {z z' : C} (h : Eqv z z') : Eqv (expS z) (expS z') := psum_respects _ h

/-- **`(Σ zⁿ/n!)' = Σ zⁿ/n!`.** -/
theorem expS_hasDeriv {M : Nat} (hM : 1 ≤ M) : HasDerivOn expS expS M (fun k => 1 * Cbd (2 * (2 * M)) * (k + 1)) :=
  (psum_hasDeriv ecoef_exp hM).congr fun z => psum_coeff _ _ ecoef_d z

theorem expS_n1 {M : Nat} {z : C} (hz : R.Le (n1 z) (R.ofQ (qn M))) : R.Le (n1 (expS z)) (R.ofQ (qn (Cbd M + 2))) :=
  R.le_of_le_of_eqv (psum_n1 ecoef_exp hz) (R.ofQ_eqv (show Q.Eqv (qn (1 * Cbd M + 2)) (qn (Cbd M + 2)) by
    generalize Cbd M = c; pring))

theorem expS_zero : Eqv (expS (ofR (R.ofQ 0))) (ofR (R.ofQ 1)) := psum_at_zero ecoef_exp

theorem cexp_zero : Eqv (cexp (ofR (R.ofQ 0))) (ofR (R.ofQ 1)) :=
  eqv_trans (cexp_ofR (R.ofQ 0)) (ofR_respects R.exp_zero)

theorem n1_mone_mul {M : Nat} {z : C} (hz : R.Le (n1 z) (R.ofQ (qn M))) : R.Le (n1 ((-ofR (R.ofQ 1)) * z)) (R.ofQ (qn M)) :=
  R.le_trans (n1_mul_le_ofQ n1_mone_le) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hz)
    (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (qn 1 * qn M) (qn M) by pring)))))

/-- **`(Σ zⁿ/n!) · exp (−z)` has derivative `0`.** -/
theorem expS_mul_hasDeriv_zero {M : Nat} (hM : 1 ≤ M) :
    ∃ ω, HasDerivOn (fun z => expS z * cexp ((-ofR (R.ofQ 1)) * z)) (fun _ => ofR (R.ofQ 0)) M ω := by
  obtain ⟨ω, hE⟩ := exp_mul_hasDeriv (M := M) (-ofR (R.ofQ 1)) n1_mone_le
  have hB1 : ∀ z h, R.Le (n1 z) (R.ofQ (qn M)) → R.Le (n1 h) (R.ofQ (qn M)) →
      R.Le (n1 (expS (z + h))) (R.ofQ (qn (Cbd (M + M) + 2 + cxB M))) := fun z h hz hh =>
    R.le_mq (expS_n1 (R.le_trans (n1_add_le z h) (R.le_of_le_of_eqv (R.add_le_add hz hh)
      (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn M + qn M) (qn (M + M)) by pring)))))) (Nat.le_add_right _ _)
  have hE1 : ∀ z, R.Le (n1 z) (R.ofQ (qn M)) → R.Le (n1 (cexp ((-ofR (R.ofQ 1)) * z))) (R.ofQ (qn (cxB M))) :=
    fun z hz => n1_cexp_le (n1_mone_mul hz)
  refine ⟨_, (HasDerivOn.mul (B := Cbd (M + M) + 2 + cxB M) (expS_hasDeriv hM) hE hB1
    (fun z hz => R.le_mq (hE1 z hz) (Nat.le_add_left _ _))
    (fun z hz => R.le_mq (expS_n1 (R.le_mq hz (Nat.le_add_right M M))) (Nat.le_add_right _ _))
    (fun z hz => R.le_mq (n1_mul_le_one (hE1 z hz) (n1_mul_le_one n1_mone_le n1_one_le)) (Nat.le_add_left _ _))).congr
      fun z => prod_zero _ _⟩

/-- **`exp z = Σ zⁿ/n!`** on all of `ℂ`. -/
theorem exp_eqv_expS (c : C) : Eqv (cexp c) (expS c) := by
  obtain ⟨ω, hD⟩ := expS_mul_hasDeriv_zero (M := cxM c + 1) (Nat.le_add_left 1 _)
  have g := const_of_deriv_zero hD (fun h => mul_respects (expS_respects h) (cexp_respects (mul_respects (eqv_refl _) h)))
    (R.le_mq (n1_le_cxM c) (Nat.le_succ _))
  have g0 : Eqv (expS (ofR (R.ofQ 0)) * cexp ((-ofR (R.ofQ 1)) * ofR (R.ofQ 0))) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects expS_zero (eqv_trans (cexp_respects (mul_zero_eqv _)) cexp_zero)) (mul_one_eqv _)
  have e1 : Eqv (cexp c * cexp ((-ofR (R.ofQ 1)) * c)) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (cexp_add _ _)) (eqv_trans (cexp_respects (add_mone_mul c)) cexp_zero)
  exact eqv_trans (eqv_symm (mul_one_eqv _)) (eqv_trans (mul_respects (eqv_refl _)
    (eqv_symm (eqv_trans g g0))) (eqv_trans (rearr _ _ _) (eqv_trans (mul_respects (eqv_refl _) e1) (mul_one_eqv _))))

end C

end TDLean.PureReal
