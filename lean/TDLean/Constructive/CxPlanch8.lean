/-
  TDLean.Constructive.CxPlanch8 -- **P2c (Selberg): Plancherel as an inequality**.

  Pointwise `|I|² ≤ 2|P|² + 2|I − P|²` and `|P|² ≤ e·e^{−t²/W²}|P|²` on `|t| ≤ W` (`sq_dom`); with the Riemann-sum
  bridge (W497 `IkP_RS`, `RS_TSh`) and the Gaussian mean-value inequality (W494 `gmvt_spaced`):
  **`∫_{−A}^{A} |∫_{−S}^{S} k(u)e^{iut/2} du|² dt ≤ 2e·R₀·Σ_j |k(x_j)Δ|² + 8Aε²`** (`planch_ineq`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPlanch7
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `|z|² = (z z̄).re`, `(z z̄).im = 0`. -/
theorem mulconj_re (z : Cx) : R.Eqv (z * conj z).re (z.re * z.re + z.im * z.im) :=
  RE.eqv [z.re, z.im] (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.neg (.var 1)))))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun _ => by simp only [RE.ev]; qeq

theorem mulconj_im (z : Cx) : R.Eqv (z * conj z).im (R.ofQ 0) :=
  RE.eqv [z.re, z.im] (e1 := .add (.mul (.var 0) (.neg (.var 1))) (.mul (.var 1) (.var 0))) (e2 := .const 0) fun _ => by
    simp only [RE.ev]; qeq

theorem norm_mulconj (z : Cx) : R.Eqv (norm (z * conj z)) (z.re * z.re + z.im * z.im) := by
  show R.Eqv (R.abs (z * conj z).re + R.abs (z * conj z).im) _
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects (mulconj_re z)) (R.abs_of_nonneg
    (R.add_nonneg' (R.mul_self_nonneg _) (R.mul_self_nonneg _)))) (R.eqv_trans (R.abs_respects (mulconj_im z))
      (R.abs_of_nonneg (R.le_refl _)))) ?_
  exact RE.eqv [z.re * z.re + z.im * z.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA

/-- `x² ≤ 2y² + 2(x − y)²`. -/
theorem sq_two (x y : R) : R.Le (x * x) (R.ofQ (mq 2) * (y * y) + R.ofQ (mq 2) * ((x + -y) * (x + -y))) := by
  have h := R.mul_self_nonneg (x + -(y + y))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (x * x)) h) (R.le_of_eqv ?_))
  · exact RE.eqv [x] (e1 := .mul (.var 0) (.var 0)) (e2 := .add (.mul (.var 0) (.var 0)) (.const 0)) fun _ => by
      simp only [RE.ev]; qeqA
  · exact RE.eqv [x, y] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.add (.var 0) (.neg (.add (.var 1) (.var 1))))
      (.add (.var 0) (.neg (.add (.var 1) (.var 1))))))
      (e2 := .add (.mul (.const (mq 2)) (.mul (.var 1) (.var 1))) (.mul (.const (mq 2)) (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1))))))
      fun _ => by simp only [RE.ev]; qeqA

/-- `(x−y)² + (u−v)² ≤ ‖a − b‖²`. -/
theorem sqd_le_norm (a b : Cx) :
    R.Le ((a.re + -b.re) * (a.re + -b.re) + (a.im + -b.im) * (a.im + -b.im)) (norm (a + -b) * norm (a + -b)) := by
  show R.Le _ ((R.abs (a.re + -b.re) + R.abs (a.im + -b.im)) * (R.abs (a.re + -b.re) + R.abs (a.im + -b.im)))
  iset p := a.re + -b.re
  iset q := a.im + -b.im
  have hp : R.Eqv (p * p) (R.abs p * R.abs p) := R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg p))) (R.abs_mul_eqv _ _)
  have hq : R.Eqv (q * q) (R.abs q * R.abs q) := R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg q))) (R.abs_mul_eqv _ _)
  have hpq : R.Le (R.ofQ 0) (R.abs p * R.abs q) := R.mul_nonneg (R.abs_nonneg _) (R.abs_nonneg _)
  refine R.le_trans (R.le_of_eqv (R.add_respects hp hq)) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.abs p * R.abs p + R.abs q * R.abs q))
    (R.add_le_add hpq hpq)) (R.le_of_eqv ?_)))
  · exact RE.eqv [R.abs p * R.abs p + R.abs q * R.abs q] (e1 := .var 0) (e2 := .add (.var 0) (.add (.const 0) (.const 0)))
      fun _ => by simp only [RE.ev]; qeqA
  · exact RE.eqv [R.abs p, R.abs q] (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 0) (.var 1))
      (.mul (.var 0) (.var 1)))) (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun _ => by simp only [RE.ev]; qeqA

/-- **`|I|² ≤ 2|P|² + 2‖I − P‖²`.** -/
theorem sq_dom (I P : Cx) :
    R.Le (norm (I * conj I)) (R.ofQ (mq 2) * (P * conj P).re + R.ofQ (mq 2) * (norm (I + -P) * norm (I + -P))) := by
  refine R.le_of_eqv_of_le (norm_mulconj I) (R.le_trans (R.add_le_add (sq_two I.re P.re) (sq_two I.im P.im)) ?_)
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm (mulconj_re P))))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (sqd_le_norm I P)))
  exact RE.eqv [P.re, P.im, (I.re + -P.re) * (I.re + -P.re), (I.im + -P.im) * (I.im + -P.im)]
    (e1 := .add (.add (.mul (.const (mq 2)) (.mul (.var 0) (.var 0))) (.mul (.const (mq 2)) (.var 2)))
      (.add (.mul (.const (mq 2)) (.mul (.var 1) (.var 1))) (.mul (.const (mq 2)) (.var 3))))
    (e2 := .add (.mul (.const (mq 2)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (.mul (.const (mq 2)) (.add (.var 2) (.var 3))))
    fun _ => by simp only [RE.ev]; qeqA

theorem TSh_resp (a : Nat → Cx) (x : Nat → R) (J : Nat) {t t' : R} (e : R.Eqv t t') : Eqv (TSh a x J t) (TSh a x J t') :=
  dsum_respects (fun j => mul_respects (eqv_refl _) (phH_resp1 e _)) J

theorem mulconj_resp {a b : Cx} (h : Eqv a b) : Eqv (a * conj a) (b * conj b) := mul_respects h (conj_resp h)

/-- `(ofR r * w).re = r · w.re`. -/
theorem ofR_mul_re (r : R) (w : Cx) : R.Eqv (ofR r * w).re (r * w.re) :=
  RE.eqv [r, w.re, w.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.var 0) (.var 1))
    fun _ => by simp only [RE.ev]; qeqA

section PlanchMain
variable (k : R → Cx) {M : Nat} {ωk : Nat → Nat} (hk : UCI k M ωk) {Bk : Nat} (hBk : ∀ u, R.Le (norm (k u)) (R.ofQ (mq Bk)))
  {E W q N S P Nn : Nat} (hE : E + 1 = W * W) (hW : 1 ≤ W) (hN : N + 1 = q * W + W) (hEN : E ≤ N)
  (hNn : Nn + 1 = S * W * P) (hS : 1 ≤ S) (hP : 1 ≤ P) (hSM : S ≤ M) (hNM : N + 1 ≤ M)
  {A : Nat} (hA : 1 ≤ A) (hAW : A ≤ W) (hAN : A < N + 1) (Kq : Nat)
  (hmesh : Q.Le (Q.abs (R.step (-mq S) (mq S) Nn)) (invSucc (ωFkP M Bk ωk (2 * Kq + 1))))

/-- The Riemann-sum error `ε`. -/
abbrev epsRS (S Kq : Nat) : R := R.ofQ (invSucc Kq * Q.abs (mq S - -mq S)) + R.ofQ (invSucc Kq * Q.abs (mq S - -mq S))

/-- The trigonometric sum at the nodes. -/
abbrev TSk (S Nn : Nat) (t : R) : Cx := TSh (aRS k S Nn) (xn S Nn) Nn t

/-- The Gaussian-weighted integrand `e^{−t²/W²}|TS(t)|²`. -/
abbrev GTk (E S Nn : Nat) (t : R) : Cx := gEa (R.ofQ (invSucc E)) t * (TSk k S Nn t * conj (TSk k S Nn t))

include hE hW hN hEN hNn hS hP hSM hNM hA hAW hAN hmesh in
/-- **Plancherel as an inequality**: `∫_{−A}^{A} |I(t)|² ≤ 2e R₀ Σ_j |k(x_j)Δ|² + 4A·(2ε²)`. -/
theorem planch_ineq {ω1 ω2 : Nat → Nat}
    (hI2 : UCI (fun t => IkP k hk hBk S hSM t * conj (IkP k hk hBk S hSM t)) A ω1)
    (hG : UCI (GTk k E S Nn) M ω2) {C : R} (hC : ∀ t, R.Le (GTk k E S Nn t).re C) :
    R.Le (intI _ hI2 (negmq_abs_le A) (mq_abs_le A)).re
      ((R.ofQ (mq 2) * R.exp (R.ofQ 1)) * (R0sp W E N P Nn * R.sumR (fun j => norm (aRS k S Nn j) * norm (aRS k S Nn j)) Nn) +
        (R.ofQ (mq 2) * (epsRS S Kq * epsRS S Kq)) * R.ofQ (mq A + -(-mq A))) := by
  have hAM : A ≤ M := by omega
  iset c1 := R.ofQ (mq 2) * R.exp (R.ofQ 1)
  iset c2 := R.ofQ (mq 2) * (epsRS S Kq * epsRS S Kq)
  iset g : R → Cx := fun t => ofR c1 * GTk k E S Nn t + ofR c2
  have hGA := uci_mono hG hAM
  have hg1 := uci_cmul (ofR c1) hGA
  have hg : UCI g A _ := uci_add hg1 (uciC (ofR c2) A)
  have hwnn : ∀ t, R.Le (R.ofQ 0) (TSk k S Nn t * conj (TSk k S Nn t)).re := fun t =>
    R.le_of_le_of_eqv (R.add_nonneg' (R.mul_self_nonneg _) (R.mul_self_nonneg _)) (R.eqv_symm (mulconj_re _))
  have hGre : ∀ t, R.Eqv (GTk k E S Nn t).re (R.exp (-(R.ofQ (invSucc E) * (t * t))) * (TSk k S Nn t * conj (TSk k S Nn t)).re) :=
    fun t => R.eqv_trans (mul_respects (gEa_ofR _ _) (eqv_refl _)).1 (ofR_mul_re _ _)
  -- step 1: the pointwise domination on `|t| ≤ A`
  have hdom : ∀ t, R.Le (R.abs t) (R.ofQ (mq A)) →
      R.Le (norm (IkP k hk hBk S hSM t * conj (IkP k hk hBk S hSM t))) (g t).re := by
    intro t ht
    have htM : R.Le (R.abs t) (R.ofQ (mq M)) := R.le_trans ht (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))
    have htW : R.Le (R.abs t) (R.ofQ (mq W)) := R.le_trans ht (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))
    iset Pt := RSc (fun u => FkP k (clM M t) u) (-mq S) (mq S) Nn
    have hPT : Eqv Pt (TSk k S Nn t) := eqv_trans (RS_TSh k S Nn (clM M t)) (TSh_resp _ _ _ (clM_fix htM))
    have hRS := IkP_RS k hk hBk S hSM Kq Nn hmesh t
    have he0 : R.Le (R.ofQ 0) (epsRS S Kq) := R.le_trans (norm_nonneg _) hRS
    have hsq : R.Le (norm (IkP k hk hBk S hSM t + -Pt) * norm (IkP k hk hBk S hSM t + -Pt)) (epsRS S Kq * epsRS S Kq) :=
      rmul_le2 hRS hRS he0 (norm_nonneg _)
    refine R.le_trans (sq_dom _ Pt) ?_
    refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_of_eqv (mulconj_resp hPT).1))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) hsq)) ?_
    -- `|TS|² ≤ e·e^{−t²/W²}|TS|²`
    have hge := e_gEa_ge hE htW
    have hw := hwnn t
    have hstep : R.Le ((TSk k S Nn t * conj (TSk k S Nn t)).re)
        (R.exp (R.ofQ 1) * (R.exp (-(R.ofQ (invSucc E) * (t * t))) * (TSk k S Nn t * conj (TSk k S Nn t)).re)) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [(TSk k S Nn t * conj (TSk k S Nn t)).re] (e1 := .var 0)
        (e2 := .mul (.const 1) (.var 0)) fun _ => by simp only [RE.ev]; qeqA)) (R.le_trans (R.mul_le_mul_nonneg hge hw) (R.le_of_eqv ?_))
      exact RE.eqv [R.exp (R.ofQ 1), R.exp (-(R.ofQ (invSucc E) * (t * t))), (TSk k S Nn t * conj (TSk k S Nn t)).re]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun _ => by simp only [RE.ev]; qeqA
    refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) hstep) (R.le_refl _)) (R.le_of_eqv ?_)
    show R.Eqv _ (ofR c1 * GTk k E S Nn t + ofR c2).re
    refine R.eqv_symm (R.eqv_trans (R.add_respects (R.eqv_trans (ofR_mul_re _ _) (R.mul_respects (R.eqv_refl _) (hGre t)))
      (R.eqv_refl _)) ?_)
    exact RE.eqv [R.exp (R.ofQ 1), R.exp (-(R.ofQ (invSucc E) * (t * t))), (TSk k S Nn t * conj (TSk k S Nn t)).re,
      epsRS S Kq * epsRS S Kq]
      (e1 := .add (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.var 1) (.var 2))) (.mul (.const (mq 2)) (.var 3)))
      (e2 := .add (.mul (.const (mq 2)) (.mul (.var 0) (.mul (.var 1) (.var 2)))) (.mul (.const (mq 2)) (.var 3)))
      fun _ => by simp only [RE.ev]; qeqA
  -- step 2: domination of the integral
  have hab : Q.Le (-mq A) (mq A) := by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  have d := intI_dom hI2 hg (negmq_abs_le A) (mq_abs_le A) hab hdom
  refine R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) d)) ?_
  -- step 3: linearity
  have lin := intI_add hg1 (uciC (ofR c2) A) hg (negmq_abs_le A) (mq_abs_le A)
  have lin1 := intI_cmul (ofR c1) hGA hg1 (negmq_abs_le A) (mq_abs_le A)
  have lin2 := intI_const (ofR c2) hA (negmq_abs_le A) (mq_abs_le A)
  refine R.le_of_eqv_of_le (R.eqv_trans lin.1 (R.add_respects (R.eqv_trans lin1.1 (ofR_mul_re _ _))
    (R.eqv_trans lin2.1 (ofR_mul_re _ _)))) ?_
  refine R.add_le_add (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _)) ?_) ?_
  · -- step 4: extend the interval and apply the Gaussian mean-value inequality
    have econg : Eqv (intI (GTk k E S Nn) hGA (negmq_abs_le A) (mq_abs_le A))
        (intI (GTk k E S Nn) hG (negmq_abs_le' hAM) (mq_abs_le' hAM)) := intI_congr _ _ _ _ _ _ fun _ => eqv_refl _
    have hfe : ∀ x y, R.Eqv x y → Eqv (GTk k E S Nn x) (GTk k E S Nn y) := fun x y e =>
      mul_respects (gEa_resp _ e) (mulconj_resp (TSh_resp _ _ _ e))
    have h0 : ∀ y, R.Le (R.ofQ (-mq (N + 1))) y → R.Le y (R.ofQ (mq (N + 1))) → R.Le (R.ofQ 0) (GTk k E S Nn y).re :=
      fun y _ _ => R.le_of_le_of_eqv (R.mul_nonneg (R.exp_nonneg _) (hwnn y)) (R.eqv_symm (hGre y))
    have ext := intI_re_ext hG hfe hA hAN hNM h0 hC
    have mv := gmvt_spaced hE hW hN hEN hNn hS hP (aRS k S Nn) Nn (Nat.le_refl _) hNM hG
    exact R.le_trans (R.le_of_eqv econg.1) (R.le_trans ext (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) mv)))
  · exact R.le_of_eqv (RE.eqv [c2] (e1 := .mul (.var 0) (.add (.const (mq A)) (.neg (.const (-mq A)))))
      (e2 := .mul (.var 0) (.const (mq A + -(-mq A)))) fun _ => Q.eqv_refl _)

end PlanchMain

end Cx

end TDLean.Constructive
