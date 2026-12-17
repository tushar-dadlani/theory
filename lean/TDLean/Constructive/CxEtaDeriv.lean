/-
  TDLean.Constructive.CxEtaDeriv -- `η = ζ − 1/(s−1)` is differentiable on `Re s ≥ 1/(j+1)`,
  including at `s = 1`.

  * `cₙ = E β` with `E = (n+1)^{−s}`, `β = 1 − X φ(L(s−1))`; the product rule
    `c(s+h) − c(s) − c'(s)h = R_E β(s+h) + E R_β + E' h (β(s+h) − β(s))` (`Cx.prod_alg`), with
    `c' = E' β + E β'`, `E' = −log(n+1) E`, `β' = −X φ'(w) L`.
  * `R_E` is bounded by the sharp `exp` remainder (`Cx.zterm_rem_gen`); `R_β` by the power
    series remainder of `φ` (`psum_rem`); `β(s+h) − β(s)` by a Lipschitz bound on `φ`
    (`Cx.phi_lip`). The extra factor `β = O(1/(n+1))` makes each piece
    `≤ C ‖h‖² (n+1)^{−1−δ/2}` on the strip `Re s ≥ δ` (`Cx.cterm_rem`).
  * **`η` is differentiable** on `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S` (`Cx.eta_hasDeriv`), with
    `η' = Σ cₙ'` (`Cx.etaD`) and an explicit modulus. Since the strip contains `s = 1`, this
    is the regular part of `ζ` at its pole: `ζ(s) = 1/(s−1) + η(s)` with `η` differentiable
    at `1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Exponents on the strip -/

/-- `−σ a + c a − a ≤ −(1 + δ/2) a` for `σ ≥ δ`, `δ − c − δ/2 = d ≥ 0`, `a ≥ 0`. -/
theorem expo_strip {j : Nat} {σ a : R} (c d : Q) (hd : Q.Le 0 d)
    (hc : Q.Eqv (invSucc j + -c + -invSucc (2 * j + 1)) d) (hs : R.Le (R.ofQ (invSucc j)) σ)
    (ha : R.Le (R.ofQ 0) a) :
    R.Le (-(σ * a) + (R.ofQ c * a + -a)) (-((R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) * a)) := by
  refine R.le_trans (R.add_le_add (R.neg_le_neg (R.mul_le_mul_nonneg hs ha)) (R.le_refl _)) ?_
  refine R.le_of_eqv_of_le (RE.eqv [a]
    (e1 := .add (.neg (.mul (.const (invSucc j)) (.var 0))) (.add (.mul (.const c) (.var 0))
      (.neg (.var 0))))
    (e2 := .add (.neg (.mul (.add (.const 1) (.const (invSucc (2 * j + 1)))) (.var 0)))
      (.neg (.mul (.const (invSucc j + -c + -invSucc (2 * j + 1))) (.var 0)))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; generalize invSucc j = A; generalize c = C
      generalize invSucc (2 * j + 1) = B
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring) ?_
  refine R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.le_of_le_of_eqv (R.neg_le_neg
    (R.ofQ_mul_nonneg (Q.le_of_le_of_eqv hd (Q.eqv_symm hc)) ha)) (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide))) (RE.eqv
    [(R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) * a] (e1 := .add (.neg (.var 0)) (.const 0))
    (e2 := .neg (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)

/-- `(n+1)^{−σ} e^{c log(n+1)} / (n+1) ≤ (n+1)^{−1−δ/2}` on the strip. -/
theorem comb_strip {j : Nat} {σ : R} (hs : R.Le (R.ofQ (invSucc j)) σ) (c d : Q) (hd : Q.Le 0 d)
    (hc : Q.Eqv (invSucc j + -c + -invSucc (2 * j + 1)) d) (n : Nat) :
    R.Le (R.exp (-(σ * R.lnat n)) * (R.exp (R.ofQ c * R.lnat n) * R.ofQ (invSucc n)))
      (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n) :=
  R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.eqv_symm (R.exp_neg_lnat n))) (R.eqv_symm (R.exp_add _ _))))
    (R.le_of_eqv_of_le (R.eqv_symm (R.exp_add _ _)) (R.exp_mono
      (expo_strip c d hd hc hs (R.lnat_nonneg n))))

theorem hc_half (j : Nat) :
    Q.Eqv (invSucc j + -invSucc (2 * j + 1) + -invSucc (2 * j + 1)) 0 := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, invSucc, Int.natCast_mul,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

theorem hc_eighth (j : Nat) :
    Q.Eqv (invSucc j + -invSucc (8 * j + 7) + -invSucc (2 * j + 1))
      (ofInt 3 * invSucc (8 * j + 7)) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, ofInt,
    Int.natCast_mul]; first | iring | (push_cast; iring)

theorem d8_nonneg (j : Nat) : Q.Le 0 (ofInt 3 * invSucc (8 * j + 7)) :=
  Q.mul_nonneg (ofInt_nonneg 3) (invSucc_nonneg _)

/-! ## The `exp` factor on the strip -/

/-- `‖(n+1)^{−s−h} − (n+1)^{−s} + log(n+1)(n+1)^{−s} h‖ ≤ C₀ ‖h‖² (n+1)^{−σ} e^{(δ/2) log(n+1)}`,
  with no half-plane assumption. -/
theorem zterm_rem_gen {j : Nat} {s h : Cx} (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3))))
    (n : Nat) :
    R.Le (norm (npow (s + h) n + -npow s n + -(gterm s n * h)))
      (R.ofQ (mq (zC0 j)) * (norm h * norm h) * (R.exp (-(s.re * R.lnat n)) *
        R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n))) := by
  have ha := R.lnat_nonneg n
  have hid : Eqv (npow (s + h) n + -npow s n + -(gterm s n * h))
      (npow s n * (exp (-(h * ofR (R.lnat n))) + -(ofR (R.ofQ 1) + -(h * ofR (R.lnat n))))) :=
    eqv_trans (add_respects (add_respects (eqv_trans (exp_respects (neg_dist_alg _ _ _))
      (exp_add _ _)) (eqv_refl _)) (eqv_refl _)) (term_id_alg _ _ _ _)
  have hw : R.Le (norm (-(h * ofR (R.lnat n)))) (norm h * R.lnat n) :=
    R.le_of_eqv_of_le (norm_neg _) (norm_mul_ofR_le h ha)
  have hrem := exp_rem_sharp (-(h * ofR (R.lnat n)))
  have hE := norm_npow_le s n
  have hlog := R.lnat_le_exp (8 * j + 7) n
  have hx0 := norm_nonneg (-(h * ofR (R.lnat n)))
  have hh0 := norm_nonneg h
  have hP0 := R.ofQ_mul_nonneg (ofInt_nonneg 2) (R.rpow_nonneg s.re n)
  refine R.le_of_eqv_of_le (norm_respects hid) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg hE (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left' hP0 hrem) ?_)))
  have hy : R.Le (norm h * R.lnat n) (R.ofQ (invSucc (4 * j + 3)) * R.lnat n) :=
    R.mul_le_mul_nonneg hh ha
  unfold R.rpowNeg at hP0 ⊢
  generalize norm (-(h * ofR (R.lnat n))) = x at hw hx0 ⊢
  have s1 : R.Le (x * x * R.exp x) ((norm h * R.lnat n) * (norm h * R.lnat n) *
      R.exp (R.ofQ (invSucc (4 * j + 3)) * R.lnat n)) :=
    R.le_trans (R.mul_le_mul_nonneg (R.sq_le hx0 hw) (R.exp_nonneg _))
      (R.mul_le_mul_left' (R.mul_self_nonneg _) (R.exp_mono (R.le_trans hw hy)))
  have s2 := R.sq_le ha hlog
  have hEx2 := R.exp_add (R.ofQ (invSucc (8 * j + 7)) * R.lnat n)
    (R.ofQ (invSucc (8 * j + 7)) * R.lnat n + R.ofQ (invSucc (4 * j + 3)) * R.lnat n)
  have hEx3 := R.exp_add (R.ofQ (invSucc (8 * j + 7)) * R.lnat n)
    (R.ofQ (invSucc (4 * j + 3)) * R.lnat n)
  have hsum := R.exp_respects (RE.eqv [R.lnat n]
    (e1 := .add (.mul (.const (invSucc (8 * j + 7))) (.var 0)) (.add (.mul
      (.const (invSucc (8 * j + 7))) (.var 0)) (.mul (.const (invSucc (4 * j + 3))) (.var 0))))
    (e2 := .mul (.const (invSucc (2 * j + 1))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = y
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc, Int.natCast_mul]
      first | iring | (push_cast; iring))
  have he0 := R.exp_nonneg (R.ofQ (invSucc (8 * j + 7)) * R.lnat n)
  have hr0 := R.exp_nonneg (R.ofQ (invSucc (4 * j + 3)) * R.lnat n)
  generalize R.exp (R.ofQ (invSucc (8 * j + 7)) * R.lnat n) = e at s2 hEx2 hEx3 he0
  generalize R.exp (R.ofQ (invSucc (4 * j + 3)) * R.lnat n) = Er at s1 hEx3 hr0
  generalize R.exp (-(s.re * R.lnat n)) = P at hP0 ⊢
  generalize norm h = H at hh0 s1 ⊢
  generalize R.lnat n = a at ha s1 s2 hEx2 hEx3 hsum ⊢
  refine R.le_trans (R.mul_le_mul_left' hP0 s1) (R.le_trans (R.mul_le_mul_left' hP0
    (R.mul_le_mul_nonneg (R.le_of_eqv_of_le (RE.eqv [H, a] (e1 := .mul (.mul (.var 0) (.var 1))
      (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      fun v => by qring) (R.mul_le_mul_left' (R.mul_self_nonneg H) s2)) hr0)) ?_)
  have hee : R.Eqv (e * (e * Er)) (R.exp (R.ofQ (invSucc (2 * j + 1)) * a)) :=
    R.eqv_trans (R.eqv_symm (R.eqv_trans hEx2 (R.mul_respects (R.eqv_refl e) hEx3))) hsum
  refine R.le_of_eqv (R.eqv_trans (RE.eqv [P, H, e, Er]
    (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.mul (.mul (.var 1) (.var 1))
      (.mul (.mul (.const (mq (8 * j + 8))) (.var 2)) (.mul (.const (mq (8 * j + 8))) (.var 2))))
      (.var 3)))
    (e2 := .mul (.mul (.const (mq (zC0 j))) (.mul (.var 1) (.var 1)))
      (.mul (.var 0) (.mul (.var 2) (.mul (.var 2) (.var 3))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv zC0; simp only [mul_num, mul_den, mq, ofInt,
        Int.natCast_mul]; first | iring | (push_cast; iring))
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl P) hee)))

/-! ## `φ'` -/

/-- `φ'(w) = Σ (k+1) (−1)^{k+1}/(k+2)! wᵏ`. -/
def phiD (w : Cx) : Cx := psum (dCoeffs phiCoef) 1 (dCoeffs_exp phi_exp) w

theorem phiD_respects {w w' : Cx} (h : Eqv w w') : Eqv (phiD w) (phiD w') := psum_respects _ h

/-- The constants of `φ` on `‖w‖ ≤ M`: `Cd = Cbd M + 2` (for `φ'`), `Cr = Cbd (4M)` (remainder). -/
def phCd (M : Nat) : Nat := Cbd M + 2
def phCr (M : Nat) : Nat := Cbd (2 * (2 * M))

theorem phiD_le {M : Nat} {w : Cx} (hw : R.Le (norm w) (R.ofQ (mq M))) :
    R.Le (norm (phiD w)) (R.ofQ (mq (phCd M))) := by
  have h := psum_norm (dCoeffs_exp phi_exp) hw
  rw [Nat.one_mul] at h
  exact h

theorem phi_rem {M : Nat} (hM : 1 ≤ M) {w k : Cx} (hw : R.Le (norm w) (R.ofQ (mq M)))
    (hk : R.Le (norm k) (R.ofQ (mq M))) :
    R.Le (norm (phi (w + k) + -phi w + -(phiD w * k))) (R.ofQ (mq (phCr M)) * (norm k * norm k)) :=
  R.le_of_le_of_eqv (psum_rem phi_exp hM hw hk) (R.mul_respects (R.ofQ_eqv (by
    unfold Q.Eqv phCr; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast
    iring)) (R.eqv_refl _))

theorem lip_split (P1 P0 D k : Cx) : Eqv (P1 + -P0) ((P1 + -P0 + -(D * k)) + D * k) :=
  ⟨RE.eqv [P1.re, P1.im, P0.re, P0.im, D.re, D.im, k.re, k.im]
    (e1 := (.add (.var 0) (.neg (.var 2))))
    (e2 := (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg
      (.mul (.var 5) (.var 7)))))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var
      7))))))
    fun v => by qring,
  RE.eqv [P1.re, P1.im, P0.re, P0.im, D.re, D.im, k.re, k.im]
    (e1 := (.add (.var 1) (.neg (.var 3))))
    (e2 := (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.var 7)) (.mul
      (.var 5) (.var 6))))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))
    fun v => by qring⟩

/-- **`φ` is Lipschitz**: `‖φ(w+k) − φ(w)‖ ≤ (Cd + Cr) ‖k‖` for `‖w‖ ≤ M`, `‖k‖ ≤ 1`. -/
theorem phi_lip {M : Nat} (hM : 1 ≤ M) {w k : Cx} (hw : R.Le (norm w) (R.ofQ (mq M)))
    (hk : R.Le (norm k) (R.ofQ (mq 1))) :
    R.Le (norm (phi (w + k) + -phi w)) (R.ofQ (mq (phCd M + phCr M)) * norm k) := by
  have hkM := R.le_mq_up hk hM
  have hk0 := norm_nonneg k
  refine R.le_of_eqv_of_le (norm_respects (lip_split _ _ (phiD w) k)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add (phi_rem hM hw hkM) (R.le_trans (norm_mul_le _ _)
      (R.mul_le_mul_nonneg (phiD_le hw) hk0))) ?_))
  have hkk : R.Le (norm k * norm k) (R.ofQ (mq 1) * norm k) := R.mul_le_mul_nonneg hk hk0
  refine R.le_trans (R.add_le_add (R.mul_le_mul_ofQ (ofInt_nonneg _) hkk) (R.le_refl _)) ?_
  generalize norm k = κ
  exact R.le_of_eqv (RE.eqv [κ] (e1 := .add (.mul (.const (mq (phCr M)))
    (.mul (.const (mq 1)) (.var 0))) (.mul (.const (mq (phCd M))) (.var 0)))
    (e2 := .mul (.const (mq (phCd M + phCr M))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = u
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]
      first | iring | (push_cast; iring))

/-! ## The bracket factor -/

theorem norm_xgap_le (n : Nat) : R.Le (norm (ofR (xgap n))) (R.ofQ 1) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (xgap_nonneg n))) (xgap_le_one n)

theorem norm_ofR_lgap (n : Nat) : R.Le (norm (ofR (lgap n))) (R.ofQ (invSucc n)) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (lgap_nonneg n))) (R.lnat_gap_up n)

/-- `k = L(n) h`. -/
def kgap (h : Cx) (n : Nat) : Cx := ofR (lgap n) * h

theorem kgap_le (h : Cx) (n : Nat) : R.Le (norm (kgap h n)) (R.ofQ (invSucc n) * norm h) :=
  R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (norm_ofR_lgap n) (norm_nonneg h))

theorem kgap_le_one {h : Cx} (hh : R.Le (norm h) (R.ofQ 1)) (n : Nat) :
    R.Le (norm (kgap h n)) (R.ofQ (mq 1)) :=
  R.le_trans (kgap_le h n) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg n)) hh)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc n)) (.const 1))
      (e2 := .const (invSucc n)) fun v => by simp only [RE.ev]; exact qmul_one _))
      (R.ofQ_le (Q.le_of_le_of_eqv (invSucc_le_one n) (by
        unfold Q.Eqv; simp only [mq, ofInt]; decide)))))

theorem w_step_alg (Lr s h : Cx) :
    Eqv (Lr * ((s + h) + -ofR (R.ofQ 1))) (Lr * (s + -ofR (R.ofQ 1)) + Lr * h) :=
  ⟨RE.eqv [Lr.re, Lr.im, s.re, s.im, h.re, h.im]
    (e1 := (.add (.mul (.var 0) (.add (.add (.var 2) (.var 4)) (.neg (.const 1)))) (.neg (.mul
      (.var 1) (.add (.add (.var 3) (.var 5)) (.neg (.const 0)))))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.var 2) (.neg (.const 1)))) (.neg (.mul (.var 1)
      (.add (.var 3) (.neg (.const 0)))))) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1)
      (.var 5))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [Lr.re, Lr.im, s.re, s.im, h.re, h.im]
    (e1 := (.add (.mul (.var 0) (.add (.add (.var 3) (.var 5)) (.neg (.const 0)))) (.mul (.var 1)
      (.add (.add (.var 2) (.var 4)) (.neg (.const 1))))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.var 3) (.neg (.const 0)))) (.mul (.var 1) (.add
      (.var 2) (.neg (.const 1))))) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem wgap_step (s h : Cx) (n : Nat) : Eqv (wgap (s + h) n) (wgap s n + kgap h n) :=
  w_step_alg _ _ _

/-- `β'(s) = −X φ'(w) L`. -/
def bD (s : Cx) (n : Nat) : Cx := -(ofR (xgap n) * (phiD (wgap s n) * ofR (lgap n)))

theorem bD_le {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (bD s n)) (R.ofQ (mq (phCd (S + 1))) * R.ofQ (invSucc n)) :=
  R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg (norm_xgap_le n) (norm_nonneg _)) (R.le_of_eqv_of_le (RE.eqv
      [norm (phiD (wgap s n) * ofR (lgap n))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
      fun v => by simp only [RE.ev]; exact one_mul' _) (R.le_trans (norm_mul_le _ _)
        (R.le_trans (R.mul_le_mul_nonneg (phiD_le (wgap_le' hS n)) (norm_nonneg _))
          (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (norm_ofR_lgap n)))))))

theorem bdiff_alg (X P1 P0 : Cx) :
    Eqv ((ofR (R.ofQ 1) + -(X * P1)) + -(ofR (R.ofQ 1) + -(X * P0))) (-(X * (P1 + -P0))) :=
  ⟨RE.eqv [X.re, X.im, P1.re, P1.im, P0.re, P0.im]
    (e1 := (.add (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var
      3)))))) (.neg (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1)
      (.var 5)))))))))
    (e2 := (.neg (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add
      (.var 3) (.neg (.var 5))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [X.re, X.im, P1.re, P1.im, P0.re, P0.im]
    (e1 := (.add (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
      (.neg (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))))
    (e2 := (.neg (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var
      2) (.neg (.var 4)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem rbeta_alg (X P1 P0 D Lr h : Cx) :
    Eqv ((ofR (R.ofQ 1) + -(X * P1)) + -(ofR (R.ofQ 1) + -(X * P0)) + -((-(X * (D * Lr))) * h))
      (-(X * (P1 + -P0 + -(D * (Lr * h))))) :=
  ⟨RE.eqv [X.re, X.im, P1.re, P1.im, P0.re, P0.im, D.re, D.im, Lr.re, Lr.im, h.re, h.im]
    (e1 := (.add (.add (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1)
      (.var 3)))))) (.neg (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var
      1) (.var 5)))))))) (.neg (.add (.mul (.neg (.add (.mul (.var 0) (.add (.mul (.var 6) (.var
      8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.var 1) (.add (.mul (.var 6) (.var 9))
      (.mul (.var 7) (.var 8))))))) (.var 10)) (.neg (.mul (.neg (.add (.mul (.var 0) (.add (.mul
      (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.var 1) (.add (.mul (.var 6) (.var 8))
      (.neg (.mul (.var 7) (.var 9))))))) (.var 11)))))))
    (e2 := (.neg (.add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.mul
      (.var 6) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul
      (.var 7) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10))))))))) (.neg (.mul (.var
      1) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.mul (.var 6) (.add (.mul (.var 8)
      (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 7) (.add (.mul (.var 8) (.var 10)) (.neg
      (.mul (.var 9) (.var 11)))))))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [X.re, X.im, P1.re, P1.im, P0.re, P0.im, D.re, D.im, Lr.re, Lr.im, h.re, h.im]
    (e1 := (.add (.add (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var
      2))))) (.neg (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var
      4))))))) (.neg (.add (.mul (.neg (.add (.mul (.var 0) (.add (.mul (.var 6) (.var 8)) (.neg
      (.mul (.var 7) (.var 9))))) (.neg (.mul (.var 1) (.add (.mul (.var 6) (.var 9)) (.mul (.var
      7) (.var 8))))))) (.var 11)) (.mul (.neg (.add (.mul (.var 0) (.add (.mul (.var 6) (.var 9))
      (.mul (.var 7) (.var 8)))) (.mul (.var 1) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var
      7) (.var 9))))))) (.var 10))))))
    (e2 := (.neg (.add (.mul (.var 0) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.mul
      (.var 6) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 7) (.add
      (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))))))) (.mul (.var 1) (.add (.add
      (.var 2) (.neg (.var 4))) (.neg (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 10)) (.neg
      (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 7) (.add (.mul (.var 8) (.var 11)) (.mul
      (.var 9) (.var 10))))))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem bracket_step (s h : Cx) (n : Nat) :
    Eqv (bracket (s + h) n) (ofR (R.ofQ 1) + -(ofR (xgap n) * phi (wgap s n + kgap h n))) :=
  add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _)
    (phi_respects (wgap_step s h n))))

/-- `‖β(s+h) − β(s)‖ ≤ Lip ‖h‖/(n+1)`. -/
theorem bracket_diff {S : Nat} {s h : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hh : R.Le (norm h) (R.ofQ 1)) (n : Nat) :
    R.Le (norm (bracket (s + h) n + -bracket s n))
      (R.ofQ (mq (phCd (S + 1) + phCr (S + 1))) * (R.ofQ (invSucc n) * norm h)) :=
  R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (bracket_step s h n) (eqv_refl _))
    (bdiff_alg _ _ _))) (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _)
      (R.le_trans (R.mul_le_mul_nonneg (norm_xgap_le n) (norm_nonneg _)) (R.le_of_eqv_of_le
        (RE.eqv [norm (phi (wgap s n + kgap h n) + -phi (wgap s n))]
          (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
            simp only [RE.ev]; exact one_mul' _)
        (R.le_trans (phi_lip (Nat.le_add_left 1 S) (wgap_le' hS n) (kgap_le_one hh n))
          (R.mul_le_mul_ofQ (ofInt_nonneg _) (kgap_le h n)))))))

/-- `‖β(s+h) − β(s) − β'(s) h‖ ≤ Cr ‖h‖²/(n+1)`. -/
theorem bracket_rem {S : Nat} {s h : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hh : R.Le (norm h) (R.ofQ 1)) (n : Nat) :
    R.Le (norm (bracket (s + h) n + -bracket s n + -(bD s n * h)))
      (R.ofQ (mq (phCr (S + 1))) * (R.ofQ (invSucc n) * (norm h * norm h))) := by
  have hk := kgap_le h n
  have hk0 := norm_nonneg (kgap h n)
  have hh0 := norm_nonneg h
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (add_respects
    (bracket_step s h n) (eqv_refl _)) (eqv_refl _)) (rbeta_alg _ _ _ _ _ _)))
    (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_trans
      (R.mul_le_mul_nonneg (norm_xgap_le n) (norm_nonneg _)) (R.le_of_eqv_of_le (RE.eqv
        [norm (phi (wgap s n + kgap h n) + -phi (wgap s n) + -(phiD (wgap s n) * kgap h n))]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
          simp only [RE.ev]; exact one_mul' _)
        (R.le_trans (phi_rem (Nat.le_add_left 1 S) (wgap_le' hS n)
          (R.le_mq_up (kgap_le_one hh n) (Nat.le_add_left 1 S))) ?_)))))
  refine R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans (R.sq_le hk0 hk) ?_)
  generalize norm h = H at hh hh0 ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [H]
    (e1 := .mul (.mul (.const (invSucc n)) (.var 0)) (.mul (.const (invSucc n)) (.var 0)))
    (e2 := .mul (.const (invSucc n)) (.mul (.var 0) (.mul (.const (invSucc n)) (.var 0))))
    fun v => by qring)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg n))
      (R.mul_le_mul_left' hh0 (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one n)) hh0)
        (R.le_of_eqv (RE.eqv [H] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
          simp only [RE.ev]; exact one_mul' _)))))

/-! ## The terms of `η'` and the per-term remainder -/

/-- `c'ₙ(s) = E' β + E β'`. -/
def cD (s : Cx) (n : Nat) : Cx := gterm s n * bracket s n + npow s n * bD s n

theorem cD_respects {s s' : Cx} (h : Eqv s s') (n : Nat) : Eqv (cD s n) (cD s' n) :=
  add_respects (mul_respects (gterm_respects h n) (add_respects (eqv_refl _) (neg_respects
    (mul_respects (eqv_refl _) (phi_respects (mul_respects (eqv_refl _)
      (add_respects h (eqv_refl _)))))))) (mul_respects (npow_respects h n) (neg_respects
        (mul_respects (eqv_refl _) (mul_respects (phiD_respects (mul_respects (eqv_refl _)
          (add_respects h (eqv_refl _)))) (eqv_refl _)))))

theorem prod_alg (E1 E b1 b g d h : Cx) :
    Eqv (E1 * b1 + -(E * b) + -((g * b + E * d) * h))
      ((E1 + -E + -(g * h)) * b1 + (E * (b1 + -b + -(d * h)) + (g * h) * (b1 + -b))) :=
  ⟨RE.eqv [E1.re, E1.im, E.re, E.im, b1.re, b1.im, b.re, b.im, g.re, g.im, d.re, d.im, h.re,
      h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add
      (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))) (.neg (.add (.mul (.add (.add
      (.mul (.var 8) (.var 6)) (.neg (.mul (.var 9) (.var 7)))) (.add (.mul (.var 2) (.var 10))
      (.neg (.mul (.var 3) (.var 11))))) (.var 12)) (.neg (.mul (.add (.add (.mul (.var 8) (.var
      7)) (.mul (.var 9) (.var 6))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10))))
      (.var 13)))))))
    (e2 := (.add (.add (.mul (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 8)
      (.var 12)) (.neg (.mul (.var 9) (.var 13)))))) (.var 4)) (.neg (.mul (.add (.add (.var 1)
      (.neg (.var 3))) (.neg (.add (.mul (.var 8) (.var 13)) (.mul (.var 9) (.var 12))))) (.var
      5)))) (.add (.add (.mul (.var 2) (.add (.add (.var 4) (.neg (.var 6))) (.neg (.add (.mul
      (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))))) (.neg (.mul (.var 3) (.add (.add
      (.var 5) (.neg (.var 7))) (.neg (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var
      12)))))))) (.add (.mul (.add (.mul (.var 8) (.var 12)) (.neg (.mul (.var 9) (.var 13))))
      (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.add (.mul (.var 8) (.var 13)) (.mul (.var 9)
      (.var 12))) (.add (.var 5) (.neg (.var 7)))))))))
    fun v => by qring,
  RE.eqv [E1.re, E1.im, E.re, E.im, b1.re, b1.im, b.re, b.im, g.re, g.im, d.re, d.im, h.re,
      h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul
      (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))) (.neg (.add (.mul (.add (.add (.mul (.var 8)
      (.var 6)) (.neg (.mul (.var 9) (.var 7)))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var
      3) (.var 11))))) (.var 13)) (.mul (.add (.add (.mul (.var 8) (.var 7)) (.mul (.var 9) (.var
      6))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))) (.var 12))))))
    (e2 := (.add (.add (.mul (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 8)
      (.var 12)) (.neg (.mul (.var 9) (.var 13)))))) (.var 5)) (.mul (.add (.add (.var 1) (.neg
      (.var 3))) (.neg (.add (.mul (.var 8) (.var 13)) (.mul (.var 9) (.var 12))))) (.var 4)))
      (.add (.add (.mul (.var 2) (.add (.add (.var 5) (.neg (.var 7))) (.neg (.add (.mul (.var 10)
      (.var 13)) (.mul (.var 11) (.var 12)))))) (.mul (.var 3) (.add (.add (.var 4) (.neg (.var
      6))) (.neg (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13)))))))) (.add
      (.mul (.add (.mul (.var 8) (.var 12)) (.neg (.mul (.var 9) (.var 13)))) (.add (.var 5) (.neg
      (.var 7)))) (.mul (.add (.mul (.var 8) (.var 13)) (.mul (.var 9) (.var 12))) (.add (.var 4)
      (.neg (.var 6))))))))
    fun v => by qring⟩

theorem gterm_le' (j : Nat) (s : Cx) (n : Nat) :
    R.Le (norm (gterm s n)) ((R.ofQ (mq (8 * j + 8)) * R.exp (R.ofQ (invSucc (8 * j + 7)) *
      R.lnat n)) * (R.ofQ (mq 2) * R.exp (-(s.re * R.lnat n)))) :=
  R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg
      (R.lnat_nonneg n)))) (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left' (R.lnat_nonneg n)
        (norm_npow_le s n)) (R.mul_le_mul_nonneg (R.lnat_le_exp (8 * j + 7) n)
          (R.ofQ_mul_nonneg (ofInt_nonneg 2) (R.exp_nonneg _))))))

/-- The per-term constant `C₀ Kb + 2 Cr + 2 (8j+8) Lip`. -/
def eK (j S : Nat) : Nat :=
  zC0 j * Kb S + 2 * phCr (S + 1) + 2 * (8 * j + 8) * (phCd (S + 1) + phCr (S + 1))

theorem comb_t1 {j S n : Nat} {nRE nb1 H P e' Q1 : R} (hP0 : R.Le (R.ofQ 0) P)
    (he0 : R.Le (R.ofQ 0) e') (r1 : R.Le nRE (R.ofQ (mq (zC0 j)) * (H * H) * (P * e')))
    (b1 : R.Le nb1 (R.ofQ (mq (Kb S) * invSucc n))) (hb1 : R.Le (R.ofQ 0) nb1)
    (c1 : R.Le (P * (e' * R.ofQ (invSucc n))) Q1) :
    R.Le (nRE * nb1) (R.ofQ (mq (zC0 j * Kb S)) * (H * H) * Q1) := by
  have hH := R.mul_self_nonneg H
  refine R.le_trans (R.mul_le_mul_nonneg r1 hb1) (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg
    (R.ofQ_mul_nonneg (ofInt_nonneg _) hH) (R.mul_nonneg hP0 he0)) b1) (R.le_of_eqv_of_le ?_
      (R.mul_le_mul_left' (R.ofQ_mul_nonneg (ofInt_nonneg _) hH) c1)))
  exact RE.eqv [H, P, e'] (e1 := .mul (.mul (.mul (.const (mq (zC0 j)))
    (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 2))) (.const (mq (Kb S) * invSucc n)))
    (e2 := .mul (.mul (.const (mq (zC0 j * Kb S))) (.mul (.var 0) (.var 0)))
      (.mul (.var 1) (.mul (.var 2) (.const (invSucc n))))) fun v => by
      simp only [RE.ev]; generalize invSucc n = I; generalize v 0 = x; generalize v 1 = y
      generalize v 2 = z
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem comb_t2 {S n : Nat} {nE nRb H P Q1 : R} (hP0 : R.Le (R.ofQ 0) P)
    (hE : R.Le nE (R.ofQ (mq 2) * P))
    (rb : R.Le nRb (R.ofQ (mq (phCr (S + 1))) * (R.ofQ (invSucc n) * (H * H))))
    (hRb : R.Le (R.ofQ 0) nRb) (c2' : R.Le (P * R.ofQ (invSucc n)) Q1) :
    R.Le (nE * nRb) (R.ofQ (mq (2 * phCr (S + 1))) * (H * H) * Q1) := by
  have hH := R.mul_self_nonneg H
  refine R.le_trans (R.mul_le_mul_nonneg hE hRb) (R.le_trans (R.mul_le_mul_left' (R.ofQ_mul_nonneg
    (ofInt_nonneg _) hP0) rb) (R.le_of_eqv_of_le ?_
      (R.mul_le_mul_left' (R.ofQ_mul_nonneg (ofInt_nonneg _) hH) c2')))
  exact RE.eqv [H, P]
    (e1 := .mul (.mul (.const (mq 2)) (.var 1)) (.mul (.const (mq (phCr (S + 1))))
      (.mul (.const (invSucc n)) (.mul (.var 0) (.var 0)))))
    (e2 := .mul (.mul (.const (mq (2 * phCr (S + 1)))) (.mul (.var 0) (.var 0)))
      (.mul (.var 1) (.const (invSucc n)))) fun v => by
      simp only [RE.ev]; generalize invSucc n = I; generalize v 0 = x; generalize v 1 = y
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem comb_t3 {j S n : Nat} {ng nbd H P e8 Q1 : R} (hP0 : R.Le (R.ofQ 0) P)
    (he8 : R.Le (R.ofQ 0) e8) (hh0 : R.Le (R.ofQ 0) H)
    (hg : R.Le ng ((R.ofQ (mq (8 * j + 8)) * e8) * (R.ofQ (mq 2) * P)))
    (bd : R.Le nbd (R.ofQ (mq (phCd (S + 1) + phCr (S + 1))) * (R.ofQ (invSucc n) * H)))
    (hbd : R.Le (R.ofQ 0) nbd) (c2 : R.Le (P * (e8 * R.ofQ (invSucc n))) Q1) :
    R.Le ((ng * H) * nbd)
      (R.ofQ (mq (2 * (8 * j + 8) * (phCd (S + 1) + phCr (S + 1)))) * (H * H) * Q1) := by
  have hH := R.mul_self_nonneg H
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hg hh0) hbd) (R.le_trans
    (R.mul_le_mul_left' (R.mul_nonneg (R.mul_nonneg (R.ofQ_mul_nonneg (ofInt_nonneg _) he8)
      (R.ofQ_mul_nonneg (ofInt_nonneg _) hP0)) hh0) bd) (R.le_of_eqv_of_le ?_
        (R.mul_le_mul_left' (R.ofQ_mul_nonneg (ofInt_nonneg _) hH) c2)))
  exact RE.eqv [H, P, e8]
    (e1 := .mul (.mul (.mul (.mul (.const (mq (8 * j + 8))) (.var 2))
      (.mul (.const (mq 2)) (.var 1))) (.var 0))
      (.mul (.const (mq (phCd (S + 1) + phCr (S + 1)))) (.mul (.const (invSucc n)) (.var 0))))
    (e2 := .mul (.mul (.const (mq (2 * (8 * j + 8) * (phCd (S + 1) + phCr (S + 1)))))
      (.mul (.var 0) (.var 0))) (.mul (.var 1) (.mul (.var 2) (.const (invSucc n)))))
    fun v => by
      simp only [RE.ev]; generalize invSucc n = I; generalize v 0 = x; generalize v 1 = y
      generalize v 2 = z; generalize phCd (S + 1) = A; generalize phCr (S + 1) = B
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem comb_sum (j S : Nat) (H Q1 : R) :
    R.Eqv (R.ofQ (mq (zC0 j * Kb S)) * (H * H) * Q1 +
      (R.ofQ (mq (2 * phCr (S + 1))) * (H * H) * Q1 +
        R.ofQ (mq (2 * (8 * j + 8) * (phCd (S + 1) + phCr (S + 1)))) * (H * H) * Q1))
      (R.ofQ (mq (eK j S)) * (H * H) * Q1) :=
  RE.eqv [H, Q1] (e1 := .add (.mul (.mul (.const (mq (zC0 j * Kb S)))
    (.mul (.var 0) (.var 0))) (.var 1)) (.add (.mul (.mul (.const (mq (2 * phCr (S + 1))))
      (.mul (.var 0) (.var 0))) (.var 1)) (.mul (.mul (.const (mq (2 * (8 * j + 8) *
        (phCd (S + 1) + phCr (S + 1))))) (.mul (.var 0) (.var 0))) (.var 1))))
    (e2 := .mul (.mul (.const (mq (eK j S))) (.mul (.var 0) (.var 0))) (.var 1)) fun v => by
      simp only [RE.ev]; unfold eK; generalize zC0 j = A; generalize Kb S = B
      generalize phCr (S + 1) = C; generalize phCd (S + 1) = D; generalize v 0 = x
      generalize v 1 = y
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]
      first | iring | (push_cast; iring)

theorem le_e8_inv {e8 : R} (he1 : R.Le (R.ofQ 1) e8) (n : Nat) :
    R.Le (R.ofQ (invSucc n)) (e8 * R.ofQ (invSucc n)) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc n)) (e2 := .mul (.const 1)
    (.const (invSucc n))) fun v => by simp only [RE.ev]; exact Q.eqv_symm (one_mul' _))
    (R.mul_le_mul_nonneg he1 (R.ofQ_le (invSucc_nonneg n)))

/-- **The per-term remainder of `η`**: `≤ eK ‖h‖² (n+1)^{−1−δ/2}` on the strip. -/
theorem cterm_rem {j S : Nat} {s h : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hSh : R.Le (norm (s + h)) (R.ofQ (mq S)))
    (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) (n : Nat) :
    R.Le (norm (cterm (s + h) n + -cterm s n + -(cD s n * h)))
      (R.ofQ (mq (eK j S)) * (norm h * norm h) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n) := by
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one _))
  have hP0 := R.exp_nonneg (-(s.re * R.lnat n))
  have he1 := R.one_le_exp (R.ofQ_mul_nonneg (invSucc_nonneg (8 * j + 7)) (R.lnat_nonneg n))
  have c2 := comb_strip hs (invSucc (8 * j + 7)) _ (d8_nonneg j) (hc_eighth j) n
  have hE := norm_npow_le s n
  unfold R.rpowNeg at hE c2 ⊢
  have t1 := comb_t1 (S := S) hP0 (R.exp_nonneg (R.ofQ (invSucc (2 * j + 1)) * R.lnat n))
    (zterm_rem_gen (s := s) hh n) (bracket_le hSh n) (norm_nonneg _)
    (comb_strip hs (invSucc (2 * j + 1)) 0 (Q.le_refl 0) (hc_half j) n)
  have t2 := comb_t2 (S := S) hP0 hE (bracket_rem hS hh1 n) (norm_nonneg _)
    (R.le_trans (R.mul_le_mul_left' hP0 (le_e8_inv he1 n)) c2)
  have t3 := comb_t3 (S := S) hP0 (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) he1)
    (norm_nonneg h) (gterm_le' j s n) (bracket_diff hS hh1 n) (norm_nonneg _) c2
  have C := R.le_of_le_of_eqv (R.add_le_add t1 (R.add_le_add t2 t3)) (comb_sum j S _ _)
  refine R.le_of_eqv_of_le (norm_respects (prod_alg _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (norm_mul_le _ _) (R.le_trans (norm_add_le _ _) (R.add_le_add
      (norm_mul_le _ _) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (norm_mul_le _ _)
        (norm_nonneg _)))))) C))

/-! ## `η'` and the remainder of `η` -/

/-- The derivative-term constant `2(8j+8) Kb + 2 Cd`. -/
def eKd (j S : Nat) : Nat := 2 * (8 * j + 8) * Kb S + 2 * phCd (S + 1)

theorem comb_d {j S n : Nat} {ng nb nE nd P e8 Q1 : R} (hP0 : R.Le (R.ofQ 0) P)
    (he1 : R.Le (R.ofQ 1) e8)
    (hg : R.Le ng ((R.ofQ (mq (8 * j + 8)) * e8) * (R.ofQ (mq 2) * P)))
    (hb : R.Le nb (R.ofQ (mq (Kb S) * invSucc n))) (hb0 : R.Le (R.ofQ 0) nb)
    (hE : R.Le nE (R.ofQ (mq 2) * P))
    (hd : R.Le nd (R.ofQ (mq (phCd (S + 1))) * R.ofQ (invSucc n))) (hd0 : R.Le (R.ofQ 0) nd)
    (c2 : R.Le (P * (e8 * R.ofQ (invSucc n))) Q1) :
    R.Le (ng * nb + nE * nd) (R.ofQ (mq (eKd j S)) * Q1) := by
  have he8 : R.Le (R.ofQ 0) e8 := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) he1
  have c2' : R.Le (P * R.ofQ (invSucc n)) Q1 :=
    R.le_trans (R.mul_le_mul_left' hP0 (le_e8_inv he1 n)) c2
  have a1 : R.Le (ng * nb) (R.ofQ (mq (2 * (8 * j + 8) * Kb S)) * Q1) :=
    R.le_trans (R.mul_le_mul_nonneg hg hb0) (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg
      (R.ofQ_mul_nonneg (ofInt_nonneg _) he8) (R.ofQ_mul_nonneg (ofInt_nonneg _) hP0)) hb)
      (R.le_of_eqv_of_le (RE.eqv [P, e8] (e1 := .mul (.mul (.mul (.const (mq (8 * j + 8)))
        (.var 1)) (.mul (.const (mq 2)) (.var 0))) (.const (mq (Kb S) * invSucc n)))
        (e2 := .mul (.const (mq (2 * (8 * j + 8) * Kb S))) (.mul (.var 0) (.mul (.var 1)
          (.const (invSucc n))))) fun v => by
          simp only [RE.ev]; generalize invSucc n = I; generalize Kb S = B
          generalize v 0 = x; generalize v 1 = y
          unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))
        (R.mul_le_mul_ofQ (ofInt_nonneg _) c2)))
  have a2 : R.Le (nE * nd) (R.ofQ (mq (2 * phCd (S + 1))) * Q1) :=
    R.le_trans (R.mul_le_mul_nonneg hE hd0) (R.le_trans (R.mul_le_mul_left' (R.ofQ_mul_nonneg
      (ofInt_nonneg _) hP0) hd) (R.le_of_eqv_of_le (RE.eqv [P]
        (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq (phCd (S + 1))))
          (.const (invSucc n))))
        (e2 := .mul (.const (mq (2 * phCd (S + 1)))) (.mul (.var 0) (.const (invSucc n))))
        fun v => by
          simp only [RE.ev]; generalize invSucc n = I; generalize phCd (S + 1) = B
          generalize v 0 = x
          unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))
        (R.mul_le_mul_ofQ (ofInt_nonneg _) c2')))
  refine R.le_trans (R.add_le_add a1 a2) (R.le_of_eqv ?_)
  exact RE.eqv [Q1] (e1 := .add (.mul (.const (mq (2 * (8 * j + 8) * Kb S))) (.var 0))
    (.mul (.const (mq (2 * phCd (S + 1)))) (.var 0)))
    (e2 := .mul (.const (mq (eKd j S))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold eKd; generalize Kb S = B; generalize phCd (S + 1) = C
      generalize v 0 = x
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]
      first | iring | (push_cast; iring)

/-- `‖c'ₙ(s)‖ ≤ eKd (n+1)^{−1−δ/2}` on the strip. -/
theorem cD_bound {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) :
    DBound (cD s) (eKd j S) (2 * j + 1) := by
  intro n
  have hP0 := R.exp_nonneg (-(s.re * R.lnat n))
  have he1 := R.one_le_exp (R.ofQ_mul_nonneg (invSucc_nonneg (8 * j + 7)) (R.lnat_nonneg n))
  have c2 := comb_strip hs (invSucc (8 * j + 7)) _ (d8_nonneg j) (hc_eighth j) n
  have hE := norm_npow_le s n
  unfold R.rpowNeg at hE c2 ⊢
  exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm_mul_le _ _)
    (norm_mul_le _ _)) (comb_d (S := S) hP0 he1 (gterm_le' j s n) (bracket_le hS n)
      (norm_nonneg _) hE (bD_le hS n) (norm_nonneg _) c2))

/-- **`η'(s) = Σ c'ₙ(s)`** on `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S`. -/
def etaD (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) : Cx :=
  (dSeq (cD s) (eKd j S) (2 * j + 1) (cD_bound hs hS)).lim

theorem etaD_spec {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (k N : Nat) (hN : dμ (eKd j S) (2 * j + 1) k ≤ N) :
    R.Le (norm (dsum (cD s) N + -etaD j S s hs hS)) (R.ofQ (invSucc k + invSucc k)) :=
  (dSeq (cD s) (eKd j S) (2 * j + 1) (cD_bound hs hS)).lim_spec k N hN

theorem etaD_eqv {j j' S S' : Nat} {s s' : Cx} (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hs' : ZStrip j' s')
    (hS' : R.Le (norm s') (R.ofQ (mq S'))) (h : Eqv s s') :
    Eqv (etaD j S s hs hS) (etaD j' S' s' hs' hS') :=
  CauchySeq.lim_eqv _ _ (dsum_respects (fun n => cD_respects h n))

/-- The partial sums' remainder: `≤ eK ‖h‖² Σ_{n ≤ N} (n+1)^{−1−δ/2}`. -/
theorem dsum_rem {j S : Nat} {s h : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hSh : R.Le (norm (s + h)) (R.ofQ (mq S)))
    (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) : ∀ N,
    R.Le (norm (dsum (cterm (s + h)) N + -dsum (cterm s) N + -(dsum (cD s) N * h)))
      (R.ofQ (mq (eK j S)) * (norm h * norm h) *
        R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1)))) N)
  | 0 => cterm_rem hs hS hSh hh 0
  | N + 1 => by
    refine R.le_of_eqv_of_le (norm_respects (sum_id_alg _ _ _ _ _ _ _)) (R.le_trans
      (norm_add_le _ _) (R.le_trans (R.add_le_add (dsum_rem hs hS hSh hh N)
        (cterm_rem hs hS hSh hh (N + 1))) (R.le_of_eqv ?_)))
    exact RE.eqv [norm h * norm h, R.rsum (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1)))) N,
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) (N + 1)]
      (e1 := .add (.mul (.mul (.const (mq (eK j S))) (.var 0)) (.var 1))
        (.mul (.mul (.const (mq (eK j S))) (.var 0)) (.var 2)))
      (e2 := .mul (.mul (.const (mq (eK j S))) (.var 0)) (.add (.var 1) (.var 2))) fun v => by
        qring

/-- The remainder constant of `η`: `eK (2j+3)`. -/
def eC (j S : Nat) : Nat := eK j S * (2 * j + 3)

/-- **The remainder of `η`**: `‖η(s+h) − η(s) − η'(s) h‖ ≤ eC ‖h‖²` on the strip,
  `‖s‖, ‖s+h‖ ≤ S`, `‖h‖ ≤ δ/4`. -/
theorem eta_rem {j S : Nat} {s h : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hsh : ZStrip j (s + h)) (hSh : R.Le (norm (s + h)) (R.ofQ (mq S)))
    (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le (norm (eta j S (s + h) hsh hSh + -eta j S s hs hS + -(etaD j S s hs hS * h)))
      (R.ofQ (mq (eC j S)) * (norm h * norm h)) := by
  have hh1 : R.Le (norm h) (R.ofQ (mq 1)) := R.le_trans hh (R.ofQ_le (Q.le_of_le_of_eqv
    (invSucc_le_one _) (by unfold Q.Eqv; simp only [mq, ofInt]; decide)))
  refine R.le_of_le_add_small (c := 6) fun k => ?_
  obtain ⟨N, hN⟩ : ∃ N, N = dμ (2 * Kb S) j k + dμ (eKd j S) (2 * j + 1) k := ⟨_, rfl⟩
  have e1 := eta_spec hsh hSh k N (by omega)
  have e2 := eta_spec hs hS k N (by omega)
  have e3 := etaD_spec hs hS k N (by omega)
  have D := R.le_trans (dsum_rem hs hS hSh hh N) (R.mul_le_mul_left' (R.ofQ_mul_nonneg
    (ofInt_nonneg _) (R.mul_self_nonneg _)) (rsum_rpow_le' (2 * j + 1) N))
  have t3 := R.le_trans (norm_mul_le _ h) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv_of_le
    (norm_sub_comm _ _) e3) (norm_nonneg h)) (R.mul_le_mul_ofQ (add_nonneg (invSucc_nonneg _)
      (invSucc_nonneg _)) hh1))
  refine R.le_of_eqv_of_le (norm_respects (rem_split_alg _ _ _ _ _ _ _)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add D (R.le_of_eqv_of_le (norm_sub_comm _ _) e1)))
      (R.le_of_eqv_of_le (norm_neg _) (R.le_of_eqv_of_le (norm_sub_comm _ _) e2))))
      (R.le_of_eqv_of_le (norm_neg _) t3)) ?_))
  have hn := R.mul_self_nonneg (norm h)
  generalize norm h * norm h = η at hn D ⊢
  exact R.le_of_eqv (RE.eqv [η]
    (e1 := .add (.add (.add (.mul (.mul (.const (mq (eK j S))) (.var 0))
      (.const (mq (2 * j + 1 + 2)))) (.const (invSucc k + invSucc k)))
      (.const (invSucc k + invSucc k))) (.mul (.const (invSucc k + invSucc k)) (.const (mq 1))))
    (e2 := .add (.mul (.const (mq (eC j S))) (.var 0))
      (.const (ofInt ((6 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold eC; generalize eK j S = A; generalize v 0 = x
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring))

/-- The domain of `η`: the strip `Re s ≥ 1/(j+1)` and the disk `‖s‖ ≤ S`. -/
abbrev EDom (j S : Nat) (s : Cx) : Prop := ZStrip j s ∧ R.Le (norm s) (R.ofQ (mq S))

/-- **`η = ζ − 1/(s−1)` is differentiable** on `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S` (a region containing
  `s = 1`), with `η' = Σ c'ₙ` and the modulus `ω k = eC (k+1) + 4j + 3`. -/
theorem eta_hasDeriv (j S : Nat) :
    HasDerivOnD (EDom j S) (fun s hs => eta j S s hs.1 hs.2) (fun s hs => etaD j S s hs.1 hs.2)
      (fun k => eC j S * (k + 1) + (4 * j + 3)) := by
  intro k s h hs hsh hsm
  have hn := norm_nonneg h
  have hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3))) :=
    R.le_trans hsm (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  have hs2 : R.Le (norm h) (R.ofQ (invSucc (eC j S * (k + 1)))) :=
    R.le_trans hsm (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have hsq : R.Le (norm h * norm h) (R.ofQ (invSucc (eC j S * (k + 1))) * norm h) :=
    R.mul_le_mul_nonneg hs2 hn
  refine R.le_trans (eta_rem hs.1 hs.2 hsh.1 hsh.2 hh) (R.le_trans (R.mul_le_mul_ofQ
    (ofInt_nonneg _) hsq) ?_)
  generalize norm h = η at hn ⊢
  exact R.le_trans (R.le_of_eqv (RE.eqv [η]
    (e1 := .mul (.const (mq (eC j S))) (.mul (.const (invSucc (eC j S * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (ofInt ((eC j S : Nat) : Int) * invSucc (eC j S * (k + 1)))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize eC j S = A; generalize v 0 = x
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
      first | iring | (push_cast; iring)))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) hn)

end Cx

end TDLean.Constructive
