/-
  TDLean.Constructive.CxDiagE -- **D5 (Selberg): one ε-weighted diagonal integral**.

  For a diagonal pair with `B = e^ℓ ≤ 1` (`|ℓ| ≤ R_b`) and `ε = 1/(e+1) ≤ ½`, the integrand
  `D(x) = e^{−εx/2}e^{x/2}ψ(e^{x+ℓ})` is `c_ℓ·(R_ε + P_ε)(x + ℓ)` with `c_ℓ = e^{(ε−1)ℓ/2} = B^{(ε−1)/2}`
  (`Cx.dg_pt`).  Integrating over `[0, S₀]`:
  the explicit part gives `(1/ε)B^{−1/2}e^{−B}` (FTC), and the remainder part is the universal constant
  `C_ε = ∫_{−S}^{S}R_ε` up to the real shift by `ℓ` (`intI_shiftR_close`) and the two end pieces:
  **`|∫₀^{S₀}D − (1/ε)B^{−1/2}e^{−B} − B^{(ε−1)/2}C_ε| ≤ (4S + 8)K_ε`** (`Cx.diag_eps`), for
  `2R_b ≤ S₀ < S`, `7R_b + 5 ≤ S`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDiagI
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `c_ℓ = e^{(ε/2 − ½)ℓ}`. -/
abbrev cl (e : Nat) (ℓ : R) : R := R.exp (R.ofQ (hqe e + -invSucc 1) * ℓ)

theorem ofR_mul_assoc (a b : R) (P : Cx) : Eqv (ofR a * (ofR b * P)) (ofR (a * b) * P) :=
  ⟨RE.eqv [a, b, P.re, P.im]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))
      (.neg (.mul (.const 0) (.add (.mul (.var 1) (.var 3)) (.mul (.const 0) (.var 2))))))
    (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))
    fun _ => by simp only [RE.ev]; qeqA,
   RE.eqv [a, b, P.re, P.im]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 1) (.var 3)) (.mul (.const 0) (.var 2))))
      (.mul (.const 0) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))
    (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.const 0) (.var 2)))
    fun _ => by simp only [RE.ev]; qeqA⟩

theorem addneg_canc (X P : Cx) : Eqv (X + -P + P) X :=
  ⟨RE.eqv [X.re, P.re] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA,
   RE.eqv [X.im, P.im] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA⟩

/-- The exponent identity `e^{−εx/2}e^{x/2} = c_ℓ e^{−ε(x+ℓ)/2}e^{(x+ℓ)/2}`. -/
theorem wvh_shift (e : Nat) (ℓ x : R) :
    R.Eqv (wv e x * R.exp (R.ofQ (invSucc 1) * x)) (cl e ℓ * (wv e (x + ℓ) * R.exp (R.ofQ (invSucc 1) * (x + ℓ)))) := by
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)))
  refine R.eqv_trans ?_ (R.exp_add _ _)
  exact R.exp_respects (RE.eqv [x, ℓ] (e1 := .add (.mul (.const (-(hqe e))) (.var 0)) (.mul (.const (invSucc 1)) (.var 0)))
    (e2 := .add (.mul (.const (hqe e + -invSucc 1)) (.var 1)) (.add (.mul (.const (-(hqe e))) (.add (.var 0) (.var 1)))
      (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))))) fun _ => by simp only [RE.ev]; qeqA)

/-! ## Exponent bookkeeping -/

/-- `(−q)ℓ ≤ q R_b` for `q ≥ 0`, `|ℓ| ≤ R_b`. -/
theorem negmul_le {ℓ : R} {Rb : Nat} (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb))) {q : Q} (hq : Q.Le 0 q) :
    R.Le (R.ofQ (-q) * ℓ) (R.ofQ q * R.ofQ (mq Rb)) := by
  have h1 : R.Le (-ℓ) (R.ofQ (mq Rb)) := R.le_trans (R.le_trans (R.le_abs_self' (-ℓ)) (R.le_of_eqv (R.abs_neg_eqv ℓ))) hℓ
  refine R.le_trans (R.le_of_eqv (RE.eqv [ℓ] (e1 := .mul (.const (-q)) (.var 0)) (e2 := .mul (.const q) (.neg (.var 0)))
    fun _ => by simp only [RE.ev]; qeqA)) (R.mul_le_mul_left' (R.ofQ_le hq) h1)

theorem exp2_le_one {a b : Q} (h : Q.Le (a + b) 0) : R.Le (R.exp (R.ofQ a) * R.exp (R.ofQ b)) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.le_trans (R.exp_mono (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le h)))
    (R.le_of_eqv R.exp_zero))

theorem exp_ofQ_mono {a b : Q} (h : Q.Le a b) : R.Le (R.exp (R.ofQ a)) (R.exp (R.ofQ b)) := R.exp_mono (R.ofQ_le h)

theorem hqe_nn (e : Nat) : Q.Le 0 (hqe e) := by
  unfold Q.Le hqe invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

/-- `k + ½ − ε/2 ≥ 0`. -/
theorem hqc0_nn (e : Nat) : Q.Le 0 (invSucc 1 + -hqe e) := by
  unfold Q.Le hqe invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem hqc1_nn (e : Nat) : Q.Le 0 (mq 1 + invSucc 1 + -hqe e) := by
  unfold Q.Le hqe mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem hqc2_nn (e : Nat) : Q.Le 0 (mq 2 + invSucc 1 + -hqe e) := by
  unfold Q.Le hqe mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

/-- `(−q)ℓ + K ≤ 0` ⇒ `e^{(−q)ℓ + K} ≤ 1`, from `q ≤ q′`, `q′R_b + K ≤ 0`. -/
theorem exp_lin_bd {ℓ : R} {Rb : Nat} (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb))) {q q' : Q} (hq : Q.Le 0 q) (hqq : Q.Le q q')
    {K : Q} (hK : Q.Le (q' * mq Rb + K) 0) : R.Le (R.exp (R.ofQ (-q) * ℓ + R.ofQ K)) (R.ofQ 1) := by
  refine R.le_trans (R.exp_mono ?_) (R.le_of_eqv R.exp_zero)
  refine R.le_trans (R.add_le_add (R.le_trans (negmul_le hℓ hq) (R.mul_le_mul_nonneg (R.ofQ_le hqq) (mq_nn Rb))) (R.le_refl _))
    (R.le_trans (R.le_of_eqv (R.eqv_trans (R.add_respects (ofQ_mulE _ _) (R.eqv_refl _)) R.ofQ_add)) (R.ofQ_le hK))

theorem cl_le (e : Nat) {ℓ : R} {Rb : Nat} (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb))) :
    R.Le (cl e ℓ) (R.exp (R.ofQ (invSucc 1 * mq Rb))) := by
  refine R.exp_mono (R.le_trans (R.le_of_eqv (R.mul_respects (R.ofQ_eqv (show Q.Eqv (hqe e + -invSucc 1) (-(invSucc 1 + -hqe e)) by
    unfold Q.Eqv hqe invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; iring)) (R.eqv_refl ℓ)))
    (R.le_trans (negmul_le hℓ (hqc0_nn e)) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (show Q.Le (invSucc 1 + -hqe e) (invSucc 1) by
      unfold Q.Le hqe invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; omega)) (mq_nn Rb))
      (R.le_of_eqv (ofQ_mulE _ _)))))

/-- `c_ℓ e^{(1−ε)ℓ/2} = 1`. -/
theorem cl_mul_half (e : Nat) (ℓ : R) : R.Eqv (cl e ℓ * R.exp (R.ofQ ((1 + -invSucc e) * invSucc 1) * ℓ)) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [ℓ]
    (e1 := .add (.mul (.const (hqe e + -invSucc 1)) (.var 0)) (.mul (.const ((1 + -invSucc e) * invSucc 1)) (.var 0)))
    (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA)) R.exp_zero)

/-- `c_ℓ e^{−εℓ/2} = e^{−ℓ/2}`. -/
theorem cl_mul_wv (e : Nat) (ℓ : R) : R.Eqv (cl e ℓ * wv e ℓ) (R.exp (-(R.ofQ (invSucc 1) * ℓ))) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [ℓ]
    (e1 := .add (.mul (.const (hqe e + -invSucc 1)) (.var 0)) (.mul (.const (-(hqe e))) (.var 0)))
    (e2 := .neg (.mul (.const (invSucc 1)) (.var 0))) fun _ => by simp only [RE.ev]; qeqA))

/-- `e^{−e^z} ≤ 4e^{−2z}`. -/
theorem tau_le (z : R) : R.Le (tauE z) (R.ofQ (mq 4) * R.exp (-(z + z))) := by
  have h4 := exp_neg_sq (R.exp_nonneg z)
  have hE : R.Eqv (R.exp z * R.exp z * R.exp (-(z + z))) (R.ofQ 1) :=
    R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_add z z)) (R.eqv_refl _)) (R.exp_mul_exp_neg (z + z))
  have hn := R.exp_nonneg (-(z + z))
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_nonneg h4 hn)
  refine R.eqv_trans (RE.eqv [tauE z] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun _ => by simp only [RE.ev]; qeqA)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm hE)) ?_)
  exact RE.eqv [tauE z, R.exp z, R.exp (-(z + z))] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 2)) fun _ => by simp only [RE.ev]; qeqA

theorem exp3_le_one {a b d : Q} (h : Q.Le (a + b + d) 0) :
    R.Le (R.exp (R.ofQ a) * R.exp (R.ofQ b) * R.exp (R.ofQ d)) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_add _ _)) (R.eqv_refl _)) (R.eqv_symm (R.exp_add _ _))))
    (R.le_trans (R.exp_mono (R.le_of_eqv_of_le (R.add_respects R.ofQ_add (R.eqv_refl _)) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le h))))
      (R.le_of_eqv R.exp_zero))

theorem dasm_alg (c : R) (X Full L Rt IR IP CR Main : Cx) (hX : Eqv X (ofR c * (IR + IP))) (hF : Eqv Full (L + (IR + Rt))) :
    Eqv (X + -(Main + ofR c * CR)) (ofR c * (Full + -CR) + -(ofR c * L) + -(ofR c * Rt) + (ofR c * IP + -Main)) := by
  refine eqv_trans (add_respects hX (eqv_refl _)) (eqv_trans ?_ (add_respects (add_respects (add_respects
    (mul_respects (eqv_refl _) (add_respects (eqv_symm hF) (eqv_refl _))) (eqv_refl _)) (eqv_refl _)) (eqv_refl _)))
  exact ⟨RE.eqv [c, (IR).re, (IR).im, (IP).re, (IP).im, (CR).re, (CR).im, (Main).re, (Main).im, (L).re, (L).im, (Rt).re, (Rt).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 1) (.var 3))) (.neg (.mul (.const 0) (.add (.var 2) (.var 4))))) (.neg (.add (.var 7) (.add (.mul (.var 0) (.var 5)) (.neg (.mul (.const 0) (.var 6))))))))
      (e2 := (.add (.add (.add (.add (.mul (.var 0) (.add (.add (.var 9) (.add (.var 1) (.var 11))) (.neg (.var 5)))) (.neg (.mul (.const 0) (.add (.add (.var 10) (.add (.var 2) (.var 12))) (.neg (.var 6)))))) (.neg (.add (.mul (.var 0) (.var 9)) (.neg (.mul (.const 0) (.var 10)))))) (.neg (.add (.mul (.var 0) (.var 11)) (.neg (.mul (.const 0) (.var 12)))))) (.add (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.const 0) (.var 4)))) (.neg (.var 7))))) fun _ => by simp only [RE.ev]; qeqA,
    RE.eqv [c, (IR).re, (IR).im, (IP).re, (IP).im, (CR).re, (CR).im, (Main).re, (Main).im, (L).re, (L).im, (Rt).re, (Rt).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.mul (.const 0) (.add (.var 1) (.var 3)))) (.neg (.add (.var 8) (.add (.mul (.var 0) (.var 6)) (.mul (.const 0) (.var 5)))))))
      (e2 := (.add (.add (.add (.add (.mul (.var 0) (.add (.add (.var 10) (.add (.var 2) (.var 12))) (.neg (.var 6)))) (.mul (.const 0) (.add (.add (.var 9) (.add (.var 1) (.var 11))) (.neg (.var 5))))) (.neg (.add (.mul (.var 0) (.var 10)) (.mul (.const 0) (.var 9))))) (.neg (.add (.mul (.var 0) (.var 12)) (.mul (.const 0) (.var 11))))) (.add (.add (.mul (.var 0) (.var 4)) (.mul (.const 0) (.var 3))) (.neg (.var 8))))) fun _ => by simp only [RE.ev]; qeqA⟩

theorem dsplitA (Full L A1 IR Rt : Cx) (h1 : Eqv Full (L + A1)) (h2 : Eqv A1 (IR + Rt)) : Eqv Full (L + (IR + Rt)) :=
  eqv_trans h1 (add_respects (eqv_refl _) h2)

section Diag
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

/-- **The ε-weighted diagonal integrand** `e^{−εx/2}e^{x/2}ψ(e^{x+ℓ})`. -/
abbrev Dg (e : Nat) (ℓ : R) (x : R) : Cx := ofR (wv e x) * (ofR (R.exp (R.ofQ (invSucc 1) * x)) * psL A hy0 hcos (x + ℓ))

/-- **`D(x) = c_ℓ (R_ε + P_ε)(x + ℓ)`.** -/
theorem dg_pt (e : Nat) (ℓ x : R) :
    Eqv (Dg A hy0 hcos e ℓ x) (ofR (cl e ℓ) * (Rpl A hy0 hcos e (x + ℓ) + PE e (x + ℓ))) := by
  refine eqv_trans (ofR_mul_assoc _ _ _) (eqv_trans (mul_respects (ofR_respects' (wvh_shift e ℓ x)) (eqv_refl _))
    (eqv_trans (eqv_symm (ofR_mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ofR_mul_assoc _ _ _)))
      (mul_respects (eqv_refl _) (eqv_symm (addneg_canc _ _))))))

theorem absS_eqv (S : Nat) : R.Eqv (R.ofQ (Q.abs (mq 0 - -mq S))) (R.ofQ (mq S)) :=
  R.ofQ_eqv (Q.eqv_trans (Q.abs_of_nonneg (by unfold Q.Le mq ofInt; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega))
    (by unfold Q.Eqv mq ofInt; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den]; push_cast; iring))

theorem absSS_le {S0 S : Nat} (h : S0 ≤ S) : R.Le (R.ofQ (Q.abs (mq S - mq S0))) (R.ofQ (mq S)) := by
  have h0 : Q.Le 0 (mq S - mq S0) := by
    unfold Q.Le mq ofInt; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  refine R.le_of_eqv_of_le (R.ofQ_eqv (Q.abs_of_nonneg h0)) (R.ofQ_le ?_)
  unfold Q.Le mq ofInt; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den]; push_cast; omega

theorem cl_nn (e : Nat) (ℓ : R) : R.Le (R.ofQ 0) (cl e ℓ) := R.exp_nonneg _

include hy0 hcos in
/-- The left end piece: `‖c_ℓ ∫_{−S}^{0} R_ε(x+ℓ)dx‖ ≤ 2S K_ε`. -/
theorem dpiece_left (e : Nat) {ℓ : R} {Rb : Nat} (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb))) (hℓ0 : R.Le ℓ (R.ofQ 0))
    {S M : Nat} (hSM : S + Rb ≤ M) (hMA : M ≤ A) {ωR : Nat → Nat} (hR : UCI (Rpl A hy0 hcos e) M ωR) :
    R.Le (norm (ofR (cl e ℓ) * intI (fun x => Rpl A hy0 hcos e (x + ℓ)) (uci_rshift hR ℓ hℓ hSM) (negmq_abs_le S)
      (mq_abs_le' (Nat.zero_le S)))) (R.ofQ (mq (2 * S * Kpf e))) := by
  have hq0 : Q.Le 0 ((1 + -invSucc e) * invSucc 1) := by
    unfold Q.Le invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hC0 : R.Le (R.ofQ 0) (R.ofQ (mq (Kpf e)) * R.exp (R.ofQ ((1 + -invSucc e) * invSucc 1) * ℓ)) :=
    R.mul_nonneg (mq_nn _) (R.exp_nonneg _)
  have hB : ∀ y, R.Le (R.ofQ (-mq S)) y → R.Le y (R.ofQ (mq 0)) →
      R.Le (norm (Rpl A hy0 hcos e (y + ℓ))) (R.ofQ (mq (Kpf e)) * R.exp (R.ofQ ((1 + -invSucc e) * invSucc 1) * ℓ)) := by
    intro y h1 h2
    have hyn : R.Le y (R.ofQ 0) := R.le_trans h2 (R.le_of_eqv (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide)))
    have hy : R.Le (R.abs y) (R.ofQ (mq S)) := R.abs_le_of_both (R.le_trans hyn (mq_nn S))
      (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-mq S))) (e2 := .const (mq S)) fun _ => by
        simp only [RE.ev]; qeqA)))
    have hz := abs_shift_le hy hℓ (show S + Rb ≤ A by omega)
    have hz0 : R.Le (y + ℓ) (R.ofQ 0) := R.le_trans (R.add_le_add hyn hℓ0) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const 0))
      (e2 := .const 0) fun _ => by simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA))
    refine R.le_of_eqv_of_le (norm_respects (Rpl_eqv A hy0 hcos e hz)) (R.le_trans (Rpf_neg e hz hz0)
      (R.mul_le_mul_left' (mq_nn _) (R.exp_mono ?_)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [y, ℓ] (e1 := .mul (.const ((1 + -invSucc e) * invSucc 1)) (.add (.var 0) (.var 1)))
      (e2 := .add (.mul (.const ((1 + -invSucc e) * invSucc 1)) (.var 0)) (.mul (.const ((1 + -invSucc e) * invSucc 1)) (.var 1)))
      fun _ => by simp only [RE.ev]; qeqA)) (R.le_trans (R.add_le_add (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hq0) hyn)
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const ((1 + -invSucc e) * invSucc 1)) (.const 0)) (e2 := .const 0) fun _ => by
          simp only [RE.ev]; qeqA))) (R.le_refl _)) (R.le_of_eqv (RE.eqv [R.ofQ ((1 + -invSucc e) * invSucc 1) * ℓ]
            (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA)))
  have hI := intI_bound_on (uci_rshift hR ℓ hℓ hSM) (negmq_abs_le S) (mq_abs_le' (Nat.zero_le S))
    (show Q.Le (-mq S) (mq 0) by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega) hC0 hB
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (cl_nn e ℓ)) (R.eqv_refl _)))
    (R.le_trans (R.mul_le_mul_left' (cl_nn e ℓ) hI) (R.le_of_eqv ?_))
  have hc := cl_mul_half e ℓ
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) (absS_eqv S))
    (R.mul_respects (R.eqv_refl _) (absS_eqv S)))) ?_
  generalize R.exp (R.ofQ ((1 + -invSucc e) * invSucc 1) * ℓ) = X at hc
  generalize cl e ℓ = c at hc
  refine R.eqv_trans (RE.eqv [c, X] (e1 := .mul (.var 0) (.add (.mul (.mul (.const (mq (Kpf e))) (.var 1)) (.const (mq S)))
    (.mul (.mul (.const (mq (Kpf e))) (.var 1)) (.const (mq S)))))
    (e2 := .mul (.const (mq (2 * S * Kpf e))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) hc) ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq (2 * S * Kpf e))) (.const 1)) (e2 := .const (mq (2 * S * Kpf e))) fun _ => by
    simp only [RE.ev]; first | qeqA | (unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)

include hy0 hcos in
/-- The right end piece: `‖c_ℓ ∫_{S₀}^{S} R_ε(x+ℓ)dx‖ ≤ 2S K_ε` for `2R_b ≤ S₀ ≤ S`. -/
theorem dpiece_right (e : Nat) {ℓ : R} {Rb : Nat} (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb)))
    {S0 S M : Nat} (hS0 : 2 * Rb ≤ S0) (hS0S : S0 ≤ S) (hSM : S + Rb ≤ M) (hMA : M ≤ A) {ωR : Nat → Nat}
    (hR : UCI (Rpl A hy0 hcos e) M ωR) :
    R.Le (norm (ofR (cl e ℓ) * intI (fun x => Rpl A hy0 hcos e (x + ℓ)) (uci_rshift hR ℓ hℓ hSM) (mq_abs_le' hS0S)
      (mq_abs_le S))) (R.ofQ (mq (2 * S * Kpf e))) := by
  have hC0 : R.Le (R.ofQ 0) (R.ofQ (mq (Kpf e)) * R.exp (-(R.ofQ (mq S0) + ℓ))) := R.mul_nonneg (mq_nn _) (R.exp_nonneg _)
  have hB : ∀ y, R.Le (R.ofQ (mq S0)) y → R.Le y (R.ofQ (mq S)) →
      R.Le (norm (Rpl A hy0 hcos e (y + ℓ))) (R.ofQ (mq (Kpf e)) * R.exp (-(R.ofQ (mq S0) + ℓ))) := by
    intro y h1 h2
    have hyp : R.Le (R.ofQ 0) y := R.le_trans (mq_nn S0) h1
    have hy : R.Le (R.abs y) (R.ofQ (mq S)) := R.le_trans (R.le_of_eqv (R.abs_of_nonneg hyp)) h2
    have hz := abs_shift_le hy hℓ (show S + Rb ≤ A by omega)
    have hzl : R.Le (R.ofQ (mq S0) + ℓ) (y + ℓ) := R.add_le_add h1 (R.le_refl _)
    have hz0 : R.Le (R.ofQ 0) (y + ℓ) := by
      refine R.le_trans ?_ hzl
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (mq Rb)) (.neg (.const (mq Rb)))) fun _ => by
        simp only [RE.ev]; qeqA)) (R.add_le_add (mqle (show Rb ≤ S0 by omega)) (rneg_le_of_abs_le hℓ))
    refine R.le_of_eqv_of_le (norm_respects (Rpl_eqv A hy0 hcos e hz)) (R.le_trans (Rpf_pos e hz hz0)
      (R.mul_le_mul_left' (mq_nn _) (R.exp_mono (R.neg_le_neg hzl))))
  have hI := intI_bound_on (uci_rshift hR ℓ hℓ hSM) (mq_abs_le' hS0S) (mq_abs_le S)
    (show Q.Le (mq S0) (mq S) by unfold Q.Le mq ofInt; push_cast; omega) hC0 hB
  -- `c_ℓ e^{−(S₀+ℓ)} ≤ 1`
  have hE : R.Le (cl e ℓ * R.exp (-(R.ofQ (mq S0) + ℓ))) (R.ofQ 1) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [ℓ]
      (e1 := .add (.mul (.const (hqe e + -invSucc 1)) (.var 0)) (.neg (.add (.const (mq S0)) (.var 0))))
      (e2 := .add (.mul (.const (-(mq 1 + invSucc 1 + -hqe e))) (.var 0)) (.const (-mq S0))) fun _ => by
        simp only [RE.ev]; qeqA)))) (exp_lin_bd hℓ (hqc1_nn e) (q' := mq 3 * invSucc 1) ?_ ?_)
    · unfold Q.Le hqe mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; omega
    · unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (cl_nn e ℓ)) (R.eqv_refl _)))
    (R.le_trans (R.mul_le_mul_left' (cl_nn e ℓ) hI) ?_)
  have hA := absSS_le hS0S
  have hAn := R.ofQ_le (Q.abs_nonneg (mq S - mq S0))
  generalize R.ofQ (Q.abs (mq S - mq S0)) = a at hA hAn ⊢
  have hX0 := R.exp_nonneg (-(R.ofQ (mq S0) + ℓ))
  generalize R.exp (-(R.ofQ (mq S0) + ℓ)) = X at hE hX0 ⊢
  have hc0 := cl_nn e ℓ
  generalize cl e ℓ = c at hE hc0 ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [c, X, a] (e1 := .mul (.var 0) (.add (.mul (.mul (.const (mq (Kpf e))) (.var 1)) (.var 2))
    (.mul (.mul (.const (mq (Kpf e))) (.var 1)) (.var 2))))
    (e2 := .mul (.mul (.const (mq (2 * Kpf e))) (.mul (.var 0) (.var 1))) (.var 2)) fun v => by
      simp only [RE.ev]; generalize v 0 = p; generalize v 1 = q; generalize v 2 = r
      unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))
    (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (mq_nn _) hE) hAn) (R.le_trans (R.mul_le_mul_left'
      (R.mul_nonneg (mq_nn _) (R.ofQ_le (by decide))) hA) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq (2 * Kpf e))) (.const 1)) (.const (mq S))) (e2 := .const (mq (2 * S * Kpf e)))
    fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring

include hy0 hcos in
/-- The shift piece: `‖c_ℓ(∫_{−S}^{S}R_ε(x+ℓ) − ∫_{−S}^{S}R_ε)‖ ≤ 4K_ε` for `7R_b + 5 ≤ S`. -/
theorem dpiece_shift (e : Nat) (he : 1 ≤ e) {ℓ : R} {Rb : Nat} (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb)))
    {S M : Nat} (hS : 7 * Rb + 5 ≤ S) (hSM : S + (Rb + 1) ≤ M) (hMA : M ≤ A) {ωR : Nat → Nat}
    (hR : UCI (Rpl A hy0 hcos e) M ωR) :
    R.Le (norm (ofR (cl e ℓ) * (intI (fun x => Rpl A hy0 hcos e (x + ℓ)) (uci_rshift hR ℓ hℓ (show S + Rb ≤ M by omega))
      (negmq_abs_le S) (mq_abs_le S) + -intI (Rpl A hy0 hcos e) hR (negmq_abs_le' (show S ≤ M by omega))
        (mq_abs_le' (show S ≤ M by omega))))) (R.ofQ (mq (4 * Kpf e))) := by
  have hBe0 : R.Le (R.ofQ 0) (R.ofQ (mq (Kpf e)) * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (S - (Rb + 1)))))) :=
    R.mul_nonneg (mq_nn _) (R.exp_nonneg _)
  have hB : ∀ u, R.Le (R.ofQ (mq (S - (Rb + 1)))) (R.abs u) → R.Le (R.abs u) (R.ofQ (mq M)) →
      R.Le (norm (Rpl A hy0 hcos e u)) (R.ofQ (mq (Kpf e)) * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (S - (Rb + 1)))))) :=
    fun u h1 h2 => R.le_of_eqv_of_le (norm_respects (Rpl_eqv A hy0 hcos e (R.le_trans h2 (mqle hMA))))
      (Rpf_edge e he (show 2 ≤ S - (Rb + 1) by omega) (R.le_trans h2 (mqle hMA)) h1)
  have SH := intI_shiftR_close hR (Rpl_resp A hy0 hcos e) ℓ hℓ (show Rb + 1 < S by omega) hSM hBe0 hB
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (cl_nn e ℓ)) (R.eqv_refl _)))
    (R.le_trans (R.mul_le_mul_left' (cl_nn e ℓ) SH) ?_)
  -- `c_ℓ (R_b+1) e^{−(S−R_b−1)/4} ≤ 1`
  have hcl := cl_le e hℓ
  have hR1 : R.Le (R.ofQ (mq (Rb + 1))) (R.exp (R.ofQ (mq (Rb + 1)))) := R.le_exp_self (mq_nn _)
  have hX : R.Eqv (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (S - (Rb + 1)))))) (R.exp (R.ofQ (-(invSucc 3 * mq (S - (Rb + 1)))))) :=
    R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (invSucc 3)) (.const (mq (S - (Rb + 1))))))
      (e2 := .const (-(invSucc 3 * mq (S - (Rb + 1))))) fun _ => Q.eqv_refl _)
  have h3 := exp3_le_one (a := invSucc 1 * mq Rb) (b := -(invSucc 3 * mq (S - (Rb + 1)))) (d := mq (Rb + 1)) (by
    have hc : S - (Rb + 1) + (Rb + 1) = S := by omega
    generalize S - (Rb + 1) = c at hc
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)
  have hc0 := cl_nn e ℓ
  have hX0 := R.exp_nonneg (-(R.ofQ (invSucc 3) * R.ofQ (mq (S - (Rb + 1)))))
  generalize R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (S - (Rb + 1))))) = X at hX hX0 ⊢
  generalize cl e ℓ = c at hcl hc0 ⊢
  have hP : R.Le (c * (X * R.ofQ (mq (Rb + 1)))) (R.ofQ 1) :=
    R.le_trans (R.le_trans (R.mul_le_mul_nonneg hcl (R.mul_nonneg hX0 (mq_nn _))) (R.mul_le_mul_left' (R.exp_nonneg _)
      (R.mul_le_mul_left' hX0 hR1))) (R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (invSucc 1 * mq Rb)), X,
        R.exp (R.ofQ (mq (Rb + 1)))] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
        fun _ => by simp only [RE.ev]; qeqA)) (R.le_trans (R.le_of_eqv (R.mul_respects (R.mul_respects (R.eqv_refl _) hX)
          (R.eqv_refl _))) h3))
  refine R.le_trans (R.le_of_eqv (RE.eqv [c, X, R.ofQ (mq (Rb + 1))] (e1 := .mul (.var 0) (.mul (.const (mq 4))
    (.mul (.mul (.const (mq (Kpf e))) (.var 1)) (.var 2))))
    (e2 := .mul (.const (mq (4 * Kpf e))) (.mul (.var 0) (.mul (.var 1) (.var 2)))) fun v => by
      simp only [RE.ev]; generalize v 0 = p; generalize v 1 = q; generalize v 2 = r
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))
    (R.le_trans (R.mul_le_mul_left' (mq_nn _) hP) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (4 * Kpf e))) (.const 1))
      (e2 := .const (mq (4 * Kpf e))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)))

/-- The explicit part: `‖c_ℓ∫₀^{S₀}P_ε(x+ℓ)dx − (1/ε)e^{−ℓ/2}e^{−e^ℓ}‖ ≤ 4(e+1)`. -/
theorem dpiece_PE (e : Nat) {ℓ : R} {Rb : Nat} (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb)))
    {S0 S : Nat} (hS0 : 2 * Rb ≤ S0) (hS0S : S0 ≤ S) (h1S : 1 ≤ S) {ωP : Nat → Nat} (hP : UCI (fun x => PE e (x + ℓ)) S ωP) :
    R.Le (norm (ofR (cl e ℓ) * intI _ hP (mq_abs_le' (Nat.zero_le S)) (mq_abs_le' hS0S) +
      -ofR (R.ofQ (mq (e + 1)) * (R.exp (-(R.ofQ (invSucc 1) * ℓ)) * tauE ℓ)))) (R.ofQ (mq (4 * (e + 1)))) := by
  have F := PE_shift_int e hℓ h1S hP (mq_abs_le' (Nat.zero_le S)) (mq_abs_le' hS0S)
  have hW0 : R.Eqv (cl e ℓ * (wv e (R.ofQ (mq 0) + ℓ) * tauE (R.ofQ (mq 0) + ℓ))) (R.exp (-(R.ofQ (invSucc 1) * ℓ)) * tauE ℓ) := by
    have e0 : R.Eqv (R.ofQ (mq 0) + ℓ) ℓ := RE.eqv [ℓ] (e1 := .add (.const (mq 0)) (.var 0)) (e2 := .var 0) fun _ => by
      simp only [RE.ev]; qeqA
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.exp_respects (R.mul_respects (R.eqv_refl _) e0))
      (R.exp_respects (R.neg_respects (R.exp_respects e0))))) ?_
    refine R.eqv_trans (RE.eqv [cl e ℓ, wv e ℓ, tauE ℓ] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun _ => by simp only [RE.ev]; qeqA) (R.mul_respects (cl_mul_wv e ℓ) (R.eqv_refl _))
  -- the end value
  have hz0 : R.Le (R.ofQ 0) (R.ofQ (mq S0) + ℓ) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const (mq Rb)) (.neg (.const (mq Rb)))) fun _ => by simp only [RE.ev]; qeqA))
    (R.add_le_add (mqle (show Rb ≤ S0 by omega)) (rneg_le_of_abs_le hℓ))
  have hW1 : R.Le (cl e ℓ * (wv e (R.ofQ (mq S0) + ℓ) * tauE (R.ofQ (mq S0) + ℓ))) (R.ofQ (mq 4)) := by
    have hE : R.Le (cl e ℓ * R.exp (-((R.ofQ (mq S0) + ℓ) + (R.ofQ (mq S0) + ℓ)))) (R.ofQ 1) := by
      refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [ℓ]
        (e1 := .add (.mul (.const (hqe e + -invSucc 1)) (.var 0)) (.neg (.add (.add (.const (mq S0)) (.var 0)) (.add (.const (mq S0)) (.var 0)))))
        (e2 := .add (.mul (.const (-(mq 2 + invSucc 1 + -hqe e))) (.var 0)) (.const (-(mq (2 * S0))))) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, hqe, mq, ofInt, invSucc]; push_cast; iring))))
        (exp_lin_bd hℓ (hqc2_nn e) (q' := mq 5 * invSucc 1) ?_ ?_)
      · unfold Q.Le hqe mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; omega
      · unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
    have hτ := tau_le (R.ofQ (mq S0) + ℓ)
    have hw1 := wv_le_one e hz0
    have hτ0 : R.Le (R.ofQ 0) (tauE (R.ofQ (mq S0) + ℓ)) := R.exp_nonneg _
    have hc0 := cl_nn e ℓ
    refine R.le_trans (R.mul_le_mul_left' hc0 (R.le_trans (R.mul_le_mul_nonneg hw1 hτ0) (R.le_trans (R.le_of_eqv (RE.eqv
      [tauE (R.ofQ (mq S0) + ℓ)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA)) hτ)))
      (R.le_trans (R.le_of_eqv (RE.eqv [cl e ℓ, R.exp (-((R.ofQ (mq S0) + ℓ) + (R.ofQ (mq S0) + ℓ)))]
        (e1 := .mul (.var 0) (.mul (.const (mq 4)) (.var 1))) (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 1))) fun _ => by
          simp only [RE.ev]; qeqA)) (R.le_trans (R.mul_le_mul_left' (mq_nn 4) hE) (R.le_of_eqv (RE.eqv []
            (e1 := .mul (.const (mq 4)) (.const 1)) (e2 := .const (mq 4)) fun _ => by
              simp only [RE.ev]; first | decide | (unfold Q.Eqv mq ofInt; decide) | qeqA))))
  have hW10 : R.Le (R.ofQ 0) (cl e ℓ * (wv e (R.ofQ (mq S0) + ℓ) * tauE (R.ofQ (mq S0) + ℓ))) :=
    R.mul_nonneg (cl_nn e ℓ) (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (eqv_refl _) F) (eqv_refl _))) ?_
  generalize wv e (R.ofQ (mq S0) + ℓ) * tauE (R.ofQ (mq S0) + ℓ) = W1 at hW1 hW10 ⊢
  generalize wv e (R.ofQ (mq 0) + ℓ) * tauE (R.ofQ (mq 0) + ℓ) = W0 at hW0 ⊢
  generalize R.exp (-(R.ofQ (invSucc 1) * ℓ)) * tauE ℓ = M0 at hW0 ⊢
  have hc0 := cl_nn e ℓ
  generalize cl e ℓ = c at hW0 hW1 hW10 hc0 ⊢
  have alg : Eqv (ofR c * (ofR (R.ofQ (-(mq (e + 1)))) * (ofR W1 + -ofR W0)) + -ofR (R.ofQ (mq (e + 1)) * M0))
      (ofR (c * (R.ofQ (-(mq (e + 1))) * (W1 + -W0)) + -(R.ofQ (mq (e + 1)) * M0))) :=
    ⟨RE.eqv [c, R.ofQ (-(mq (e + 1))), W1, W0, R.ofQ (mq (e + 1)) * M0]
      (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 1) (.add (.var 2) (.neg (.var 3)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0))))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 2) (.neg (.var 3)))))))) (.neg (.var 4))))
      (e2 := (.add (.mul (.var 0) (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))) (.neg (.var 4)))) fun _ => by simp only [RE.ev]; qeqA,
    RE.eqv [c, R.ofQ (-(mq (e + 1))), W1, W0, R.ofQ (mq (e + 1)) * M0]
      (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 1) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 2) (.neg (.var 3)))))) (.mul (.const 0) (.add (.mul (.var 1) (.add (.var 2) (.neg (.var 3)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))) (.neg (.const 0))))
      (e2 := (.const 0)) fun _ => by simp only [RE.ev]; qeqA⟩
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects alg) (norm_ofR _)) ?_
  -- the value is `−(e+1)·c·W₁`
  have hv : R.Eqv (c * (R.ofQ (-(mq (e + 1))) * (W1 + -W0)) + -(R.ofQ (mq (e + 1)) * M0)) (-(R.ofQ (mq (e + 1)) * (c * W1))) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hW0)))) ?_
    exact RE.eqv [c, W1, W0] (e1 := .add (.mul (.var 0) (.mul (.const (-(mq (e + 1)))) (.add (.var 1) (.neg (.var 2)))))
      (.neg (.mul (.const (mq (e + 1))) (.mul (.var 0) (.var 2)))))
      (e2 := .neg (.mul (.const (mq (e + 1))) (.mul (.var 0) (.var 1)))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = d
        unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; iring
  refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects hv) (R.eqv_trans (R.abs_neg_eqv _)
    (R.abs_of_nonneg (R.mul_nonneg (mq_nn _) hW10)))) (R.le_trans (R.mul_le_mul_left' (mq_nn _) hW1) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (e + 1))) (.const (mq 4))) (e2 := .const (mq (4 * (e + 1)))) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

include hy0 hcos in
/-- **One ε-weighted diagonal integral**: `|∫₀^{S₀}D − (1/ε)e^{−ℓ/2}e^{−e^ℓ} − c_ℓC_ε| ≤ (4S + 8)K_ε`, `C_ε = ∫_{−S}^{S}R_ε`. -/
theorem diag_eps (e : Nat) (he : 1 ≤ e) {ℓ : R} {Rb : Nat} (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb))) (hℓ0 : R.Le ℓ (R.ofQ 0))
    {S0 S M : Nat} (hS0 : 2 * Rb ≤ S0) (h1S0 : 1 ≤ S0) (hS0S : S0 < S) (hS : 7 * Rb + 5 ≤ S) (hSM : S + (Rb + 1) ≤ M)
    (hMA : M ≤ A) {ωD ωR : Nat → Nat} (hD : UCI (Dg A hy0 hcos e ℓ) S ωD) (hR : UCI (Rpl A hy0 hcos e) M ωR) :
    R.Le (norm (intI (Dg A hy0 hcos e ℓ) hD (mq_abs_le' (Nat.zero_le S)) (mq_abs_le' (Nat.le_of_lt hS0S)) +
      -(ofR (R.ofQ (mq (e + 1)) * (R.exp (-(R.ofQ (invSucc 1) * ℓ)) * tauE ℓ)) +
        ofR (cl e ℓ) * intI (Rpl A hy0 hcos e) hR (negmq_abs_le' (show S ≤ M by omega)) (mq_abs_le' (show S ≤ M by omega)))))
      (R.ofQ (mq ((4 * S + 8) * Kpf e))) := by
  have hSM' : S + Rb ≤ M := by omega
  have uR := uci_rshift hR ℓ hℓ hSM'
  obtain ⟨ωP, uP⟩ := PE_shift_uci e hℓ (show 1 ≤ S by omega)
  have uS := uci_add uR uP
  have uC := uci_cmul (ofR (cl e ℓ)) uS
  have a0 : Q.Le (Q.abs (mq 0)) (mq S) := mq_abs_le' (Nat.zero_le S)
  have aS0 : Q.Le (Q.abs (mq S0)) (mq S) := mq_abs_le' (Nat.le_of_lt hS0S)
  have I1 : Eqv (intI (Dg A hy0 hcos e ℓ) hD a0 aS0) (ofR (cl e ℓ) * (intI _ uR a0 aS0 + intI _ uP a0 aS0)) :=
    eqv_trans (intI_congr hD uC a0 aS0 a0 aS0 (fun x => dg_pt A hy0 hcos e ℓ x))
      (eqv_trans (intI_cmul _ uS uC a0 aS0) (mul_respects (eqv_refl _) (intI_add uR uP uS a0 aS0)))
  have fRe : ∀ x y, R.Eqv x y → Eqv (Rpl A hy0 hcos e (x + ℓ)) (Rpl A hy0 hcos e (y + ℓ)) :=
    fun x y h => Rpl_resp A hy0 hcos e _ _ (R.add_respects h (R.eqv_refl ℓ))
  have sp1 := intI_split uR fRe (negmq_abs_le S) a0 (mq_abs_le S)
    (show Q.Lt (-mq S) (mq 0) by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega)
    (show Q.Lt (mq 0) (mq S) by unfold Q.Lt mq ofInt; push_cast; omega)
  have sp2 := intI_split uR fRe a0 aS0 (mq_abs_le S)
    (show Q.Lt (mq 0) (mq S0) by unfold Q.Lt mq ofInt; push_cast; omega)
    (show Q.Lt (mq S0) (mq S) by unfold Q.Lt mq ofInt; push_cast; omega)
  have hA := dasm_alg (cl e ℓ) _ _ _ _ _ _ (intI (Rpl A hy0 hcos e) hR (negmq_abs_le' (show S ≤ M by omega))
    (mq_abs_le' (show S ≤ M by omega))) (ofR (R.ofQ (mq (e + 1)) * (R.exp (-(R.ofQ (invSucc 1) * ℓ)) * tauE ℓ))) I1
    (dsplitA _ _ _ _ _ sp1 sp2)
  have n1 := dpiece_shift A hy0 hcos e he hℓ hS hSM hMA hR
  have n2 := dpiece_left A hy0 hcos e hℓ hℓ0 hSM' hMA hR
  have n3 := dpiece_right A hy0 hcos e hℓ hS0 (Nat.le_of_lt hS0S) hSM' hMA hR
  have n4 := dpiece_PE e hℓ hS0 (Nat.le_of_lt hS0S) (show 1 ≤ S by omega) uP
  refine R.le_of_eqv_of_le (norm_respects hA) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add n1
      (R.le_of_eqv_of_le (norm_neg _) n2))) (R.le_of_eqv_of_le (norm_neg _) n3))) n4) (R.le_trans (R.le_of_eqv ?_)
        (mqle (show 4 * Kpf e + 2 * S * Kpf e + 2 * S * Kpf e + 4 * (e + 1) ≤ (4 * S + 8) * Kpf e by
          rw [show 4 * Kpf e + 2 * S * Kpf e + 2 * S * Kpf e + 4 * (e + 1) = 4 * S * Kpf e + (4 * Kpf e + 4 * (e + 1)) by iring,
            show (4 * S + 8) * Kpf e = 4 * S * Kpf e + 8 * Kpf e by iring]
          exact Nat.add_le_add_left (by unfold Kpf; omega) _)))))
  exact RE.eqv [] (e1 := .add (.add (.add (.const (mq (4 * Kpf e))) (.const (mq (2 * S * Kpf e)))) (.const (mq (2 * S * Kpf e))))
    (.const (mq (4 * (e + 1))))) (e2 := .const (mq (4 * Kpf e + 2 * S * Kpf e + 2 * S * Kpf e + 4 * (e + 1)))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring

end Diag

end Cx

end TDLean.Constructive
