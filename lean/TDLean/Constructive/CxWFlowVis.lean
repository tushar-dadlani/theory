/-
  TDLean.Constructive.CxWFlowVis -- **W1159: visibility — where the hat weight `ĝ` vanishes, and off-line points
  always carry weight** (move 17).

  RH is OPEN; these are identities and bounds for the fixed weight `ĝ = tfH = f̂²` (`f` the hat on `[−1, 1]`); nothing
  here is progress on RH.

  Normalisation: a zero `s = β + iγ` of `ζ` sits at `z = −i(s − ½) = γ − i(β − ½)` (`Cx.gam_of_w`, `Cx.qlb_zs`:
  `i·(wC·w + wD) = 2w − ½` with `s = 2w`), so `i z = s − ½`, `Re(i z) = β − ½ = −Im z`.
  * **`Cx.wfv_closed : z⁴·ĝ(z) = (2 − e^{iz} − e^{−iz})²`** (every complex `z`);
  * **`Cx.wfv_line : t⁴·ĝ(t) = (2 − 2cos t)²`** for real `t` — so on the real line `ĝ` vanishes only where
    `cos t = 1`, `t ≠ 0` (`ĝ(0) = 1`, `Cx.tfH_zero`);
  * **`Cx.wfv_zero2pi : ĝ(2πk) = 0`** for `k = n + 1 ≥ 1` (and `ĝ(−2πk) = 0` by `Cx.tfH_even`);
  * **`Cx.wfv_line_low`**: `1 − cos t ≥ 1/(K+1)`, `|t| ≤ B` ⇒ `‖ĝ(t)‖ ≥ 1/(wfvL K B + 1)` (away from `2πℤ`, `ĝ` is
    bounded below on the line);
  * **`Cx.wfv_low`**: `Re(i z) ≥ 1/(K+1)`, `‖z‖ ≤ B` ⇒ `‖ĝ(z)‖ ≥ 1/(wfvK K B + 1)` (via `z⁴ĝ(z) = e^{2s}(1 − e^{−s})⁴`,
    `s = iz`, `Cx.qlb_hat`, `Cx.qlb_one_sub`, `Cx.qlb_exp`);
  * **`Cx.wfv_offline`**: the same for `|Re(i z)| = |Im z| ≥ 1/(K+1)` (either sign, by evenness), and
    `Cx.wfv_offline_im` stated with `Im z`;
  * **`Cx.wfv_adW`**: at the zero coordinate: `|Re s − ½| ≥ 1/(K+1)` (`s − ½ = qns w`), `‖wC·w + wD‖ ≤ B` ⇒
    `‖adW S0.adm w‖ ≥ 1/(wfvK K B + 1)` — an off-line zero always carries nonzero hat weight; only on-line zeros with
    `γ ∈ 2πℤ ∖ {0}` are invisible to `ĝ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWFlow

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The closed form -/

theorem wfv_two : Eqv (ofR (R.ofQ 2)) (ofR (R.ofQ (mq 2))) :=
  ofR_respR (RE.eqv [] (e1 := .const 2) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; decide)

/-- `z²·f̂(z) = 2 − e^{iz} − e^{−iz}`. -/
theorem wfv_s2 (z : Cx) : Eqv (z * z * tfS z) (ofR (R.ofQ (mq 2)) + -exp (cI * z) + -exp (-cI * z)) := by
  have c := tfS_closed z
  refine eqv_trans ?_ (add_respects (add_respects wfv_two (eqv_refl _)) (eqv_refl _))
  generalize z * z * tfS z = a at c ⊢
  generalize exp (cI * z) = u at c ⊢
  generalize exp (-cI * z) = v at c ⊢
  refine eqv_trans ?_ (add_respects (add_respects c (eqv_refl _)) (eqv_refl _))
  exact CE.eqv [a, u, v] (e1 := .var 0) (e2 := .add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.var 1)))
    (.neg (.var 2))) (fun v => by cering) (fun v => by cering)

/-- **`z⁴·ĝ(z) = (2 − e^{iz} − e^{−iz})²`.** -/
theorem wfv_closed (z : Cx) : Eqv (z * z * z * z * tfH z)
    ((ofR (R.ofQ (mq 2)) + -exp (cI * z) + -exp (-cI * z)) * (ofR (R.ofQ (mq 2)) + -exp (cI * z) + -exp (-cI * z))) := by
  have e1 : Eqv (z * z * z * z * tfH z) ((z * z * tfS z) * (z * z * tfS z)) :=
    CE.eqv [z, tfS z] (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.mul (.var 1) (.var 1)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.mul (.var 0) (.var 0)) (.var 1)))
      (fun v => by cering) (fun v => by cering)
  exact eqv_trans e1 (mul_respects (wfv_s2 z) (wfv_s2 z))

/-! ## The real line -/

theorem wfv_eit (t : R) : Eqv (exp (cI * ofR t)) ⟨R.cos t, R.sin t⟩ :=
  ml_exp _ (RE.eqv [t] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (e2 := .const 0)
      fun v => by qrc)
    (RE.eqv [t] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (e2 := .var 0) fun v => by qrc)

theorem wfv_emit (t : R) : Eqv (exp (-cI * ofR t)) ⟨R.cos t, -R.sin t⟩ :=
  eqv_trans (ml_exp _ (a := -t)
    (RE.eqv [t] (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.const 0))))
      (e2 := .const 0) fun v => by qrc)
    (RE.eqv [t] (e1 := .add (.mul (.neg (.const 0)) (.const 0)) (.mul (.neg (.const 1)) (.var 0)))
      (e2 := .neg (.var 0)) fun v => by qrc)) ⟨R.cos_neg t, R.sin_neg t⟩

/-- `2 − e^{it} − e^{−it} = 2 − 2cos t`. -/
theorem wfv_line_two (t : R) : Eqv (ofR (R.ofQ (mq 2)) + -exp (cI * ofR t) + -exp (-cI * ofR t))
    (ofR (R.ofQ (mq 2) + -(R.ofQ (mq 2) * R.cos t))) :=
  eqv_trans (add_respects (add_respects (eqv_refl _) (neg_respects (wfv_eit t))) (neg_respects (wfv_emit t)))
    ⟨RE.eqv [R.cos t] (e1 := .add (.add (.const (mq 2)) (.neg (.var 0))) (.neg (.var 0)))
      (e2 := .add (.const (mq 2)) (.neg (.mul (.const (mq 2)) (.var 0)))) fun v => by qrc,
     RE.eqv [R.sin t] (e1 := .add (.add (.const 0) (.neg (.var 0))) (.neg (.neg (.var 0)))) (e2 := .const 0)
      fun v => by qrc⟩

/-- **`t⁴·ĝ(t) = (2 − 2cos t)²` on the real line.** -/
theorem wfv_line (t : R) : Eqv (ofR t * ofR t * ofR t * ofR t * tfH (ofR t))
    (ofR ((R.ofQ (mq 2) + -(R.ofQ (mq 2) * R.cos t)) * (R.ofQ (mq 2) + -(R.ofQ (mq 2) * R.cos t)))) :=
  eqv_trans (wfv_closed _) (eqv_trans (mul_respects (wfv_line_two t) (wfv_line_two t)) (ofR_mul_ofR _ _))

/-- `cos(2πn) = 1`. -/
theorem wfv_cos2pi : ∀ n : Nat, R.Eqv (R.cos (R.ofQ (mq (2 * n)) * R.pi)) (R.ofQ 1)
  | 0 => R.eqv_trans (R.cos_respects (RE.eqv [R.pi] (e1 := .mul (.const (mq (2 * 0))) (.var 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; qeq)) R.cos_zero
  | n + 1 => by
    have e : R.Eqv (R.ofQ (mq (2 * (n + 1))) * R.pi) (R.ofQ (mq (2 * n)) * R.pi + R.pi + R.pi) :=
      RE.eqv [R.pi] (e1 := .mul (.const (mq (2 * (n + 1)))) (.var 0))
        (e2 := .add (.add (.mul (.const (mq (2 * n))) (.var 0)) (.var 0)) (.var 0)) fun v => by simp only [RE.ev]; qeq
    refine R.eqv_trans (R.cos_respects e) (R.eqv_trans (R.cos_add_pi _) (R.eqv_trans (R.neg_respects (R.cos_add_pi _))
      (R.eqv_trans (R.neg_respects (R.neg_respects (wfv_cos2pi n))) ?_)))
    exact RE.eqv [] (e1 := .neg (.neg (.const 1))) (e2 := .const 1) fun v => by simp only [RE.ev]; decide

/-- Cancel a factor of norm `≥ 1` from a vanishing product. -/
theorem wfv_cancel {a b : Cx} (ha : R.Le (R.ofQ 1) (norm a)) (hab : Eqv (a * b) (ofR (R.ofQ 0))) :
    Eqv b (ofR (R.ofQ 0)) := by
  have h0 : R.Le (norm (a * b)) (R.ofQ 0) :=
    R.le_trans (R.le_of_eqv (norm_respects hab)) (R.le_of_eqv (R.eqv_trans (norm_ofR _)
      (RE.eqv [] (e1 := .abs (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)))
  have h1 : R.Le (R.ofQ (invSucc 1) * (R.ofQ 1 * norm b)) (R.ofQ 0) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.mul_le_mul_nonneg ha (norm_nonneg b)))
      (R.le_trans (norm_mul_ge a b) h0)
  refine eqv_zero_of_norm (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide :
    Q.Le 0 (mq 2))) h1) (R.le_of_eqv ?_)))
  · exact RE.eqv [norm b] (e1 := .var 0) (e2 := .mul (.const (mq 2)) (.mul (.const (invSucc 1)) (.mul (.const 1) (.var 0))))
      fun v => by qrc
  · exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide

theorem wfv_ofR4 (t : R) : Eqv (ofR t * ofR t * ofR t * ofR t) (ofR (t * t * t * t)) :=
  eqv_trans (mul_respects (eqv_trans (mul_respects (ofR_mul_ofR t t) (eqv_refl _)) (ofR_mul_ofR _ _)) (eqv_refl _))
    (ofR_mul_ofR _ _)

/-- **`ĝ(2πk) = 0` for `k = n + 1 ≥ 1`.** -/
theorem wfv_zero2pi (n : Nat) : Eqv (tfH (ofR (R.ofQ (mq (2 * (n + 1))) * R.pi))) (ofR (R.ofQ 0)) := by
  generalize ht : R.ofQ (mq (2 * (n + 1))) * R.pi = t
  have hc : R.Eqv (R.cos t) (R.ofQ 1) := ht ▸ wfv_cos2pi (n + 1)
  have hm : R.Le (R.ofQ 1) (R.ofQ (mq (2 * (n + 1)))) := R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
  have h1 : R.Le (R.ofQ 1) t := by
    rw [← ht]
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by
      simp only [RE.ev]; decide)) (rmul_le2 hm R.one_le_pi (R.le_trans (R.ofQ_le (by decide)) hm) (R.ofQ_le (by decide)))
  have h0 : R.Le (R.ofQ 0) (R.ofQ 1) := R.ofQ_le (by decide)
  have h11 : R.Eqv (R.ofQ 1) (R.ofQ 1 * R.ofQ 1) :=
    RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by simp only [RE.ev]; decide
  have h2 : R.Le (R.ofQ 1) (t * t) :=
    R.le_trans (R.le_of_eqv h11) (rmul_le2 h1 h1 (R.le_trans h0 h1) h0)
  have h3 : R.Le (R.ofQ 1) (t * t * t) :=
    R.le_trans (R.le_of_eqv h11) (rmul_le2 h2 h1 (R.le_trans h0 h2) h0)
  have h4 : R.Le (R.ofQ 1) (t * t * t * t) :=
    R.le_trans (R.le_of_eqv h11) (rmul_le2 h3 h1 (R.le_trans h0 h3) h0)
  have ha : R.Le (R.ofQ 1) (norm (ofR t * ofR t * ofR t * ofR t)) :=
    R.le_trans h4 (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_symm (R.eqv_trans
      (norm_respects (wfv_ofR4 t)) (norm_ofR _)))))
  refine wfv_cancel ha (eqv_trans (wfv_line t) (ofR_respR ?_))
  refine R.eqv_trans (R.mul_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) hc)))
    (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) hc)))) ?_
  exact RE.eqv [] (e1 := .mul (.add (.const (mq 2)) (.neg (.mul (.const (mq 2)) (.const 1))))
    (.add (.const (mq 2)) (.neg (.mul (.const (mq 2)) (.const 1))))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; decide

/-! ## Division by a bounded factor -/

theorem wfv_q_le (M : Nat) : Q.Le (invSucc M * mq M) 1 := by
  unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

/-- From `1/(N+1) ≤ ‖a b‖` and `‖a‖ ≤ M`: `‖b‖ ≥ 1/((N+1)(M+1))`. -/
theorem wfv_div {a b : Cx} {N M : Nat} (hab : R.Le (R.ofQ (invSucc N)) (norm (a * b)))
    (ha : R.Le (norm a) (R.ofQ (mq M))) : R.Le (R.ofQ (invSucc (cmW N M))) (norm b) := by
  have h1 : R.Le (R.ofQ (invSucc N)) (R.ofQ (mq M) * norm b) := R.le_trans hab (norm_mul_le_of ha)
  have h2 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg M)) h1
  have h3 : R.Le (R.ofQ (invSucc M * mq M) * norm b) (R.ofQ 1 * norm b) :=
    R.mul_le_mul_nonneg (R.ofQ_le (wfv_q_le M)) (norm_nonneg b)
  refine R.le_trans (R.ofQ_le (wcm_le (Q.le_refl _) (Q.le_refl _))) (R.le_trans (R.le_of_eqv ?_)
    (R.le_trans h2 (R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_of_eqv ?_)))))
  · exact R.eqv_trans (R.eqv_symm (ofQ_mulE _ _)) (R.mul_comm _ _)
  · generalize norm b = X
    exact R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _))
  · exact RE.eqv [norm b] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc

/-! ## On the real line, away from `2πℤ` -/

/-- The constant of the real-line lower bound. -/
def wfvL (K B : Nat) : Nat := cmW (cmW 1 (cmW K K)) (B * B * B * B)

theorem wfv_bd4 {z : Cx} {B : Nat} (hB : R.Le (norm z) (R.ofQ (mq B))) :
    R.Le (norm (z * z * z * z)) (R.ofQ (mq (B * B * B * B))) :=
  bd_mul (bd_mul (bd_mul hB hB) hB) hB

/-- **`1 − cos t ≥ 1/(K+1)` and `|t| ≤ B` ⇒ `‖ĝ(t)‖ ≥ 1/(wfvL K B + 1)`.** -/
theorem wfv_line_low {t : R} {K B : Nat} (hc : R.Le (R.ofQ (invSucc K)) (R.ofQ 1 + -R.cos t))
    (hB : R.Le (R.abs t) (R.ofQ (mq B))) : R.Le (R.ofQ (invSucc (wfvL K B))) (norm (tfH (ofR t))) := by
  have hx : R.Le (R.ofQ (invSucc K)) (norm (ofR (R.ofQ (mq 2) + -(R.ofQ (mq 2) * R.cos t)))) := by
    refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_symm (norm_ofR _))))
    have hk : R.Le (R.ofQ 0) (R.ofQ (invSucc K)) := R.ofQ_le (invSucc_nonneg K)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc K))
      (e2 := .add (.add (.const (invSucc K)) (.const (invSucc K))) (.neg (.const (invSucc K)))) fun v => by
        simp only [RE.ev]; generalize invSucc K = a; qk_ring)) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add hc hc) (R.neg_le_neg hk)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.cos t] (e1 := .add (.add (.add (.const 1) (.neg (.var 0)))
        (.add (.const 1) (.neg (.var 0)))) (.neg (.const 0)))
      (e2 := .add (.const (mq 2)) (.neg (.mul (.const (mq 2)) (.var 0)))) fun v => by qrc)) (R.le_refl _)
  have hsq := qlb_mul hx hx
  have hab : R.Le (R.ofQ (invSucc (cmW 1 (cmW K K)))) (norm (ofR t * ofR t * ofR t * ofR t * tfH (ofR t))) :=
    R.le_of_le_of_eqv hsq (norm_respects (eqv_symm (eqv_trans (wfv_line t) (eqv_symm (ofR_mul_ofR _ _)))))
  have hz : R.Le (norm (ofR t)) (R.ofQ (mq B)) := R.le_trans (R.le_of_eqv (norm_ofR t)) hB
  exact wfv_div hab (wfv_bd4 hz)

/-! ## Off the real line -/

/-- The constant of the off-line lower bound. -/
def wfvK (K B : Nat) : Nat :=
  cmW (cmW 1 (cmW (cmW 1 (cmW (2 * eB (1 * B)) (2 * eB (1 * B))))
    (cmW 1 (cmW (cmW 1 (cmW (cmW 1 (cmW (2 * K + 1) (2 * K + 1))) (2 * K + 1))) (2 * K + 1)))))
    (B * B * B * B)

/-- `z⁴·ĝ(z) = e^{2s}(1 − e^{−s})⁴` with `s = i z`. -/
theorem wfv_s4 (z : Cx) : Eqv (z * z * z * z * tfH z)
    (exp (cI * z) * exp (cI * z) * ((ofR (R.ofQ 1) + -exp (-(cI * z))) * (ofR (R.ofQ 1) + -exp (-(cI * z))) *
      (ofR (R.ofQ 1) + -exp (-(cI * z))) * (ofR (R.ofQ 1) + -exp (-(cI * z))))) := by
  have e2 : Eqv (exp (-cI * z)) (exp (-(cI * z))) :=
    exp_respects (CE.eqv [z] (e1 := .mul (.neg .ci) (.var 0)) (e2 := .neg (.mul .ci (.var 0)))
      (fun v => by cering) (fun v => by cering))
  refine eqv_trans (tfH_closed4 z) (eqv_trans ?_ (qlb_hat (exp_neg_mul _)))
  exact add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects (eqv_refl _) e2)))
    (add_respects (eqv_refl _) (mul_respects e2 e2))

/-- **`Re(i z) ≥ 1/(K+1)`, `‖z‖ ≤ B` ⇒ `‖ĝ(z)‖ ≥ 1/(wfvK K B + 1)`.** -/
theorem wfv_low {z : Cx} {K B : Nat} (hre : R.Le (R.ofQ (invSucc K)) (cI * z).re)
    (hB : R.Le (norm z) (R.ofQ (mq B))) : R.Le (R.ofQ (invSucc (wfvK K B))) (norm (tfH z)) := by
  have hs : R.Le (norm (cI * z)) (R.ofQ (mq (1 * B))) := bd_mul norm_cI hB
  have hu := qlb_exp hs
  have h1 := qlb_one_sub hre
  have hAW := qlb_mul (qlb_mul hu hu) (qlb_mul (qlb_mul (qlb_mul h1 h1) h1) h1)
  have hab := R.le_of_le_of_eqv hAW (norm_respects (eqv_symm (wfv_s4 z)))
  exact wfv_div hab (wfv_bd4 hB)

theorem wfv_re_neg (z : Cx) : R.Eqv (cI * -z).re (-(cI * z).re) :=
  RE.eqv [z.re, z.im] (e1 := .add (.mul (.const 0) (.neg (.var 0))) (.neg (.mul (.const 1) (.neg (.var 1)))))
    (e2 := .neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))) fun v => by qrc

theorem wfv_re_im (z : Cx) : R.Eqv (cI * z).re (-z.im) :=
  RE.eqv [z.re, z.im] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
    (e2 := .neg (.var 1)) fun v => by qrc

/-- **`|Re(i z)| ≥ 1/(K+1)` (either sign), `‖z‖ ≤ B` ⇒ `‖ĝ(z)‖ ≥ 1/(wfvK K B + 1)`.** -/
theorem wfv_offline {z : Cx} {K B : Nat}
    (h : R.Le (R.ofQ (invSucc K)) (cI * z).re ∨ R.Le (R.ofQ (invSucc K)) (-(cI * z).re))
    (hB : R.Le (norm z) (R.ofQ (mq B))) : R.Le (R.ofQ (invSucc (wfvK K B))) (norm (tfH z)) := by
  rcases h with h | h
  · exact wfv_low h hB
  · have h' : R.Le (R.ofQ (invSucc K)) (cI * -z).re := R.le_trans h (R.le_of_eqv (R.eqv_symm (wfv_re_neg z)))
    have hB' : R.Le (norm (-z)) (R.ofQ (mq B)) := R.le_trans (R.le_of_eqv (norm_neg z)) hB
    exact R.le_of_le_of_eqv (wfv_low h' hB') (norm_respects (tfH_even z))

/-- **`|Im z| ≥ 1/(K+1)` (either sign), `‖z‖ ≤ B` ⇒ `‖ĝ(z)‖ ≥ 1/(wfvK K B + 1)`.** -/
theorem wfv_offline_im {z : Cx} {K B : Nat}
    (h : R.Le (R.ofQ (invSucc K)) z.im ∨ R.Le (R.ofQ (invSucc K)) (-z.im))
    (hB : R.Le (norm z) (R.ofQ (mq B))) : R.Le (R.ofQ (invSucc (wfvK K B))) (norm (tfH z)) := by
  refine wfv_offline ?_ hB
  rcases h with h | h
  · exact Or.inr (R.le_trans h (R.le_of_eqv (R.eqv_trans (RE.eqv [z.im] (e1 := .var 0) (e2 := .neg (.neg (.var 0)))
      fun v => by qrc) (R.neg_respects (R.eqv_symm (wfv_re_im z))))))
  · exact Or.inl (R.le_trans h (R.le_of_eqv (R.eqv_symm (wfv_re_im z))))

/-- **At the zero coordinate**: if `|Re s − ½| ≥ 1/(K+1)` (`s − ½ = qns w`, `s = 2w`) and `‖wC·w + wD‖ ≤ B`, then the
  hat weight at `w` is `≥ 1/(wfvK K B + 1)` in norm — an off-line zero is always visible to `ĝ`. -/
theorem wfv_adW {w : Cx} {K B : Nat}
    (h : R.Le (R.ofQ (invSucc K)) (qns w).re ∨ R.Le (R.ofQ (invSucc K)) (-(qns w).re))
    (hB : R.Le (norm (wC * w + wD)) (R.ofQ (mq B))) : R.Le (R.ofQ (invSucc (wfvK K B))) (norm (adW S0.adm w)) := by
  have hz := (qlb_zs w).1
  have h' : R.Le (R.ofQ (invSucc K)) (cI * (wC * w + wD)).re ∨ R.Le (R.ofQ (invSucc K)) (-(cI * (wC * w + wD)).re) := by
    rcases h with h | h
    · exact Or.inl (R.le_trans h (R.le_of_eqv (R.eqv_symm hz)))
    · exact Or.inr (R.le_trans h (R.le_of_eqv (R.neg_respects (R.eqv_symm hz))))
  exact R.le_of_le_of_eqv (wfv_offline h' hB) (norm_respects (eqv_symm (spH_S0_eq _)))

end Cx

end TDLean.Constructive
