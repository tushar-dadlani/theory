/-
  TDLean.Constructive.CxTestDecay -- **the closed form and the decay of the test weight** (Move 7, stage 2, second
  part; W818).

  * Power-series algebra for coefficients of `exp` type: sums (`Cx.psum_add`), the substitution `z ↦ c z` for
    `‖c‖ ≤ 1` (`Cx.psum_scale`), the shift by `z²` (`Cx.psum_shift2`), constants (`Cx.psum_c2`).
  * **The closed form** (`Cx.tfS_closed`): `z² f̂(z) + e^{iz} + e^{−iz} = 2`, i.e. `f̂(z) = 2(1 − cos z)/z²`, from the
    coefficient identity `tfaₙ₋₂ + (iⁿ + (−i)ⁿ)/n! = 2·[n = 0]` (`Cx.tf_coef`, a two-step induction) and `exp = Σ zⁿ/n!`.
  * **The decay** (`Cx.tfS_decay`): `(1 + ‖z‖²)‖f̂(z)‖ ≤ C e^{|Im z|}`, and so (`Cx.tfH_decay`)
    **`‖h(z)‖ (1 + x²)² ≤ C² e^{2|y|}`** for `z = x + iy`, with the explicit constant `C = 5(Cbd 2 + 2) + 48`. The norm is
    the ℓ¹ norm `|Re| + |Im|` of the tower. This is the bound `|h(x+iy)| ≤ C e^{2a|y|}/(1+x²)²` with `a = 1` (the support of
    `g = f ∗ f̃` is `[−2, 2]`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTestFn
import TDLean.Constructive.CxRealPow
import TDLean.Constructive.CxLowPt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `qrc` without its first `simp only [RE.ev]`. -/
macro "qtail" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; try (push_cast; iring)))

namespace Cx

/-! ## Power-series algebra -/

theorem tfadd4_alg (A B x y p : Cx) : Eqv ((A + B) + (x + y) * p) ((A + x * p) + (B + y * p)) :=
  CE.eqv [A, B, x, y, p] (e1 := .add (.add (.var 0) (.var 1)) (.mul (.add (.var 2) (.var 3)) (.var 4)))
    (e2 := .add (.add (.var 0) (.mul (.var 2) (.var 4))) (.add (.var 1) (.mul (.var 3) (.var 4))))
    (fun v => by cering) (fun v => by cering)

theorem tfadd_mul_alg (x y p : Cx) : Eqv ((x + y) * p) (x * p + y * p) :=
  CE.eqv [x, y, p] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem tdPsumN_add (a b : Nat → Cx) (z : Cx) : ∀ N, Eqv (psumN (fun n => a n + b n) z N) (psumN a z N + psumN b z N)
  | 0 => tfadd_mul_alg _ _ _
  | N + 1 => eqv_trans (add_respects (tdPsumN_add a b z N) (eqv_refl _)) (tfadd4_alg _ _ _ _ _)

theorem expC_add {a b : Nat → Cx} {A B : Nat} (hA : ExpCoeffs a A) (hB : ExpCoeffs b B) :
    ExpCoeffs (fun n => a n + b n) (A + B) := fun n =>
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hA n) (hB n)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq A * tm (mq 1) n)) (.const (mq B * tm (mq 1) n))) (e2 := .const (mq (A + B) * tm (mq 1) n))
    fun v => by simp only [RE.ev]; generalize tm (mq 1) n = t; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num,
      mul_den]; push_cast; iring)))

/-- **`Σ (aₙ + bₙ) zⁿ = Σ aₙ zⁿ + Σ bₙ zⁿ`.** -/
theorem psum_add {a b : Nat → Cx} {A B : Nat} (hA : ExpCoeffs a A) (hB : ExpCoeffs b B) (z : Cx) :
    Eqv (psum (fun n => a n + b n) (A + B) (expC_add hA hB) z) (psum a A hA z + psum b B hB z) :=
  CauchySeq.lim_add _ _ _ (tdPsumN_add a b z)

theorem tfpow_mul_alg (P Q c z : Cx) : Eqv ((P * Q) * (c * z)) ((P * c) * (Q * z)) :=
  CE.eqv [P, Q, c, z] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering)

theorem tfpow_cmul (c z : Cx) : ∀ n, Eqv (pow (c * z) n) (pow c n * pow z n)
  | 0 => eqv_symm (one_mul_eqv _)
  | n + 1 => eqv_trans (mul_respects (tfpow_cmul c z n) (eqv_refl _)) (tfpow_mul_alg _ _ _ _)

theorem pow_norm_one {c : Cx} (hc : R.Le (norm c) (R.ofQ (mq 1))) : ∀ n, R.Le (norm (pow c n)) (R.ofQ (mq 1))
  | 0 => norm_one_le
  | n + 1 => bd_mul (pow_norm_one hc n) hc

theorem expC_scale {a : Nat → Cx} {A : Nat} (hA : ExpCoeffs a A) {c : Cx} (hc : R.Le (norm c) (R.ofQ (mq 1))) :
    ExpCoeffs (fun n => a n * pow c n) A := fun n =>
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (hA n) (norm_nonneg _))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (tm_nonneg 1 n))) (pow_norm_one hc n))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq A * tm (mq 1) n)) (.const (mq 1))) (e2 := .const (mq A * tm (mq 1) n))
        fun v => by simp only [RE.ev]; generalize mq A * tm (mq 1) n = t; unfold Q.Eqv mq ofInt; simp only [mul_num,
          mul_den]; push_cast; iring))))

theorem tfscale_term_alg (a P Q : Cx) : Eqv (a * (P * Q)) ((a * P) * Q) :=
  CE.eqv [a, P, Q] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (fun v => by cering) (fun v => by cering)

theorem tdPsumN_scale (a : Nat → Cx) (c z : Cx) : ∀ N, Eqv (psumN a (c * z) N) (psumN (fun n => a n * pow c n) z N)
  | 0 => eqv_trans (mul_respects (eqv_refl _) (tfpow_cmul c z 0)) (tfscale_term_alg _ _ _)
  | N + 1 => add_respects (tdPsumN_scale a c z N) (eqv_trans (mul_respects (eqv_refl _) (tfpow_cmul c z _)) (tfscale_term_alg _ _ _))

/-- **`Σ aₙ (cz)ⁿ = Σ (aₙ cⁿ) zⁿ`** for `‖c‖ ≤ 1`. -/
theorem psum_scale {a : Nat → Cx} {A : Nat} (hA : ExpCoeffs a A) {c : Cx} (hc : R.Le (norm c) (R.ofQ (mq 1))) (z : Cx) :
    Eqv (psum a A hA (c * z)) (psum (fun n => a n * pow c n) A (expC_scale hA hc) z) :=
  CauchySeq.lim_eqv _ _ (tdPsumN_scale a c z)

/-- The shift by two: `tfsh2 a = (0, 0, a₀, a₁, …)`. -/
def tfsh2 (a : Nat → Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | 1 => ofR (R.ofQ 0)
  | n + 2 => a n

theorem sh2_base_alg (z a : Cx) :
    Eqv ((ofR (R.ofQ 0) * (ofR (R.ofQ 1)) + ofR (R.ofQ 0) * (ofR (R.ofQ 1) * z)) + a * ((ofR (R.ofQ 1) * z) * z))
      (z * z * (a * ofR (R.ofQ 1))) :=
  CE.eqv [z, a] (e1 := .add (.add (.mul (.const 0) (.const 1)) (.mul (.const 0) (.mul (.const 1) (.var 0))))
      (.mul (.var 1) (.mul (.mul (.const 1) (.var 0)) (.var 0))))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.const 1))) (fun v => by cering) (fun v => by cering)

theorem sh2_step_alg (z S a P : Cx) : Eqv (z * z * S + a * ((P * z) * z)) (z * z * (S + a * P)) :=
  CE.eqv [z, S, a, P] (e1 := .add (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.var 2) (.mul (.mul (.var 3) (.var 0)) (.var 0))))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.add (.var 1) (.mul (.var 2) (.var 3)))) (fun v => by cering) (fun v => by cering)

theorem psumN_sh2 (a : Nat → Cx) (z : Cx) : ∀ N, Eqv (psumN (tfsh2 a) z (N + 2)) (z * z * psumN a z N)
  | 0 => sh2_base_alg z (a 0)
  | N + 1 => eqv_trans (add_respects (psumN_sh2 a z N) (eqv_refl _)) (sh2_step_alg _ _ _ _)

theorem shift2_err_alg (X Sa Pa Sb Pb : Cx) (h : Eqv Sb (X * Sa)) :
    Eqv (X * Pa + -Pb) (-(X * (Sa + -Pa)) + (Sb + -Pb)) :=
  eqv_trans (CE.eqv [X, Sa, Pa, Pb] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3)))
      (e2 := .add (.neg (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))) (.add (.mul (.var 0) (.var 1)) (.neg (.var 3))))
      (fun v => by cering) (fun v => by cering))
    (add_respects (eqv_refl _) (add_respects (eqv_symm h) (eqv_refl _)))

/-- **`z² Σ aₙ zⁿ = Σ (tfsh2 a)ₙ zⁿ`.** -/
theorem psum_shift2 {a : Nat → Cx} {A B : Nat} (hA : ExpCoeffs a A) (hB : ExpCoeffs (tfsh2 a) B) (z : Cx) :
    Eqv (z * z * psum a A hA z) (psum (tfsh2 a) B hB z) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := cxM z * cxM z * 2 + 2) fun k => ?_)
  have e1 := psum_spec hA z k (psumμ A (cxM z) k + psumμ B (cxM z) k) (Nat.le_add_right _ _)
  have e2 := psum_spec hB z k (psumμ A (cxM z) k + psumμ B (cxM z) k + 2)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hid := psumN_sh2 a z (psumμ A (cxM z) k + psumμ B (cxM z) k)
  have hzz : R.Le (norm (z * z)) (R.ofQ (mq (cxM z * cxM z))) := bd_mul (norm_le_cxM z) (norm_le_cxM z)
  generalize psumN a z (psumμ A (cxM z) k + psumμ B (cxM z) k) = Sa at e1 hid
  generalize psumN (tfsh2 a) z (psumμ A (cxM z) k + psumμ B (cxM z) k + 2) = Sb at e2 hid
  generalize psum a A hA z = Pa at e1 ⊢
  generalize psum (tfsh2 a) B hB z = Pb at e2 ⊢
  generalize z * z = X at hid hzz ⊢
  refine R.le_of_eqv_of_le (norm_respects (shift2_err_alg X Sa Pa Sb Pb hid)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _)
      (rmul_le2 hzz e1 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))) e2) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (cxM z * cxM z))) (.const (invSucc k + invSucc k)))
    (.const (invSucc k + invSucc k))) (e2 := .add (.const 0) (.const (ofInt ((cxM z * cxM z * 2 + 2 : Nat) : Int) * invSucc k)))
    fun v => by qrc

/-- The constant `2` as a power series. -/
def tfc2 : Nat → Cx
  | 0 => ofR (R.ofQ 2)
  | _ + 1 => ofR (R.ofQ 0)

theorem c2_exp : ExpCoeffs tfc2 2
  | 0 => R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const 2)) (.abs (.const 0))) (e2 := .const (mq 2 * tm (mq 1) 0))
      fun v => by simp only [RE.ev]; decide)
  | n + 1 => R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _)))
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (tm_nonneg 1 _)))

theorem psumN_c2 (z : Cx) : ∀ N, Eqv (psumN tfc2 z N) (ofR (R.ofQ 2))
  | 0 => mul_one_eqv _
  | N + 1 => by
      show Eqv (psumN tfc2 z N + ofR (R.ofQ 0) * pow z (N + 1)) _
      exact eqv_trans (add_respects (eqv_refl _) (zero_mul_eqv _)) (eqv_trans (eqv_symm (add_zero' _)) (psumN_c2 z N))

theorem psum_c2 (z : Cx) : Eqv (psum tfc2 2 c2_exp z) (ofR (R.ofQ 2)) := CauchySeq.lim_const _ (psumN_c2 z)

/-! ## The coefficient identity -/

theorem tfa_le2 : ∀ n, Q.Le (Q.abs (tfa n)) (mq 2 * tm (mq 1) (n + 2))
  | 0 => by decide
  | 1 => by unfold tfa tm; decide
  | n + 2 => by
    have ih := tfa_le2 n
    show Q.Le (Q.abs (-(tfa n * (invSucc (n + 2) * invSucc (n + 3))))) _
    refine Q.le_trans (Q.le_of_eqv (Q.eqv_trans (Q.abs_neg _) (Q.eqv_trans (Q.abs_mul _ _)
      (Q.mul_respects (Q.eqv_refl _) (Q.abs_of_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))))) ?_
    refine Q.le_trans (Q.mul_le_mul (Q.abs_nonneg _) ih (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (Q.le_refl _))
      (Q.le_of_eqv ?_)
    have e := tm_two (n + 2)
    generalize tm (mq 1) (n + 2) = T at e ⊢
    exact Q.eqv_trans (Q.mul_assoc _ _ _) (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm e))

theorem sh2_exp : ExpCoeffs (tfsh2 tfc) 2
  | 0 => R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (tm_nonneg 1 _)))
  | 1 => R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (tm_nonneg 1 _)))
  | n + 2 => R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (RE.eqv [] (e1 := .abs (.const (tfa n)))
      (e2 := .const (Q.abs (tfa n))) fun _ => Q.eqv_refl _))) (R.ofQ_le (tfa_le2 n))

/-- The exponential coefficients `iⁿ/n!` and `(−i)ⁿ/n!`. -/
abbrev tfeP (n : Nat) : Cx := ecoef n * pow cI n
abbrev tfeM (n : Nat) : Cx := ecoef n * pow (-cI) n

theorem norm_cI : R.Le (norm cI) (R.ofQ (mq 1)) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const 1))) (e2 := .const (mq 1)) fun v => by
    simp only [RE.ev]; decide)

theorem norm_mcI : R.Le (norm (-cI)) (R.ofQ (mq 1)) := R.le_of_eqv_of_le (norm_neg _) norm_cI

/-- The full coefficient. -/
abbrev tftcoef (n : Nat) : Cx := (tfsh2 tfc n + tfeP n) + tfeM n

theorem ecoef_two (n : Nat) : Eqv (ecoef (n + 2)) (ecoef n * ofR (R.ofQ (invSucc n * invSucc (n + 1)))) :=
  ⟨R.eqv_trans (R.ofQ_eqv (tm_two n)) (RE.eqv [] (e1 := .const (tm (mq 1) n * (invSucc n * invSucc (n + 1))))
      (e2 := .add (.mul (.const (tm (mq 1) n)) (.const (invSucc n * invSucc (n + 1)))) (.neg (.mul (.const 0) (.const 0))))
      fun v => by simp only [RE.ev]; generalize tm (mq 1) n = t; generalize invSucc n * invSucc (n + 1) = s; qtail),
   RE.eqv [] (e1 := .const 0) (e2 := .add (.mul (.const (tm (mq 1) n)) (.const 0)) (.mul (.const 0)
      (.const (invSucc n * invSucc (n + 1))))) fun v => by simp only [RE.ev]; generalize tm (mq 1) n = t; generalize invSucc n * invSucc (n + 1) = s; qtail⟩

theorem tfc_two (n : Nat) : Eqv (tfc (n + 2)) (-(tfc n * ofR (R.ofQ (invSucc (n + 2) * invSucc (n + 3))))) :=
  ⟨RE.eqv [] (e1 := .const (-(tfa n * (invSucc (n + 2) * invSucc (n + 3)))))
      (e2 := .neg (.add (.mul (.const (tfa n)) (.const (invSucc (n + 2) * invSucc (n + 3)))) (.neg (.mul (.const 0) (.const 0)))))
      fun v => by simp only [RE.ev]; generalize tfa n = t; generalize invSucc (n + 2) * invSucc (n + 3) = s; qtail,
   RE.eqv [] (e1 := .const 0) (e2 := .neg (.add (.mul (.const (tfa n)) (.const 0)) (.mul (.const 0)
      (.const (invSucc (n + 2) * invSucc (n + 3)))))) fun v => by simp only [RE.ev]; generalize tfa n = t; generalize invSucc (n + 2) * invSucc (n + 3) = s; qtail⟩

/-- The step: `T(n+2) = −r·T(n)` with `r = 1/((n+3)(n+4))`. -/
theorem tf_tstep_alg (t E r P Q : Cx) :
    Eqv (-(t * r) + (E * r) * ((P * cI) * cI) + (E * r) * ((Q * -cI) * -cI)) (-(r * ((t + E * P) + E * Q))) :=
  CE.eqv [t, E, r, P, Q]
    (e1 := .add (.add (.neg (.mul (.var 0) (.var 2))) (.mul (.mul (.var 1) (.var 2)) (.mul (.mul (.var 3) .ci) .ci)))
      (.mul (.mul (.var 1) (.var 2)) (.mul (.mul (.var 4) (.neg .ci)) (.neg .ci))))
    (e2 := .neg (.mul (.var 2) (.add (.add (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 1) (.var 4)))))
    (fun v => by cering) (fun v => by cering)

theorem tcoef_succ2 (n : Nat) : Eqv (tftcoef (n + 4)) (-(ofR (R.ofQ (invSucc (n + 2) * invSucc (n + 3))) * tftcoef (n + 2))) := by
  show Eqv ((tfc (n + 2) + ecoef (n + 4) * ((pow cI (n + 2) * cI) * cI)) + ecoef (n + 4) * ((pow (-cI) (n + 2) * -cI) * -cI)) _
  refine eqv_trans (add_respects (add_respects (tfc_two n) (mul_respects (ecoef_two (n + 2)) (eqv_refl _)))
    (mul_respects (ecoef_two (n + 2)) (eqv_refl _))) ?_
  exact tf_tstep_alg _ _ _ _ _

theorem tcoef_zero_alg :
    Eqv ((ofR (R.ofQ 0) + ofR (R.ofQ 1) * ofR (R.ofQ 1)) + ofR (R.ofQ 1) * ofR (R.ofQ 1)) (ofR (R.ofQ 2)) :=
  CE.eqv [] (e1 := .add (.add (.const 0) (.mul (.const 1) (.const 1))) (.mul (.const 1) (.const 1))) (e2 := .const 2)
    (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)

/-- **The coefficient identity**: `tftcoef n = 2·[n = 0]`. -/
theorem tf_coef : ∀ n, Eqv (tftcoef n) (tfc2 n)
  | 0 => tcoef_zero_alg
  | 1 => CE.eqv [] (e1 := .add (.add (.const 0) (.mul (.const (tm (mq 1) 1)) (.mul (.const 1) .ci)))
      (.mul (.const (tm (mq 1) 1)) (.mul (.const 1) (.neg .ci)))) (e2 := .const 0) (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)
  | 2 => CE.eqv [] (e1 := .add (.add (.const (tfa 0)) (.mul (.const (tm (mq 1) 2)) (.mul (.mul (.const 1) .ci) .ci)))
      (.mul (.const (tm (mq 1) 2)) (.mul (.mul (.const 1) (.neg .ci)) (.neg .ci)))) (e2 := .const 0) (fun v => by simp only [CE.ri, RE.ev]; decide)
      (fun v => by simp only [CE.ri, RE.ev]; decide)
  | 3 => CE.eqv [] (e1 := .add (.add (.const (tfa 1)) (.mul (.const (tm (mq 1) 3))
      (.mul (.mul (.mul (.const 1) .ci) .ci) .ci))) (.mul (.const (tm (mq 1) 3))
      (.mul (.mul (.mul (.const 1) (.neg .ci)) (.neg .ci)) (.neg .ci)))) (e2 := .const 0) (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)
  | n + 4 => eqv_trans (tcoef_succ2 n) (eqv_trans (neg_respects (mul_respects (eqv_refl _) (tf_coef (n + 2))))
      (CE.eqv [ofR (R.ofQ (invSucc (n + 2) * invSucc (n + 3)))] (e1 := .neg (.mul (.var 0) (.const 0))) (e2 := .const 0)
        (fun v => by cering) (fun v => by cering)))

/-! ## The closed form -/

theorem expS_scale (c : Cx) (hc : R.Le (norm c) (R.ofQ (mq 1))) (z : Cx) :
    Eqv (exp (c * z)) (psum (fun n => ecoef n * pow c n) 1 (expC_scale ecoef_exp hc) z) :=
  eqv_trans (exp_eqv_expS _) (psum_scale ecoef_exp hc z)

/-- **`z² f̂(z) + e^{iz} + e^{−iz} = 2`**: `f̂(z) = 2(1 − cos z)/z²`. -/
theorem tfS_closed (z : Cx) : Eqv ((z * z * tfS z + exp (cI * z)) + exp (-cI * z)) (ofR (R.ofQ 2)) := by
  have h1 := psum_shift2 tfa_exp sh2_exp z
  have h2 := expS_scale cI norm_cI z
  have h3 := expS_scale (-cI) norm_mcI z
  have hs1 := psum_add sh2_exp (expC_scale ecoef_exp norm_cI) z
  have hs2 := psum_add (expC_add sh2_exp (expC_scale ecoef_exp norm_cI)) (expC_scale ecoef_exp norm_mcI) z
  have hc := psum_coeff (expC_add (expC_add sh2_exp (expC_scale ecoef_exp norm_cI)) (expC_scale ecoef_exp norm_mcI)) c2_exp
    tf_coef z
  refine eqv_trans (add_respects (add_respects h1 h2) h3) ?_
  refine eqv_trans (add_respects (eqv_symm hs1) (eqv_refl _)) ?_
  exact eqv_trans (eqv_symm hs2) (eqv_trans hc (psum_c2 z))

/-! ## The decay -/

theorem re_cIz (z : Cx) : R.Eqv (cI * z).re (-z.im) :=
  RE.eqv [z.re, z.im] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1)))) (e2 := .neg (.var 1))
    fun v => by qrc

theorem re_mcIz (z : Cx) : R.Eqv (-cI * z).re z.im :=
  RE.eqv [z.re, z.im] (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1)))) (e2 := .var 1)
    fun v => by qrc

theorem exp_le_abs {x a : R} (h : R.Le x (R.abs a)) {z : Cx} (hz : R.Eqv z.re x) :
    R.Le (norm (exp z)) (R.ofQ (mq 2) * R.exp (R.abs a)) :=
  R.le_trans (norm_exp_le2 z) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.exp_mono (R.le_trans (R.le_of_eqv hz) h)))

theorem tfclosed_alg (X P M : Cx) : Eqv X (ofR (R.ofQ 2) + -P + -M + ((X + P) + M + -ofR (R.ofQ 2))) :=
  CE.eqv [X, P, M] (e1 := .var 0)
    (e2 := .add (.add (.add (.const 2) (.neg (.var 1))) (.neg (.var 2))) (.add (.add (.add (.var 0) (.var 1)) (.var 2))
      (.neg (.const 2)))) (fun v => by cering) (fun v => by cering)

/-- **`‖z² f̂(z)‖ ≤ 6 e^{|Im z|}`.** -/
theorem tfS_big (z : Cx) : R.Le (norm (z * z * tfS z)) (R.ofQ (mq 6) * R.exp (R.abs z.im)) := by
  have hE := R.one_le_exp (R.abs_nonneg z.im)
  have hP := exp_le_abs (R.neg_le_abs z.im) (re_cIz z)
  have hM := exp_le_abs (R.le_abs_self' z.im) (re_mcIz z)
  have h0 : R.Le (norm ((z * z * tfS z + exp (cI * z)) + exp (-cI * z) + -ofR (R.ofQ 2))) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (tfS_closed z) (eqv_refl _)) (sub_self_zero _)))
  refine R.le_of_eqv_of_le (norm_respects (tfclosed_alg _ _ _)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const 2)) (.abs (.const 0))) (e2 := .const 2) fun v => by
        simp only [RE.ev]; decide)) (R.le_of_eqv_of_le (norm_neg _) hP))) (R.le_of_eqv_of_le (norm_neg _) hM)))
    h0) ?_))
  generalize R.exp (R.abs z.im) = E at hE ⊢
  refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 2) (e2 := .mul (.const 2) (.const 1)) fun v => by simp only [RE.ev]; decide))
    (R.mul_le_mul_left' (R.ofQ_le (by decide)) hE)) (R.le_refl _)) (R.le_refl _)) (R.le_refl (R.ofQ 0))) (R.le_of_eqv ?_)
  exact RE.eqv [E] (e1 := .add (.add (.add (.mul (.const 2) (.var 0)) (.mul (.const (mq 2)) (.var 0)))
    (.mul (.const (mq 2)) (.var 0))) (.const 0)) (e2 := .mul (.const (mq 6)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = e; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring

/-- `‖z‖² ‖f̂‖ ≤ 24 e^{|y|}` (the ℓ¹ norm is only quasi-multiplicative: `‖ab‖ ≥ ½‖a‖‖b‖`). -/
theorem tfS_big2 (z : Cx) :
    R.Le (norm z * norm z * norm (tfS z)) (R.ofQ (mq 24) * R.exp (R.abs z.im)) := by
  have g1 := norm_mul_ge (z * z) (tfS z)
  have g2 := norm_mul_ge z z
  have hb := tfS_big z
  have n0 := norm_nonneg (tfS z)
  have nz := norm_nonneg z
  have nzz := norm_nonneg (z * z)
  generalize norm (z * z * tfS z) = W at g1 hb
  generalize norm (z * z) = Z2 at g1 g2 nzz
  generalize norm (tfS z) = S at g1 n0 ⊢
  generalize norm z = N at g2 nz ⊢
  generalize R.exp (R.abs z.im) = E at hb ⊢
  -- `¼ N² S ≤ ½ Z2 S ≤ W ≤ 6E`
  have h1 : R.Le (R.ofQ (invSucc 1) * (R.ofQ (invSucc 1) * (N * N) * S)) (R.ofQ (invSucc 1) * (Z2 * S)) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.mul_le_mul_nonneg g2 n0)
  have h2 := R.le_trans h1 (R.le_trans g1 hb)
  refine R.le_trans (R.le_of_eqv (RE.eqv [N, S] (e1 := .mul (.mul (.var 0) (.var 0)) (.var 1))
    (e2 := .mul (.const (mq 4)) (.mul (.const (invSucc 1)) (.mul (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 0))) (.var 1)))) fun v => by
      qrc)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide : Q.Le 0 (mq 4))) h2) (R.le_of_eqv ?_))
  exact RE.eqv [E] (e1 := .mul (.const (mq 4)) (.mul (.const (mq 6)) (.var 0))) (e2 := .mul (.const (mq 24)) (.var 0)) fun v => by qrc

/-- The constant of the decay bound. -/
abbrev tfC : Nat := 5 * (1 * Cbd 2 + 2) + 48

/-- **`(1 + ‖z‖²)‖f̂(z)‖ ≤ C e^{|Im z|}`.** -/
theorem tfS_decay (z : Cx) :
    R.Le ((R.ofQ 1 + norm z * norm z) * norm (tfS z)) (R.ofQ (mq tfC) * R.exp (R.abs z.im)) := by
  have hE := R.one_le_exp (R.abs_nonneg z.im)
  have hb := tfS_big2 z
  have n0 := norm_nonneg (tfS z)
  have nz := norm_nonneg z
  have ht : R.Lt (R.ofQ 1) (R.ofQ (mq 2)) := ⟨3, by decide⟩
  rcases ht.cotrans (norm z) with h | h
  · -- `‖z‖ > 1`: `1 + ‖z‖² ≤ 2‖z‖²`
    have h1 : R.Le (R.ofQ 1) (norm z * norm z) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by
        simp only [RE.ev]; decide)) (rmul_le2 (R.le_of_lt h) (R.le_of_lt h) nz (R.ofQ_le (by decide)))
    generalize norm z * norm z = N2 at h1 hb ⊢
    generalize norm (tfS z) = S at hb n0 ⊢
    generalize R.exp (R.abs z.im) = E at hb hE ⊢
    have hE0 : R.Le (R.ofQ 0) E := R.le_trans (R.ofQ_le (by decide)) hE
    refine R.le_trans (R.mul_le_mul_nonneg (R.add_le_add h1 (R.le_refl N2)) n0) (R.le_trans (R.le_of_eqv (RE.eqv [N2, S]
      (e1 := .mul (.add (.var 0) (.var 0)) (.var 1)) (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrc))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide : Q.Le 0 (mq 2))) hb) ?_))
    refine R.le_trans (R.le_of_eqv (RE.eqv [E] (e1 := .mul (.const (mq 2)) (.mul (.const (mq 24)) (.var 0)))
      (e2 := .mul (.const (mq 48)) (.var 0)) fun v => by qrc)) (R.mul_le_mul_nonneg (R.ofQ_le (mqw_mono (Nat.le_add_left _ _))) hE0)
  · -- `‖z‖ < 2`: `‖f̂‖ ≤ Cbd 2 + 2`
    have hs := psum_norm tfa_exp (M := 2) (R.le_of_lt h)
    have h4 : R.Le (norm z * norm z) (R.ofQ (mq 4)) :=
      R.le_trans (rmul_le2 (R.le_of_lt h) (R.le_of_lt h) (R.ofQ_le (ofInt_nonneg 2)) nz)
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq 2))) (e2 := .const (mq 4)) fun v => by
          simp only [RE.ev]; decide))
    change R.Le (norm (tfS z)) _ at hs
    generalize norm z * norm z = N2 at h4 ⊢
    generalize norm (tfS z) = S at hs n0 ⊢
    generalize R.exp (R.abs z.im) = E at hE ⊢
    refine R.le_trans (rmul_le2 (R.add_le_add (R.le_refl _) h4) hs (R.ofQ_le (Q.add_nonneg (by decide) (ofInt_nonneg 4))) n0) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.add (.const 1) (.const (mq 4))) (.const (mq (1 * Cbd 2 + 2))))
      (e2 := .const (mq (5 * (1 * Cbd 2 + 2)))) fun v => by simp only [RE.ev]; generalize Cbd 2 = c; qtail)) ?_
    refine R.le_trans (R.ofQ_le (mqw_mono (Nat.le_add_right _ 48))) ?_
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq tfC)) (e2 := .mul (.const (mq tfC)) (.const 1)) fun v => by
      simp only [RE.ev]; generalize tfC = c; qtail)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hE)

/-- **The decay of the weight**: `‖h(x+iy)‖ (1 + x²)² ≤ C² e^{2|y|}`. -/
theorem tfH_decay (z : Cx) :
    R.Le (norm (tfH z) * ((R.ofQ 1 + z.re * z.re) * (R.ofQ 1 + z.re * z.re)))
      (R.ofQ (mq (tfC * tfC)) * R.exp (R.abs z.im + R.abs z.im)) := by
  have hd := tfS_decay z
  have hx : R.Le (z.re * z.re) (norm z * norm z) := by
    have a := abs_re_le z
    exact R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (rmul_le2 a a (norm_nonneg z) (R.abs_nonneg _)))
  have hX : R.Le (R.ofQ 1 + z.re * z.re) (R.ofQ 1 + norm z * norm z) := R.add_le_add (R.le_refl _) hx
  have hX0 : R.Le (R.ofQ 0) (R.ofQ 1 + z.re * z.re) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide))
      (R.add_le_add (R.ofQ_le (by decide)) (R.mul_self_nonneg _))
  have hH : R.Le (norm (tfH z)) (norm (tfS z) * norm (tfS z)) := norm_mul_le _ _
  have hexp := R.exp_add (R.abs z.im) (R.abs z.im)
  have hE0 := R.exp_nonneg (R.abs z.im)
  have hS0 := norm_nonneg (tfS z)
  have hZ0 : R.Le (R.ofQ 0) (R.ofQ 1 + norm z * norm z) := R.le_trans hX0 hX
  generalize R.exp (R.abs z.im + R.abs z.im) = E2 at hexp ⊢
  generalize R.exp (R.abs z.im) = E at hd hexp hE0
  generalize norm (tfH z) = Hn at hH ⊢
  generalize norm (tfS z) = S at hd hH hS0
  generalize R.ofQ 1 + z.re * z.re = X at hX hX0 ⊢
  generalize R.ofQ 1 + norm z * norm z = Z at hX hd hZ0
  have hZS : R.Le (R.ofQ 0) (Z * S) := R.mul_nonneg hZ0 hS0
  refine R.le_trans (R.mul_le_mul_nonneg hH (R.mul_nonneg hX0 hX0)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hS0 hS0) (rmul_le2 hX hX hZ0 hX0)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [S, Z] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.mul (.var 1) (.var 0))) fun v => by qrc)) ?_
  refine R.le_trans (rmul_le2 hd hd (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hE0) hZS) ?_
  refine R.le_of_eqv (R.eqv_trans (RE.eqv [E] (e1 := .mul (.mul (.const (mq tfC)) (.var 0)) (.mul (.const (mq tfC)) (.var 0)))
    (e2 := .mul (.const (mq (tfC * tfC))) (.mul (.var 0) (.var 0))) fun v => by simp only [RE.ev]; generalize tfC = c; qtail)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm hexp)))

end Cx

end TDLean.Constructive
