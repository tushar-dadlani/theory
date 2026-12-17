/-
  TDLean.Constructive.CxThetaE -- **H2c (Hardy): the complex θ transformation**.

  On the box `|Re u| ≤ A`, `|Im u| ≤ y₀` with `cos y ≥ 1/(C₀+1)` for `|y| ≤ y₀`: `Re eᵘ ≥ 1/(E₁ᴬ(C₀+1))` and
  `‖eᵘ‖ ≤ 2E₁ᴬ` (`Cx.sbox_re`, `Cx.sbox_norm`), so `Cx.psiC_hasDeriv` applies; clamping onto the box (`Cx.clB`) gives
  total functions `ψ_T`, `ψ_T′` with `ψ_T′` the derivative of `ψ_T` on the box (`Cx.psiT_hasDeriv`).

  `E_T(u) = e^{u/4}(1 + 2ψ_T(u))` and `D_T(u) = E_T(u) − E_T(−u)` get explicit derivatives and bounds
  (`Cx.ET_hasDeriv`, `Cx.DT_hasDeriv`); `D_T` vanishes on the real axis by the real θ transformation
  `Cx.theta_u` (`Cx.DT_real`), so `Cx.vert_zero` climbs to **`E(u) = E(−u)` for `|Re u| ≤ A′`, `|Im u| ≤ y₁`**,
  `A′ + 1 ≤ A`, `y₁ + 4/(m+1) ≤ y₀ ≤ 2` (`Cx.theta_cx`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStripZero
import TDLean.Constructive.CxThetaCx
import TDLean.Constructive.CxHoloUniform
import TDLean.Constructive.CxTheta3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The strip box `|Re u| ≤ A`, `|Im u| ≤ y₀`. -/
abbrev sBox (A : Nat) (y0 : Q) (u : Cx) : Prop :=
  (R.Le (R.ofQ (-(mq A))) u.re ∧ R.Le u.re (R.ofQ (mq A))) ∧ (R.Le (R.ofQ (-y0)) u.im ∧ R.Le u.im (R.ofQ y0))

/-- Clamp onto the box. -/
def clB (A : Nat) (y0 : Q) (u : Cx) : Cx := ⟨R.clampQ (-(mq A)) (mq A) u.re, R.clampQ (-y0) y0 u.im⟩

theorem sb_negmq_le (A : Nat) : Q.Le (-(mq A)) (mq A) := qneg_le' (ofInt_nonneg _)

theorem clB_mem (A : Nat) {y0 : Q} (hy : Q.Le 0 y0) (u : Cx) : sBox A y0 (clB A y0 u) :=
  ⟨⟨R.clampQ_lo _ _ _, R.clampQ_hi (sb_negmq_le A) _⟩, ⟨R.clampQ_lo _ _ _, R.clampQ_hi (qneg_le' hy) _⟩⟩

theorem clB_fix {A : Nat} {y0 : Q} {u : Cx} (hu : sBox A y0 u) : Eqv (clB A y0 u) u :=
  ⟨R.clampQ_eqv hu.1.1 hu.1.2, R.clampQ_eqv hu.2.1 hu.2.2⟩

theorem clB_resp (A : Nat) (y0 : Q) {u v : Cx} (h : Eqv u v) : Eqv (clB A y0 u) (clB A y0 v) :=
  ⟨R.clampQ_respects _ _ h.1, R.clampQ_respects _ _ h.2⟩

theorem sBox_resp {A : Nat} {y0 : Q} {u v : Cx} (h : Eqv u v) (hu : sBox A y0 u) : sBox A y0 v :=
  ⟨⟨R.le_trans hu.1.1 (R.le_of_eqv h.1), R.le_trans (R.le_of_eqv (R.eqv_symm h.1)) hu.1.2⟩,
   ⟨R.le_trans hu.2.1 (R.le_of_eqv h.2), R.le_trans (R.le_of_eqv (R.eqv_symm h.2)) hu.2.2⟩⟩

/-- **Uniform continuity from a bounded derivative** (local Lipschitz). -/
theorem uc_of_deriv {S : Cx → Prop} (hSe : ∀ {a b : Cx}, Eqv a b → S a → S b) {F F' : Cx → Cx} {ω : Nat → Nat} {B : Nat}
    (hF : HasDerivOnD S (fun z _ => F z) (fun z _ => F' z) ω) (hB : ∀ z, S z → R.Le (norm (F' z)) (R.ofQ (mq B)))
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) :
    ∀ k z w, S z → S w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ω 0 + (B + 1) * (k + 1)))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)) := fun k z w hz hw hzw => by
  have h1 := deriv_lip hSe hF hB hFe hz hw (R.le_trans hzw (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans hzw
    (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le ?_)))
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  have e1 : ((B : Int) + 1) * 1 * ((k : Int) + 1) = ((B : Int) + 1) * ((k : Int) + 1) := by iring
  have e2 : (1 : Int) * (1 * (((B : Int) + 1) * ((k : Int) + 1) + 1)) = ((B : Int) + 1) * ((k : Int) + 1) + 1 := by iring
  rw [e1, e2]; omega

/-- `e^{u/4}`. -/
abbrev eq4 (u : Cx) : Cx := exp (ofR (R.ofQ (invSucc 3)) * u)

theorem norm_c4 : R.Le (norm (ofR (R.ofQ (invSucc 3)))) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 3))))) (R.ofQ_le (by
    unfold Q.Le mq ofInt invSucc; decide))

theorem box_c4 (A : Nat) {u : Cx} {y0 : Q} (hy : Q.Le y0 2) (hu : sBox A y0 u) :
    R.Le (norm (ofR (R.ofQ (invSucc 3)) * u)) (R.ofQ (mq (A + 2))) := by
  have hre : R.Le (R.abs u.re) (R.ofQ (mq A)) := R.abs_le_of_both hu.1.2 (R.le_trans (R.neg_le_neg hu.1.1)
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq A)))) (e2 := .const (mq A)) fun v => by simp only [RE.ev]; qeq)))
  have him : R.Le (R.abs u.im) (R.ofQ 2) := R.abs_le_of_both (R.le_trans hu.2.2 (R.ofQ_le hy)) (R.le_trans (R.neg_le_neg hu.2.1)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-y0))) (e2 := .const y0) fun v => by simp only [RE.ev]; qeq))
      (R.ofQ_le hy)))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg norm_c4 (norm_nonneg _)) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add hre him)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const (mq 1)) (.add (.const (mq A)) (.const 2))) (e2 := .const (mq (A + 2)))
    fun v => by simp only [RE.ev]; qeq

theorem eq4_hasDeriv (A : Nat) {y0 : Q} (hy : Q.Le y0 2) :
    ∃ ω, HasDerivOnD (sBox A y0) (fun u _ => eq4 u) (fun u _ => eq4 u * (ofR (R.ofQ (invSucc 3)) * ofR (R.ofQ 1))) ω :=
  ⟨_, compD (E := fun z => R.Le (norm z) (R.ofQ (mq (A + 2)))) (fun e h => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) h)
    (exp_hasDerivOnD (A + 2)) (fun e => exp_respects e)
    (K := fun z _ => ofR (R.ofQ (invSucc 3)) * z) (GK := fun _ _ => ofR (R.ofQ (invSucc 3)) * ofR (R.ofQ 1))
    (cmulD (id_hasDerivOnD (sBox A y0)) _ norm_c4) (fun z hz => box_c4 A hy hz) (B := 2 * eB (A + 2) + 1)
    (fun z hz => R.le_trans (norm_exp_ball (box_c4 A hy hz)) (R.ofQ_le (mq_le_of (Nat.le_succ _))))
    (fun z hz => R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg norm_c4 (norm_nonneg _))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.eqv_trans (norm_ofR _)
        (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))))) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const 1))
          (e2 := .const (mq 1)) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (mq_le_of (by omega)))))))⟩

section Box
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

/-- `κ = 1/(E₁ᴬ(C₀+1))`. -/
abbrev bK (A C0 : Nat) : Nat := E1 ^ A * (C0 + 1) - 1

include hcos in
theorem sbox_re {u : Cx} (hu : sBox A y0 u) : R.Le (R.ofQ (invSucc (bK A C0))) (exp u).re := by
  have h1 : R.Le (R.ofQ (invSucc (E1 ^ A - 1))) (R.exp u.re) :=
    R.le_trans (exp_neg_ge A) (R.exp_mono (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (mq A)))
      (e2 := .const (-(mq A))) fun _ => Q.eqv_refl _)) hu.1.1))
  have h2 := hcos u.im hu.2.1 hu.2.2
  have hp : 1 ≤ E1 ^ A := Nat.one_le_pow _ _ (by unfold E1; omega)
  refine R.le_trans (R.le_of_eqv ?_) (rmul_le2 h1 h2 (R.exp_nonneg _) (R.ofQ_le (invSucc_nonneg _)))
  refine R.eqv_trans (R.ofQ_eqv ?_) (R.eqv_symm (ofQ_mulE _ _))
  unfold Q.Eqv invSucc bK; simp only [mul_num, mul_den]
  rw [Nat.sub_add_cancel hp, Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos _) : 1 ≤ E1 ^ A * (C0 + 1))]; iring

theorem sbox_norm {u : Cx} (hu : sBox A y0 u) : R.Le (norm (exp u)) (R.ofQ (mq (2 * E1 ^ A))) :=
  R.le_trans (norm_exp_le2 u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono hu.1.2) (R.le_trans (exp_le_E1 A) (R.le_of_eqv (R.eqv_symm (mq_pow _ A))))))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq (E1 ^ A)))) (e2 := .const (mq (2 * E1 ^ A)))
      fun v => by simp only [RE.ev]; qeq)))

include hcos in
theorem sbox_hk : ∀ u, sBox A y0 u → R.Le (R.ofQ (invSucc (bK A C0))) (exp u).re := fun _ hu => sbox_re A hcos hu

theorem sbox_hX : ∀ u, sBox A y0 u → R.Le (norm (exp u)) (R.ofQ (mq (2 * E1 ^ A))) := fun _ hu => sbox_norm A hu

theorem tmC_resp (n : Nat) {a b : Cx} (h : Eqv a b) : Eqv (tmC n a) (tmC n b) :=
  exp_respects (mul_respects (eqv_refl _) (exp_respects h))

theorem tdC_resp (n : Nat) {a b : Cx} (h : Eqv a b) : Eqv (tdC n a) (tdC n b) :=
  mul_respects (mul_respects (eqv_refl _) (exp_respects h)) (tmC_resp n h)

/-- **`ψ(eᵘ)`, total.** -/
abbrev psiT (u : Cx) : Cx := psiC (sbox_hk A hcos) (clB A y0 u) (clB_mem A hy0 u)

/-- **`(ψ(eᵘ))′`, total.** -/
abbrev psiT' (u : Cx) : Cx := psiC' (sbox_hk A hcos) (sbox_hX A) (clB A y0 u) (clB_mem A hy0 u)

include hy0 hcos in
theorem psiT_eq {u : Cx} (hu : sBox A y0 u) : Eqv (psiT A hy0 hcos u) (psiC (sbox_hk A hcos) u hu) :=
  dLim_congr _ _ (fun n => tmC_resp n (clB_fix hu))

include hy0 hcos in
theorem psiT'_eq {u : Cx} (hu : sBox A y0 u) : Eqv (psiT' A hy0 hcos u) (psiC' (sbox_hk A hcos) (sbox_hX A) u hu) :=
  dLim_congr _ _ (fun n => tdC_resp n (clB_fix hu))

theorem psiT_resp {u v : Cx} (h : Eqv u v) : Eqv (psiT A hy0 hcos u) (psiT A hy0 hcos v) :=
  dLim_congr _ _ (fun n => tmC_resp n (clB_resp A y0 h))

theorem psiT'_resp {u v : Cx} (h : Eqv u v) : Eqv (psiT' A hy0 hcos u) (psiT' A hy0 hcos v) :=
  dLim_congr _ _ (fun n => tdC_resp n (clB_resp A y0 h))

/-- **`ψ_T′` is the derivative of `ψ_T` on the box.** -/
theorem psiT_hasDeriv : HasDerivOnD (sBox A y0) (fun u _ => psiT A hy0 hcos u) (fun u _ => psiT' A hy0 hcos u)
    (fun k => tK2 (bK A C0) (2 * E1 ^ A) * (0 + 2) * (k + 1) + 0) := by
  intro k u h hu huh hh
  have d := psiC_hasDeriv (sbox_hk A hcos) (sbox_hX A) k u h hu huh hh
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (psiT_eq A hy0 hcos huh) (neg_respects (psiT_eq A hy0 hcos hu)))
    (neg_respects (mul_respects (psiT'_eq A hy0 hcos hu) (eqv_refl _))))) d

/-- Bounds for `ψ_T`, `ψ_T′`, everywhere. -/
abbrev bPs (A C0 : Nat) : Nat := (bK A C0 + 1) * (0 + 2) + 2
abbrev bPs' (A C0 : Nat) : Nat := 4 * (2 * E1 ^ A) * ((bK A C0 + 1) * (bK A C0 + 1)) * (0 + 2) + 2

theorem psiT_bd (u : Cx) : R.Le (norm (psiT A hy0 hcos u)) (R.ofQ (mq (bPs A C0))) := dLim_bd _

theorem psiT'_bd (u : Cx) : R.Le (norm (psiT' A hy0 hcos u)) (R.ofQ (mq (bPs' A C0))) := dLim_bd _

/-- **`E_T(u) = e^{u/4}(1 + 2ψ_T(u))`.** -/
abbrev ET (u : Cx) : Cx := eq4 u * Th (psiT A hy0 hcos u)

/-- Its derivative. -/
abbrev ET' (u : Cx) : Cx := eq4 u * (ofR (R.ofQ (invSucc 3)) * ofR (R.ofQ 1)) * Th (psiT A hy0 hcos u) +
  eq4 u * (ofR (R.ofQ 0) + (psiT' A hy0 hcos u + psiT' A hy0 hcos u))

theorem ET_resp {u v : Cx} (h : Eqv u v) : Eqv (ET A hy0 hcos u) (ET A hy0 hcos v) :=
  mul_respects (exp_respects (mul_respects (eqv_refl _) h))
    (add_respects (eqv_refl _) (add_respects (psiT_resp A hy0 hcos h) (psiT_resp A hy0 hcos h)))

theorem ET'_resp {u v : Cx} (h : Eqv u v) : Eqv (ET' A hy0 hcos u) (ET' A hy0 hcos v) :=
  add_respects (mul_respects (mul_respects (exp_respects (mul_respects (eqv_refl _) h)) (eqv_refl _))
      (add_respects (eqv_refl _) (add_respects (psiT_resp A hy0 hcos h) (psiT_resp A hy0 hcos h))))
    (mul_respects (exp_respects (mul_respects (eqv_refl _) h))
      (add_respects (eqv_refl _) (add_respects (psiT'_resp A hy0 hcos h) (psiT'_resp A hy0 hcos h))))

theorem te_one : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))))
    (R.ofQ_le (by unfold Q.Le mq ofInt; decide))

theorem te_zero : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 0)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _))))
    (R.ofQ_le (by unfold Q.Le mq ofInt; decide))

/-- The bound of `E_T′` on the box. -/
abbrev bET (A C0 : Nat) : Nat :=
  2 * eB (A + 2) * (1 * 1) * (1 + (bPs A C0 + bPs A C0)) + 2 * eB (A + 2) * (0 + (bPs' A C0 + bPs' A C0))

theorem eq4_bd {y0 : Q} (hy : Q.Le y0 2) {u : Cx} (hu : sBox A y0 u) : R.Le (norm (eq4 u)) (R.ofQ (mq (2 * eB (A + 2)))) :=
  norm_exp_ball (box_c4 A hy hu)

include hy0 hcos in
theorem ET'_bd (hy : Q.Le y0 2) {u : Cx} (hu : sBox A y0 u) : R.Le (norm (ET' A hy0 hcos u)) (R.ofQ (mq (bET A C0))) :=
  bd_add (bd_mul (bd_mul (eq4_bd A hy hu) (bd_mul norm_c4 te_one)) (bd_add te_one (bd_add (psiT_bd A hy0 hcos u)
      (psiT_bd A hy0 hcos u))))
    (bd_mul (eq4_bd A hy hu) (bd_add te_zero (bd_add (psiT'_bd A hy0 hcos u) (psiT'_bd A hy0 hcos u))))

include hy0 hcos in
theorem ET_hasDeriv (hy : Q.Le y0 2) :
    ∃ ω, HasDerivOnD (sBox A y0) (fun u _ => ET A hy0 hcos u) (fun u _ => ET' A hy0 hcos u) ω := by
  obtain ⟨ω, he⟩ := eq4_hasDeriv A hy
  exact ⟨_, mulD he (addD (const_hasDerivOnD _ (ofR (R.ofQ 1))) (addD (psiT_hasDeriv A hy0 hcos) (psiT_hasDeriv A hy0 hcos)))
    (fun z hz => eq4_bd A hy hz) (fun z hz => bd_mul (eq4_bd A hy hz) (bd_mul norm_c4 te_one))
    (fun z _ => bd_add te_one (bd_add (psiT_bd A hy0 hcos z) (psiT_bd A hy0 hcos z)))
    (fun z _ => bd_add te_zero (bd_add (psiT'_bd A hy0 hcos z) (psiT'_bd A hy0 hcos z)))⟩

theorem sBox_neg {u : Cx} (hu : sBox A y0 u) : sBox A y0 (-u) :=
  ⟨⟨R.le_trans (R.neg_le_neg hu.1.2) (R.le_refl _), R.le_trans (R.neg_le_neg hu.1.1)
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq A)))) (e2 := .const (mq A)) fun v => by simp only [RE.ev]; qeq))⟩,
    ⟨R.le_trans (R.neg_le_neg hu.2.2) (R.le_refl _), R.le_trans (R.neg_le_neg hu.2.1)
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-y0))) (e2 := .const y0) fun v => by simp only [RE.ev]; qeq))⟩⟩

/-- **`D_T(u) = E_T(u) − E_T(−u)`.** -/
abbrev DT (u : Cx) : Cx := ET A hy0 hcos u + -ET A hy0 hcos (-u)

abbrev DT' (u : Cx) : Cx := ET' A hy0 hcos u + -(ET' A hy0 hcos (-u) * -ofR (R.ofQ 1))

theorem DT_resp {u v : Cx} (h : Eqv u v) : Eqv (DT A hy0 hcos u) (DT A hy0 hcos v) :=
  add_respects (ET_resp A hy0 hcos h) (neg_respects (ET_resp A hy0 hcos (neg_respects h)))

theorem DT'_resp {u v : Cx} (h : Eqv u v) : Eqv (DT' A hy0 hcos u) (DT' A hy0 hcos v) :=
  add_respects (ET'_resp A hy0 hcos h) (neg_respects (mul_respects (ET'_resp A hy0 hcos (neg_respects h)) (eqv_refl _)))

include hy0 hcos in
theorem DT'_bd (hy : Q.Le y0 2) {u : Cx} (hu : sBox A y0 u) :
    R.Le (norm (DT' A hy0 hcos u)) (R.ofQ (mq (bET A C0 + bET A C0 * 1))) :=
  bd_add (ET'_bd A hy0 hcos hy hu) (bd_neg (bd_mul (ET'_bd A hy0 hcos hy (sBox_neg A hu)) (bd_neg te_one)))

include hy0 hcos in
theorem DT_hasDeriv (hy : Q.Le y0 2) :
    ∃ ω, HasDerivOnD (sBox A y0) (fun u _ => DT A hy0 hcos u) (fun u _ => DT' A hy0 hcos u) ω := by
  obtain ⟨ω, he⟩ := ET_hasDeriv A hy0 hcos hy
  exact ⟨_, addD he (negD (compD (fun e h => sBox_resp e h) he (fun e => ET_resp A hy0 hcos e)
    (K := fun z _ => -z) (GK := fun _ _ => -ofR (R.ofQ 1)) (negD (id_hasDerivOnD (sBox A y0)))
    (fun z hz => sBox_neg A hz) (B := bET A C0 + 1)
    (fun z hz => R.le_trans (ET'_bd A hy0 hcos hy (sBox_neg A hz)) (R.ofQ_le (mq_le_of (Nat.le_succ _))))
    (fun z hz => R.le_trans (bd_neg te_one) (R.ofQ_le (mq_le_of (by omega))))))⟩

/-! ### The real axis: `D_T = 0` there, by the real θ transformation -/

theorem negmul_ofR (a b : R) : Eqv (-(ofR a) * ofR b) (ofR (-(a * b))) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.neg (.const 0)) (.const 0))))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [a, b] (e1 := .add (.mul (.neg (.var 0)) (.const 0)) (.mul (.neg (.const 0)) (.var 1)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; qeq⟩

theorem neg_ofR' (x : R) : Eqv (-(ofR x)) (ofR (-x)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩

theorem tmC_real (n : Nat) (x : R) : Eqv (tmC n (ofR x)) (qt x n) :=
  eqv_trans (exp_respects (eqv_trans (mul_respects (eqv_refl _) (exp_ofR x)) (negmul_ofR _ _))) (exp_ofR _)

theorem eq4_real (x : R) : Eqv (eq4 (ofR x)) (ofR (R.exp (R.ofQ (invSucc 3) * x))) :=
  eqv_trans (exp_respects (eqv_symm (ofR_mul' _ _))) (exp_ofR _)

include hy0 in
theorem sBox_ofR {x : R} (h1 : R.Le (R.ofQ (-(mq A))) x) (h2 : R.Le x (R.ofQ (mq A))) : sBox A y0 (ofR x) :=
  ⟨⟨h1, h2⟩, ⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-y0)) (e2 := .neg (.const y0)) fun v => by
      simp only [RE.ev]; first | decide | exact Q.eqv_refl _)) (R.le_trans (R.neg_le_neg (R.ofQ_le hy0)) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide))), R.ofQ_le hy0⟩⟩

theorem box_negx {x : R} (h1 : R.Le (R.ofQ (-(mq A))) x) (h2 : R.Le x (R.ofQ (mq A))) :
    R.Le (R.ofQ (-(mq A))) (-x) ∧ R.Le (-x) (R.ofQ (mq A)) :=
  ⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq A))) (e2 := .neg (.const (mq A))) fun v => by
      simp only [RE.ev]; first | decide | exact Q.eqv_refl _)) (R.neg_le_neg h2),
    R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq A)))) (e2 := .const (mq A)) fun v => by
      simp only [RE.ev]; qeq))⟩

include hy0 hcos in
theorem qtE_dbound {x : R} (h1 : R.Le (R.ofQ (-(mq A))) x) (h2 : R.Le x (R.ofQ (mq A))) :
    DBound (qt x) (bK A C0 + 1) 0 := fun n =>
  R.le_of_eqv_of_le (norm_respects (eqv_symm (tmC_real n x))) (tmC_dbound (sbox_hk A hcos) (sBox_ofR A hy0 h1 h2) n)

include hy0 hcos in
theorem ET_real {x : R} (h1 : R.Le (R.ofQ (-(mq A))) x) (h2 : R.Le x (R.ofQ (mq A))) {K j : Nat} (h : DBound (qt x) K j) :
    Eqv (ET A hy0 hcos (ofR x)) (ofR (R.exp (R.ofQ (invSucc 3) * x)) * Th (dLim (qt x) h)) := by
  have hp : Eqv (psiT A hy0 hcos (ofR x)) (dLim (qt x) h) :=
    eqv_trans (psiT_eq A hy0 hcos (sBox_ofR A hy0 h1 h2)) (dLim_congr _ _ (fun n => tmC_real n x))
  exact mul_respects (eq4_real x) (add_respects (eqv_refl _) (add_respects hp hp))

include hy0 hcos in
/-- **`E_T(x) = E_T(−x)` for real `x`** — the real θ transformation. -/
theorem DT_real {x : R} (h1 : R.Le (R.ofQ (-(mq A))) x) (h2 : R.Le x (R.ofQ (mq A))) :
    Eqv (DT A hy0 hcos (ofR x)) (ofR (R.ofQ 0)) := by
  obtain ⟨n1, n2⟩ := box_negx A h1 h2
  have hd1 := qtE_dbound A hy0 hcos h1 h2
  have hd2 := qtE_dbound A hy0 hcos n1 n2
  have habs : R.Le (R.abs x) (R.ofQ (mq A)) := R.abs_le_of_both h2 (R.le_trans (R.neg_le_neg h1)
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq A)))) (e2 := .const (mq A)) fun v => by simp only [RE.ev]; qeq)))
  have th := theta_u habs hd1 hd2
  have eL := ET_real A hy0 hcos h1 h2 hd1
  have eR := eqv_trans (ET_resp A hy0 hcos (neg_ofR' x)) (ET_real A hy0 hcos n1 n2 hd2)
  have ex : R.Eqv (R.exp (R.ofQ (invSucc 3) * -x) * R.exp (R.ofQ (invSucc 1) * x)) (R.exp (R.ofQ (invSucc 3) * x)) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [x]
      (e1 := .add (.mul (.const (invSucc 3)) (.neg (.var 0))) (.mul (.const (invSucc 1)) (.var 0)))
      (e2 := .mul (.const (invSucc 3)) (.var 0)) fun v => by simp only [RE.ev]; qeq))
  have eR2 : Eqv (ET A hy0 hcos (-ofR x)) (ofR (R.exp (R.ofQ (invSucc 3) * x)) * Th (dLim (qt x) hd1)) :=
    eqv_trans eR (eqv_trans (mul_respects (eqv_refl _) (eqv_symm th)) (eqv_trans (eqv_symm (mul_assoc _ _ _))
      (mul_respects (eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' ex)) (eqv_refl _))))
  exact eqv_trans (add_respects eL (neg_respects eR2)) (add_neg _)

/-! ### Off the axis: the complex θ transformation -/

theorem box_of_near {x y : R} {c r d : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ r)) (hy : R.Le (R.abs y) (R.ofQ c))
    (hd : Q.Le (c + r) d) : R.Le (R.ofQ (-d)) x ∧ R.Le x (R.ofQ d) :=
  ⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-d)) (e2 := .neg (.const d)) fun _ => Q.eqv_refl _))
      (R.le_trans (R.neg_le_neg (R.ofQ_le hd)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (c + r)))
        (e2 := .add (.neg (.const c)) (.neg (.const r))) fun v => by simp only [RE.ev]; qeq))
        (R.le_trans (R.add_le_add (R.le_trans (R.neg_le_neg hy) (R.neg_abs_le_self' y)) (R.le_refl _)) (lo_absR h)))),
    R.le_trans (hi_absR h) (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' y) hy) (R.le_refl _))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const c) (.const r)) (e2 := .const (c + r)) fun _ => Q.eqv_refl _))
        (R.ofQ_le hd)))⟩

theorem cxe_of_sub0 {a b : Cx} (h : Eqv (a + -b) (ofR (R.ofQ 0))) : Eqv a b :=
  ⟨R.eqv_trans (RE.eqv [a.re, b.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)
      (R.eqv_trans (R.add_respects h.1 (R.eqv_refl _)) (RE.eqv [b.re] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
        fun v => by simp only [RE.ev]; qeq)),
    R.eqv_trans (RE.eqv [a.im, b.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)
      (R.eqv_trans (R.add_respects h.2 (R.eqv_refl _)) (RE.eqv [b.im] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
        fun v => by simp only [RE.ev]; qeq))⟩

theorem q4rho_le (m : Nat) (hm : 3 ≤ m) : Q.Le (mq 4 * rho m) 1 := by
  unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem qA_le {A' : Nat} (m : Nat) (hm : 3 ≤ m) (hA : A' + 1 ≤ A) : Q.Le (mq A' + mq 4 * rho m) (mq A) :=
  Q.le_trans (Q.add_le_add (Q.le_refl _) (q4rho_le m hm)) (by unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)

/-- The Taylor discs along the climb stay in the box. -/
theorem zcV_sub {a b : R} {A' m K : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A)
    (ha : R.Le (R.abs a) (R.ofQ (mq A'))) (hb : R.Le (R.abs b) (R.ofQ y1)) (hy1 : Q.Le (y1 + mq 4 * rho m) y0) :
    ∀ k, k ≤ K + 1 → ∀ w, DB (zcV a b K k) m w → sBox A y0 w := by
  intro k hk w hw
  have hre := R.le_trans (abs_re_le (w + -zcV a b K k)) hw
  have him := R.le_trans (abs_im_le (w + -zcV a b K k)) hw
  have hq1 : Q.Le (mq k * invSucc K) 1 := by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hq0 : Q.Le 0 (mq k * invSucc K) := by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hbq : R.Le (R.abs (b * R.ofQ (mq k * invSucc K))) (R.ofQ y1) :=
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
      (R.abs_of_nonneg (R.ofQ_le hq0)))) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (R.ofQ_le hq1))
        (R.le_trans (R.le_of_eqv (RE.eqv [R.abs b] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq)) hb)))
  exact ⟨box_of_near hre ha (qA_le A m hm hA), box_of_near him hbq hy1⟩

abbrev bEv (A C0 : Nat) : Nat := 2 * eB (A + 2) * (1 + (bPs A C0 + bPs A C0))

include hy0 hcos in
theorem DT_bd (hy : Q.Le y0 2) {u : Cx} (hu : sBox A y0 u) : R.Le (norm (DT A hy0 hcos u)) (R.ofQ (mq (bEv A C0 + bEv A C0))) :=
  bd_add (bd_mul (eq4_bd A hy hu) (bd_add te_one (bd_add (psiT_bd A hy0 hcos u) (psiT_bd A hy0 hcos u))))
    (bd_neg (bd_mul (eq4_bd A hy (sBox_neg A hu)) (bd_add te_one (bd_add (psiT_bd A hy0 hcos _) (psiT_bd A hy0 hcos _)))))

include hy0 hcos in
/-- **The complex θ transformation** `E(u) = E(−u)` on the inner box `|Re u| ≤ A′`, `|Im u| ≤ y₁`. -/
theorem theta_cx (hy : Q.Le y0 2) {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A)
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) {u : Cx} (hre : R.Le (R.abs u.re) (R.ofQ (mq A')))
    (him : R.Le (R.abs u.im) (R.ofQ y1)) : Eqv (ET A hy0 hcos u) (ET A hy0 hcos (-u)) := by
  obtain ⟨ω, hD⟩ := DT_hasDeriv A hy0 hcos hy
  have h4 : Q.Le 0 (mq 4 * rho m) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hy12 : R.Le (R.ofQ y1) (R.ofQ 2) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const y1) (e2 := .add (.const y1) (.const 0)) fun v => by
      simp only [RE.ev]; qeq)) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le h4)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const y1) (.const (mq 4 * rho m))) (e2 := .const (y1 + mq 4 * rho m)) fun _ => Q.eqv_refl _))
        (R.ofQ_le (Q.le_trans hy1 hy))))
  have hK : R.Le (R.abs u.im * R.ofQ (invSucc (16 * m + 15))) (R.ofQ (invSucc (8 * m + 7))) :=
    R.le_trans (R.mul_le_mul_nonneg (R.le_trans him hy12) (R.ofQ_le (invSucc_nonneg _)))
      (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (by
        unfold Q.Le invSucc; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl];
        push_cast; omega)))
  have hreal : ∀ M, 0 ≤ M → Eqv (DT A hy0 hcos ⟨u.re + R.ofQ (invSucc M), R.ofQ 0⟩) (ofR (R.ofQ 0)) := by
    intro M _
    have hn : R.Le (R.abs (u.re + R.ofQ (invSucc M) + -u.re)) (R.ofQ 1) :=
      R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [u.re] (e1 := .add (.add (.var 0) (.const (invSucc M))) (.neg (.var 0)))
        (e2 := .const (invSucc M)) fun v => by simp only [RE.ev]; qeq))) (R.le_trans (R.le_of_eqv
          (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))) (R.ofQ_le (by unfold Q.Le invSucc; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)))
    have hb := box_of_near hn hre (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_refl _))
      (by unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega : Q.Le (mq A' + 1) (mq A)))
    exact DT_real A hy0 hcos hb.1 hb.2
  have hz := vert_zero (S := sBox A y0) (m := m) hD (fun e => DT_resp A hy0 hcos e) (fun e => DT'_resp A hy0 hcos e)
    (fun w hw => DT_bd A hy0 hcos hy hw) (fun w hw => DT'_bd A hy0 hcos hy hw)
    (uc_of_deriv (fun e h => sBox_resp e h) hD (fun w hw => DT'_bd A hy0 hcos hy hw) (fun e => DT_resp A hy0 hcos e))
    u.re u.im (16 * m + 15) hK (zcV_sub A hm hA hre him hy1) (M0 := 0) hreal
  exact cxe_of_sub0 hz

end Box

end Cx

end TDLean.Constructive
