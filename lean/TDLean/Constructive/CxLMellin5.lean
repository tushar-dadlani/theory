/-
  TDLean.Constructive.CxLMellin5 -- **W1348: the root number of an even real character is a sign, and the functional
  equation** (Dirichlet L-function layer, rung L2m).

  UNCONDITIONAL. Data as in `Cx.fe_mellin_chi`, plus `v(1) = 1` and `N ≥ 2`.
  * `Cx.psiN0_apart`: `Ψ(1) = Σ_{m≥1} v(m) e^{−πm²}` is apart from `0` — the first term `e^{−π}` dominates the tail
    `Σ_{m≥2} e^{−πm²} ≤ e^{−π}/2` (via `e^{−(n+1)(n+3)} ≤ 1/(4(n+1)²)`);
  * **`Cx.eps_one`**: `ε² = 1` for `ε = τ/√N`, i.e. `τ² = N` (by the theta transformation applied twice,
    `Cx.eps_sq`) — the Gauss sum of an even real character is `±√N`;
  * **`Cx.LamChi_fe`**: the completed `Λ(w) = I(w) + ε I(1/2 − w)` — equal to `N^w π^{−w} Γ(w) L(2w, v)` on
    `Re w > 1/2` (`Cx.LamChi_eq`) and defined for every `w` — satisfies **`ε Λ(1/2 − w) = Λ(w)`**, i.e.
    `Λ(s, χ) = ε Λ(1 − s, χ)`;
  * instances: the Legendre symbol mod 5 and `(2/·)` mod 8 (`Cx.LamChi_fe_chi5`, `Cx.LamChi_fe_chi8a`).
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLMellin4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The tail of `Ψ(1)` -/

theorem nat_sq_bd (n : Nat) : 8 * ((n + 1) * (n + 1)) ≤ ((n + 1) * (n + 3)) * ((n + 1) * (n + 3)) := by
  have h9 : 9 ≤ (n + 3) * (n + 3) := Nat.mul_le_mul (show 3 ≤ n + 3 by omega) (show 3 ≤ n + 3 by omega)
  have h := Nat.mul_le_mul_left ((n + 1) * (n + 1)) h9
  calc 8 * ((n + 1) * (n + 1)) ≤ (n + 1) * (n + 1) * 9 := by omega
    _ ≤ (n + 1) * (n + 1) * ((n + 3) * (n + 3)) := h
    _ = ((n + 1) * (n + 3)) * ((n + 1) * (n + 3)) := by iring

/-- `e^{−(n+1)(n+3)} ≤ (1/4)(n+1)^{−2}`. -/
theorem expM_le (n : Nat) :
    R.Le (R.exp (-R.ofQ (mq ((n + 1) * (n + 3)))))
      (R.ofQ (invSucc 3) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hx : R.Le (R.ofQ 0) (R.ofQ (mq ((n + 1) * (n + 3)))) := R.ofQ_le (ofInt_nonneg _)
  have hp := pw_le_fact_exp hx 2
  generalize hM : (n + 1) * (n + 3) = M at hx hp
  have hnat := nat_sq_bd n
  rw [hM] at hnat
  have hq : Q.Le (mq 2 * mq (4 * ((n + 1) * (n + 1)))) (1 * mq M * mq M) := by
    unfold Q.Le mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast
    have h3 := Int.ofNat_le.2 hnat
    push_cast at h3
    exact le_of_le_of_eq (le_of_eq_of_le (by iring) h3) (by iring)
  have h2 : R.Le (R.ofQ (mq 2) * R.ofQ (mq (4 * ((n + 1) * (n + 1))))) (R.ofQ (mq 2) * R.exp (R.ofQ (mq M))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq (4 * ((n + 1) * (n + 1))))))
      (e2 := .const (mq 2 * mq (4 * ((n + 1) * (n + 1))))) fun _ => Q.eqv_refl _))
      (R.le_trans (R.ofQ_le hq) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .const (1 * mq M * mq M)) (e2 := .mul (.mul (.const 1) (.const (mq M))) (.const (mq M)))
        fun _ => Q.eqv_refl _)) hp))
  have hB : R.Le (R.ofQ (mq (4 * ((n + 1) * (n + 1))))) (R.exp (R.ofQ (mq M))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (4 * ((n + 1) * (n + 1)))))
      (e2 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.const (mq (4 * ((n + 1) * (n + 1))))))) fun v => by
        qrz)) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 1) h2) (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (mq M))]
          (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0) fun v => by qrz)))
  have hcB : R.Eqv (R.ofQ (invSucc 3 * (invSucc n * invSucc n)) * R.ofQ (mq (4 * ((n + 1) * (n + 1)))))
      (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (invSucc 3 * (invSucc n * invSucc n))) (.const (mq (4 * ((n + 1) * (n + 1))))))
      (e2 := .const 1) fun v => by qrz
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 3 * (invSucc n * invSucc n))) :=
    R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  have e1 : R.Le (R.exp (-R.ofQ (mq M))) (R.ofQ (invSucc 3 * (invSucc n * invSucc n))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.exp (-R.ofQ (mq M))] (e1 := .var 0)
      (e2 := .mul (.const 1) (.var 0)) fun v => by qringc) (R.mul_respects (R.eqv_symm hcB) (R.eqv_refl _))))
      (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' hc0 hB) (R.exp_nonneg _)) (R.le_of_eqv ?_))
    exact R.eqv_trans (R.mul_assoc _ _ _) (R.eqv_trans (R.mul_respects (R.eqv_refl _)
      (R.exp_mul_exp_neg _)) (RE.eqv [R.ofQ (invSucc 3 * (invSucc n * invSucc n))]
        (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc))
  refine R.le_trans e1 (R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .const (invSucc 3 * (invSucc n * invSucc n)))
    (e2 := .mul (.const (invSucc 3)) (.const (invSucc n * invSucc n))) fun _ => Q.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (inv_sq_rpow n))))

/-- `π(n+2)² · 1 = π + π(n+1)(n+3)` for the exponent of `qt 0 (n+1)`. -/
theorem qt0_exp (n : Nat) :
    R.Eqv (R.exp (R.Lm (n + 1)) * R.exp (R.ofQ 0)) (R.pi + R.pi * R.ofQ (mq ((n + 1) * (n + 3)))) :=
  R.eqv_trans (R.mul_respects (R.exp_Lm (n + 1)) R.exp_zero) (RE.eqv [R.pi]
    (e1 := .mul (.mul (.var 0) (.mul (.const (mq (n + 1 + 1))) (.const (mq (n + 1 + 1))))) (.const 1))
    (e2 := .add (.var 0) (.mul (.var 0) (.const (mq ((n + 1) * (n + 3)))))) fun v => by qrz)

/-- **The terms of the tail**: `e^{−π(n+2)²} ≤ e^{−π} (1/4) (n+1)^{−2}`. -/
theorem qt0_bd (n : Nat) :
    R.Le (norm (qt (R.ofQ 0) (n + 1)))
      (R.exp (-R.pi) * (R.ofQ (invSucc 3) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n)) := by
  have hx : R.Le (R.ofQ 0) (R.ofQ (mq ((n + 1) * (n + 3)))) := R.ofQ_le (ofInt_nonneg _)
  have hM : R.Le (R.ofQ (mq ((n + 1) * (n + 3)))) (R.pi * R.ofQ (mq ((n + 1) * (n + 3)))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq ((n + 1) * (n + 3)))] (e1 := .var 0)
      (e2 := .mul (.const (invSucc 0)) (.var 0)) fun v => by qrz)) (R.mul_le_mul_nonneg R.one_le_pi hx)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_respects (R.eqv_trans (R.neg_respects (qt0_exp n))
    (RE.eqv [R.pi, R.pi * R.ofQ (mq ((n + 1) * (n + 3)))] (e1 := .neg (.add (.var 0) (.var 1)))
      (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qring))) (R.exp_add _ _))) ?_
  exact R.mul_le_mul_left' (R.exp_nonneg _) (R.le_trans (R.exp_mono (R.neg_le_neg hM)) (expM_le n))

/-- The first term: `e^{−π · 1² · 1} = e^{−π}`. -/
theorem qt00 : Eqv (qt (R.ofQ 0) 0) (ofR (R.exp (-R.pi))) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.eqv_trans (R.mul_respects (R.exp_Lm 0) R.exp_zero)
    (RE.eqv [R.pi] (e1 := .mul (.mul (.var 0) (.mul (.const (mq (0 + 1))) (.const (mq (0 + 1))))) (.const 1))
      (e2 := .var 0) fun v => by qrz))))

theorem pi_abs4 : R.Le (R.abs (-R.pi)) (R.ofQ (mq 4)) :=
  R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.le_trans
    (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi)) (R.le_trans R.pi_le_four
      (R.ofQ_le (by unfold Q.Le mq ofInt; decide))))

/-- **The head dominates**: if `X = f₀ + T` with `‖f₀‖ = E ≥ 1/(B+1)` and `‖T‖ ≤ 2 · E/4`, then
  `‖X‖ ≥ 1/(2B + 2)`. -/
theorem dom_apart {X f0 T : Cx} {E : R} {B : Nat} (hE : R.Le (R.ofQ (invSucc B)) E) (h : Eqv X (f0 + T))
    (hf : R.Eqv (norm f0) E) (hT : R.Le (norm T) ((E * R.ofQ (invSucc 3)) * R.ofQ (mq (0 + 2)))) :
    R.Le (R.ofQ (invSucc (2 * B + 1))) (norm X) := by
  have e0 : Eqv ((f0 + T) + -T) f0 := ⟨RE.eqv [f0.re, T.re]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qring,
    RE.eqv [f0.im, T.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0)
      fun v => by qring⟩
  have f0e : Eqv f0 (X + -T) := eqv_trans (eqv_symm e0) (add_respects (eqv_symm h) (eqv_refl _))
  have h1 : R.Le E (norm X + norm T) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm hf)) (R.le_trans (R.le_of_eqv (norm_respects f0e))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _)))))
  have h2 : R.Le E (norm X + E * R.ofQ (invSucc 1)) :=
    R.le_trans h1 (R.add_le_add (R.le_refl _) (R.le_trans hT (R.le_of_eqv (RE.eqv [E]
      (e1 := .mul (.mul (.var 0) (.const (invSucc 3))) (.const (mq (0 + 2))))
      (e2 := .mul (.var 0) (.const (invSucc 1))) fun v => by qrz))))
  have h3 : R.Le (E * R.ofQ (invSucc 1)) (norm X) :=
    R.le_trans (R.le_of_eqv (RE.eqv [E] (e1 := .mul (.var 0) (.const (invSucc 1)))
      (e2 := .add (.var 0) (.neg (.mul (.var 0) (.const (invSucc 1))))) fun v => by qrz))
      (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv [norm X, E * R.ofQ (invSucc 1)]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qring)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * B + 1)))
    (e2 := .mul (.const (invSucc B)) (.const (invSucc 1))) fun v => by qrz))
    (R.le_trans (R.mul_le_mul_nonneg hE (R.ofQ_le (invSucc_nonneg 1))) h3)

section Chi

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hP : 1 ≤ P) (h1 : v 1 = 1)

/-- A dominated series whose first term has norm `E ≥ 1/(B+1)` and whose later terms are at most
  `(E/4)(n+1)^{−2}` is apart from `0`. -/
def apart_of_head {f : Nat → Cx} {K : Nat} (hf : DBound f K 0) {E : R} {B : Nat}
    (hE : R.Le (R.ofQ (invSucc B)) E) (h0 : R.Eqv (norm (f 0)) E)
    (ht : ∀ m, R.Le (norm (f (m + 1))) ((E * R.ofQ (invSucc 3)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m))
    (hc0 : R.Le (R.ofQ 0) (E * R.ofQ (invSucc 3))) : Apart0 (dLim f hf) :=
  ⟨2 * B + 1, dom_apart hE (dLim_succ hf (dbound_succ hf)) h0 (dLim_norm_real (dbound_succ hf) hc0 ht)⟩

include hP h1 in
/-- **`Ψ(1) = Σ_{m≥1} v(m) e^{−πm²}` is apart from `0`.** -/
def psiN0_apart : Apart0 (PsiNc P v hb (R.ofQ 0)) :=
  have hc := vN_bd' P v hb
  have hv1 : vN P v (0 + 1) = 1 := by
    show v ((0 + 1) % (P + 1)) = 1
    rw [Nat.mod_eq_of_lt (by omega)]; exact h1
  apart_of_head _ (exp_two_bounds pi_abs4).1
    (by
      show R.Eqv (norm (ofZ (vN P v (0 + 1)) * qt (R.ofQ 0) 0)) (R.exp (-R.pi))
      rw [hv1]
      exact R.eqv_trans (norm_respects (eqv_trans (mul_respects ofZ_one (eqv_refl _))
        (eqv_trans (one_mul_eqv' _) qt00))) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _))))
    (fun m => R.le_trans (norm_mul_le_of (ofZ_le1 (hc (m + 1 + 1)).1 (hc (m + 1 + 1)).2)) (R.le_trans
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (qt0_bd m)) (R.le_of_eqv (RE.eqv
        [R.exp (-R.pi), R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m]
        (e1 := .mul (.const (mq 1)) (.mul (.var 0) (.mul (.const (invSucc 3)) (.var 1))))
        (e2 := .mul (.mul (.var 0) (.const (invSucc 3))) (.var 1)) fun v => by qrz))))
    (R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (invSucc_nonneg _)))

include hb h0 hz hev hfib hneg hP h1 in
/-- **`ε² = 1`**, i.e. `τ² = N`: the Gauss sum of an even real character with `v(1) = 1` is `±√N`. -/
theorem eps_one : Eqv (epsT P v * epsT P v) (ofR (R.ofQ 1)) :=
  eps_sq P v hb h0 hz hev hfib hneg (R.lnat P) ((psiN0_apart P v hb hP h1).congr
    (PsiN_respects P v hb (RE.eqv [R.lnat P] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0)))
      fun v => by qringc)))

include h0 hz hev hfib hneg hP h1 in
/-- **The functional equation of the completed `L(s, χ)`**: `ε Λ(1/2 − w) = Λ(w)` for every `w`, i.e.
  `Λ(s, χ) = ε Λ(1 − s, χ)`, `ε = τ/√N`, `ε² = 1`. -/
theorem LamChi_fe (w : Cx) {S S' : Nat} (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm (hf + -w)) (R.ofQ (mq S'))) :
    Eqv (epsT P v * LamChi P v hb (hf + -w) hS') (LamChi P v hb w hS) :=
  LamChi_symm P v hb (eps_one P v hb h0 hz hev hfib hneg hP h1) w hS hS'

end Chi

/-! ## Instances -/

/-- **`Λ(s, χ₅) = ε Λ(1 − s, χ₅)`** for the Legendre symbol mod 5. -/
theorem LamChi_fe_chi5 (w : Cx) {S S' : Nat} (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm (hf + -w)) (R.ofQ (mq S'))) :
    Eqv (epsT 4 chi5v * LamChi 4 chi5v chi5_bd (hf + -w) hS') (LamChi 4 chi5v chi5_bd w hS) :=
  LamChi_fe 4 chi5v chi5_bd (by decide) (by decide) (by decide) chi5_gauss (by decide) (by decide)
    (by decide) w hS hS'

/-- **`Λ(s, χ₈) = ε Λ(1 − s, χ₈)`** for `χ₈ = (2/·)` mod 8. -/
theorem LamChi_fe_chi8a (w : Cx) {S S' : Nat} (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm (hf + -w)) (R.ofQ (mq S'))) :
    Eqv (epsT 7 chi8av * LamChi 7 chi8av chi8a_bd (hf + -w) hS') (LamChi 7 chi8av chi8a_bd w hS) :=
  LamChi_fe 7 chi8av chi8a_bd (by decide) (by decide) (by decide) chi8a_gauss (by decide) (by decide)
    (by decide) w hS hS'

/-- **`τ(χ₅)² = 5`** (as `ε² = 1`). -/
theorem eps_one_chi5 : Eqv (epsT 4 chi5v * epsT 4 chi5v) (ofR (R.ofQ 1)) :=
  eps_one 4 chi5v chi5_bd (by decide) (by decide) (by decide) chi5_gauss (by decide) (by decide) (by decide)

/-- **`τ(χ₈)² = 8`** (as `ε² = 1`). -/
theorem eps_one_chi8a : Eqv (epsT 7 chi8av * epsT 7 chi8av) (ofR (R.ofQ 1)) :=
  eps_one 7 chi8av chi8a_bd (by decide) (by decide) (by decide) chi8a_gauss (by decide) (by decide) (by decide)

end Cx

end TDLean.Constructive
