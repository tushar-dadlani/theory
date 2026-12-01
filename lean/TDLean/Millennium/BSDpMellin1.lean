/-
  TDLean.Millennium.BSDpMellin1 -- **BSD for `E_p : y² = x³ − p²x`, conductor `32p²`: the shifted theta function and its half-line
  integrals** (choice-free continuation, part 1).

  Generic in an integer table `c` with `|c(m+1)| ≤ B(m+1)` (`CBd`). With `β = e^{lB} = 2π/√32` and
  `ℓ = log p = R.lnat (p - 1)`, the theta function of conductor `32p²` is
  **`PsiP p c u = Φ(u − ℓ) = Σ_{n≥1} cₙ e^{−βn eᵘ/p} = Σ cₙ e^{−2πn eᵘ/√(32p²)}`** (`PsiP p`).
  * `lBP p = lB − log p` (`β/p = 2π/√(32p²) = e^{lBP p}`, now `< 1`), `LbP p m = lBP p + log(m+1)`;
  * the terms `thBcP p c v m u = c(m+1) e^{vu − (β/p)(m+1)eᵘ}`, with the right estimate
    `(m+1) e^{σu − (β/p)(m+1)eᵘ} ≤ (S+3)! p^{S+3} (m+1)^{−2}(n+1)^{−2}` for `σ ≤ S`, `u ≥ n` (`thBP_right p`):
    the factor `p^{S+3}` pays for `lBP p < 0` (`coefP p`, from `e^{k log p} ≤ p^k`);
  * `HvP p c v u = e^{vu⁺} Ψ(u⁺)` and **`IvP p c v = ∫_0^∞ e^{vu} Ψ(u) du`**, defined for every `v`, with
    `HvP_split p`: `HvP p c v u = e^{vu} Ψ(u)` for `u ≥ 0`.
  Uniform in `p`: the constant `(p−1+1)^{S+3}` replaces `41^{S+3}`. Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDMellinCx3
import TDLean.Constructive.CxGauss
import TDLean.Constructive.CxRPolyInt
import TDLean.Constructive.CxOddP3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The constant `β/p = 2π/√(32p²)` -/

/-- `log(β/p) = lB − log p`. -/
abbrev lBP (p : Nat) : R := lB + -R.lnat (p - 1)

/-- `log((β/p)(m+1))`. -/
abbrev LbP (p : Nat) (m : Nat) : R := lBP p + R.lnat m

/-- `e^{L'_m} eᵗ = e^{L_m} e^{t − log p}`. -/
theorem eP_eqv (p : Nat) (m : Nat) (t : R) :
    R.Eqv (R.exp (LbP p m) * R.exp t) (R.exp (Lb m) * R.exp (t + -R.lnat (p - 1))) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat (p - 1), R.lnat m, t]
    (e1 := .add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.var 3))
    (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 3) (.neg (.var 1)))) fun v => by qrv))
    (R.exp_add _ _))

/-- `e^{k log p} ≤ p^k`. -/
theorem exp_lP_le (p : Nat) (k : Nat) : R.Le (R.exp (R.ofQ (mq k) * R.lnat (p - 1))) (R.ofQ (mq ((p - 1 + 1) ^ k))) :=
  R.le_of_eqv_of_le (R.eqv_symm (R.pw_exp _ k)) (R.le_trans (R.pw_mono (R.exp_nonneg _)
    (R.le_of_eqv (R.exp_lnat (p - 1))) k) (pw_mq_le (p - 1 + 1) k))

/-! ## The real estimates -/

/-- `e^{σu − e^{L}e^u} ≤ k! e^{(σ−k)u − kL}`, for any real `L`. -/
theorem thB_expLP (k : Nat) (σ u L : R) :
    R.Le (R.exp (σ * u + -(R.exp L * R.exp u)))
      (R.ofQ (mq (fact k)) * R.exp ((σ + -R.ofQ (mq k)) * u + -(R.ofQ (mq k) * L))) := by
  have hx : R.Eqv (R.exp L * R.exp u) (R.exp (u + L)) :=
    R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (R.exp_add _ _))
  have e1 : R.Eqv (R.exp (σ * u + -(R.exp L * R.exp u)))
      (R.exp (σ * (u + L) + -R.exp (u + L)) * R.exp (-(σ * L))) := by
    refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hx)) ?_
    exact RE.eqv [σ, u, L, R.exp (u + L)]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 3)))
      (e2 := .add (.add (.mul (.var 0) (.add (.var 1) (.var 2))) (.neg (.var 3)))
        (.neg (.mul (.var 0) (.var 2)))) fun v => by qring
  have e2 : R.Eqv ((R.ofQ (mq (fact k)) * R.exp ((σ + -R.ofQ (mq k)) * (u + L))) * R.exp (-(σ * L)))
      (R.ofQ (mq (fact k)) * R.exp ((σ + -R.ofQ (mq k)) * u + -(R.ofQ (mq k) * L))) :=
    R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans
      (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [σ, u, L]
        (e1 := .add (.mul (.add (.var 0) (.neg (.const (mq k)))) (.add (.var 1) (.var 2)))
          (.neg (.mul (.var 0) (.var 2))))
        (e2 := .add (.mul (.add (.var 0) (.neg (.const (mq k)))) (.var 1)) (.neg (.mul (.const (mq k)) (.var 2))))
        fun v => by qring))))
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_nonneg (gexp_bound σ (u + L) k)
    (R.exp_nonneg _)) (R.le_of_eqv e2))

/-- **The weight is absorbed, at the cost of `p^{k+3}`**: `(m+1) e^{−(k+3)L'_m} ≤ p^{k+3} (m+1)^{−2}`. -/
theorem coefP (p : Nat) (k m : Nat) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (k + 3)) * LbP p m)))
      (R.ofQ (mq ((p - 1 + 1) ^ (k + 3))) * r2 m) := by
  have e1 : R.Eqv (R.exp (-(R.ofQ (mq (k + 3)) * LbP p m)))
      (R.exp (R.ofQ (mq (k + 3)) * R.lnat (p - 1)) * R.exp (-(R.ofQ (mq (k + 3)) * Lb m))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat (p - 1), R.lnat m]
      (e1 := .neg (.mul (.const (mq (k + 3))) (.add (.add (.var 0) (.neg (.var 1))) (.var 2))))
      (e2 := .add (.mul (.const (mq (k + 3))) (.var 1)) (.neg (.mul (.const (mq (k + 3)))
        (.add (.var 0) (.var 2))))) fun v => by qrv)) (R.exp_add _ _)
  have e2 : R.Eqv (R.ofQ (mq (m + 1)) * (R.exp (R.ofQ (mq (k + 3)) * R.lnat (p - 1)) *
      R.exp (-(R.ofQ (mq (k + 3)) * Lb m))))
      (R.exp (R.ofQ (mq (k + 3)) * R.lnat (p - 1)) * (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (k + 3)) * Lb m)))) :=
    RE.eqv [R.ofQ (mq (m + 1)), R.exp (R.ofQ (mq (k + 3)) * R.lnat (p - 1)), R.exp (-(R.ofQ (mq (k + 3)) * Lb m))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      fun v => by qring
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) e1) e2))
    (rmul_le2 (exp_lP_le p (k + 3)) (coef_abs k m) (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))

/-- The constant of the right estimate. -/
abbrev KP (p : Nat) (S : Nat) : Nat := fact (S + 3) * (p - 1 + 1) ^ (S + 3)

/-- **The right estimate**: `(m+1) e^{σu − (β/p)(m+1)e^u} ≤ (S+3)! p^{S+3} (m+1)^{−2}(n+1)^{−2}` for `σ ≤ S`,
  `u ≥ n`. -/
theorem thBP_right (p : Nat) {S m n : Nat} {σ u : R} (hσS : R.Le σ (R.ofQ (mq S))) (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (σ * u + -(R.exp (LbP p m) * R.exp u)))
      (R.ofQ (mq (KP p S)) * (r2 m * r2 n)) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hq : Q.Le (mq S + -mq (S + 3)) (-mq 2) := by
    unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega
  have hk : R.Le (σ + -R.ofQ (mq (S + 3))) (-R.ofQ (mq 2)) :=
    R.le_trans (R.add_le_add hσS (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq S)) (.neg (.const (mq (S + 3))))) (e2 := .const (mq S + -mq (S + 3)))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le hq) (R.le_of_eqv (RE.eqv []
        (e1 := .const (-mq 2)) (e2 := .neg (.const (mq 2))) fun _ => Q.eqv_refl _))))
  have h1 : R.Le ((σ + -R.ofQ (mq (S + 3))) * u) (-(R.ofQ (mq 2) * R.lnat n)) :=
    R.le_trans (R.mul_le_mul_nonneg hk hu0) (R.le_trans (R.le_of_eqv (RE.eqv [u]
      (e1 := .mul (.neg (.const (mq 2))) (.var 0)) (e2 := .neg (.mul (.const (mq 2)) (.var 0)))
      fun v => by qring)) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        (R.le_trans (R.lnat_le_nat n) hu))))
  have hb := thB_expLP (S + 3) σ u (LbP p m)
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1))) := R.ofQ_le (ofInt_nonneg _)
  have e1 : R.Eqv (R.ofQ (mq (m + 1)) * (R.ofQ (mq (fact (S + 3))) *
      R.exp ((σ + -R.ofQ (mq (S + 3))) * u + -(R.ofQ (mq (S + 3)) * LbP p m))))
      (R.ofQ (mq (fact (S + 3))) * (R.exp ((σ + -R.ofQ (mq (S + 3))) * u) *
        (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (S + 3)) * LbP p m))))) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _))) ?_
    exact RE.eqv [R.ofQ (mq (m + 1)), R.ofQ (mq (fact (S + 3))), R.exp ((σ + -R.ofQ (mq (S + 3))) * u),
      R.exp (-(R.ofQ (mq (S + 3)) * LbP p m))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3)))) fun v => by qring
  refine R.le_trans (R.mul_le_mul_left' hm0 hb) (R.le_trans (R.le_of_eqv e1) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rmul_le2 (R.le_trans (R.exp_mono h1)
    (R.le_of_eqv (two_rpow n))) (coefP p S m) (R.rpow_nonneg _ _) (R.mul_nonneg hm0 (R.exp_nonneg _))))
    (R.le_of_eqv ?_)
  exact RE.eqv [r2 m, r2 n]
    (e1 := .mul (.const (mq (fact (S + 3)))) (.mul (.var 1) (.mul (.const (mq ((p - 1 + 1) ^ (S + 3)))) (.var 0))))
    (e2 := .mul (.const (mq (KP p S))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul, KP]; push_cast; ring

/-! ## The terms -/

/-- `e^{wu − (β/p)(m+1)e^u}`. -/
abbrev thBP (p : Nat) (w : Cx) (m : Nat) (u : R) : Cx := exp (w * ofR u + -ofR (R.exp (LbP p m) * R.exp u))

/-- `c(m+1) e^{wu − (β/p)(m+1)e^u}`. -/
abbrev thBcP (p : Nat) (c : Nat → Int) (w : Cx) (m : Nat) (u : R) : Cx := ofZ (c (m + 1)) * thBP p w m u

theorem thBP_re (p : Nat) (w : Cx) (m : Nat) (u : R) :
    R.Eqv (w * ofR u + -ofR (R.exp (LbP p m) * R.exp u)).re (w.re * u + -(R.exp (LbP p m) * R.exp u)) :=
  RE.eqv [w.re, w.im, u, R.exp (LbP p m) * R.exp u]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by qringc

/-- `‖thBcP p‖ ≤ 2B (m+1) e^{σu − (β/p)(m+1)e^u}`. -/
theorem thBcP_norm (p : Nat) {c : Nat → Int} {B : Nat} (hc : CBd c B) (w : Cx) (m : Nat) (u : R) :
    R.Le (norm (thBcP p c w m u)) (R.ofQ (mq (2 * B)) *
      (R.ofQ (mq (m + 1)) * R.exp (w.re * u + -(R.exp (LbP p m) * R.exp u)))) := by
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  have n2 : R.Le (norm (thBP p w m u)) (R.ofQ (mq 2) * R.exp (w.re * u + -(R.exp (LbP p m) * R.exp u))) :=
    R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' h2 (R.le_of_eqv (R.exp_respects (thBP_re p w m u))))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_ofZ_le hc m) n2
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (mq (m + 1)), R.exp (w.re * u + -(R.exp (LbP p m) * R.exp u))]
    (e1 := .mul (.mul (.const (mq B)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq (2 * B))) (.mul (.var 0) (.var 1))) fun v => by qrv

/-- `w ℓ + (w(u − ℓ) − X) = wu − X`. -/
theorem shP_alg (w : Cx) (L u X : R) :
    Eqv (w * ofR L + (w * ofR (u + -L) + -ofR X)) (w * ofR u + -ofR X) :=
  eqv_trans (add_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) (eqv_trans (ofR_add' _ _)
    (add_respects (eqv_refl _) (ofR_neg_eqv _)))) (eqv_refl _)))
    (CE.eqv [w, ofR L, ofR u, ofR X]
      (e1 := .add (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))) (.neg (.var 3))))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) (fun v => by cering) (fun v => by cering))

/-- **`thBP p w m u = e^{w log p} thB w m (u − log p)`**. -/
theorem thBP_eqv (p : Nat) (w : Cx) (m : Nat) (u : R) :
    Eqv (exp (w * ofR (R.lnat (p - 1))) * thB w m (u + -R.lnat (p - 1))) (thBP p w m u) :=
  eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eqv_trans (shP_alg w (R.lnat (p - 1)) u _)
    (add_respects (eqv_refl _) (neg_respects (ofR_respects' (R.eqv_symm (eP_eqv p m u)))))))

/-- The modulus of continuity of `thBP p`. -/
abbrev thBωP (p : Nat) (w : Cx) (m : Nat) : Nat → Nat → Nat := fun A k =>
  thBω w m (A + 2 ^ (p - 1)) (cxM (exp (w * ofR (R.lnat (p - 1)))) * (k + 1))

theorem thBP_locuc (p : Nat) (w : Cx) (m : Nat) : LocUC (thBP p w m) (thBωP p w m) := by
  have h := locuc_congr (thBP_eqv p w m) (locuc_cmul (exp (w * ofR (R.lnat (p - 1))))
    (locuc_shift (thB_locuc w m) (lnat_abs_neg (p - 1))))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

abbrev thBcωP (p : Nat) (c : Nat → Int) (w : Cx) (m : Nat) : Nat → Nat → Nat := fun A k =>
  thBωP p w m A (cxM (ofZ (c (m + 1))) * (k + 1))

theorem thBcP_locuc (p : Nat) (c : Nat → Int) (w : Cx) (m : Nat) : LocUC (thBcP p c w m) (thBcωP p c w m) :=
  locuc_cmul (g := thBP p w m) (ω := thBωP p w m) (ofZ (c (m + 1))) (thBP_locuc p w m)

/-! ## The shifted theta function -/

/-- **`Ψ(u) = Φ(u − log p) = Σ_{n≥1} cₙ e^{−2πn eᵘ/√(32p²)}`**. -/
def PsiP (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B) (u : R) : Cx := Phi c hc (u + -R.lnat (p - 1))

theorem thBcP_split (p : Nat) (c : Nat → Int) (w : Cx) (m : Nat) (t : R) :
    Eqv (thBcP p c w m t) (exp (w * ofR t) * qB c (t + -R.lnat (p - 1)) m) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_respects (add_respects (eqv_refl _)
    (neg_respects (ofR_respects' (eP_eqv p m t))))) (exp_add _ _)))
    (CE.eqv [ofZ (c (m + 1)), exp (w * ofR t), exp (-ofR (R.exp (Lb m) * R.exp (t + -R.lnat (p - 1))))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      (fun v => by cering) (fun v => by cering))

/-! ## The half-line integrals -/

/-- `c(m+1) e^{vu⁺ − (β/p)(m+1)e^{u⁺}}`. -/
abbrev hBP (p : Nat) (c : Nat → Int) (v : Cx) (m : Nat) (u : R) : Cx := thBcP p c v m (R.rpos u)

/-- **The right product bound for every `v`** with `‖v‖ ≤ S`. -/
theorem hBP_rpb (p : Nat) {c : Nat → Int} {B : Nat} (hc : CBd c B) {S : Nat} {v : Cx} (hS : R.Le (norm v) (R.ofQ (mq S))) :
    RPB (hBP p c v) (2 * B * KP p S) 0 := fun m n u hu =>
  R.le_trans (thBcP_norm p hc v m (R.rpos u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thBP_right p (re_le_S hS) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem hBP_locuc (p : Nat) (c : Nat → Int) (v : Cx) (m : Nat) : LocUC (hBP p c v m) (thBcωP p c v m) :=
  locuc_rpos (f := thBcP p c v m) (thBcP_locuc p c v m)

/-- **`H_v(u) = e^{vu⁺} Ψ(u⁺)`** as a series. -/
def HvP (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (u : R) : Cx :=
  tsumR (hBP p c v) (hBP_rpb p hc hS) u

theorem HvP_locuc (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) :
    LocUC (HvP p c hc v hS) (fun A k => ωS (thBcωP p c v) (dμ (2 * B * KP p S) 0 (3 * k + 2)) A (3 * k + 2)) :=
  locuc_tsumR (fun m => hBP_locuc p c v m) (hBP_rpb p hc hS)

theorem HvP_rdecay (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) : RDecay (HvP p c hc v hS) (2 * B * KP p S * (0 + 2)) :=
  rdecay_tsumR (hBP_rpb p hc hS)

/-- **`I(v) = ∫_0^∞ e^{vu} Ψ(u) du`**, defined for every `v`. -/
def IvP (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) : Cx :=
  HInt (HvP p c hc v hS) (HvP_locuc p c hc v hS) (HvP_rdecay p c hc v hS)

theorem thBP_respects_w (p : Nat) {v v' : Cx} (e : Eqv v v') (m : Nat) (u : R) : Eqv (thBP p v m u) (thBP p v' m u) :=
  exp_respects (add_respects (mul_respects e (eqv_refl _)) (eqv_refl _))

theorem HvP_congr (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B) {v v' : Cx} (e : Eqv v v') {S S' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm v') (R.ofQ (mq S'))) (u : R) :
    Eqv (HvP p c hc v hS u) (HvP p c hc v' hS' u) :=
  dLim_congr _ _ fun m => mul_respects (eqv_refl _) (thBP_respects_w p e m _)

theorem IvP_congr (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B) {v v' : Cx} (e : Eqv v v') {S S' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm v') (R.ofQ (mq S'))) :
    Eqv (IvP p c hc v hS) (IvP p c hc v' hS') :=
  HInt_congr _ _ _ _ fun u => HvP_congr p c hc e hS hS' u

/-- **`H_v(u) = e^{vu} Ψ(u)`** for `u ≥ 0`. -/
theorem HvP_split (p : Nat) {c : Nat → Int} {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (HvP p c hc v hS u) (exp (v * ofR u) * PsiP p c hc u) := by
  unfold HvP tsumR PsiP Phi
  exact eqv_trans (dLim_congr _ (DBound_cmul (exp (v * ofR u)) (qB_dbound hc (u + -R.lnat (p - 1)))) fun m =>
    eqv_trans (locuc_respects (thBcP_locuc p c v m) (R.rpos_of_nonneg hu)) (thBcP_split p c v m u))
    (dLim_cmul _ _ _)

end TDLean.Millennium.BSD.MCx
