/-
  TDLean.Millennium.BSD17Mellin1 -- **BSD, conductor 9248: the shifted theta function and its half-line
  integrals** (choice-free continuation, part 1).

  Generic in an integer table `c` with `|c(m+1)| ≤ B(m+1)` (`CBd`). With `β = e^{lB} = 2π/√32` and
  `ℓ = log 17 = R.lnat 16`, the theta function of conductor `9248 = 32·17²` is
  **`Psi17 c u = Φ(u − ℓ) = Σ_{n≥1} cₙ e^{−βn eᵘ/17} = Σ cₙ e^{−2πn eᵘ/√9248}`** (`Psi17`).
  * `lB17 = lB − log 17` (`β/17 = 2π/√9248 = e^{lB17}`, now `< 1`), `Lb17 m = lB17 + log(m+1)`;
  * the terms `thBc17 c v m u = c(m+1) e^{vu − (β/17)(m+1)eᵘ}`, with the right estimate
    `(m+1) e^{σu − (β/17)(m+1)eᵘ} ≤ (S+3)! 17^{S+3} (m+1)^{−2}(n+1)^{−2}` for `σ ≤ S`, `u ≥ n` (`thB17_right`):
    the factor `17^{S+3}` pays for `lB17 < 0` (`coef17`, from `e^{k log 17} ≤ 17^k`);
  * `Hv17 c v u = e^{vu⁺} Ψ(u⁺)` and **`Iv17 c v = ∫_0^∞ e^{vu} Ψ(u) du`**, defined for every `v`, with
    `Hv17_split`: `Hv17 c v u = e^{vu} Ψ(u)` for `u ≥ 0`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDMellinCx3
import TDLean.Constructive.CxGauss
import TDLean.Constructive.CxRPolyInt
import TDLean.Constructive.CxOddP3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The constant `β/17 = 2π/√9248` -/

/-- `log(β/17) = lB − log 17`. -/
abbrev lB17 : R := lB + -R.lnat 16

/-- `log((β/17)(m+1))`. -/
abbrev Lb17 (m : Nat) : R := lB17 + R.lnat m

/-- `e^{L'_m} eᵗ = e^{L_m} e^{t − log 17}`. -/
theorem e17_eqv (m : Nat) (t : R) :
    R.Eqv (R.exp (Lb17 m) * R.exp t) (R.exp (Lb m) * R.exp (t + -R.lnat 16)) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat 16, R.lnat m, t]
    (e1 := .add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.var 3))
    (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 3) (.neg (.var 1)))) fun v => by qrv))
    (R.exp_add _ _))

/-- `e^{k log 17} ≤ 17^k`. -/
theorem exp_l17_le (k : Nat) : R.Le (R.exp (R.ofQ (mq k) * R.lnat 16)) (R.ofQ (mq (17 ^ k))) :=
  R.le_of_eqv_of_le (R.eqv_symm (R.pw_exp _ k)) (R.le_trans (R.pw_mono (R.exp_nonneg _)
    (R.le_of_eqv (R.exp_lnat 16)) k) (pw_mq_le 17 k))

/-! ## The real estimates -/

/-- `e^{σu − e^{L}e^u} ≤ k! e^{(σ−k)u − kL}`, for any real `L`. -/
theorem thB_expL17 (k : Nat) (σ u L : R) :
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

/-- **The weight is absorbed, at the cost of `17^{k+3}`**: `(m+1) e^{−(k+3)L'_m} ≤ 17^{k+3} (m+1)^{−2}`. -/
theorem coef17 (k m : Nat) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (k + 3)) * Lb17 m)))
      (R.ofQ (mq (17 ^ (k + 3))) * r2 m) := by
  have e1 : R.Eqv (R.exp (-(R.ofQ (mq (k + 3)) * Lb17 m)))
      (R.exp (R.ofQ (mq (k + 3)) * R.lnat 16) * R.exp (-(R.ofQ (mq (k + 3)) * Lb m))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat 16, R.lnat m]
      (e1 := .neg (.mul (.const (mq (k + 3))) (.add (.add (.var 0) (.neg (.var 1))) (.var 2))))
      (e2 := .add (.mul (.const (mq (k + 3))) (.var 1)) (.neg (.mul (.const (mq (k + 3)))
        (.add (.var 0) (.var 2))))) fun v => by qrv)) (R.exp_add _ _)
  have e2 : R.Eqv (R.ofQ (mq (m + 1)) * (R.exp (R.ofQ (mq (k + 3)) * R.lnat 16) *
      R.exp (-(R.ofQ (mq (k + 3)) * Lb m))))
      (R.exp (R.ofQ (mq (k + 3)) * R.lnat 16) * (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (k + 3)) * Lb m)))) :=
    RE.eqv [R.ofQ (mq (m + 1)), R.exp (R.ofQ (mq (k + 3)) * R.lnat 16), R.exp (-(R.ofQ (mq (k + 3)) * Lb m))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      fun v => by qring
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) e1) e2))
    (rmul_le2 (exp_l17_le (k + 3)) (coef_abs k m) (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))

/-- The constant of the right estimate. -/
abbrev K17 (S : Nat) : Nat := fact (S + 3) * 17 ^ (S + 3)

/-- **The right estimate**: `(m+1) e^{σu − (β/17)(m+1)e^u} ≤ (S+3)! 17^{S+3} (m+1)^{−2}(n+1)^{−2}` for `σ ≤ S`,
  `u ≥ n`. -/
theorem thB17_right {S m n : Nat} {σ u : R} (hσS : R.Le σ (R.ofQ (mq S))) (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (σ * u + -(R.exp (Lb17 m) * R.exp u)))
      (R.ofQ (mq (K17 S)) * (r2 m * r2 n)) := by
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
  have hb := thB_expL17 (S + 3) σ u (Lb17 m)
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1))) := R.ofQ_le (ofInt_nonneg _)
  have e1 : R.Eqv (R.ofQ (mq (m + 1)) * (R.ofQ (mq (fact (S + 3))) *
      R.exp ((σ + -R.ofQ (mq (S + 3))) * u + -(R.ofQ (mq (S + 3)) * Lb17 m))))
      (R.ofQ (mq (fact (S + 3))) * (R.exp ((σ + -R.ofQ (mq (S + 3))) * u) *
        (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (S + 3)) * Lb17 m))))) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _))) ?_
    exact RE.eqv [R.ofQ (mq (m + 1)), R.ofQ (mq (fact (S + 3))), R.exp ((σ + -R.ofQ (mq (S + 3))) * u),
      R.exp (-(R.ofQ (mq (S + 3)) * Lb17 m))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3)))) fun v => by qring
  refine R.le_trans (R.mul_le_mul_left' hm0 hb) (R.le_trans (R.le_of_eqv e1) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rmul_le2 (R.le_trans (R.exp_mono h1)
    (R.le_of_eqv (two_rpow n))) (coef17 S m) (R.rpow_nonneg _ _) (R.mul_nonneg hm0 (R.exp_nonneg _))))
    (R.le_of_eqv ?_)
  exact RE.eqv [r2 m, r2 n]
    (e1 := .mul (.const (mq (fact (S + 3)))) (.mul (.var 1) (.mul (.const (mq (17 ^ (S + 3)))) (.var 0))))
    (e2 := .mul (.const (mq (K17 S))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul, K17]; push_cast; ring

/-! ## The terms -/

/-- `e^{wu − (β/17)(m+1)e^u}`. -/
abbrev thB17 (w : Cx) (m : Nat) (u : R) : Cx := exp (w * ofR u + -ofR (R.exp (Lb17 m) * R.exp u))

/-- `c(m+1) e^{wu − (β/17)(m+1)e^u}`. -/
abbrev thBc17 (c : Nat → Int) (w : Cx) (m : Nat) (u : R) : Cx := ofZ (c (m + 1)) * thB17 w m u

theorem thB17_re (w : Cx) (m : Nat) (u : R) :
    R.Eqv (w * ofR u + -ofR (R.exp (Lb17 m) * R.exp u)).re (w.re * u + -(R.exp (Lb17 m) * R.exp u)) :=
  RE.eqv [w.re, w.im, u, R.exp (Lb17 m) * R.exp u]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by qringc

/-- `‖thBc17‖ ≤ 2B (m+1) e^{σu − (β/17)(m+1)e^u}`. -/
theorem thBc17_norm {c : Nat → Int} {B : Nat} (hc : CBd c B) (w : Cx) (m : Nat) (u : R) :
    R.Le (norm (thBc17 c w m u)) (R.ofQ (mq (2 * B)) *
      (R.ofQ (mq (m + 1)) * R.exp (w.re * u + -(R.exp (Lb17 m) * R.exp u)))) := by
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  have n2 : R.Le (norm (thB17 w m u)) (R.ofQ (mq 2) * R.exp (w.re * u + -(R.exp (Lb17 m) * R.exp u))) :=
    R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' h2 (R.le_of_eqv (R.exp_respects (thB17_re w m u))))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_ofZ_le hc m) n2
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (mq (m + 1)), R.exp (w.re * u + -(R.exp (Lb17 m) * R.exp u))]
    (e1 := .mul (.mul (.const (mq B)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq (2 * B))) (.mul (.var 0) (.var 1))) fun v => by qrv

/-- `w ℓ + (w(u − ℓ) − X) = wu − X`. -/
theorem sh17_alg (w : Cx) (L u X : R) :
    Eqv (w * ofR L + (w * ofR (u + -L) + -ofR X)) (w * ofR u + -ofR X) :=
  eqv_trans (add_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) (eqv_trans (ofR_add' _ _)
    (add_respects (eqv_refl _) (ofR_neg_eqv _)))) (eqv_refl _)))
    (CE.eqv [w, ofR L, ofR u, ofR X]
      (e1 := .add (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))) (.neg (.var 3))))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) (fun v => by cering) (fun v => by cering))

/-- **`thB17 w m u = e^{w log 17} thB w m (u − log 17)`**. -/
theorem thB17_eqv (w : Cx) (m : Nat) (u : R) :
    Eqv (exp (w * ofR (R.lnat 16)) * thB w m (u + -R.lnat 16)) (thB17 w m u) :=
  eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eqv_trans (sh17_alg w (R.lnat 16) u _)
    (add_respects (eqv_refl _) (neg_respects (ofR_respects' (R.eqv_symm (e17_eqv m u)))))))

/-- The modulus of continuity of `thB17`. -/
abbrev thBω17 (w : Cx) (m : Nat) : Nat → Nat → Nat := fun A k =>
  thBω w m (A + 2 ^ 16) (cxM (exp (w * ofR (R.lnat 16))) * (k + 1))

theorem thB17_locuc (w : Cx) (m : Nat) : LocUC (thB17 w m) (thBω17 w m) := by
  have h := locuc_congr (thB17_eqv w m) (locuc_cmul (exp (w * ofR (R.lnat 16)))
    (locuc_shift (thB_locuc w m) (lnat_abs_neg 16)))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

abbrev thBcω17 (c : Nat → Int) (w : Cx) (m : Nat) : Nat → Nat → Nat := fun A k =>
  thBω17 w m A (cxM (ofZ (c (m + 1))) * (k + 1))

theorem thBc17_locuc (c : Nat → Int) (w : Cx) (m : Nat) : LocUC (thBc17 c w m) (thBcω17 c w m) :=
  locuc_cmul (g := thB17 w m) (ω := thBω17 w m) (ofZ (c (m + 1))) (thB17_locuc w m)

/-! ## The shifted theta function -/

/-- **`Ψ(u) = Φ(u − log 17) = Σ_{n≥1} cₙ e^{−2πn eᵘ/√9248}`**. -/
def Psi17 (c : Nat → Int) {B : Nat} (hc : CBd c B) (u : R) : Cx := Phi c hc (u + -R.lnat 16)

theorem thBc17_split (c : Nat → Int) (w : Cx) (m : Nat) (t : R) :
    Eqv (thBc17 c w m t) (exp (w * ofR t) * qB c (t + -R.lnat 16) m) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_respects (add_respects (eqv_refl _)
    (neg_respects (ofR_respects' (e17_eqv m t))))) (exp_add _ _)))
    (CE.eqv [ofZ (c (m + 1)), exp (w * ofR t), exp (-ofR (R.exp (Lb m) * R.exp (t + -R.lnat 16)))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      (fun v => by cering) (fun v => by cering))

/-! ## The half-line integrals -/

/-- `c(m+1) e^{vu⁺ − (β/17)(m+1)e^{u⁺}}`. -/
abbrev hB17 (c : Nat → Int) (v : Cx) (m : Nat) (u : R) : Cx := thBc17 c v m (R.rpos u)

/-- **The right product bound for every `v`** with `‖v‖ ≤ S`. -/
theorem hB17_rpb {c : Nat → Int} {B : Nat} (hc : CBd c B) {S : Nat} {v : Cx} (hS : R.Le (norm v) (R.ofQ (mq S))) :
    RPB (hB17 c v) (2 * B * K17 S) 0 := fun m n u hu =>
  R.le_trans (thBc17_norm hc v m (R.rpos u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thB17_right (re_le_S hS) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem hB17_locuc (c : Nat → Int) (v : Cx) (m : Nat) : LocUC (hB17 c v m) (thBcω17 c v m) :=
  locuc_rpos (f := thBc17 c v m) (thBc17_locuc c v m)

/-- **`H_v(u) = e^{vu⁺} Ψ(u⁺)`** as a series. -/
def Hv17 (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (u : R) : Cx :=
  tsumR (hB17 c v) (hB17_rpb hc hS) u

theorem Hv17_locuc (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) :
    LocUC (Hv17 c hc v hS) (fun A k => ωS (thBcω17 c v) (dμ (2 * B * K17 S) 0 (3 * k + 2)) A (3 * k + 2)) :=
  locuc_tsumR (fun m => hB17_locuc c v m) (hB17_rpb hc hS)

theorem Hv17_rdecay (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) : RDecay (Hv17 c hc v hS) (2 * B * K17 S * (0 + 2)) :=
  rdecay_tsumR (hB17_rpb hc hS)

/-- **`I₁₇(v) = ∫_0^∞ e^{vu} Ψ(u) du`**, defined for every `v`. -/
def Iv17 (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) : Cx :=
  HInt (Hv17 c hc v hS) (Hv17_locuc c hc v hS) (Hv17_rdecay c hc v hS)

theorem thB17_respects_w {v v' : Cx} (e : Eqv v v') (m : Nat) (u : R) : Eqv (thB17 v m u) (thB17 v' m u) :=
  exp_respects (add_respects (mul_respects e (eqv_refl _)) (eqv_refl _))

theorem Hv17_congr (c : Nat → Int) {B : Nat} (hc : CBd c B) {v v' : Cx} (e : Eqv v v') {S S' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm v') (R.ofQ (mq S'))) (u : R) :
    Eqv (Hv17 c hc v hS u) (Hv17 c hc v' hS' u) :=
  dLim_congr _ _ fun m => mul_respects (eqv_refl _) (thB17_respects_w e m _)

theorem Iv17_congr (c : Nat → Int) {B : Nat} (hc : CBd c B) {v v' : Cx} (e : Eqv v v') {S S' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm v') (R.ofQ (mq S'))) :
    Eqv (Iv17 c hc v hS) (Iv17 c hc v' hS') :=
  HInt_congr _ _ _ _ fun u => Hv17_congr c hc e hS hS' u

/-- **`H_v(u) = e^{vu} Ψ(u)`** for `u ≥ 0`. -/
theorem Hv17_split {c : Nat → Int} {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (Hv17 c hc v hS u) (exp (v * ofR u) * Psi17 c hc u) := by
  unfold Hv17 tsumR Psi17 Phi
  exact eqv_trans (dLim_congr _ (DBound_cmul (exp (v * ofR u)) (qB_dbound hc (u + -R.lnat 16))) fun m =>
    eqv_trans (locuc_respects (thBc17_locuc c v m) (R.rpos_of_nonneg hu)) (thBc17_split c v m u))
    (dLim_cmul _ _ _)

end TDLean.Millennium.BSD.MCx
