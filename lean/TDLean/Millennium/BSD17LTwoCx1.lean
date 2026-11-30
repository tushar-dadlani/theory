/-
  TDLean.Millennium.BSD17LTwoCx1 -- **BSD rank 2, conductor `32(a+1)²`: the shifted theta function and its
  half-line integrals, generic in the shift** (choice-free, part 1).

  The construction of `BSD800Mellin1` (conductor `800 = 32·5²`, shift `log 5`) with the shift `ℓ = log(a+1)`
  (`R.lnat a`) a parameter; `a = 16` is the conductor `9248 = 32·17²` of `y² = x³ − 17x`.
  Generic in an integer table `c` with `|c(m+1)| ≤ B(m+1)` (`CBd`). With `β = e^{lB} = 2π/√32`:
  **`PsiA a c u = Φ(u − ℓ) = Σ_{n≥1} cₙ e^{−βn eᵘ/(a+1)}`**, `λₘ = β(m+1)/(a+1) = e^{LbA a m}`;
  * the terms `thBcA a c v m u = c(m+1) e^{vu − λₘ eᵘ}`, with the right estimate
    `(m+1) e^{σu − λₘ eᵘ} ≤ (S+3)! (a+1)^{S+3} (m+1)^{−2}(n+1)^{−2}` for `σ ≤ S`, `u ≥ n` (`thBA_right`);
  * `HvA a c v u = e^{vu⁺} Ψ(u⁺)` and **`IvA a c v = ∫_0^∞ e^{vu} Ψ(u) du`**, with `HvA_split`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD800Mellin1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

section ShiftA

variable (a : Nat)

/-- `log(β/(a+1)) = lB − log(a+1)`. -/
abbrev lBA : R := lB + -R.lnat a

/-- `log λₘ = log(β(m+1)/(a+1))`. -/
abbrev LbA (m : Nat) : R := lBA a + R.lnat m

theorem eA_eqv (m : Nat) (t : R) :
    R.Eqv (R.exp (LbA a m) * R.exp t) (R.exp (Lb m) * R.exp (t + -R.lnat a)) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat a, R.lnat m, t]
    (e1 := .add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.var 3))
    (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 3) (.neg (.var 1)))) fun v => by qrv))
    (R.exp_add _ _))

/-- `e^{k log(a+1)} ≤ (a+1)^k`. -/
theorem exp_lA_le (k : Nat) : R.Le (R.exp (R.ofQ (mq k) * R.lnat a)) (R.ofQ (mq ((a + 1) ^ k))) :=
  R.le_of_eqv_of_le (R.eqv_symm (R.pw_exp _ k)) (R.le_trans (R.pw_mono (R.exp_nonneg _)
    (R.le_of_eqv (R.exp_lnat a)) k) (pw_mq_le (a + 1) k))

theorem coefA (k m : Nat) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (k + 3)) * LbA a m)))
      (R.ofQ (mq ((a + 1) ^ (k + 3))) * r2 m) := by
  have e1 : R.Eqv (R.exp (-(R.ofQ (mq (k + 3)) * LbA a m)))
      (R.exp (R.ofQ (mq (k + 3)) * R.lnat a) * R.exp (-(R.ofQ (mq (k + 3)) * Lb m))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat a, R.lnat m]
      (e1 := .neg (.mul (.const (mq (k + 3))) (.add (.add (.var 0) (.neg (.var 1))) (.var 2))))
      (e2 := .add (.mul (.const (mq (k + 3))) (.var 1)) (.neg (.mul (.const (mq (k + 3)))
        (.add (.var 0) (.var 2))))) fun v => by qrv)) (R.exp_add _ _)
  have e2 : R.Eqv (R.ofQ (mq (m + 1)) * (R.exp (R.ofQ (mq (k + 3)) * R.lnat a) *
      R.exp (-(R.ofQ (mq (k + 3)) * Lb m))))
      (R.exp (R.ofQ (mq (k + 3)) * R.lnat a) * (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (k + 3)) * Lb m)))) :=
    RE.eqv [R.ofQ (mq (m + 1)), R.exp (R.ofQ (mq (k + 3)) * R.lnat a), R.exp (-(R.ofQ (mq (k + 3)) * Lb m))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      fun v => by qring
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) e1) e2))
    (rmul_le2 (exp_lA_le a (k + 3)) (coef_abs k m) (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))

/-- The constant of the right estimate. -/
abbrev KA (S : Nat) : Nat := fact (S + 3) * (a + 1) ^ (S + 3)

/-- **The right estimate**: `(m+1) e^{σu − λₘ e^u} ≤ (S+3)! (a+1)^{S+3} (m+1)^{−2}(n+1)^{−2}`. -/
theorem thBA_right {S m n : Nat} {σ u : R} (hσS : R.Le σ (R.ofQ (mq S))) (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (σ * u + -(R.exp (LbA a m) * R.exp u)))
      (R.ofQ (mq (KA a S)) * (r2 m * r2 n)) := by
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
  have hb := thB_expL (S + 3) σ u (LbA a m)
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1))) := R.ofQ_le (ofInt_nonneg _)
  have e1 : R.Eqv (R.ofQ (mq (m + 1)) * (R.ofQ (mq (fact (S + 3))) *
      R.exp ((σ + -R.ofQ (mq (S + 3))) * u + -(R.ofQ (mq (S + 3)) * LbA a m))))
      (R.ofQ (mq (fact (S + 3))) * (R.exp ((σ + -R.ofQ (mq (S + 3))) * u) *
        (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (S + 3)) * LbA a m))))) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _))) ?_
    exact RE.eqv [R.ofQ (mq (m + 1)), R.ofQ (mq (fact (S + 3))), R.exp ((σ + -R.ofQ (mq (S + 3))) * u),
      R.exp (-(R.ofQ (mq (S + 3)) * LbA a m))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3)))) fun v => by qring
  refine R.le_trans (R.mul_le_mul_left' hm0 hb) (R.le_trans (R.le_of_eqv e1) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rmul_le2 (R.le_trans (R.exp_mono h1)
    (R.le_of_eqv (two_rpow n))) (coefA a S m) (R.rpow_nonneg _ _) (R.mul_nonneg hm0 (R.exp_nonneg _))))
    (R.le_of_eqv ?_)
  exact RE.eqv [r2 m, r2 n]
    (e1 := .mul (.const (mq (fact (S + 3)))) (.mul (.var 1) (.mul (.const (mq ((a + 1) ^ (S + 3)))) (.var 0))))
    (e2 := .mul (.const (mq (KA a S))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul, KA]; push_cast; ring

/-! ## The terms -/

/-- `e^{wu − λₘ e^u}`. -/
abbrev thBA (w : Cx) (m : Nat) (u : R) : Cx := exp (w * ofR u + -ofR (R.exp (LbA a m) * R.exp u))

/-- `c(m+1) e^{wu − λₘ e^u}`. -/
abbrev thBcA (c : Nat → Int) (w : Cx) (m : Nat) (u : R) : Cx := ofZ (c (m + 1)) * thBA a w m u

theorem thBA_re (w : Cx) (m : Nat) (u : R) :
    R.Eqv (w * ofR u + -ofR (R.exp (LbA a m) * R.exp u)).re (w.re * u + -(R.exp (LbA a m) * R.exp u)) :=
  RE.eqv [w.re, w.im, u, R.exp (LbA a m) * R.exp u]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by qringc

theorem thBcA_norm {c : Nat → Int} {B : Nat} (hc : CBd c B) (w : Cx) (m : Nat) (u : R) :
    R.Le (norm (thBcA a c w m u)) (R.ofQ (mq (2 * B)) *
      (R.ofQ (mq (m + 1)) * R.exp (w.re * u + -(R.exp (LbA a m) * R.exp u)))) := by
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  have n2 : R.Le (norm (thBA a w m u)) (R.ofQ (mq 2) * R.exp (w.re * u + -(R.exp (LbA a m) * R.exp u))) :=
    R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' h2 (R.le_of_eqv (R.exp_respects (thBA_re a w m u))))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_ofZ_le hc m) n2
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (mq (m + 1)), R.exp (w.re * u + -(R.exp (LbA a m) * R.exp u))]
    (e1 := .mul (.mul (.const (mq B)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq (2 * B))) (.mul (.var 0) (.var 1))) fun v => by qrv

/-- **`thBA w m u = e^{w log(a+1)} thB w m (u − log(a+1))`**. -/
theorem thBA_eqv (w : Cx) (m : Nat) (u : R) :
    Eqv (exp (w * ofR (R.lnat a)) * thB w m (u + -R.lnat a)) (thBA a w m u) :=
  eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eqv_trans (sh8_alg w (R.lnat a) u _)
    (add_respects (eqv_refl _) (neg_respects (ofR_respects' (R.eqv_symm (eA_eqv a m u)))))))

abbrev thBωA (w : Cx) (m : Nat) : Nat → Nat → Nat := fun A k =>
  thBω w m (A + 2 ^ a) (cxM (exp (w * ofR (R.lnat a))) * (k + 1))

theorem thBA_locuc (w : Cx) (m : Nat) : LocUC (thBA a w m) (thBωA a w m) := by
  have h := locuc_congr (thBA_eqv a w m) (locuc_cmul (exp (w * ofR (R.lnat a)))
    (locuc_shift (thB_locuc w m) (lnat_abs_neg a)))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

abbrev thBcωA (c : Nat → Int) (w : Cx) (m : Nat) : Nat → Nat → Nat := fun A k =>
  thBωA a w m A (cxM (ofZ (c (m + 1))) * (k + 1))

theorem thBcA_locuc (c : Nat → Int) (w : Cx) (m : Nat) : LocUC (thBcA a c w m) (thBcωA a c w m) :=
  locuc_cmul (g := thBA a w m) (ω := thBωA a w m) (ofZ (c (m + 1))) (thBA_locuc a w m)

/-! ## The shifted theta function -/

/-- **`Ψ(u) = Φ(u − log(a+1)) = Σ_{n≥1} cₙ e^{−βn eᵘ/(a+1)}`**. -/
def PsiA (c : Nat → Int) {B : Nat} (hc : CBd c B) (u : R) : Cx := Phi c hc (u + -R.lnat a)

theorem thBcA_split (c : Nat → Int) (w : Cx) (m : Nat) (t : R) :
    Eqv (thBcA a c w m t) (exp (w * ofR t) * qB c (t + -R.lnat a) m) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_respects (add_respects (eqv_refl _)
    (neg_respects (ofR_respects' (eA_eqv a m t))))) (exp_add _ _)))
    (CE.eqv [ofZ (c (m + 1)), exp (w * ofR t), exp (-ofR (R.exp (Lb m) * R.exp (t + -R.lnat a)))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      (fun v => by cering) (fun v => by cering))

/-! ## The half-line integrals -/

abbrev hBA (c : Nat → Int) (v : Cx) (m : Nat) (u : R) : Cx := thBcA a c v m (R.rpos u)

theorem hBA_rpb {c : Nat → Int} {B : Nat} (hc : CBd c B) {S : Nat} {v : Cx} (hS : R.Le (norm v) (R.ofQ (mq S))) :
    RPB (hBA a c v) (2 * B * KA a S) 0 := fun m n u hu =>
  R.le_trans (thBcA_norm a hc v m (R.rpos u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thBA_right a (re_le_S hS) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem hBA_locuc (c : Nat → Int) (v : Cx) (m : Nat) : LocUC (hBA a c v m) (thBcωA a c v m) :=
  locuc_rpos (f := thBcA a c v m) (thBcA_locuc a c v m)

/-- **`H_v(u) = e^{vu⁺} Ψ(u⁺)`** as a series. -/
def HvA (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (u : R) : Cx :=
  tsumR (hBA a c v) (hBA_rpb a hc hS) u

theorem HvA_locuc (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) :
    LocUC (HvA a c hc v hS) (fun A k => ωS (thBcωA a c v) (dμ (2 * B * KA a S) 0 (3 * k + 2)) A (3 * k + 2)) :=
  locuc_tsumR (fun m => hBA_locuc a c v m) (hBA_rpb a hc hS)

theorem HvA_rdecay (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) : RDecay (HvA a c hc v hS) (2 * B * KA a S * (0 + 2)) :=
  rdecay_tsumR (hBA_rpb a hc hS)

/-- **`I(v) = ∫_0^∞ e^{vu} Ψ(u) du`**, defined for every `v`. -/
def IvA (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) : Cx :=
  HInt (HvA a c hc v hS) (HvA_locuc a c hc v hS) (HvA_rdecay a c hc v hS)

theorem thBA_respects_w {v v' : Cx} (e : Eqv v v') (m : Nat) (u : R) : Eqv (thBA a v m u) (thBA a v' m u) :=
  exp_respects (add_respects (mul_respects e (eqv_refl _)) (eqv_refl _))

theorem HvA_congr (c : Nat → Int) {B : Nat} (hc : CBd c B) {v v' : Cx} (e : Eqv v v') {S S' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm v') (R.ofQ (mq S'))) (u : R) :
    Eqv (HvA a c hc v hS u) (HvA a c hc v' hS' u) :=
  dLim_congr _ _ fun m => mul_respects (eqv_refl _) (thBA_respects_w a e m _)

theorem IvA_congr (c : Nat → Int) {B : Nat} (hc : CBd c B) {v v' : Cx} (e : Eqv v v') {S S' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm v') (R.ofQ (mq S'))) :
    Eqv (IvA a c hc v hS) (IvA a c hc v' hS') :=
  HInt_congr _ _ _ _ fun u => HvA_congr a c hc e hS hS' u

/-- **`H_v(u) = e^{vu} Ψ(u)`** for `u ≥ 0`. -/
theorem HvA_split {c : Nat → Int} {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (HvA a c hc v hS u) (exp (v * ofR u) * PsiA a c hc u) := by
  unfold HvA tsumR PsiA Phi
  exact eqv_trans (dLim_congr _ (DBound_cmul (exp (v * ofR u)) (qB_dbound hc (u + -R.lnat a))) fun m =>
    eqv_trans (locuc_respects (thBcA_locuc a c v m) (R.rpos_of_nonneg hu)) (thBcA_split a c v m u))
    (dLim_cmul _ _ _)

end ShiftA

end TDLean.Millennium.BSD.MCx
