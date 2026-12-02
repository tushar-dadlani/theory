/-
  TDLean.Millennium.BSDeMellin1 -- **the shifted theta function and its half-line integrals at a general
  scale** (choice-free continuation, part 1), for the even congruent family `E_{2m} : y² = x³ − (2m)²x`.

  `BSDpMellin1` with the scale `log p` replaced by any real `ℓ` with `0 ≤ ℓ ≤ 2^J` and `e^ℓ ≤ K`
  (**`ScaleE`**): for `E_{2m}` (conductor `64m²`) the scale is `ℓ = log m + (1/2) log 2`, which is not
  `log` of an integer. Generic in an integer table `c` with `|c(m+1)| ≤ B(m+1)` (`CBd`):
  * **`PsiPE sc c u = Φ(u − ℓ) = Σ_{n≥1} cₙ e^{−βn eᵘ e^{−ℓ}}`**, `β = e^{lB} = 2π/√32`;
  * `lBPE sc = lB − ℓ`, `LbPE sc m = lBPE sc + log(m+1)`, the terms `thBcPE`, and the right estimate
    `thBP_rightE` with the constant `(S+3)! K^{S+3}` (`coefPE`, from `e^{kℓ} ≤ K^k`, `exp_lP_leE`);
  * `HvPE sc c v u = e^{vu⁺} Ψ(u⁺)` and **`IvPE sc c v = ∫_0^∞ e^{vu} Ψ(u) du`**, `HvP_splitE`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDMellinCx3
import TDLean.Constructive.CxGauss
import TDLean.Constructive.CxRPolyInt
import TDLean.Constructive.CxOddP3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## A general scale -/

/-- **A scale** `ℓ ≥ 0` with `ℓ ≤ 2^J` and `e^ℓ ≤ K`: the theta function is `Φ(u − ℓ)`. For
`E_p` (`BSDpMellin1`) `ℓ = log p`; for `E_{2m}` it is `log m + (1/2) log 2`. -/
structure ScaleE where
  ℓ : R
  J : Nat
  K : Nat
  h0 : R.Le (R.ofQ 0) ℓ
  hJ : R.Le ℓ (R.ofQ (mq (2 ^ J)))
  hK : R.Le (R.exp ℓ) (R.ofQ (mq K))

theorem ScaleE.absn (sc : ScaleE) : R.Le (R.abs (-sc.ℓ)) (R.ofQ (mq (2 ^ sc.J))) :=
  R.le_of_eqv_of_le (Constructive.R.abs_neg_eqv _) (R.le_of_eqv_of_le (R.abs_of_nonneg sc.h0) sc.hJ)

/-! ## The constant `β/sc = 2π/√(32p²)` -/

/-- `log(β/sc) = lB − log sc`. -/
abbrev lBPE (sc : ScaleE) : R := lB + -sc.ℓ

/-- `log((β/sc)(m+1))`. -/
abbrev LbPE (sc : ScaleE) (m : Nat) : R := lBPE sc + R.lnat m

/-- `e^{L'_m} eᵗ = e^{L_m} e^{t − log sc}`. -/
theorem eP_eqvE (sc : ScaleE) (m : Nat) (t : R) :
    R.Eqv (R.exp (LbPE sc m) * R.exp t) (R.exp (Lb m) * R.exp (t + -sc.ℓ)) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [lB, sc.ℓ, R.lnat m, t]
    (e1 := .add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.var 3))
    (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 3) (.neg (.var 1)))) fun v => by qrv))
    (R.exp_add _ _))

/-- `e^{k log sc} ≤ sc^k`. -/
theorem exp_lP_leE (sc : ScaleE) (k : Nat) : R.Le (R.exp (R.ofQ (mq k) * sc.ℓ)) (R.ofQ (mq (sc.K ^ k))) :=
  R.le_of_eqv_of_le (R.eqv_symm (R.pw_exp _ k)) (R.le_trans (R.pw_mono (R.exp_nonneg _)
    sc.hK k) (pw_mq_le sc.K k))

/-! ## The real estimates -/

/-- `e^{σu − e^{L}e^u} ≤ k! e^{(σ−k)u − kL}`, for any real `L`. -/
theorem thB_expLPE (k : Nat) (σ u L : R) :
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

/-- **The weight is absorbed, at the cost of `sc^{k+3}`**: `(m+1) e^{−(k+3)L'_m} ≤ sc^{k+3} (m+1)^{−2}`. -/
theorem coefPE (sc : ScaleE) (k m : Nat) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (k + 3)) * LbPE sc m)))
      (R.ofQ (mq (sc.K ^ (k + 3))) * r2 m) := by
  have e1 : R.Eqv (R.exp (-(R.ofQ (mq (k + 3)) * LbPE sc m)))
      (R.exp (R.ofQ (mq (k + 3)) * sc.ℓ) * R.exp (-(R.ofQ (mq (k + 3)) * Lb m))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [lB, sc.ℓ, R.lnat m]
      (e1 := .neg (.mul (.const (mq (k + 3))) (.add (.add (.var 0) (.neg (.var 1))) (.var 2))))
      (e2 := .add (.mul (.const (mq (k + 3))) (.var 1)) (.neg (.mul (.const (mq (k + 3)))
        (.add (.var 0) (.var 2))))) fun v => by qrv)) (R.exp_add _ _)
  have e2 : R.Eqv (R.ofQ (mq (m + 1)) * (R.exp (R.ofQ (mq (k + 3)) * sc.ℓ) *
      R.exp (-(R.ofQ (mq (k + 3)) * Lb m))))
      (R.exp (R.ofQ (mq (k + 3)) * sc.ℓ) * (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (k + 3)) * Lb m)))) :=
    RE.eqv [R.ofQ (mq (m + 1)), R.exp (R.ofQ (mq (k + 3)) * sc.ℓ), R.exp (-(R.ofQ (mq (k + 3)) * Lb m))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      fun v => by qring
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) e1) e2))
    (rmul_le2 (exp_lP_leE sc (k + 3)) (coef_abs k m) (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))

/-- The constant of the right estimate. -/
abbrev KPE (sc : ScaleE) (S : Nat) : Nat := fact (S + 3) * sc.K ^ (S + 3)

/-- **The right estimate**: `(m+1) e^{σu − (β/sc)(m+1)e^u} ≤ (S+3)! sc^{S+3} (m+1)^{−2}(n+1)^{−2}` for `σ ≤ S`,
  `u ≥ n`. -/
theorem thBP_rightE (sc : ScaleE) {S m n : Nat} {σ u : R} (hσS : R.Le σ (R.ofQ (mq S))) (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.ofQ (mq (m + 1)) * R.exp (σ * u + -(R.exp (LbPE sc m) * R.exp u)))
      (R.ofQ (mq (KPE sc S)) * (r2 m * r2 n)) := by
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
  have hb := thB_expLPE (S + 3) σ u (LbPE sc m)
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1))) := R.ofQ_le (ofInt_nonneg _)
  have e1 : R.Eqv (R.ofQ (mq (m + 1)) * (R.ofQ (mq (fact (S + 3))) *
      R.exp ((σ + -R.ofQ (mq (S + 3))) * u + -(R.ofQ (mq (S + 3)) * LbPE sc m))))
      (R.ofQ (mq (fact (S + 3))) * (R.exp ((σ + -R.ofQ (mq (S + 3))) * u) *
        (R.ofQ (mq (m + 1)) * R.exp (-(R.ofQ (mq (S + 3)) * LbPE sc m))))) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _))) ?_
    exact RE.eqv [R.ofQ (mq (m + 1)), R.ofQ (mq (fact (S + 3))), R.exp ((σ + -R.ofQ (mq (S + 3))) * u),
      R.exp (-(R.ofQ (mq (S + 3)) * LbPE sc m))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3)))) fun v => by qring
  refine R.le_trans (R.mul_le_mul_left' hm0 hb) (R.le_trans (R.le_of_eqv e1) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rmul_le2 (R.le_trans (R.exp_mono h1)
    (R.le_of_eqv (two_rpow n))) (coefPE sc S m) (R.rpow_nonneg _ _) (R.mul_nonneg hm0 (R.exp_nonneg _))))
    (R.le_of_eqv ?_)
  exact RE.eqv [r2 m, r2 n]
    (e1 := .mul (.const (mq (fact (S + 3)))) (.mul (.var 1) (.mul (.const (mq (sc.K ^ (S + 3)))) (.var 0))))
    (e2 := .mul (.const (mq (KPE sc S))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul, KPE]; push_cast; ring

/-! ## The terms -/

/-- `e^{wu − (β/sc)(m+1)e^u}`. -/
abbrev thBPE (sc : ScaleE) (w : Cx) (m : Nat) (u : R) : Cx := exp (w * ofR u + -ofR (R.exp (LbPE sc m) * R.exp u))

/-- `c(m+1) e^{wu − (β/sc)(m+1)e^u}`. -/
abbrev thBcPE (sc : ScaleE) (c : Nat → Int) (w : Cx) (m : Nat) (u : R) : Cx := ofZ (c (m + 1)) * thBPE sc w m u

theorem thBP_reE (sc : ScaleE) (w : Cx) (m : Nat) (u : R) :
    R.Eqv (w * ofR u + -ofR (R.exp (LbPE sc m) * R.exp u)).re (w.re * u + -(R.exp (LbPE sc m) * R.exp u)) :=
  RE.eqv [w.re, w.im, u, R.exp (LbPE sc m) * R.exp u]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by qringc

/-- `‖thBcPE sc‖ ≤ 2B (m+1) e^{σu − (β/sc)(m+1)e^u}`. -/
theorem thBcP_normE (sc : ScaleE) {c : Nat → Int} {B : Nat} (hc : CBd c B) (w : Cx) (m : Nat) (u : R) :
    R.Le (norm (thBcPE sc c w m u)) (R.ofQ (mq (2 * B)) *
      (R.ofQ (mq (m + 1)) * R.exp (w.re * u + -(R.exp (LbPE sc m) * R.exp u)))) := by
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  have n2 : R.Le (norm (thBPE sc w m u)) (R.ofQ (mq 2) * R.exp (w.re * u + -(R.exp (LbPE sc m) * R.exp u))) :=
    R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' h2 (R.le_of_eqv (R.exp_respects (thBP_reE sc w m u))))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_ofZ_le hc m) n2
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (mq (m + 1)), R.exp (w.re * u + -(R.exp (LbPE sc m) * R.exp u))]
    (e1 := .mul (.mul (.const (mq B)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq (2 * B))) (.mul (.var 0) (.var 1))) fun v => by qrv

/-- `w ℓ + (w(u − ℓ) − X) = wu − X`. -/
theorem shP_algE (w : Cx) (L u X : R) :
    Eqv (w * ofR L + (w * ofR (u + -L) + -ofR X)) (w * ofR u + -ofR X) :=
  eqv_trans (add_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) (eqv_trans (ofR_add' _ _)
    (add_respects (eqv_refl _) (ofR_neg_eqv _)))) (eqv_refl _)))
    (CE.eqv [w, ofR L, ofR u, ofR X]
      (e1 := .add (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))) (.neg (.var 3))))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) (fun v => by cering) (fun v => by cering))

/-- **`thBPE sc w m u = e^{w log sc} thB w m (u − log sc)`**. -/
theorem thBP_eqvE (sc : ScaleE) (w : Cx) (m : Nat) (u : R) :
    Eqv (exp (w * ofR (sc.ℓ)) * thB w m (u + -sc.ℓ)) (thBPE sc w m u) :=
  eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eqv_trans (shP_algE w (sc.ℓ) u _)
    (add_respects (eqv_refl _) (neg_respects (ofR_respects' (R.eqv_symm (eP_eqvE sc m u)))))))

/-- The modulus of continuity of `thBPE sc`. -/
abbrev thBωPE (sc : ScaleE) (w : Cx) (m : Nat) : Nat → Nat → Nat := fun A k =>
  thBω w m (A + 2 ^ sc.J) (cxM (exp (w * ofR (sc.ℓ))) * (k + 1))

theorem thBP_locucE (sc : ScaleE) (w : Cx) (m : Nat) : LocUC (thBPE sc w m) (thBωPE sc w m) := by
  have h := locuc_congr (thBP_eqvE sc w m) (locuc_cmul (exp (w * ofR (sc.ℓ)))
    (locuc_shift (thB_locuc w m) (sc.absn)))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

abbrev thBcωPE (sc : ScaleE) (c : Nat → Int) (w : Cx) (m : Nat) : Nat → Nat → Nat := fun A k =>
  thBωPE sc w m A (cxM (ofZ (c (m + 1))) * (k + 1))

theorem thBcP_locucE (sc : ScaleE) (c : Nat → Int) (w : Cx) (m : Nat) : LocUC (thBcPE sc c w m) (thBcωPE sc c w m) :=
  locuc_cmul (g := thBPE sc w m) (ω := thBωPE sc w m) (ofZ (c (m + 1))) (thBP_locucE sc w m)

/-! ## The shifted theta function -/

/-- **`Ψ(u) = Φ(u − log sc) = Σ_{n≥1} cₙ e^{−2πn eᵘ/√(32p²)}`**. -/
def PsiPE (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (u : R) : Cx := Phi c hc (u + -sc.ℓ)

theorem thBcP_splitE (sc : ScaleE) (c : Nat → Int) (w : Cx) (m : Nat) (t : R) :
    Eqv (thBcPE sc c w m t) (exp (w * ofR t) * qB c (t + -sc.ℓ) m) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_respects (add_respects (eqv_refl _)
    (neg_respects (ofR_respects' (eP_eqvE sc m t))))) (exp_add _ _)))
    (CE.eqv [ofZ (c (m + 1)), exp (w * ofR t), exp (-ofR (R.exp (Lb m) * R.exp (t + -sc.ℓ)))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      (fun v => by cering) (fun v => by cering))

/-! ## The half-line integrals -/

/-- `c(m+1) e^{vu⁺ − (β/sc)(m+1)e^{u⁺}}`. -/
abbrev hBPE (sc : ScaleE) (c : Nat → Int) (v : Cx) (m : Nat) (u : R) : Cx := thBcPE sc c v m (R.rpos u)

/-- **The right product bound for every `v`** with `‖v‖ ≤ S`. -/
theorem hBP_rpbE (sc : ScaleE) {c : Nat → Int} {B : Nat} (hc : CBd c B) {S : Nat} {v : Cx} (hS : R.Le (norm v) (R.ofQ (mq S))) :
    RPB (hBPE sc c v) (2 * B * KPE sc S) 0 := fun m n u hu =>
  R.le_trans (thBcP_normE sc hc v m (R.rpos u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thBP_rightE sc (re_le_S hS) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem hBP_locucE (sc : ScaleE) (c : Nat → Int) (v : Cx) (m : Nat) : LocUC (hBPE sc c v m) (thBcωPE sc c v m) :=
  locuc_rpos (f := thBcPE sc c v m) (thBcP_locucE sc c v m)

/-- **`H_v(u) = e^{vu⁺} Ψ(u⁺)`** as a series. -/
def HvPE (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (u : R) : Cx :=
  tsumR (hBPE sc c v) (hBP_rpbE sc hc hS) u

theorem HvP_locucE (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) :
    LocUC (HvPE sc c hc v hS) (fun A k => ωS (thBcωPE sc c v) (dμ (2 * B * KPE sc S) 0 (3 * k + 2)) A (3 * k + 2)) :=
  locuc_tsumR (fun m => hBP_locucE sc c v m) (hBP_rpbE sc hc hS)

theorem HvP_rdecayE (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) : RDecay (HvPE sc c hc v hS) (2 * B * KPE sc S * (0 + 2)) :=
  rdecay_tsumR (hBP_rpbE sc hc hS)

/-- **`I(v) = ∫_0^∞ e^{vu} Ψ(u) du`**, defined for every `v`. -/
def IvPE (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) : Cx :=
  HInt (HvPE sc c hc v hS) (HvP_locucE sc c hc v hS) (HvP_rdecayE sc c hc v hS)

theorem thBP_respects_wE (sc : ScaleE) {v v' : Cx} (e : Eqv v v') (m : Nat) (u : R) : Eqv (thBPE sc v m u) (thBPE sc v' m u) :=
  exp_respects (add_respects (mul_respects e (eqv_refl _)) (eqv_refl _))

theorem HvP_congrE (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) {v v' : Cx} (e : Eqv v v') {S S' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm v') (R.ofQ (mq S'))) (u : R) :
    Eqv (HvPE sc c hc v hS u) (HvPE sc c hc v' hS' u) :=
  dLim_congr _ _ fun m => mul_respects (eqv_refl _) (thBP_respects_wE sc e m _)

theorem IvP_congrE (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) {v v' : Cx} (e : Eqv v v') {S S' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm v') (R.ofQ (mq S'))) :
    Eqv (IvPE sc c hc v hS) (IvPE sc c hc v' hS') :=
  HInt_congr _ _ _ _ fun u => HvP_congrE sc c hc e hS hS' u

/-- **`H_v(u) = e^{vu} Ψ(u)`** for `u ≥ 0`. -/
theorem HvP_splitE (sc : ScaleE) {c : Nat → Int} {B : Nat} (hc : CBd c B) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (HvPE sc c hc v hS u) (exp (v * ofR u) * PsiPE sc c hc u) := by
  unfold HvPE tsumR PsiPE Phi
  exact eqv_trans (dLim_congr _ (DBound_cmul (exp (v * ofR u)) (qB_dbound hc (u + -sc.ℓ))) fun m =>
    eqv_trans (locuc_respects (thBcP_locucE sc c v m) (R.rpos_of_nonneg hu)) (thBcP_splitE sc c v m u))
    (dLim_cmul _ _ _)

end TDLean.Millennium.BSD.MCx
