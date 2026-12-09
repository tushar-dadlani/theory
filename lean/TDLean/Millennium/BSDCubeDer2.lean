/-
  TDLean.Millennium.BSDCubeDer2 -- **the near-exact certificate `Re Λ'(1) ≥ 2T` at an arbitrary scale**
  (choice-free `L'(E, 1)` for the cube sums `x³ + y³ = p`, `p ≡ 4, 7, 8 (mod 9)`, part 2).

  The `E_p` certificate `BSDp5Gen4` ported from the grid `λₘ = β(m+1)/p` to the grid of an arbitrary
  scale `sc : ScaleE`, `λₘ = e^{LbPE sc m} = β e^{−ℓ} (m+1)` (`expLbE`), `ιₘ = 1/λₘ = e^{−lB} e^ℓ/(m+1)`:
  * `GQ.Ok sc g`: rational enclosures `eL ≤ e^ℓ ≤ eH`, `fL ≤ e^{−ℓ} ≤ fH` (and `1/(Ki+1) ≤ β fL`), giving
    `iLoE g m ≤ ιₘ ≤ UmE g m` (`iota_geE`, `iotaUE`), `λₘ ≥ (m+1)·1.1106·fL` (`lam_geE`), `e^{−λₘ} ≤ r^{m+1}`
    (`epsUE`, from one Taylor check `Gk1_leE`), `e₀ ≤ e^{−λ₀}` (`e0E`);
  * the ray integrals `Tₘ(x) = ∫_0^∞ e^{xu − λₘeᵘ} du` (`BSDp5Gen4.TQ`) telescoped along the grid
    (`telUE`, `telLE`), so rational tables `U`, `L` with local checks (`TabsE`) give `Tₘ(ε) ≤ Uₘ`,
    `Tₘ(−ε) ≥ Lₘ` (`chainUE`, `chainLE`);
  * the term `m` with `c(m+1) ≥ aₘ` (`aₘ = A[m]`) is `≥ hdE g U L A m` (`termTbE`), the partial sums
    `≥ LwE` (`head_sumE`), and the tail `m > N0` is `≥ −At r^{m+1}`, `At = Bt (0.90033 eH)²`, from
    `|c(n)| ≤ Bt n` (`tail_termE`);
  * **`LamPED_one_geE`**: `Re Λ'(1) ≥ 2T` for `Λ = LamPE sc (−1) c`, as soon as the rational
    `CcE g a b Bt U L A N0 = LwE N0 − Kt·At·r^{N0+2}` is `≥ T` (`decide +kernel` per curve).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDer1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## The rational data of a scale -/

/-- Rational data for the grid `λₘ = e^{LbPE sc m} = β e^{−ℓ} (m+1)`. -/
structure GQ where
  eL : Q
  eH : Q
  fL : Q
  fH : Q
  Ki : Nat

/-- The enclosures `eL ≤ e^ℓ ≤ eH`, `fL ≤ e^{−ℓ} ≤ fH`, and `1/(Ki+1) ≤ 1.1106 fL`. -/
structure GQ.Ok (sc : ScaleE) (g : GQ) : Prop where
  Ele : R.Le (R.exp sc.ℓ) (R.ofQ g.eH)
  Ege : R.Le (R.ofQ g.eL) (R.exp sc.ℓ)
  Fle : R.Le (R.exp (-sc.ℓ)) (R.ofQ g.fH)
  Fge : R.Le (R.ofQ g.fL) (R.exp (-sc.ℓ))
  eL0 : Q.Le 0 g.eL
  eH0 : Q.Le 0 g.eH
  fL0 : Q.Le 0 g.fL
  fH0 : Q.Le 0 g.fH
  hinv : Q.Le (invSucc g.Ki) (blo17 * g.fL)

/-- `ιₘ ≤ UmE g m = 0.90033·eH/(m+1)`. -/
abbrev UmE (g : GQ) (m : Nat) : Q := iq17 * (g.eH * invSucc m)

/-- `iLoE g m = 0.90025·eL/(m+1) ≤ ιₘ`. -/
abbrev iLoE (g : GQ) (m : Nat) : Q := ilo17 * (g.eL * invSucc m)

/-- `q₀ = 1.1106·fL ≤ λ₀`. -/
abbrev q0E (g : GQ) : Q := blo17 * g.fL

/-- `e^{−k q₀}`. -/
abbrev GkE (g : GQ) (k : Nat) : R := R.exp (-(R.ofQ (mq k) * R.ofQ (q0E g)))

/-- `e^{−q₀} ≤ r` from a Taylor lower bound of `e^{q₀}` (one `decide` per curve). -/
theorem Gk1_leE (g : GQ) (r : Q) {K : Nat} (hK : 2 * R.bound (R.ofQ (q0E g)) ≤ K)
    (hUL : Q.Le 1 (r * (tay (q0E g) K + -(tm (mq (R.bound (R.ofQ (q0E g)))) K)))) (hr : Q.Le 0 r) :
    R.Le (GkE g 1) (R.ofQ r) :=
  R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [R.ofQ (q0E g)] (e1 := .neg (.mul (.const (mq 1)) (.var 0)))
    (e2 := .neg (.var 0)) fun v => by qrc))) (exp_neg_hi (R.exp_ofQ_ge (q0E g) hK) hUL hr)

theorem GkE_succ (g : GQ) (k : Nat) : R.Eqv (GkE g (k + 1)) (GkE g k * GkE g 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ (q0E g)] (e1 := .neg (.mul (.const (mq (k + 1))) (.var 0)))
    (e2 := .add (.neg (.mul (.const (mq k)) (.var 0))) (.neg (.mul (.const (mq 1)) (.var 0))))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; ring)) (R.exp_add _ _)

theorem GkE_le (g : GQ) {r : Q} (h1 : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r) :
    ∀ k, R.Le (GkE g k) (R.ofQ (pwQ r k))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ (q0E g)]
      (e1 := .neg (.mul (.const (mq 0)) (.var 0))) (e2 := .const 0) fun v => by qrc))
      R.exp_zero)
  | k + 1 => R.le_trans (R.le_of_eqv (GkE_succ g k)) (R.le_trans (rmul_le2 (GkE_le g h1 hr k) h1
      (R.ofQ_le (pwQ_nonneg hr k)) (R.exp_nonneg _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (pwQ r k)) (.const r)) (e2 := .const (pwQ r (k + 1))) fun _ => Q.eqv_refl _)))

/-- The head bound of the term `m` (`n = m + 1`) with `c(m+1) ≥ aₘ = A[m]`. -/
def hdE (g : GQ) (U L : List Q) (A : List Int) (m : Nat) : Q :=
  if A.getD m 0 < 0 then -(mq (-(A.getD m 0)).toNat * (UmE g m * lgQ U m))
  else mq (A.getD m 0).toNat * (iLoE g m * lgQ L m)

/-- The lower bounds of the partial sums. -/
def LwE (g : GQ) (U L : List Q) (A : List Int) : Nat → Q
  | 0 => hdE g U L A 0
  | N + 1 => if A.getD (N + 1) 0 = 0 then LwE g U L A N else LwE g U L A N + hdE g U L A (N + 1)

/-- `At = Bt · 0.90033 eH · 0.90033 eH/(N+1)`, the tail constant for the terms `m ≥ N`. -/
abbrev AtE (g : GQ) (Bt N : Nat) : Q := mq Bt * (iq17 * g.eH) * UmE g N

/-- `C = LwE N − Kt At r^{N+2}`. -/
def CcE (g : GQ) (a b Bt : Nat) (U L : List Q) (A : List Int) (N : Nat) : Q :=
  LwE g U L A N + -(Ktg a b * AtE g Bt (N + 1) * pwQ (rr a b) (N + 2))

/-- The tables' hypotheses. -/
structure TabsE (g : GQ) (r e0 : Q) (k : Nat) (U L : List Q) (M : Nat) : Prop where
  hU : ∀ m, m < M → Q.Le (lgQ U (m + 1) + invSucc m * (pwQ r (m + 1) + invSucc k * (UmE g m * pwQ r (m + 1))))
    (lgQ U m)
  hUe : Q.Le (UmE g M * pwQ r (M + 1)) (lgQ U M)
  hL : ∀ m, m < M → Q.Le (lgQ L m) (lgQ L (m + 1) + invSucc (m + 1) * (pwQ e0 (m + 2) +
      -(invSucc k * (UmE g (m + 1) * pwQ r (m + 2)))))
  hLe : Q.Le (lgQ L M) 0

section Grid

variable (sc : ScaleE) (g : GQ) (hg : g.Ok sc)
include hg

/-! ## `λₘ`, `ιₘ = 1/λₘ`, `e^{−λₘ}` -/

theorem expLbE (m : Nat) :
    R.Eqv (R.exp (LbPE sc m)) (R.exp lB * (R.exp (-sc.ℓ) * R.ofQ (mq (m + 1)))) :=
  R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_add _ _) (R.exp_lnat m)) (R.mul_assoc _ _ _))

theorem expLbE_neg (m : Nat) :
    R.Eqv (R.exp (-LbPE sc m)) (R.exp (-lB) * (R.exp sc.ℓ * R.ofQ (invSucc m))) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [lB, sc.ℓ, R.lnat m]
    (e1 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.var 2)))
    (e2 := .add (.add (.neg (.var 0)) (.var 1)) (.neg (.var 2))) fun v => by qrc)) ?_
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_add _ _) (R.exp_neg_lnat m)) ?_)
  exact R.mul_assoc _ _ _

theorem UmE_nonneg (m : Nat) : Q.Le 0 (UmE g m) :=
  Q.mul_nonneg (by unfold iq17; decide) (Q.mul_nonneg hg.eH0 (invSucc_nonneg _))

theorem iLoE_nonneg (m : Nat) : Q.Le 0 (iLoE g m) :=
  Q.mul_nonneg (by unfold ilo17; decide) (Q.mul_nonneg hg.eL0 (invSucc_nonneg _))

theorem iotaUE (m : Nat) : R.Le (R.exp (-LbPE sc m)) (R.ofQ (UmE g m)) :=
  R.le_trans (R.le_of_eqv (expLbE_neg sc g hg m)) (R.le_trans (rmul_le2 iota0_le
    (R.mul_le_mul_nonneg hg.Ele (R.ofQ_le (invSucc_nonneg _))) (R.ofQ_le (by unfold iq17; decide))
    (R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (invSucc_nonneg _)))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const iq17) (.mul (.const g.eH) (.const (invSucc m)))) (e2 := .const (UmE g m))
      fun _ => Q.eqv_refl _)))

theorem lam_geE (m : Nat) : R.Le (R.ofQ (mq (m + 1)) * R.ofQ (q0E g)) (R.exp (LbPE sc m)) := by
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (ofQ_mulG _ _))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (m + 1)), R.ofQ blo17, R.ofQ g.fL]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 2) (.var 0))) fun v => by qrc)) ?_
  exact R.le_trans (rmul_le2 beta_ge17 (R.mul_le_mul_nonneg hg.Fge (R.ofQ_le (ofInt_nonneg _))) (R.exp_nonneg _)
    (R.mul_nonneg (R.ofQ_le hg.fL0) (R.ofQ_le (ofInt_nonneg _)))) (R.le_of_eqv (R.eqv_symm (expLbE sc g hg m)))

theorem one_le_mqE (m : Nat) : Q.Le 1 (mq (m + 1)) := by
  unfold Q.Le mq ofInt
  simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

/-- `λₘ ≥ 1/(Ki+1)`. -/
theorem hlamE (m : Nat) : R.Le (R.ofQ (invSucc g.Ki)) (R.exp (LbPE sc m)) := by
  have hq0 : Q.Le 0 (q0E g) := Q.mul_nonneg (by unfold blo17; decide) hg.fL0
  refine R.le_trans (R.ofQ_le hg.hinv) (R.le_trans ?_ (lam_geE sc g hg m))
  exact R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (q0E g)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
    fun v => by qrc)) (R.mul_le_mul_nonneg (R.ofQ_le (one_le_mqE sc g hg m)) (R.ofQ_le hq0))

/-- `e^{−λₘ} ≤ r^{m+1}`. -/
theorem epsUE {r : Q} (h1 : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r) (m : Nat) :
    R.Le (R.exp (-R.exp (LbPE sc m))) (R.ofQ (pwQ r (m + 1))) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (lam_geE sc g hg m))) (GkE_le g h1 hr (m + 1))

/-- `ε ≤ e^{−λ₀}` from `λ₀ ≤ 1.1108·fH ≤ x` and a Taylor upper bound of `eˣ`. -/
theorem e0E (x ε : Q) {K : Nat} (hK : 2 * R.bound (R.ofQ x) ≤ K) (hx : Q.Le (qbU * g.fH) x)
    (hLH : Q.Le (ε * (tay x K + tm (mq (R.bound (R.ofQ x))) K)) 1) (hε : Q.Le 0 ε) :
    R.Le (R.ofQ ε) (R.exp (-R.exp (LbPE sc 0))) := by
  have hL : R.Le (R.exp (LbPE sc 0)) (R.ofQ x) := by
    refine R.le_trans (R.le_of_eqv (expLbE sc g hg 0)) (R.le_trans (rmul_le2 expLB_le'
      (R.mul_le_mul_nonneg hg.Fle (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le (by unfold qbU; decide))
      (R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (ofInt_nonneg _)))) (R.le_trans (R.le_of_eqv (RE.eqv
        [R.ofQ qbU, R.ofQ g.fH] (e1 := .mul (.var 0) (.mul (.var 1) (.const (mq (0 + 1)))))
        (e2 := .mul (.var 0) (.var 1)) fun v => by qrc)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulG _ _)))
          (R.ofQ_le hx))))
  exact exp_neg_lo (R.le_trans (R.exp_mono hL) (R.exp_ofQ_le x hK)) hLH hε

/-! ## The telescoping along the grid -/

/-- `λₘ₊₁ − λₘ = λₘ/(m+1)`. -/
theorem lam_stepE (m : Nat) :
    R.Eqv (R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) (R.exp (LbPE sc m) * R.ofQ (invSucc m)) :=
  R.eqv_trans (R.add_respects (expLbE sc g hg (m + 1)) (R.neg_respects (expLbE sc g hg m))) (R.eqv_trans
    (RE.eqv [R.exp lB, R.exp (-sc.ℓ)] (e1 := .add (.mul (.var 0) (.mul (.var 1) (.const (mq (m + 1 + 1)))))
      (.neg (.mul (.var 0) (.mul (.var 1) (.const (mq (m + 1)))))))
      (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.const (mq (m + 1))))) (.const (invSucc m)))
      fun v => by qrc) (R.mul_respects (R.eqv_symm (expLbE sc g hg m)) (R.eqv_refl _)))

/-- `λₘ₊₁ − λₘ = λₘ₊₁/(m+2)`. -/
theorem lam_stepLE (m : Nat) :
    R.Eqv (R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m))
      (R.exp (LbPE sc (m + 1)) * R.ofQ (invSucc (m + 1))) :=
  R.eqv_trans (R.add_respects (expLbE sc g hg (m + 1)) (R.neg_respects (expLbE sc g hg m))) (R.eqv_trans
    (RE.eqv [R.exp lB, R.exp (-sc.ℓ)] (e1 := .add (.mul (.var 0) (.mul (.var 1) (.const (mq (m + 1 + 1)))))
      (.neg (.mul (.var 0) (.mul (.var 1) (.const (mq (m + 1)))))))
      (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.const (mq (m + 1 + 1))))) (.const (invSucc (m + 1))))
      fun v => by qrc) (R.mul_respects (R.eqv_symm (expLbE sc g hg (m + 1))) (R.eqv_refl _)))

/-- **`Tₘ(x) ≤ Tₘ₊₁(x) + (e^{−λₘ} + x Tₘ(x))/(m+1)`.** -/
theorem telUE (m : Nat) (x : Q) :
    R.Le (TQ (LbPE sc m) (hlamE sc g hg m) x).re ((TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re +
      R.ofQ (invSucc m) * (R.exp (-R.exp (LbPE sc m)) + R.ofQ x * (TQ (LbPE sc m) (hlamE sc g hg m) x).re)) := by
  have h := telG _ _ (hlamE sc g hg m) (hlamE sc g hg (m + 1)) x
  have hr := TQ_rec (LbPE sc m) (hlamE sc g hg m) (x + 1)
  have ex := TQ_congr (LbPE sc m) (hlamE sc g hg m) (x := x + 1 + -1) (y := x) (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; ring)
  have e : R.Eqv ((R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) *
      (TQ (LbPE sc m) (hlamE sc g hg m) (x + 1)).re)
      (R.ofQ (invSucc m) * (R.exp (-R.exp (LbPE sc m)) + R.ofQ x * (TQ (LbPE sc m) (hlamE sc g hg m) x).re)) := by
    refine R.eqv_trans (R.mul_respects (lam_stepE sc g hg m) (R.eqv_refl _)) ?_
    refine R.eqv_trans (RE.eqv [R.exp (LbPE sc m), (TQ (LbPE sc m) (hlamE sc g hg m) (x + 1)).re]
      (e1 := .mul (.mul (.var 0) (.const (invSucc m))) (.var 1))
      (e2 := .mul (.const (invSucc m)) (.mul (.var 0) (.var 1))) fun v => by qrc) ?_
    refine R.mul_respects (R.eqv_refl _) (R.eqv_trans hr (R.add_respects (R.eqv_refl _) ?_))
    refine R.mul_respects (R.ofQ_eqv ?_) ex
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; ring
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) x).re = A at h e ⊢
  generalize (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re = B at h e ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [A, B] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0)
    (.neg (.var 1)))) fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.le_trans h (R.le_of_eqv e)))

/-- **`Tₘ₊₁(x) + (e^{−λₘ₊₁} + x Tₘ₊₁(x))/(m+2) ≤ Tₘ(x)`.** -/
theorem telLE (m : Nat) (x : Q) :
    R.Le ((TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re + R.ofQ (invSucc (m + 1)) *
      (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ x * (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re))
      (TQ (LbPE sc m) (hlamE sc g hg m) x).re := by
  have h := telGL _ _ (hlamE sc g hg m) (hlamE sc g hg (m + 1)) x
  have hr := TQ_rec (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (x + 1)
  have ex := TQ_congr (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (x := x + 1 + -1) (y := x) (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; ring)
  have e : R.Eqv ((R.exp (LbPE sc (m + 1)) + -R.exp (LbPE sc m)) *
      (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (x + 1)).re)
      (R.ofQ (invSucc (m + 1)) * (R.exp (-R.exp (LbPE sc (m + 1))) +
        R.ofQ x * (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re)) := by
    refine R.eqv_trans (R.mul_respects (lam_stepLE sc g hg m) (R.eqv_refl _)) ?_
    refine R.eqv_trans (RE.eqv [R.exp (LbPE sc (m + 1)),
      (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (x + 1)).re]
      (e1 := .mul (.mul (.var 0) (.const (invSucc (m + 1)))) (.var 1))
      (e2 := .mul (.const (invSucc (m + 1))) (.mul (.var 0) (.var 1))) fun v => by qrc) ?_
    refine R.mul_respects (R.eqv_refl _) (R.eqv_trans hr (R.add_respects (R.eqv_refl _) ?_))
    refine R.mul_respects (R.ofQ_eqv ?_) ex
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; ring
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) x).re = A at h e ⊢
  generalize (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) x).re = B at h e ⊢
  generalize R.ofQ (invSucc (m + 1)) * (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ x * B) = C at h e ⊢
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (R.eqv_symm e)) h))
    (R.le_of_eqv (RE.eqv [A, B] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (e2 := .var 0)
      fun v => by qrc))

/-- `e^{−λₘ} ≥ e₀^{m+1}` from `e₀ ≤ e^{−λ₀}`. -/
theorem epsLgE {e0 : Q} (he : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he0 : Q.Le 0 e0) :
    ∀ m, R.Le (R.ofQ (pwQ e0 (m + 1))) (R.exp (-R.exp (LbPE sc m)))
  | 0 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (pwQ e0 (0 + 1))) (e2 := .const e0)
      fun v => by unfold pwQ pwQ; qrc)) he
  | m + 1 => by
    have ih := epsLgE he he0 m
    have e : R.Eqv (R.exp (-R.exp (LbPE sc (m + 1))))
        (R.exp (-R.exp (LbPE sc m)) * R.exp (-R.exp (LbPE sc 0))) := by
      refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
      refine R.eqv_trans (R.neg_respects (expLbE sc g hg (m + 1))) (R.eqv_trans ?_ (R.add_respects
        (R.neg_respects (R.eqv_symm (expLbE sc g hg m))) (R.neg_respects (R.eqv_symm (expLbE sc g hg 0)))))
      exact RE.eqv [R.exp lB, R.exp (-sc.ℓ)] (e1 := .neg (.mul (.var 0) (.mul (.var 1) (.const (mq (m + 1 + 1))))))
        (e2 := .add (.neg (.mul (.var 0) (.mul (.var 1) (.const (mq (m + 1))))))
          (.neg (.mul (.var 0) (.mul (.var 1) (.const (mq (0 + 1))))))) fun v => by qrc
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (pwQ e0 (m + 1 + 1)))
      (e2 := .mul (.const (pwQ e0 (m + 1))) (.const e0)) fun _ => Q.eqv_refl _))
      (R.le_trans (rmul_le2 ih he (R.exp_nonneg _) (R.ofQ_le he0)) (R.le_of_eqv (R.eqv_symm e)))

theorem TQ_le_oneE (m : Nat) {r : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r) {x : Q} (hx : Q.Le x 1) :
    R.Le (TQ (LbPE sc m) (hlamE sc g hg m) x).re (R.ofQ (UmE g m * pwQ r (m + 1))) :=
  R.le_trans (TQ_mono _ _ hx) (R.le_trans (R.le_of_eqv (TQ1 _ _)) (R.le_trans (rmul_le2 (iotaUE sc g hg m)
    (epsUE sc g hg hG hr m) (R.ofQ_le (UmE_nonneg sc g hg m)) (R.exp_nonneg _)) (R.le_of_eqv (R.eqv_symm (ofQ_mulG _ _)))))

/-! ## The rational tables -/

/-- **The upper chain**: `Tₘ(ε) ≤ Uₘ` for `m ≤ M`. -/
theorem chainUE {r : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r) (k : Nat) (U : List Q) (M : Nat)
    (hc : ∀ m, m < M → Q.Le (lgQ U (m + 1) + invSucc m * (pwQ r (m + 1) + invSucc k * (UmE g m * pwQ r (m + 1))))
      (lgQ U m))
    (he : Q.Le (UmE g M * pwQ r (M + 1)) (lgQ U M)) :
    ∀ d, d ≤ M → R.Le (TQ (LbPE sc (M - d)) (hlamE sc g hg (M - d)) (invSucc k)).re (R.ofQ (lgQ U (M - d)))
  | 0, _ => R.le_trans (TQ_le_oneE sc g hg M hG hr (invSucc_le1 k)) (R.ofQ_le he)
  | d + 1, hd => by
    have ih := chainUE hG hr k U M hc he d (by omega)
    obtain ⟨m, hm⟩ : ∃ m, M - d = m + 1 := ⟨M - d - 1, by omega⟩
    rw [hm] at ih
    rw [show M - (d + 1) = m by omega]
    have ht := telUE sc g hg m (invSucc k)
    have h1 := TQ_le_oneE sc g hg m hG hr (invSucc_le1 k)
    have hE := epsUE sc g hg hG hr m
    have hk : Q.Le 0 (invSucc k) := invSucc_nonneg _
    have hm' : Q.Le 0 (invSucc m) := invSucc_nonneg _
    refine R.le_trans ht (R.le_trans ?_ (R.ofQ_le (hc m (by omega))))
    refine R.le_trans (R.add_le_add ih (R.mul_le_mul_left' (R.ofQ_le hm') (R.add_le_add hE
      (R.mul_le_mul_left' (R.ofQ_le hk) h1)))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const (lgQ U (m + 1))) (.mul (.const (invSucc m)) (.add (.const (pwQ r (m + 1)))
      (.mul (.const (invSucc k)) (.const (UmE g m * pwQ r (m + 1)))))))
      (e2 := .const (lgQ U (m + 1) + invSucc m * (pwQ r (m + 1) + invSucc k * (UmE g m * pwQ r (m + 1)))))
      fun _ => Q.eqv_refl _

/-- **The lower chain**: `Tₘ(−ε) ≥ Lₘ` for `m ≤ M`. -/
theorem chainLE {r e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r)
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0) (k : Nat) (L : List Q) (M : Nat)
    (hc : ∀ m, m < M → Q.Le (lgQ L m) (lgQ L (m + 1) + invSucc (m + 1) * (pwQ e0 (m + 2) +
      -(invSucc k * (UmE g (m + 1) * pwQ r (m + 2))))))
    (he : Q.Le (lgQ L M) 0) :
    ∀ d, d ≤ M → R.Le (R.ofQ (lgQ L (M - d))) (TQ (LbPE sc (M - d)) (hlamE sc g hg (M - d)) (-invSucc k)).re
  | 0, _ => R.le_trans (R.ofQ_le he) (TQ_nonneg _ _ _)
  | d + 1, hd => by
    have ih := chainLE hG hr he0 he00 k L M hc he d (by omega)
    obtain ⟨m, hm⟩ : ∃ m, M - d = m + 1 := ⟨M - d - 1, by omega⟩
    rw [hm] at ih
    rw [show M - (d + 1) = m by omega]
    have ht := telLE sc g hg m (-invSucc k)
    have h1 := TQ_le_oneE sc g hg (m + 1) hG hr (ninvSucc_le1 k)
    have hE := epsLgE sc g hg he0 he00 (m + 1)
    have hk : Q.Le 0 (invSucc k) := invSucc_nonneg _
    have hm' : Q.Le 0 (invSucc (m + 1)) := invSucc_nonneg _
    refine R.le_trans (R.ofQ_le (hc m (by omega))) (R.le_trans ?_ ht)
    generalize (TQ (LbPE sc (m + 1)) (hlamE sc g hg (m + 1)) (-invSucc k)).re = B at ih h1 ⊢
    have h2 : R.Le (R.ofQ (pwQ e0 (m + 2)) + -(R.ofQ (invSucc k) * R.ofQ (UmE g (m + 1) * pwQ r (m + 2))))
        (R.exp (-R.exp (LbPE sc (m + 1))) + R.ofQ (-invSucc k) * B) :=
      R.le_trans (R.add_le_add hE (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le hk) h1))) (R.le_of_eqv
        (RE.eqv [R.exp (-R.exp (LbPE sc (m + 1))), B] (e1 := .add (.var 0) (.neg (.mul (.const (invSucc k))
          (.var 1)))) (e2 := .add (.var 0) (.mul (.const (-invSucc k)) (.var 1))) fun v => by qrc))
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add ih (R.mul_le_mul_left' (R.ofQ_le hm') h2))
    exact RE.eqv [] (e1 := .const (lgQ L (m + 1) + invSucc (m + 1) * (pwQ e0 (m + 2) +
        -(invSucc k * (UmE g (m + 1) * pwQ r (m + 2))))))
      (e2 := .add (.const (lgQ L (m + 1))) (.mul (.const (invSucc (m + 1))) (.add (.const (pwQ e0 (m + 2)))
        (.neg (.mul (.const (invSucc k)) (.const (UmE g (m + 1) * pwQ r (m + 2))))))))
      fun _ => Q.eqv_refl _


section Cert

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-! ## The terms -/

theorem iota_geE (m : Nat) : R.Le (R.ofQ (iLoE g m)) (R.exp (-LbPE sc m)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (iLoE g m))
    (e2 := .mul (.const ilo17) (.mul (.const g.eL) (.const (invSucc m)))) fun _ => Q.eqv_refl _))
    (R.le_trans (rmul_le2 iota0_ge (R.mul_le_mul_nonneg hg.Ege (R.ofQ_le (invSucc_nonneg _))) (R.exp_nonneg _)
      (R.mul_nonneg (R.ofQ_le hg.eL0) (R.ofQ_le (invSucc_nonneg _)))) (R.le_of_eqv (R.eqv_symm (expLbE_neg sc g hg m))))

theorem termLinQE (m : Nat) (x1 x2 : Q) (α β : R)
    (hpt : ∀ t Y : R, R.Le (R.ofQ 0) t →
      R.Le (α * R.exp (R.ofQ x1 * t + -Y) + -(β * R.exp (R.ofQ x2 * t + -Y)))
        (R.ofQ (ofInt (c (m + 1))) * (t * R.exp (t + -Y)))) :
    R.Le (α * (TQ (LbPE sc m) (hlamE sc g hg m) x1).re + -(β * (TQ (LbPE sc m) (hlamE sc g hg m) x2).re))
      (termDPE sc c hc m).re :=
  lin2 (gDPE_locuc sc hc m) (rdecay_m (gDPE_tpb sc hc) m) _ _ _ _ x1 x2 α β fun u hu =>
    R.le_of_le_of_eqv (hpt (R.abs u) (R.exp (LbPE sc m) * R.exp (R.abs u)) (R.abs_nonneg u))
      (R.eqv_symm (gDPE_real sc c m u).1)

/-- **`c(m+1) ≥ −t ⇒ term ≥ −t ιₘ Tₘ(ε)`**, `ε = 1/(k+1)`. -/
theorem termNegJE (m t k : Nat) (hct : -((t : Nat) : Int) ≤ c (m + 1)) :
    R.Le (-(R.ofQ (mq t) * (R.exp (-LbPE sc m) * (TQ (LbPE sc m) (hlamE sc g hg m) (invSucc k)).re)))
      (termDPE sc c hc m).re := by
  have hL := termLinQE sc g hg c hc m 1 (1 + invSucc k) (R.ofQ (mq t * mq (k + 1))) (R.ofQ (mq t * mq (k + 1)))
    fun s Y hs => by
      -- `t(k+1)(X − e^{εs}X) ≤ −t s X ≤ c s X`
      have hX := R.exp_nonneg (s + -Y)
      have e1 : R.Eqv (R.exp (R.ofQ 1 * s + -Y)) (R.exp (s + -Y)) :=
        R.exp_respects (RE.eqv [s, Y] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.var 1)))
          (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc)
      have e2 : R.Eqv (R.exp (R.ofQ (1 + invSucc k) * s + -Y)) (R.exp (R.ofQ (invSucc k) * s) * R.exp (s + -Y)) :=
        R.eqv_trans (R.exp_respects (RE.eqv [s, Y] (e1 := .add (.mul (.const (1 + invSucc k)) (.var 0))
          (.neg (.var 1)))
          (e2 := .add (.mul (.const (invSucc k)) (.var 0)) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
          (R.exp_add _ _)
      have h1 := one_add_le_exp' (R.ofQ (invSucc k) * s)
      -- `s ≤ (k+1)(e^{εs} − 1)`
      have h2 : R.Le s (R.ofQ (mq (k + 1)) * (R.exp (R.ofQ (invSucc k) * s) + -R.ofQ 1)) := by
        refine R.le_trans (R.le_of_eqv (RE.eqv [s] (e1 := .var 0) (e2 := .mul (.const (mq (k + 1)))
          (.add (.add (.const 1) (.mul (.const (invSucc k)) (.var 0))) (.neg (.const 1)))) fun v => by qrc))
          (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add h1 (R.le_refl _)))
      have h3 := R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg t)) (R.mul_le_mul_nonneg h2 hX))
      have hq : Q.Le (-mq t) (ofInt (c (m + 1))) := by
        unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
      have h4 := R.mul_le_mul_nonneg (R.ofQ_le hq) (R.mul_nonneg hs hX)
      refine R.le_trans (R.le_of_eqv (R.add_respects (R.mul_respects (R.eqv_refl _) e1)
        (R.neg_respects (R.mul_respects (R.eqv_refl _) e2)))) ?_
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_trans (R.le_of_eqv ?_) h4))
      · exact RE.eqv [R.exp (s + -Y), R.exp (R.ofQ (invSucc k) * s)]
          (e1 := .add (.mul (.const (mq t * mq (k + 1))) (.var 0))
            (.neg (.mul (.const (mq t * mq (k + 1))) (.mul (.var 1) (.var 0)))))
          (e2 := .neg (.mul (.const (mq t)) (.mul (.mul (.const (mq (k + 1))) (.add (.var 1) (.neg (.const 1))))
            (.var 0)))) fun v => by qrc
      · exact RE.eqv [s, R.exp (s + -Y)] (e1 := .neg (.mul (.const (mq t)) (.mul (.var 0) (.var 1))))
          (e2 := .mul (.const (-mq t)) (.mul (.var 0) (.var 1))) fun v => by qrc
  have hd := TQ_diff (LbPE sc m) (hlamE sc g hg m) (invSucc k)
  refine R.le_trans (R.le_of_eqv ?_) hL
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) (1 + invSucc k)).re = A at hd ⊢
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) 1).re = C at hd ⊢
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) (invSucc k)).re = T at hd ⊢
  generalize R.exp (-LbPE sc m) = I at hd ⊢
  refine R.eqv_trans ?_ (R.eqv_symm (R.eqv_trans (RE.eqv [A, C]
    (e1 := .add (.mul (.const (mq t * mq (k + 1))) (.var 1)) (.neg (.mul (.const (mq t * mq (k + 1))) (.var 0))))
    (e2 := .neg (.mul (.const (mq t * mq (k + 1))) (.add (.var 0) (.neg (.var 1))))) fun v => by qrc)
    (R.neg_respects (R.mul_respects (R.eqv_refl _) hd))))
  exact RE.eqv [I, T] (e1 := .neg (.mul (.const (mq t)) (.mul (.var 0) (.var 1))))
    (e2 := .neg (.mul (.const (mq t * mq (k + 1))) (.mul (.var 0) (.mul (.const (invSucc k)) (.var 1)))))
    fun v => by qrc

/-- **`c(m+1) ≥ s ≥ 0 ⇒ term ≥ s ιₘ Tₘ(−ε)`**, `ε = 1/(k+1)`. -/
theorem termPosJE (m s k : Nat) (hct : ((s : Nat) : Int) ≤ c (m + 1)) :
    R.Le (R.ofQ (mq s) * (R.exp (-LbPE sc m) * (TQ (LbPE sc m) (hlamE sc g hg m) (-invSucc k)).re))
      (termDPE sc c hc m).re := by
  have hL := termLinQE sc g hg c hc m 1 (1 + -invSucc k) (R.ofQ (mq s * mq (k + 1))) (R.ofQ (mq s * mq (k + 1)))
    fun w Y hw => by
      have hX := R.exp_nonneg (w + -Y)
      have e1 : R.Eqv (R.exp (R.ofQ 1 * w + -Y)) (R.exp (w + -Y)) :=
        R.exp_respects (RE.eqv [w, Y] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.var 1)))
          (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc)
      have e2 : R.Eqv (R.exp (R.ofQ (1 + -invSucc k) * w + -Y))
          (R.exp (R.ofQ (-invSucc k) * w) * R.exp (w + -Y)) :=
        R.eqv_trans (R.exp_respects (RE.eqv [w, Y] (e1 := .add (.mul (.const (1 + -invSucc k)) (.var 0))
          (.neg (.var 1)))
          (e2 := .add (.mul (.const (-invSucc k)) (.var 0)) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
          (R.exp_add _ _)
      have h1 := one_add_le_exp' (R.ofQ (-invSucc k) * w)
      have h2 : R.Le (R.ofQ (mq (k + 1)) * (R.ofQ 1 + -R.exp (R.ofQ (-invSucc k) * w))) w := by
        refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add (R.le_refl _)
          (R.neg_le_neg h1))) (R.le_of_eqv (RE.eqv [w] (e1 := .mul (.const (mq (k + 1)))
          (.add (.const 1) (.neg (.add (.const 1) (.mul (.const (-invSucc k)) (.var 0))))))
          (e2 := .var 0) fun v => by qrc))
      have h3 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg s)) (R.mul_le_mul_nonneg h2 hX)
      have hq : Q.Le (mq s) (ofInt (c (m + 1))) := by
        unfold Q.Le mq ofInt; push_cast; omega
      have h4 := R.mul_le_mul_nonneg (R.ofQ_le hq) (R.mul_nonneg hw hX)
      refine R.le_trans (R.le_of_eqv (R.add_respects (R.mul_respects (R.eqv_refl _) e1)
        (R.neg_respects (R.mul_respects (R.eqv_refl _) e2)))) ?_
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 h4)
      exact RE.eqv [R.exp (w + -Y), R.exp (R.ofQ (-invSucc k) * w)]
        (e1 := .add (.mul (.const (mq s * mq (k + 1))) (.var 0))
          (.neg (.mul (.const (mq s * mq (k + 1))) (.mul (.var 1) (.var 0)))))
        (e2 := .mul (.const (mq s)) (.mul (.mul (.const (mq (k + 1))) (.add (.const 1) (.neg (.var 1))))
          (.var 0))) fun v => by qrc
  have hd := TQ_diff (LbPE sc m) (hlamE sc g hg m) (-invSucc k)
  refine R.le_trans (R.le_of_eqv ?_) hL
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) (1 + -invSucc k)).re = A at hd ⊢
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) 1).re = C at hd ⊢
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) (-invSucc k)).re = T at hd ⊢
  generalize R.exp (-LbPE sc m) = I at hd ⊢
  refine R.eqv_trans ?_ (R.eqv_symm (R.eqv_trans (RE.eqv [A, C]
    (e1 := .add (.mul (.const (mq s * mq (k + 1))) (.var 1)) (.neg (.mul (.const (mq s * mq (k + 1))) (.var 0))))
    (e2 := .neg (.mul (.const (mq s * mq (k + 1))) (.add (.var 0) (.neg (.var 1))))) fun v => by qrc)
    (R.neg_respects (R.mul_respects (R.eqv_refl _) hd))))
  exact RE.eqv [I, T] (e1 := .mul (.const (mq s)) (.mul (.var 0) (.var 1)))
    (e2 := .neg (.mul (.const (mq s * mq (k + 1))) (.mul (.var 0) (.mul (.const (-invSucc k)) (.var 1)))))
    fun v => by qrc

/-! ## The head with the tables -/

theorem termTbE {r e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r)
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0) {k : Nat} {U L : List Q} {M : Nat}
    (ht : TabsE g r e0 k U L M) (A : List Int) (m : Nat) (hmM : m ≤ M)
    (hd : A.getD m 0 ≤ c (m + 1)) :
    R.Le (R.ofQ (hdE g U L A m)) (termDPE sc c hc m).re := by
  have hTU := chainUE sc g hg hG hr k U M ht.hU ht.hUe (M - m) (by omega)
  rw [show M - (M - m) = m by omega] at hTU
  have hTL := chainLE sc g hg hG hr he0 he00 k L M ht.hL ht.hLe (M - m) (by omega)
  rw [show M - (M - m) = m by omega] at hTL
  unfold hdE
  by_cases hn : A.getD m 0 < 0
  · rw [if_pos hn]
    have h := termNegJE sc g hg c hc m (-(A.getD m 0)).toNat k (by omega)
    refine R.le_trans ?_ h
    have hb := rmul_le2 (iotaUE sc g hg m) hTU (R.ofQ_le (UmE_nonneg sc g hg m)) (TQ_nonneg _ _ _)
    refine R.le_trans (R.le_of_eqv ?_) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb))
    exact RE.eqv [] (e1 := .const (-(mq (-(A.getD m 0)).toNat * (UmE g m * lgQ U m))))
      (e2 := .neg (.mul (.const (mq (-(A.getD m 0)).toNat)) (.mul (.const (UmE g m)) (.const (lgQ U m)))))
      fun _ => Q.eqv_refl _
  · rw [if_neg hn]
    have h := termPosJE sc g hg c hc m (A.getD m 0).toNat k (by omega)
    refine R.le_trans ?_ h
    have hb := R.le_trans (R.mul_le_mul_left' (R.ofQ_le (iLoE_nonneg sc g hg m)) hTL)
      (R.mul_le_mul_nonneg (iota_geE sc g hg m) (TQ_nonneg _ _ _))
    refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb)
    exact RE.eqv [] (e1 := .const (mq (A.getD m 0).toNat * (iLoE g m * lgQ L m)))
      (e2 := .mul (.const (mq (A.getD m 0).toNat)) (.mul (.const (iLoE g m)) (.const (lgQ L m))))
      fun _ => Q.eqv_refl _

/-- The terms with `c(m+1) ≥ 0` are `≥ 0`. -/
theorem termZeroE (m : Nat) (k : Nat) (hd : (0 : Int) ≤ c (m + 1)) : R.Le (R.ofQ 0) (termDPE sc c hc m).re := by
  have h := termPosJE sc g hg c hc m 0 k (by omega)
  refine R.le_trans (R.le_of_eqv ?_) h
  exact RE.eqv [R.exp (-LbPE sc m) * (TQ (LbPE sc m) (hlamE sc g hg m) (-invSucc k)).re] (e1 := .const 0)
    (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qrc

theorem head_sumE {r e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r)
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0) {k : Nat} {U L : List Q} {M : Nat}
    (ht : TabsE g r e0 k U L M) (A : List Int) (N0 : Nat) (hNM : N0 ≤ M)
    (hlow : ∀ m, m < N0 + 1 → A.getD m 0 ≤ c (m + 1)) :
    ∀ N, N ≤ N0 → R.Le (R.ofQ (LwE g U L A N)) (dsum (termDPE sc c hc) N).re
  | 0, _ => termTbE sc g hg c hc hG hr he0 he00 ht A 0 (by omega) (hlow 0 (by omega))
  | N + 1, h => by
    have ih := head_sumE hG hr he0 he00 ht A N0 hNM hlow N (by omega)
    have hl := hlow (N + 1) (by omega)
    show R.Le (R.ofQ (if A.getD (N + 1) 0 = 0 then LwE g U L A N else LwE g U L A N + hdE g U L A (N + 1)))
      ((dsum (termDPE sc c hc) N).re + (termDPE sc c hc (N + 1)).re)
    by_cases hz : A.getD (N + 1) 0 = 0
    · rw [if_pos hz]
      have ht0 := termZeroE sc g hg c hc (N + 1) k (by omega)
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (LwE g U L A N))
        (e2 := .add (.const (LwE g U L A N)) (.const 0)) fun v => by qrc)) (R.add_le_add ih ht0)
    · rw [if_neg hz]
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (LwE g U L A N + hdE g U L A (N + 1)))
        (e2 := .add (.const (LwE g U L A N)) (.const (hdE g U L A (N + 1)))) fun _ => Q.eqv_refl _))
        (R.add_le_add ih (termTbE sc g hg c hc hG hr he0 he00 ht A (N + 1) (by omega) hl))

/-! ## The tail -/

theorem negBt_le {Bt : Nat} (hBt : CBd c Bt) (m : Nat) : -(((Bt * (m + 1) : Nat)) : Int) ≤ c (m + 1) := by
  have h := hBt m
  generalize Bt * (m + 1) = t at h ⊢
  generalize c (m + 1) = z at h ⊢
  rcases Int.natAbs_eq z with e | e <;> rw [e] <;> generalize z.natAbs = j at h ⊢ <;> omega

theorem keyAtE (Bt m : Nat) : Q.Eqv (mq (Bt * (m + 1)) * UmE g m) (mq Bt * (iq17 * g.eH)) := by
  unfold UmE Q.Eqv mq ofInt invSucc
  simp only [mul_num, mul_den]
  generalize iq17 = I
  generalize g.eH = E
  push_cast
  ring

theorem invSucc_antiE {N m : Nat} (hm : N ≤ m) : Q.Le (invSucc m) (invSucc N) := by
  unfold Q.Le invSucc; simp only; push_cast; omega

theorem UmE_anti {N m : Nat} (hm : N ≤ m) : R.Le (R.ofQ (UmE g m)) (R.ofQ (UmE g N)) := by
  have h0 : Q.Le 0 (iq17 * g.eH) := Q.mul_nonneg (by unfold iq17; decide) hg.eH0
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (UmE g m))
    (e2 := .mul (.const (iq17 * g.eH)) (.const (invSucc m))) fun v => by
      simp only [RE.ev]; unfold UmE Q.Eqv; simp only [mul_num, mul_den]; push_cast; ring)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le h0) (R.ofQ_le (invSucc_antiE sc g hg hm))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (iq17 * g.eH)) (.const (invSucc N))) (e2 := .const (UmE g N)) fun v => by
      simp only [RE.ev]; unfold UmE Q.Eqv; simp only [mul_num, mul_den]; push_cast; ring

/-- **The tail terms**: `Re ∫ gDPE sc c m ≥ −At r^{m+1}`, from `|c(n)| ≤ Bt n`. -/
theorem tail_termE {r : Q} (hG : R.Le (GkE g 1) (R.ofQ r)) (hr : Q.Le 0 r) {Bt : Nat} (hBt : CBd c Bt)
    {N m : Nat} (hm : N ≤ m) : R.Le (-(R.ofQ (AtE g Bt N) * R.ofQ (pwQ r (m + 1)))) (termDPE sc c hc m).re := by
  have h := termNegJE sc g hg c hc m (Bt * (m + 1)) 0 (negBt_le sc g hg c hBt m)
  have hT := TQ_le_oneE sc g hg m hG hr (invSucc_le1 0)
  have hI := iotaUE sc g hg m
  have hU0 := R.ofQ_le (UmE_nonneg sc g hg m)
  have hP0 := R.ofQ_le (pwQ_nonneg hr (m + 1))
  have hUle := UmE_anti sc g hg hm
  have hJ0 : Q.Le 0 (iq17 * g.eH) := Q.mul_nonneg (by unfold iq17; decide) hg.eH0
  have hB0 : Q.Le 0 (mq Bt * (iq17 * g.eH)) := Q.mul_nonneg (ofInt_nonneg _) hJ0
  have hT0 := TQ_nonneg (LbPE sc m) (hlamE sc g hg m) (invSucc 0)
  have hT' := R.le_trans hT (R.le_of_eqv (ofQ_mulG (UmE g m) (pwQ r (m + 1))))
  refine R.le_trans (R.neg_le_neg ?_) h
  generalize (TQ (LbPE sc m) (hlamE sc g hg m) (invSucc 0)).re = T at hT' hT0 ⊢
  generalize R.exp (-LbPE sc m) = I at hI ⊢
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rmul_le2 hI hT' hU0 hT0)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (pwQ r (m + 1))]
    (e1 := .mul (.const (mq (Bt * (m + 1)))) (.mul (.const (UmE g m)) (.mul (.const (UmE g m)) (.var 0))))
    (e2 := .mul (.const (mq (Bt * (m + 1)) * UmE g m)) (.mul (.const (UmE g m)) (.var 0))) fun v => by qrc)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.ofQ_eqv (keyAtE sc g hg Bt m)) (R.eqv_refl _))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hB0) (R.mul_le_mul_nonneg hUle hP0)) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (pwQ r (m + 1))]
    (e1 := .mul (.const (mq Bt * (iq17 * g.eH))) (.mul (.const (UmE g N)) (.var 0)))
    (e2 := .mul (.const (AtE g Bt N)) (.var 0)) fun v => by qrc

theorem tail_sumE {a b : Nat} {e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ (rr a b)))
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0) {k : Nat} {U L : List Q} {M : Nat}
    (ht : TabsE g (rr a b) e0 k U L M) (A : List Int) (N0 : Nat) (hNM : N0 ≤ M)
    (hlow : ∀ m, m < N0 + 1 → A.getD m 0 ≤ c (m + 1)) {Bt : Nat} (hBt : CBd c Bt) :
    ∀ d, R.Le (R.ofQ (CcE g a b Bt U L A N0) + R.ofQ (Ktg a b * AtE g Bt (N0 + 1)) * R.ofQ (pwQ (rr a b) (N0 + d + 2)))
      (dsum (termDPE sc c hc) (N0 + d)).re
  | 0 => by
    have h := head_sumE sc g hg c hc hG (rr_nonneg a b) he0 he00 ht A N0 hNM hlow N0 (Nat.le_refl _)
    have e : R.Eqv (R.ofQ (CcE g a b Bt U L A N0) + R.ofQ (Ktg a b * AtE g Bt (N0 + 1)) * R.ofQ (pwQ (rr a b) (N0 + 0 + 2)))
        (R.ofQ (LwE g U L A N0)) := by
      unfold CcE
      generalize LwE g U L A N0 = x
      generalize Ktg a b * AtE g Bt (N0 + 1) = k
      show R.Eqv (R.ofQ (x + -(k * pwQ (rr a b) (N0 + 2))) + R.ofQ k * R.ofQ (pwQ (rr a b) (N0 + 2))) (R.ofQ x)
      generalize pwQ (rr a b) (N0 + 2) = y
      exact RE.eqv [] (e1 := .add (.const (x + -(k * y))) (.mul (.const k) (.const y)))
        (e2 := .const x) fun v => by
          simp only [RE.ev]
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; ring
    exact R.le_trans (R.le_of_eqv e) h
  | d + 1 => by
    have ih := tail_sumE hG he0 he00 ht A N0 hNM hlow hBt d
    have hT : R.Le (-(R.ofQ (AtE g Bt (N0 + 1)) * R.ofQ (pwQ (rr a b) (N0 + d + 2))))
        (termDPE sc c hc (N0 + d + 1)).re :=
      tail_termE sc g hg c hc hG (rr_nonneg a b) hBt (N := N0 + 1) (m := N0 + d + 1) (by omega)
    exact R.le_trans (R.le_of_eqv (tail_keyg a b (CcE g a b Bt U L A N0) (AtE g Bt (N0 + 1)) (pwQ (rr a b) (N0 + d + 2))))
      (R.add_le_add ih hT)

theorem AtE_nonneg (Bt N : Nat) : Q.Le 0 (AtE g Bt N) :=
  Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (by unfold iq17; decide) hg.eH0)) (UmE_nonneg sc g hg N)

/-- **`Re Λ'(1) ≥ 2T`** for `Λ = LamPE sc (−1) c`, from the tables, `c(m+1) ≥ A[m]` (`m ≤ N0 ≤ M`),
  `|c(n)| ≤ Bt n` and the rational check `T ≤ CcE …`. -/
theorem LamPED_one_geE {a b : Nat} {e0 : Q} (hG : R.Le (GkE g 1) (R.ofQ (rr a b)))
    (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE sc 0)))) (he00 : Q.Le 0 e0) {k : Nat} {U L : List Q} {M : Nat}
    (ht : TabsE g (rr a b) e0 k U L M) (A : List Int) (N0 : Nat) (hNM : N0 ≤ M)
    (hlow : ∀ m, m < N0 + 1 → A.getD m 0 ≤ c (m + 1)) {Bt : Nat} (hBt : CBd c Bt)
    {T : Q} (hC : Q.Le T (CcE g a b Bt U L A N0)) :
    R.Le (R.ofQ (T + T)) (LamPED sc (-1) c hc oneB).re := by
  have hI : R.Le (R.ofQ T) (IvCPE' sc c hc oneB).re := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (IvCPE'_tsum sc c hc).1))
    refine dLim_re_ge _ N0 fun N hN => ?_
    obtain ⟨d, rfl⟩ : ∃ d, N = N0 + d := ⟨N - N0, by omega⟩
    refine R.le_trans (R.ofQ_le hC) (R.le_trans ?_ (tail_sumE sc g hg c hc hG he0 he00 ht A N0 hNM hlow hBt d))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (CcE g a b Bt U L A N0))
      (e2 := .add (.const (CcE g a b Bt U L A N0)) (.const 0)) fun v => by qrc))
      (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (Ktg_nonneg a b) (AtE_nonneg sc g hg Bt (N0 + 1))))
        (R.ofQ_le (pwQ_nonneg (rr_nonneg a b) _))))
  exact R.le_trans (R.le_trans (R.le_of_eqv (ofQ_addG _ _)) (R.add_le_add hI hI))
    (R.le_of_eqv (R.eqv_symm (LamPED_one sc c hc).1))

end Cert

end Grid

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.chainUE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chainUE

/-- info: 'TDLean.Millennium.BSD.MCx.chainLE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chainLE

/-- info: 'TDLean.Millennium.BSD.MCx.e0E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.e0E

/-- info: 'TDLean.Millennium.BSD.MCx.Gk1_leE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Gk1_leE

/-- info: 'TDLean.Millennium.BSD.MCx.LamPED_one_geE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPED_one_geE
