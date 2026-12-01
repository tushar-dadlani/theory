/-
  TDLean.Millennium.BSD41ZeroCx1 -- **`L(y² = x³ − 1681x, 1) = 0`, choice-free: the Eichler integral of `32a2`
  on the right half-plane** (shared definitions).

  In the rotated coordinate `w = −iz` (`z = 4τ` in the upper half-plane, `w` in the right half-plane), the
  Eichler integral of the `32a2` newform is, for a coefficient table `a` with `|a(m+1)| ≤ B(m+1)` (`CBd`),

    `R(w) = Σ_{m≥0} (a(m+1)/(m+1)) e^{−Λₘ w}`,   `Λₘ = π(m+1)/2`.

  To have a total function, the real part is clamped to `≥ 1/(k+1)` (`clZ41`); `RZ41 a hc k w` is the series
  at the clamped point. Each term is `≤ 8B(k+1)²(m+1)^{−2}` (`rtZ41_dbound`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ContCx
import TDLean.Millennium.BSDThetaGlue
import TDLean.Millennium.BSD41Kappa
import TDLean.Constructive.CxThetaE
import TDLean.Constructive.CxIntHolo
import TDLean.Constructive.CxGaussSum

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The terms -/

/-- `Λₘ = π(m+1)/2`. -/
abbrev LamZ41 (m : Nat) : R := R.pi * R.ofQ (mq (m + 1) * invSucc 1)

/-- The term `a(m+1) · (1/(m+1)) · e^{−Λₘ w}`. -/
abbrev rtZ41 (a : Nat → Int) (m : Nat) (w : Cx) : Cx :=
  ofZ (a (m + 1)) * ofR (R.ofQ (invSucc m)) * exp (-(ofR (LamZ41 m)) * w)

/-- Clamp the real part to `≥ 1/(k+1)`. -/
def clZ41 (k : Nat) (w : Cx) : Cx := ⟨R.ofQ (invSucc k) + R.rpos (w.re + -R.ofQ (invSucc k)), w.im⟩

theorem clZ41_re (k : Nat) (w : Cx) : R.Le (R.ofQ (invSucc k)) (clZ41 k w).re :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k)) (e2 := .add (.const (invSucc k)) (.const 0))
    fun v => by simp only [RE.ev]; qeq)) (R.add_le_add (R.le_refl _) (R.rpos_nonneg _))

theorem clZ41_fix {k : Nat} {w : Cx} (h : R.Le (R.ofQ (invSucc k)) w.re) : Eqv (clZ41 k w) w :=
  ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) (R.rpos_of_nonneg (R.sub_nonneg h)))
      (RE.eqv [w.re] (e1 := .add (.const (invSucc k)) (.add (.var 0) (.neg (.const (invSucc k)))))
        (e2 := .var 0) fun v => by qrc), R.eqv_refl _⟩

theorem clZ41_respects (k : Nat) {w w' : Cx} (h : Eqv w w') : Eqv (clZ41 k w) (clZ41 k w') :=
  ⟨R.add_respects (R.eqv_refl _) (R.rpos_respects (R.add_respects h.1 (R.eqv_refl _))), h.2⟩

theorem LamZ41_ge (m : Nat) : R.Le (R.ofQ (mq (m + 1))) (LamZ41 m) := by
  refine R.le_trans ?_ (R.mul_le_mul_nonneg R.two_le_pi (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
    (invSucc_nonneg 1))))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m + 1))) (e2 := .mul (.const 2) (.const (mq (m + 1) * invSucc 1)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
      show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; ring)

theorem LamZ41_nonneg (m : Nat) : R.Le (R.ofQ 0) (LamZ41 m) :=
  R.le_trans (R.ofQ_le (ofInt_nonneg _)) (LamZ41_ge m)

/-- `‖e^{−Λ w}‖ ≤ 2 e^{−Λ Re w}`. -/
theorem norm_expZ41 (L : R) (w : Cx) : R.Le (norm (exp (-(ofR L) * w))) (R.ofQ (mq 2) * R.exp (-(L * w.re))) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv
    (R.exp_respects (re_negmul L w))))

/-- `e^{−Λₘ x} ≤ 4(k+1)²/(m+1)²` for `x ≥ 1/(k+1)`. -/
theorem expZ41_le (m k : Nat) {x : R} (hx : R.Le (R.ofQ (invSucc k)) x) :
    R.Le (R.exp (-(LamZ41 m * x))) (R.ofQ (mq (4 * ((k + 1) * (k + 1))) * (invSucc m * invSucc m))) := by
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1) * invSucc k)) :=
    R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hx
  have hyx : R.Le (R.ofQ (mq (m + 1) * invSucc k)) (LamZ41 m * x) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (rmul_le2 (LamZ41_ge m) hx (LamZ41_nonneg m)
      (R.ofQ_le (invSucc_nonneg _)))
  have h1 : R.Le (R.exp (-(LamZ41 m * x))) (R.exp (-R.ofQ (mq (m + 1) * invSucc k))) :=
    R.exp_mono (R.neg_le_neg hyx)
  have h2 := exp_neg_sq hy0
  refine R.le_trans h1 ?_
  have hE0 := R.exp_nonneg (-R.ofQ (mq (m + 1) * invSucc k))
  generalize R.exp (-R.ofQ (mq (m + 1) * invSucc k)) = E at h2 hE0 ⊢
  have hC : Q.Le 0 (mq ((k + 1) * (k + 1)) * (invSucc m * invSucc m)) :=
    Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [E] (e1 := .var 0)
    (e2 := .mul (.const (mq ((k + 1) * (k + 1)) * (invSucc m * invSucc m)))
      (.mul (.var 0) (.mul (.const (mq (m + 1) * invSucc k)) (.const (mq (m + 1) * invSucc k)))))
    fun v => by simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
      invSucc]; push_cast; ring)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hC) h2) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq ((k + 1) * (k + 1)) * (invSucc m * invSucc m))) (.const 4))
    (e2 := .const (mq (4 * ((k + 1) * (k + 1))) * (invSucc m * invSucc m))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
        show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; push_cast; ring

/-- The constant `8B(k+1)²`. -/
abbrev KZ41 (B k : Nat) : Nat := 8 * B * ((k + 1) * (k + 1))

theorem norm_ofRinv (m : Nat) : R.Le (norm (ofR (R.ofQ (invSucc m)))) (R.ofQ (invSucc m)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))))

/-- **One term**: `‖a(m+1)/(m+1) · e^{−Λₘ w}‖ ≤ 8B(k+1)²(m+1)^{−2}` for `Re w ≥ 1/(k+1)`. -/
theorem rtZ41_norm {a : Nat → Int} {B : Nat} (hc : CBd a B) (m k : Nat) {w : Cx}
    (hw : R.Le (R.ofQ (invSucc k)) w.re) :
    R.Le (norm (rtZ41 a m w)) (R.ofQ (mq (KZ41 B k)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  have h1 : R.Le (norm (ofZ (a (m + 1)) * ofR (R.ofQ (invSucc m))))
      ((R.ofQ (mq B) * R.ofQ (mq (m + 1))) * R.ofQ (invSucc m)) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_ofZ_le hc m) (norm_ofRinv m)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))
  have h2 : R.Le (norm (exp (-(ofR (LamZ41 m)) * w)))
      (R.ofQ (mq 2) * R.ofQ (mq (4 * ((k + 1) * (k + 1))) * (invSucc m * invSucc m))) :=
    R.le_trans (norm_expZ41 _ w) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (expZ41_le m k hw))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 h1 h2 (R.mul_nonneg (R.mul_nonneg
    (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le (invSucc_nonneg _))) (norm_nonneg _))
    (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 m)))
  exact RE.eqv [] (e1 := .mul (.mul (.mul (.const (mq B)) (.const (mq (m + 1)))) (.const (invSucc m)))
      (.mul (.const (mq 2)) (.const (mq (4 * ((k + 1) * (k + 1))) * (invSucc m * invSucc m)))))
    (e2 := .mul (.const (mq (KZ41 B k))) (.mul (.const (invSucc m)) (.const (invSucc m)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc KZ41; simp only [mul_num, mul_den]; push_cast; ring

theorem rtZ41_dbound {a : Nat → Int} {B : Nat} (hc : CBd a B) (k : Nat) (w : Cx) :
    DBound (fun m => rtZ41 a m (clZ41 k w)) (KZ41 B k) 0 := fun m => rtZ41_norm hc m k (clZ41_re k w)

/-- **The Eichler integral of `32a2` in the rotated coordinate**, at the point clamped to `Re ≥ 1/(k+1)`:
  `R(w) = Σ_{m≥0} a(m+1)/(m+1) · e^{−π(m+1)w/2}`. -/
def RZ41 (a : Nat → Int) {B : Nat} (hc : CBd a B) (k : Nat) (w : Cx) : Cx :=
  dLim (fun m => rtZ41 a m (clZ41 k w)) (rtZ41_dbound hc k w)

theorem rtZ41_respects (a : Nat → Int) (m : Nat) {w w' : Cx} (h : Eqv w w') : Eqv (rtZ41 a m w) (rtZ41 a m w') :=
  mul_respects (eqv_refl _) (exp_respects (mul_respects (eqv_refl _) h))

theorem RZ41_respects (a : Nat → Int) {B : Nat} (hc : CBd a B) (k : Nat) {w w' : Cx} (h : Eqv w w') :
    Eqv (RZ41 a hc k w) (RZ41 a hc k w') :=
  dLim_congr _ _ fun m => rtZ41_respects a m (clZ41_respects k h)

/-- On `Re w ≥ 1/(k+1)` the clamp does nothing: `R` is the series at `w`. -/
theorem RZ41_eq {a : Nat → Int} {B : Nat} (hc : CBd a B) {k : Nat} {w : Cx} (hw : R.Le (R.ofQ (invSucc k)) w.re) :
    Eqv (RZ41 a hc k w) (dLim (fun m => rtZ41 a m w) (fun m => rtZ41_norm hc m k hw)) :=
  dLim_congr _ _ fun m => rtZ41_respects a m (clZ41_fix hw)

/-- **Independence of the clamp.** -/
theorem RZ41_indep {a : Nat → Int} {B : Nat} (hc : CBd a B) {k k' : Nat} {w : Cx}
    (hw : R.Le (R.ofQ (invSucc k)) w.re) (hw' : R.Le (R.ofQ (invSucc k')) w.re) :
    Eqv (RZ41 a hc k w) (RZ41 a hc k' w) :=
  eqv_trans (RZ41_eq hc hw) (eqv_trans (dLim_congr _ _ fun _ => eqv_refl _) (eqv_symm (RZ41_eq hc hw')))

/-! ## The real-axis Eichler integral in the Mellin variable

`P(u) = Σ_{m≥0} c(m+1) e^{−λₘ eᵘ}/λₘ` with `λₘ = e^{Lb m − L} = β(m+1)e^{−L}` (`β = 2π/√32`), i.e. the
`m`-th term is `e^{L − Lb m} · qB c (u − L) m`; so `P′(u) = −eᵘ Φ(u − L)`. For `L = log 41` and `c = c41`,
`P(0) = I(1)`. -/

theorem dbound_cmulZ41 {c f : Nat → Cx} {N : Nat} (hc : ∀ n, R.Le (norm (c n)) (R.ofQ (mq N))) {K j : Nat}
    (hf : DBound f K j) : DBound (fun n => c n * f n) (N * K) j := fun n =>
  R.le_trans (norm_mul_le_of (hc n)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hf n))
    (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n] (e1 := .mul (.const (mq N))
      (.mul (.const (mq K)) (.var 0))) (e2 := .mul (.const (mq (N * K))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; ring)))

/-- The weight `e^{L − Lb m} = 1/λₘ`. -/
abbrev wPZ41 (L : R) (m : Nat) : Cx := ofR (R.exp (L + -Lb m))

theorem wPZ41_bd (L : R) (m : Nat) : R.Le (norm (wPZ41 L m)) (R.ofQ (mq (cxM (ofR (R.exp L))))) := by
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))) ?_
  refine R.le_trans (R.exp_mono (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (Lb_nonneg m)))
    (R.le_of_eqv (RE.eqv [L] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc)))) ?_
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))))
    (norm_le_cxM _)

theorem PZ41_dbound {c : Nat → Int} {B : Nat} (hc : CBd c B) (L u : R) :
    DBound (fun m => wPZ41 L m * qB c (u + -L) m) (cxM (ofR (R.exp L)) *
      (cxM (exp (-(w4 * ofR (u + -L)))) * (2 * B * tbK 0 4))) 0 :=
  dbound_cmulZ41 (wPZ41_bd L) (qB_dbound hc (u + -L))

/-- **`P(u) = Σ_{m≥0} c(m+1) e^{−λₘ eᵘ}/λₘ`**, `λₘ = β(m+1)e^{−L}`. -/
def PZ41 (c : Nat → Int) {B : Nat} (hc : CBd c B) (L u : R) : Cx :=
  dLim (fun m => wPZ41 L m * qB c (u + -L) m) (PZ41_dbound hc L u)

theorem PZ41_respects (c : Nat → Int) {B : Nat} (hc : CBd c B) (L : R) {u u' : R} (h : R.Eqv u u') :
    Eqv (PZ41 c hc L u) (PZ41 c hc L u') :=
  dLim_congr _ _ fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (exp_respects (neg_respects
    (ofR_respects' (R.mul_respects (R.eqv_refl _) (R.exp_respects (R.add_respects h (R.eqv_refl _))))))))

end TDLean.Millennium.BSD.MCx
