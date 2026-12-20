/-
  TDLean.Constructive.CxEllTheta -- **C3-0: Jacobi theta functions at complex argument, nome `q = e^{−π}`
  (`τ = i`) and `q²`**, as two-sided series over `ℤ` with explicit dominations, choice-free.

  Conventions (Whittaker–Watson, elliptic variable `x`; the numerics `scripts/explore/c3/mpc.py` use the same):
  * the term `Cx.ellTm w j x = e^{−π w j²/4} · e^{i j x}` (`w = 1`: nome `q`; `w = 2`: nome `q²`);
  * `θ₃(x) = Σ_n q^{n²} e^{2inx}` (`Cx.ellTh3`), `θ₂(x) = Σ_n q^{(n+½)²} e^{i(2n+1)x}` (`Cx.ellTh2`),
    `θ₄(x) = Σ_n (−1)ⁿ q^{n²} e^{2inx}` (`Cx.ellTh4`),
    `θ₁(x) = −i Σ_n (−1)ⁿ q^{(n+½)²} e^{i(2n+1)x}` (`Cx.ellTh1`, `= 2 Σ_{n≥0} (−1)ⁿ q^{(n+½)²} sin((2n+1)x)`);
  * at nome `q²`: `θ̃₃ = Cx.ellTq3`, `θ̃₂ = Cx.ellTq2`.
  The argument `x` is the elliptic variable; the lattice variable is `z = x/π`.

  Dominations (locally uniform in the argument): for `‖x‖ ≤ B` and `w ≥ 1`,
  **`Cx.ellTm_bd`**: `‖e^{−πwj²/4} e^{ijx}‖ ≤ 2e^{B²+1} · e^{−π(j²+1)/8}`, from
  `−πwj²/4 + |j||Im x| ≤ B² + 1 − π(j²+1)/8` (`Cx.ell_expo`, using `2 ≤ π ≤ 4`). Hence every theta series is
  dominated by the Jacobi series at `1/128` (**`Cx.zd_ell3`**, `zd_ell2`, `zd_ell1`, `zd_ell4`: constant
  `ellC B · latKP 7`, `ellC B = 2·eB(B²+1)`), which gives the tail bounds of `bzs`. The values do not depend on
  the bound used (`Cx.ellTh3_any`, …), and they respect `Eqv` in the argument (`Cx.ellTh3_congr`, …).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDTh6
import TDLean.Constructive.CxRealPow
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- Rational ring normalisation with `mq`, `ofInt`, `invSucc` and the numerals `0, 1, 2, 4`. -/
macro "qrell" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl,
    show (4 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

namespace Cx

/-! ## Terms -/

/-- The phase `e^{ijx}`. -/
abbrev ellPh (j : Int) (x : Cx) : Cx := exp (ofZ j * (cI * x))

/-- The theta term `e^{−πwj²/4} e^{ijx}`. -/
abbrev ellTm (w j : Int) (x : Cx) : Cx := gq (R.ofQ (invSucc 3)) (w * (j * j)) * ellPh j x

/-- The domination constant `2 e^{B²+1}` (as a natural bound). -/
abbrev ellC (B : Nat) : Nat := 2 * eB (B * B + 1)

theorem ellTm_congr (w j : Int) {x x' : Cx} (h : Eqv x x') : Eqv (ellTm w j x) (ellTm w j x') :=
  mul_respects (eqv_refl _) (exp_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) h)))

/-! ## The exponent estimate -/

theorem ell_re (j : Int) (x : Cx) : R.Eqv (ofZ j * (cI * x)).re (-(R.ofQ (ofInt j) * x.im)) :=
  RE.eqv [R.ofQ (ofInt j), x.re, x.im]
    (e1 := .add (.mul (.var 0) (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.const 1) (.var 2)))))
      (.neg (.mul (.const 0) (.add (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 1))))))
    (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qrell

theorem ell_add_nn {a b : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) : R.Le (R.ofQ 0) (a + b) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qrell))
    (R.add_le_add ha hb)

theorem ell_ofInt_nn {n : Int} (h : 0 ≤ n) : Q.Le 0 (ofInt n) := by
  unfold Q.Le ofInt; change (0 : Int) * 1 ≤ n * 1; omega

/-- **The exponent estimate**: `−π(j²+D)/4 − jt ≤ B² + 1 − π(j²+1)/8` for `D ≥ 0`, `|t| ≤ B`. -/
theorem ell_expo (j D : Int) (hD : 0 ≤ D) {B : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq B))) :
    R.Le (-(R.pi * R.ofQ (ofInt (j * j + D)) * R.ofQ (invSucc 3)) + -(R.ofQ (ofInt j) * t))
      (R.ofQ (mq (B * B + 1)) + -(R.pi * R.ofQ (ofInt (j * j + 1)) * R.ofQ (invSucc 7))) := by
  have h1 := R.mul_self_nonneg (R.ofQ (ofInt j) * R.ofQ (invSucc 1) + t)
  have hB1 : R.Le (R.ofQ 0) (R.ofQ (mq B) + -t) := R.sub_nonneg (R.le_trans (R.le_abs_self' t) ht)
  have hB2' : R.Le (R.ofQ 0) (R.ofQ (mq B) + -(-t)) :=
    R.sub_nonneg (R.le_trans (R.le_abs_self' (-t)) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv t)) ht))
  have hB2 : R.Le (R.ofQ 0) (R.ofQ (mq B) + t) :=
    R.le_of_le_of_eqv hB2' (RE.eqv [t] (e1 := .add (.const (mq B)) (.neg (.neg (.var 0))))
      (e2 := .add (.const (mq B)) (.var 0)) fun v => by qrell)
  have h2 := R.mul_nonneg hB1 hB2
  have h3 : R.Le (R.ofQ 0) ((R.pi + -R.ofQ 2) * (R.ofQ (ofInt (j * j + 2 * D)) * R.ofQ (invSucc 7))) :=
    R.mul_nonneg (R.sub_nonneg R.two_le_pi) (R.mul_nonneg (R.ofQ_le (ell_ofInt_nn (by
      have := bsq_nn j; omega))) (R.ofQ_le (invSucc_nonneg 7)))
  have h4 : R.Le (R.ofQ 0) ((R.ofQ 4 + -R.pi) * R.ofQ (invSucc 7)) :=
    R.mul_nonneg (R.sub_nonneg R.pi_le_four) (R.ofQ_le (invSucc_nonneg 7))
  have h5 : R.Le (R.ofQ 0) (R.ofQ (ofInt D) * R.ofQ (invSucc 1) + R.ofQ (invSucc 1)) :=
    ell_add_nn (R.mul_nonneg (R.ofQ_le (ell_ofInt_nn hD)) (R.ofQ_le (invSucc_nonneg 1)))
      (R.ofQ_le (invSucc_nonneg 1))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (ell_add_nn (ell_add_nn (ell_add_nn (ell_add_nn h1 h2) h3) h4) h5) ?_)
  exact RE.eqv [R.pi, t]
    (e1 := .add (.add (.add (.add
      (.mul (.add (.mul (.const (ofInt j)) (.const (invSucc 1))) (.var 1))
        (.add (.mul (.const (ofInt j)) (.const (invSucc 1))) (.var 1)))
      (.mul (.add (.const (mq B)) (.neg (.var 1))) (.add (.const (mq B)) (.var 1))))
      (.mul (.add (.var 0) (.neg (.const 2))) (.mul (.const (ofInt (j * j + 2 * D))) (.const (invSucc 7)))))
      (.mul (.add (.const 4) (.neg (.var 0))) (.const (invSucc 7))))
      (.add (.mul (.const (ofInt D)) (.const (invSucc 1))) (.const (invSucc 1))))
    (e2 := .add (.add (.const (mq (B * B + 1))) (.neg (.mul (.mul (.var 0) (.const (ofInt (j * j + 1))))
        (.const (invSucc 7)))))
      (.neg (.add (.neg (.mul (.mul (.var 0) (.const (ofInt (j * j + D)))) (.const (invSucc 3))))
        (.neg (.mul (.const (ofInt j)) (.var 1)))))) fun v => by qrell

theorem ell_c_alg (E : Nat) (X : R) :
    R.Eqv (R.ofQ (mq 2) * (R.ofQ (mq E) * X)) (R.ofQ (mq (2 * E)) * X) :=
  RE.eqv [X] (e1 := .mul (.const (mq 2)) (.mul (.const (mq E)) (.var 0)))
    (e2 := .mul (.const (mq (2 * E))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **The term bound**: `‖e^{−πwj²/4} e^{ijx}‖ ≤ 2e^{B²+1} e^{−π(j²+1)/8}` for `‖x‖ ≤ B`, `w ≥ 1`. -/
theorem ellTm_bd {w : Int} (hw : 1 ≤ w) {B : Nat} {x : Cx} (hx : R.Le (norm x) (R.ofQ (mq B))) (j : Int) :
    R.Le (norm (ellTm w j x)) (R.ofQ (mq (ellC B)) * norm (gq (R.ofQ (invSucc 7)) (j * j + 1))) := by
  have hD : 0 ≤ (w - 1) * (j * j) := Int.mul_nonneg (by omega) (bsq_nn j)
  have hN : w * (j * j) = j * j + (w - 1) * (j * j) := by iring
  have ht : R.Le (R.abs x.im) (R.ofQ (mq B)) := R.le_trans (abs_im_le x) hx
  have ex := ell_expo j _ hD ht
  have hE : R.Le (R.exp (R.ofQ (mq (B * B + 1)))) (R.ofQ (mq (eB (B * B + 1)))) :=
    R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)
  show R.Le (norm (gq (R.ofQ (invSucc 3)) (w * (j * j)) * ellPh j x)) _
  rw [hN]
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _))
    (R.eqv_refl _))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) (norm_exp_le2 _)) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.exp (-(R.pi * R.ofQ (ofInt (j * j + (w - 1) * (j * j)))
      * R.ofQ (invSucc 3))), R.exp (ofZ j * (cI * x)).re]
      (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1))) (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1)))
      fun v => by qrell) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.exp_mono
    (R.le_of_eqv_of_le (R.add_respects (R.eqv_refl _) (ell_re j x)) ex))) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.exp_add _ _))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.mul_le_mul_nonneg hE (R.exp_nonneg _))) ?_
  refine R.le_of_eqv (R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (gq_norm _ _))))
  exact ell_c_alg _ _

theorem ell_sgn_le (n : Int) (z : Cx) : R.Le (norm (ofZ (bsgn n) * z)) (norm z) :=
  R.le_trans (norm_mul_le_of (ofZ_nat_le (M := 1) (by rw [bsg_abs]))) (R.le_of_eqv
    (RE.eqv [norm z] (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0) fun v => by qrell))

/-! ## Dominations -/

theorem ell_hy7 : R.Le (R.ofQ (invSucc 7)) (R.ofQ (invSucc 7)) := R.le_of_eqv (R.eqv_refl _)

/-- A two-sided domination from a comparison with `e^{−π(φ(n)²+1)/8}`. -/
theorem zd_ellG {f : Int → Cx} {φ : Int → Int} {C : Nat}
    (hφ : ∀ n, (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) ≤ 16 * (φ n * φ n + 1))
    (hf : ∀ n, R.Le (norm (f n)) (R.ofQ (mq C) * norm (gq (R.ofQ (invSucc 7)) (φ n * φ n + 1)))) :
    BZD f (C * latKP 7) 0 :=
  zd_of_pt (lat_dP ell_hy7) fun n => R.le_trans (hf n) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (gq_le_pt (R.ofQ_le (invSucc_nonneg 7)) (hφ n)))

theorem ell_zi0 (n : Int) :
    (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) ≤ 16 * ((2 * n) * (2 * n) + 1) := by
  have h1 := zi_sq_le2 n
  have h2 := bsq_nn n
  rw [show (2 * n) * (2 * n) = 4 * (n * n) by iring]
  generalize (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) = X at *
  generalize n * n = Y at *
  omega

theorem ell_zi1 (n : Int) :
    (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) ≤ 16 * ((2 * n + 1) * (2 * n + 1) + 1) := by
  have h1 := zi_sq_le n
  have h2 := bsq_nn (2 * n + 1)
  generalize (((zi n : Nat) : Int) + 1) * (((zi n : Nat) : Int) + 1) = X at *
  generalize (2 * n + 1) * (2 * n + 1) = Y at *
  omega

/-- The terms of `θ₃` (`w = 1`) and `θ̃₃` (`w = 2`): `e^{−πw(2n)²/4} e^{2inx}`. -/
abbrev ell3t (w : Int) (x : Cx) (n : Int) : Cx := ellTm w (2 * n) x
/-- The terms of `θ₂` (`w = 1`) and `θ̃₂` (`w = 2`): `e^{−πw(2n+1)²/4} e^{i(2n+1)x}`. -/
abbrev ell2t (w : Int) (x : Cx) (n : Int) : Cx := ellTm w (2 * n + 1) x
/-- The terms of `iθ₁`: `(−1)ⁿ q^{(n+½)²} e^{i(2n+1)x}`. -/
abbrev ell1t (x : Cx) (n : Int) : Cx := ofZ (bsgn n) * ellTm 1 (2 * n + 1) x
/-- The terms of `θ₄`: `(−1)ⁿ q^{n²} e^{2inx}`. -/
abbrev ell4t (x : Cx) (n : Int) : Cx := ofZ (bsgn n) * ellTm 1 (2 * n) x

section Dom

variable {w : Int} (hw : 1 ≤ w) {B : Nat} {x : Cx} (hx : R.Le (norm x) (R.ofQ (mq B)))

include hw hx in
theorem ell3t_bd (n : Int) : R.Le (norm (ell3t w x n))
    (R.ofQ (mq (ellC B)) * norm (gq (R.ofQ (invSucc 7)) ((2 * n) * (2 * n) + 1))) := ellTm_bd hw hx (2 * n)

include hw hx in
theorem ell2t_bd (n : Int) : R.Le (norm (ell2t w x n))
    (R.ofQ (mq (ellC B)) * norm (gq (R.ofQ (invSucc 7)) ((2 * n + 1) * (2 * n + 1) + 1))) :=
  ellTm_bd hw hx (2 * n + 1)

include hx in
theorem ell1t_bd (n : Int) : R.Le (norm (ell1t x n))
    (R.ofQ (mq (ellC B)) * norm (gq (R.ofQ (invSucc 7)) ((2 * n + 1) * (2 * n + 1) + 1))) :=
  R.le_trans (ell_sgn_le n _) (ellTm_bd (Int.le_refl 1) hx (2 * n + 1))

include hx in
theorem ell4t_bd (n : Int) : R.Le (norm (ell4t x n))
    (R.ofQ (mq (ellC B)) * norm (gq (R.ofQ (invSucc 7)) ((2 * n) * (2 * n) + 1))) :=
  R.le_trans (ell_sgn_le n _) (ellTm_bd (Int.le_refl 1) hx (2 * n))

include hw hx in
/-- **Domination of the `θ₃`/`θ̃₃` terms** on `‖x‖ ≤ B`. -/
theorem zd_ell3 : BZD (ell3t w x) (ellC B * latKP 7) 0 :=
  zd_ellG (φ := fun n => 2 * n) ell_zi0 (ell3t_bd hw hx)

include hw hx in
/-- **Domination of the `θ₂`/`θ̃₂` terms** on `‖x‖ ≤ B`. -/
theorem zd_ell2 : BZD (ell2t w x) (ellC B * latKP 7) 0 :=
  zd_ellG (φ := fun n => 2 * n + 1) ell_zi1 (ell2t_bd hw hx)

include hx in
/-- **Domination of the `θ₁` terms** on `‖x‖ ≤ B`. -/
theorem zd_ell1 : BZD (ell1t x) (ellC B * latKP 7) 0 :=
  zd_ellG (φ := fun n => 2 * n + 1) ell_zi1 (ell1t_bd hx)

include hx in
/-- **Domination of the `θ₄` terms** on `‖x‖ ≤ B`. -/
theorem zd_ell4 : BZD (ell4t x) (ellC B * latKP 7) 0 :=
  zd_ellG (φ := fun n => 2 * n) ell_zi0 (ell4t_bd hx)

end Dom

theorem ell_w1 : (1 : Int) ≤ 1 := Int.le_refl 1
theorem ell_w2 : (1 : Int) ≤ 2 := by decide

/-! ## The theta functions -/

/-- **`θ₃(x) = Σ_n q^{n²} e^{2inx}`**, `q = e^{−π}`. -/
def ellTh3 (x : Cx) : Cx := bzs (ell3t 1 x) (zd_ell3 ell_w1 (norm_le_cxM x))
/-- **`θ₂(x) = Σ_n q^{(n+½)²} e^{i(2n+1)x}`**. -/
def ellTh2 (x : Cx) : Cx := bzs (ell2t 1 x) (zd_ell2 ell_w1 (norm_le_cxM x))
/-- **`θ₁(x) = −i Σ_n (−1)ⁿ q^{(n+½)²} e^{i(2n+1)x}`**. -/
def ellTh1 (x : Cx) : Cx := -(cI * bzs (ell1t x) (zd_ell1 (norm_le_cxM x)))
/-- **`θ₄(x) = Σ_n (−1)ⁿ q^{n²} e^{2inx}`**. -/
def ellTh4 (x : Cx) : Cx := bzs (ell4t x) (zd_ell4 (norm_le_cxM x))
/-- **`θ̃₃(x) = θ₃(x | q²) = Σ_n q^{2n²} e^{2inx}`**. -/
def ellTq3 (x : Cx) : Cx := bzs (ell3t 2 x) (zd_ell3 ell_w2 (norm_le_cxM x))
/-- **`θ̃₂(x) = θ₂(x | q²) = Σ_n q^{2(n+½)²} e^{i(2n+1)x}`**. -/
def ellTq2 (x : Cx) : Cx := bzs (ell2t 2 x) (zd_ell2 ell_w2 (norm_le_cxM x))

/-! ## Independence of the bound, and congruence in the argument -/

section Any

variable {B : Nat} {x : Cx} (hx : R.Le (norm x) (R.ofQ (mq B)))

theorem ellTh3_any : Eqv (bzs (ell3t 1 x) (zd_ell3 ell_w1 hx)) (ellTh3 x) :=
  bzs_congr _ _ fun _ => eqv_refl _
theorem ellTh2_any : Eqv (bzs (ell2t 1 x) (zd_ell2 ell_w1 hx)) (ellTh2 x) :=
  bzs_congr _ _ fun _ => eqv_refl _
theorem ellTh1_any : Eqv (-(cI * bzs (ell1t x) (zd_ell1 hx))) (ellTh1 x) :=
  neg_respects (mul_respects (eqv_refl _) (bzs_congr _ _ fun _ => eqv_refl _))
theorem ellTh4_any : Eqv (bzs (ell4t x) (zd_ell4 hx)) (ellTh4 x) :=
  bzs_congr _ _ fun _ => eqv_refl _
theorem ellTq3_any : Eqv (bzs (ell3t 2 x) (zd_ell3 ell_w2 hx)) (ellTq3 x) :=
  bzs_congr _ _ fun _ => eqv_refl _
theorem ellTq2_any : Eqv (bzs (ell2t 2 x) (zd_ell2 ell_w2 hx)) (ellTq2 x) :=
  bzs_congr _ _ fun _ => eqv_refl _

end Any

section Congr

variable {x x' : Cx} (h : Eqv x x')

include h in
theorem ellTh3_congr : Eqv (ellTh3 x) (ellTh3 x') := bzs_congr _ _ fun n => ellTm_congr _ _ h
include h in
theorem ellTh2_congr : Eqv (ellTh2 x) (ellTh2 x') := bzs_congr _ _ fun n => ellTm_congr _ _ h
include h in
theorem ellTh1_congr : Eqv (ellTh1 x) (ellTh1 x') :=
  neg_respects (mul_respects (eqv_refl _) (bzs_congr _ _ fun n => mul_respects (eqv_refl _) (ellTm_congr _ _ h)))
include h in
theorem ellTh4_congr : Eqv (ellTh4 x) (ellTh4 x') :=
  bzs_congr _ _ fun n => mul_respects (eqv_refl _) (ellTm_congr _ _ h)
include h in
theorem ellTq3_congr : Eqv (ellTq3 x) (ellTq3 x') := bzs_congr _ _ fun n => ellTm_congr _ _ h
include h in
theorem ellTq2_congr : Eqv (ellTq2 x) (ellTq2 x') := bzs_congr _ _ fun n => ellTm_congr _ _ h

end Congr

/-! ## Axiom guards -/

/-- info: 'TDLean.Constructive.Cx.ellTm_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.ellTm_bd

/-- info: 'TDLean.Constructive.Cx.zd_ell1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.zd_ell1

/-- info: 'TDLean.Constructive.Cx.ellTh1_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.ellTh1_congr

end Cx

end TDLean.Constructive
