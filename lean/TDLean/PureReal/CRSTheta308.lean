/-
  TDLean.PureReal.CRSTheta308 -- **H249: the theta integrand on the half-strip and its decay, with no axioms at all** (the parts of
  `TDLean.Constructive.CxRSTheta` the height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave289.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRSRotate308
import TDLean.PureReal.CThetaCx308
import TDLean.PureReal.CHardyZ
import TDLean.PureReal.CXiEval

set_option Elab.async false


namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## The half-strip and the clamp -/

/-- The domain `Re e^u ≥ 1/(Kk+1)` of the complex theta series. -/
abbrev DK (Kk : Nat) (u : C) : Prop := R.Le (R.ofQ (invSucc Kk)) (cexp u).re

theorem DK_respects {Kk : Nat} {a b : C} (h : Eqv a b) (ha : DK Kk a) : DK Kk b :=
  R.le_of_le_of_eqv ha (cexp_respects h).1

/-- The clamp into the half-strip `Re ≥ 0`, `0 ≤ Im ≤ φ`. -/
def clS (φ : Q) (z : C) : C := ⟨R.rpos z.re, R.clampQ 0 φ z.im⟩

theorem clS_respects (φ : Q) {a b : C} (h : Eqv a b) : Eqv (clS φ a) (clS φ b) :=
  ⟨R.rpos_respects h.1, R.clampQ_respects 0 φ h.2⟩

/-- `cos y ≥ 1/(Kk+1)` on `[0, φ]` (the certificate supplies it for `φ < π/2`). -/
def CosLow (φ : Q) (Kk : Nat) : Prop :=
  ∀ y : R, R.Le (R.ofQ 0) y → R.Le y (R.ofQ φ) → R.Le (R.ofQ (invSucc Kk)) (R.cos y)

theorem one_mulR (x : R) : R.Eqv (R.ofQ 1 * x) x :=
  RE.eqvQ [x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel)

/-- Points of the half-strip lie in `DK`: `Re e^u = e^{Re u} cos(Im u) ≥ 1 · κ`. -/
theorem strip_DK {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) {u : C} (h0 : R.Le (R.ofQ 0) u.re)
    (h1 : R.Le (R.ofQ 0) u.im) (h2 : R.Le u.im (R.ofQ φ)) : DK Kk u := by
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (cexp_re_eqv u))
  have he : R.Le (R.ofQ 1) (R.exp u.re) := R.le_of_eqv_of_le (R.eqv_symm R.exp_zero) (R.exp_mono h0)
  have hcos := hc u.im h1 h2
  have hc0 : R.Le (R.ofQ 0) (R.cos u.im) := R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) hcos
  exact R.le_trans hcos (R.le_trans (R.le_of_eqv (R.eqv_symm (one_mulR _))) (R.mul_le_mul_right_r he hc0))

theorem clS_DK {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Le 0 φ) (z : C) : DK Kk (clS φ z) :=
  strip_DK hc (R.rpos_nonneg _) (R.clampQ_lo _ _ _) (R.clampQ_hi hφ _)

/-- **`Ψ(u) = Σₙ e^{−λₙ e^u}`** on `DK Kk`. -/
abbrev Psi (Kk : Nat) (u : C) (hu : DK Kk u) : C := psiC (D := DK Kk) (Kk := Kk) (fun _ h => h) u hu

theorem Psi_respects {Kk : Nat} {u v : C} (h : Eqv u v) (hu : DK Kk u) (hv : DK Kk v) :
    Eqv (Psi Kk u hu) (Psi Kk v hv) :=
  dLim_congr _ _ fun n => cexp_respects (mul_respects (eqv_refl _) (cexp_respects h))

/-- **The theta integrand** `e^{w·clS z} Ψ(clS z)`, a total function. -/
def Hth (w : C) (φ : Q) {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Le 0 φ) (z : C) : C :=
  cexp (w * clS φ z) * Psi Kk (clS φ z) (clS_DK hc hφ z)

theorem Hth_respects (w : C) (φ : Q) {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Le 0 φ) {a b : C}
    (h : Eqv a b) : Eqv (Hth w φ hc hφ a) (Hth w φ hc hφ b) :=
  mul_respects (cexp_respects (mul_respects (eqv_refl _) (clS_respects φ h)))
    (Psi_respects (clS_respects φ h) _ _)

/-! ## The term bound on the strip -/

/-- `2 e^{−λₙ/(Kk+1)} ≤ (Kk+1)(n+1)^{−2}` (the computation inside `tmC_dbound`). -/
theorem rst_re1 (v0 : Q) (n : Nat) :
    Q.Eqv (((qn 2) * (v0)) * (qn ((n + 1) * (n + 1)))) ((v0) * (qn (2 * ((n + 1) * (n + 1))))) := by pring

theorem rst_re2 (v0 v1 : Q) (Kk : Nat) :
    Q.Eqv ((v0) * ((v1) * (qn (Kk + 1)))) (((v0) * (v1)) * (qn (Kk + 1))) := by pring

theorem rst_re3  (Kk : Nat) :
    Q.Eqv ((1) * (qn (Kk + 1))) (qn (Kk + 1)) := by pring

theorem two_exp_yN_le (Kk n : Nat) :
    R.Le (R.ofQ (qn 2) * R.exp (-(yN Kk n))) (R.ofQ (qn (Kk + 1)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  refine R.le_trans (div_sq n ?_) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 n))))
  have h1 := exp_neg_mul_self (yN_nonneg Kk n)
  have h2 := sq_le_y Kk n
  have e : R.Eqv (R.ofQ (qn 2) * R.exp (-yN Kk n) * R.ofQ (qn ((n + 1) * (n + 1))))
      (R.exp (-yN Kk n) * R.ofQ (qn (2 * ((n + 1) * (n + 1))))) :=
    RE.eqv [R.exp (-yN Kk n)] (e1 := .mul (.mul (.const (qn 2)) (.var 0)) (.const (qn ((n + 1) * (n + 1)))))
      (e2 := .mul (.var 0) (.const (qn (2 * ((n + 1) * (n + 1)))))) fun v => rst_re1 (v 0) n
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_left (R.exp_nonneg _) h2) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-yN Kk n), yN Kk n] (e1 := .mul (.var 0) (.mul (.var 1) (.const (qn (Kk + 1)))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.const (qn (Kk + 1)))) fun v => rst_re2 (v 0) (v 1) Kk)) ?_
  exact R.le_trans (R.mul_le_mul_right_r h1 (R.ofQ_le (Q.ofNat_nonneg _))) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const 1) (.const (qn (Kk + 1)))) (e2 := .const (qn (Kk + 1))) fun v => rst_re3 Kk))

/-- The decay factor `e^{−2κ(e^x − 1)}`. -/
abbrev decF (Kk : Nat) (x : R) : R := R.exp (-(R.ofQ (invSucc Kk) * (R.ofQ (qn 2) * (R.exp x + -R.ofQ 1))))

theorem decF_nonneg (Kk : Nat) (x : R) : R.Le (R.ofQ 0) (decF Kk x) := R.exp_nonneg _

/-- `e^x ≥ 1` for `x ≥ 0`. -/
theorem exp_ge_one {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le (R.ofQ 1) (R.exp x) :=
  R.le_of_eqv_of_le (R.eqv_symm R.exp_zero) (R.exp_mono hx)

/-- **The term bound on the strip**: for `Re u ≥ x ≥ 0`, `0 ≤ Im u ≤ φ`,
  `‖tₙ(u)‖ ≤ e^{−2κ(e^x − 1)} (Kk+1)(n+1)^{−2}`. -/
theorem rst_re4 (v0 v1 : Q) (Kk : Nat) :
    Q.Eqv (((v0) * (invSucc Kk)) + ((invSucc Kk) * ((v0) * ((v1) + (-(1)))))) ((v0) * ((v1) * (invSucc Kk))) := by pring

theorem rst_re5 (v0 v1 : Q) :
    Q.Eqv ((qn 2) * ((v0) * (v1))) (((qn 2) * (v0)) * (v1)) := by pring

theorem rst_negadd (a b : R) : R.Eqv (-(a + b)) (-a + -b) :=
  RE.eqvQ [a, b] (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1))) (by decide +kernel)

theorem rst_assoc (a b c : R) : R.Eqv (a * (b * c)) ((a * b) * c) :=
  RE.eqvQ [a, b, c] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (by decide +kernel)

theorem rst_comm3 (p d k : R) : R.Eqv ((k * p) * d) ((d * k) * p) :=
  RE.eqvQ [p, d, k] (e1 := .mul (.mul (.var 2) (.var 0)) (.var 1)) (e2 := .mul (.mul (.var 1) (.var 2)) (.var 0)) (by decide +kernel)

theorem tmC_strip {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) {u : C} {x : R} (hx0 : R.Le (R.ofQ 0) x)
    (hux : R.Le x u.re) (h1 : R.Le (R.ofQ 0) u.im) (h2 : R.Le u.im (R.ofQ φ)) (n : Nat) :
    R.Le (n1 (tmC n u))
      ((decF Kk x * R.ofQ (qn (Kk + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hκ : R.Le (R.ofQ (invSucc Kk)) (R.cos u.im) := hc u.im h1 h2
  have hκ0 : R.Le (R.ofQ 0) (R.ofQ (invSucc Kk)) := R.ofQ_le (Q.invSucc_nonneg _)
  have hex : R.Le (R.exp x) (R.exp u.re) := R.exp_mono hux
  -- `Re e^u ≥ e^x κ`
  have hre : R.Le (R.exp x * R.ofQ (invSucc Kk)) (cexp u).re :=
    R.le_of_le_of_eqv (rmul_le2 hex hκ (R.exp_nonneg _) hκ0) (R.eqv_symm (cexp_re_eqv u))
  have hl2 : R.Le (R.ofQ (qn 2)) (lamN n) :=
    R.le_trans (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_mul_of_pos_right 2 (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)))))) (lamN_ge n)
  have hE1 : R.Le (R.ofQ 0) (R.exp x + -R.ofQ 1) :=
    R.le_of_le_of_eqv (R.le_of_eqv_of_le (R.eqv_symm (R.add_neg _)) (R.add_le_add (exp_ge_one hx0) (R.le_refl _)))
      (R.eqv_refl _)
  -- `λₙ Re e^u ≥ λₙ κ + 2κ(e^x − 1)`
  have hprod : R.Le (yN Kk n + R.ofQ (invSucc Kk) * (R.ofQ (qn 2) * (R.exp x + -R.ofQ 1))) (lamN n * (cexp u).re) := by
    refine R.le_trans ?_ (R.mul_le_mul_left (lamN_nonneg n) hre)
    have h3 : R.Le (R.ofQ (invSucc Kk) * (R.ofQ (qn 2) * (R.exp x + -R.ofQ 1)))
        (R.ofQ (invSucc Kk) * (lamN n * (R.exp x + -R.ofQ 1))) :=
      R.mul_le_mul_left hκ0 (R.mul_le_mul_right_r hl2 hE1)
    refine R.le_trans (R.add_le_add (R.le_refl _) h3) (R.le_of_eqv ?_)
    exact RE.eqv [lamN n, R.exp x] (e1 := .add (.mul (.var 0) (.const (invSucc Kk)))
      (.mul (.const (invSucc Kk)) (.mul (.var 0) (.add (.var 1) (.neg (.const 1))))))
      (e2 := .mul (.var 0) (.mul (.var 1) (.const (invSucc Kk)))) fun v => rst_re4 (v 0) (v 1) Kk
  -- `‖tₙ(u)‖ ≤ 2 e^{−λₙ Re e^u} ≤ 2 e^{−yN} e^{−2κ(e^x−1)}`
  have hn : R.Le (n1 (tmC n u)) (R.ofQ (qn 2) * (R.exp (-(yN Kk n)) * decF Kk x)) := by
    refine R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) ?_)
    refine R.le_trans (R.le_of_eqv (R.exp_respects (re_negmul _ _))) (R.le_trans (R.exp_mono (R.neg_le_neg hprod)) ?_)
    exact R.le_of_eqv (R.eqv_trans (R.exp_respects (rst_negadd _ _)) (R.exp_add _ _))
  have e1 : R.Eqv (R.ofQ (qn 2) * (R.exp (-(yN Kk n)) * decF Kk x)) ((R.ofQ (qn 2) * R.exp (-(yN Kk n))) * decF Kk x) :=
    rst_assoc _ _ _
  have e2 : R.Eqv ((R.ofQ (qn (Kk + 1)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) * decF Kk x)
      ((decF Kk x * R.ofQ (qn (Kk + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    rst_comm3 _ _ _
  exact R.le_trans hn (R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_right_r (two_exp_yN_le Kk n) (decF_nonneg Kk x))
    (R.le_of_eqv e2)))

/-- **`‖Ψ(u)‖ ≤ 2(Kk+1) e^{−2κ(e^x − 1)}`** on the strip with `Re u ≥ x ≥ 0`. -/
theorem Psi_strip {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) {u : C} (hu : DK Kk u) {x : R}
    (hx0 : R.Le (R.ofQ 0) x) (hux : R.Le x u.re) (h1 : R.Le (R.ofQ 0) u.im) (h2 : R.Le u.im (R.ofQ φ)) :
    R.Le (n1 (Psi Kk u hu)) ((decF Kk x * R.ofQ (qn (Kk + 1))) * R.ofQ (qn (0 + 2))) :=
  dLim_norm_real _ (R.mul_nonneg (decF_nonneg Kk x) (R.ofQ_le (Q.ofNat_nonneg _))) fun n => tmC_strip hc hx0 hux h1 h2 n

/-! ## The exponential factor -/

/-- `Re(w u) ≤ S Re u + S φ` on the strip for `‖w‖ ≤ S`. -/
theorem re_wu_le {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) {u : C} {φ : Q}
    (h0 : R.Le (R.ofQ 0) u.re) (h1 : R.Le (R.ofQ 0) u.im) (h2 : R.Le u.im (R.ofQ φ)) :
    R.Le (w * u).re (R.ofQ (qn S) * u.re + R.ofQ (qn S) * R.ofQ φ) := by
  show R.Le (w.re * u.re + -(w.im * u.im)) _
  have hre : R.Le (w.re * u.re) (R.ofQ (qn S) * u.re) := R.mul_le_mul_right_r (re_le_S hS) h0
  have him1 : R.Le (-w.im) (R.ofQ (qn S)) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (R.le_trans (abs_im_le w) hS)
  have him : R.Le (-(w.im * u.im)) (R.ofQ (qn S) * R.ofQ φ) :=
    R.le_trans (R.le_of_eqv (RE.eqvQ [w.im, u.im] (e1 := .neg (.mul (.var 0) (.var 1))) (e2 := .mul (.neg (.var 0)) (.var 1))
      (by decide +kernel))) (rmul_le2 him1 h2 (R.ofQ_le (Q.ofNat_nonneg _)) h1)
  exact R.add_le_add hre him

/-- `e^x − 1 ≥ x + x²/4` for `x ≥ 0`, from `e^x = (e^{x/2})²` and `e^{x/2} ≥ 1 + x/2`. -/
theorem exp_sub_one_ge {x : R} (hx : R.Le (R.ofQ 0) x) :
    R.Le (x + R.ofQ (invSucc 3) * (x * x)) (R.exp x + -R.ofQ 1) := by
  have hh : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * x) := R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg _)) hx
  have h1 := R.one_add_le_exp hh
  have h10 : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc 1) * x) :=
    R.le_trans (R.ofQ_le (by decide : Q.Le 0 1)) (R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _)))
      (R.add_le_add (R.le_refl _) hh))
  have hsq : R.Le ((R.ofQ 1 + R.ofQ (invSucc 1) * x) * (R.ofQ 1 + R.ofQ (invSucc 1) * x))
      (R.exp (R.ofQ (invSucc 1) * x) * R.exp (R.ofQ (invSucc 1) * x)) :=
    rmul_le2 h1 h1 (R.le_trans h10 h1) h10
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [x] (e1 := .add (.var 0) (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 0))))
    (e2 := .add (.mul (.add (.const 1) (.mul (.const (invSucc 1)) (.var 0))) (.add (.const 1) (.mul (.const (invSucc 1)) (.var 0))))
      (.neg (.const 1))) (by decide +kernel))) ?_
  exact R.add_le_add (R.le_of_le_of_eqv hsq (R.eqv_symm (exp_half_sq x))) (R.le_refl _)

/-- **The quadratic bound** `(S+1)x − κ x²/2 ≤ (S+1)²(Kk+1)`, `κ = 1/(Kk+1)`, for every real `x`. -/
theorem rst_re6 (v0 : Q) (S Kk : Nat) :
    Q.Eqv ((((qn (S + 1)) * (v0)) + (-((invSucc Kk) * ((invSucc 1) * ((v0) * (v0)))))) + (((invSucc Kk) * ((invSucc 1) * (((v0) + (-(qn ((S + 1) * (Kk + 1))))) * ((v0) + (-(qn ((S + 1) * (Kk + 1)))))))) + (invSucc 1 * qn ((S + 1) * (S + 1) * (Kk + 1))))) (qn ((S + 1) * (S + 1) * (Kk + 1))) := by pring

theorem rs_quad (S Kk : Nat) (x : R) :
    R.Le (R.ofQ (qn (S + 1)) * x + -(R.ofQ (invSucc Kk) * (R.ofQ (invSucc 1) * (x * x))))
      (R.ofQ (qn ((S + 1) * (S + 1) * (Kk + 1)))) := by
  have h := R.mul_self_nonneg (x + -R.ofQ (qn ((S + 1) * (Kk + 1))))
  -- `(S+1)²(Kk+1) − [(S+1)x − κx²/2] = κ/2 · (x − (S+1)(Kk+1))² + (S+1)²(Kk+1)/2 ≥ 0`
  have hA : R.Le (R.ofQ 0) (R.ofQ (invSucc Kk) * (R.ofQ (invSucc 1) * ((x + -R.ofQ (qn ((S + 1) * (Kk + 1)))) *
      (x + -R.ofQ (qn ((S + 1) * (Kk + 1))))))) :=
    R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg _)) (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg _)) h)
  have hB : R.Le (R.ofQ 0) (R.ofQ (invSucc 1 * qn ((S + 1) * (S + 1) * (Kk + 1)))) :=
    R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.ofNat_nonneg _))
  have hr : R.Le (R.ofQ 0) (R.ofQ (invSucc Kk) * (R.ofQ (invSucc 1) * ((x + -R.ofQ (qn ((S + 1) * (Kk + 1)))) *
      (x + -R.ofQ (qn ((S + 1) * (Kk + 1)))))) + R.ofQ (invSucc 1 * qn ((S + 1) * (S + 1) * (Kk + 1)))) :=
    R.le_trans hA (R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.add_le_add (R.le_refl _) hB))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.le_trans (R.add_le_add (R.le_refl _) hr) (R.le_of_eqv ?_))
  exact RE.eqv [x] (e1 := .add (.add (.mul (.const (qn (S + 1))) (.var 0))
      (.neg (.mul (.const (invSucc Kk)) (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 0))))))
      (.add (.mul (.const (invSucc Kk)) (.mul (.const (invSucc 1)) (.mul
      (.add (.var 0) (.neg (.const (qn ((S + 1) * (Kk + 1)))))) (.add (.var 0) (.neg (.const (qn ((S + 1) * (Kk + 1)))))))))
      (.const (invSucc 1 * qn ((S + 1) * (S + 1) * (Kk + 1))))))
    (e2 := .const (qn ((S + 1) * (S + 1) * (Kk + 1)))) fun v => rst_re6 (v 0) S Kk

/-- **`e^{Sx} e^{−2κ(e^x − 1)} ≤ e^{A} e^{−x}`**, `A = (S+1)²(Kk+1)`, for `x ≥ 0`. -/
theorem rst_re7 (v0 : Q) (S Kk : Nat) :
    Q.Eqv (((qn S) * (v0)) + (-((invSucc Kk) * ((qn 2) * ((v0) + ((invSucc 3) * ((v0) * (v0)))))))) (((((qn (S + 1)) * (v0)) + (-((invSucc Kk) * ((invSucc 1) * ((v0) * (v0)))))) + (-(v0))) + (-((invSucc Kk) * ((qn 2) * (v0))))) := by pring

theorem rst_re8 (v0 : Q) (S Kk : Nat) :
    Q.Eqv (((qn ((S + 1) * (S + 1) * (Kk + 1))) + (-(v0))) + (-(0))) ((qn ((S + 1) * (S + 1) * (Kk + 1))) + (-(v0))) := by pring


theorem rst_qmul (S B : Nat) : Q.Eqv (qn S * qn B) (qn (S * B)) := by pring

theorem rst_qn0 (n : Nat) : Q.Eqv (qn n) (invSucc 0 * qn n) := by pring

/-- `e^B ≤ eB B`. -/
theorem exp_le_eB (B : Nat) : R.Le (R.exp (R.ofQ (qn B))) (R.ofQ (qn (eB B))) :=
  R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)
theorem exp_absorb {S Kk : Nat} {x : R} (hx : R.Le (R.ofQ 0) x) :
    R.Le (R.exp (R.ofQ (qn S) * x) * decF Kk x)
      (R.ofQ (qn (eB ((S + 1) * (S + 1) * (Kk + 1)))) * R.exp (-x)) := by
  have hq := rs_quad S Kk x
  have he := exp_sub_one_ge hx
  have hκ0 : R.Le (R.ofQ 0) (R.ofQ (invSucc Kk)) := R.ofQ_le (Q.invSucc_nonneg _)
  -- `Sx − 2κ(e^x − 1) ≤ Sx − 2κ(x + x²/4) ≤ (S+1)x − κx²/2 − x ≤ A − x`
  have h1 : R.Le (R.ofQ (qn S) * x + -(R.ofQ (invSucc Kk) * (R.ofQ (qn 2) * (R.exp x + -R.ofQ 1))))
      (R.ofQ (qn ((S + 1) * (S + 1) * (Kk + 1))) + -x) := by
    have h2 : R.Le (R.ofQ (invSucc Kk) * (R.ofQ (qn 2) * (x + R.ofQ (invSucc 3) * (x * x))))
        (R.ofQ (invSucc Kk) * (R.ofQ (qn 2) * (R.exp x + -R.ofQ 1))) :=
      R.mul_le_mul_left hκ0 (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) he)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h2)) ?_
    have hx2 : R.Le (R.ofQ 0) (R.ofQ (invSucc Kk) * (R.ofQ (qn 2) * x)) :=
      R.mul_nonneg hκ0 (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hx)
    -- `Sx − 2κx − κx²/2 ≤ (S+1)x − κx²/2 − x`, and `quad_bound`
    refine R.le_trans (R.le_of_eqv (RE.eqv [x, R.exp x] (e1 := .add (.mul (.const (qn S)) (.var 0))
      (.neg (.mul (.const (invSucc Kk)) (.mul (.const (qn 2)) (.add (.var 0) (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 0))))))))
      (e2 := .add (.add (.add (.mul (.const (qn (S + 1))) (.var 0)) (.neg (.mul (.const (invSucc Kk)) (.mul (.const (invSucc 1))
        (.mul (.var 0) (.var 0)))))) (.neg (.var 0))) (.neg (.mul (.const (invSucc Kk)) (.mul (.const (qn 2)) (.var 0)))))
      fun v => rst_re7 (v 0) S Kk)) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add hq (R.le_refl _)) (R.neg_le_neg hx2)) (R.le_of_eqv ?_)
    exact RE.eqv [x] (e1 := .add (.add (.const (qn ((S + 1) * (S + 1) * (Kk + 1)))) (.neg (.var 0))) (.neg (.const 0)))
      (e2 := .add (.const (qn ((S + 1) * (S + 1) * (Kk + 1)))) (.neg (.var 0))) fun v => rst_re8 (v 0) S Kk
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.le_trans (R.exp_mono h1) ?_)
  refine R.le_trans (R.le_of_eqv (R.exp_add _ _)) (R.mul_le_mul_right_r (exp_le_eB _) (R.exp_nonneg _))

/-! ## The decay of the theta integrand -/

/-- The decay constant. -/
abbrev KsTh (S Kk Bb : Nat) : Nat := 24 * (Kk + 1) * eB (S * Bb) * eB ((S + 1) * (S + 1) * (Kk + 1))

theorem exp_neg_n_le (n : Nat) :
    R.Le (R.exp (-R.ofQ (qn n))) (R.ofQ (qn 6) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
  R.le_trans (R.le_of_eqv (R.exp_respects (R.neg_respects (R.ofQ_eqv (rst_qn0 n))))) (R.le_trans (exp_neg_lin_le 0 n)
    (R.le_refl _))

/-- **The theta integrand decays on the half-strip**: `‖H(z)‖ ≤ KsTh (n+1)^{−2}` for `Re z ≥ n`. -/
theorem rst_re9 (v0 v1 : Q) (Kk E : Nat) :
    Q.Eqv (((qn 2) * ((v0) * (qn E))) * (((v1) * (qn (Kk + 1))) * (qn (0 + 2)))) ((qn (2 * E * ((Kk + 1) * (0 + 2)))) * ((v0) * (v1))) := by pring

theorem rst_re10 (v0 : Q) (Kk E E' : Nat) :
    Q.Eqv ((qn (2 * E * ((Kk + 1) * (0 + 2)))) * ((qn E') * ((qn 6) * (v0)))) ((qn (24 * (Kk + 1) * E * E')) * (v0)) := by pring

theorem rst_fin (Kk E E' : Nat) (r : R) :
    R.Eqv (R.ofQ (qn (2 * E * ((Kk + 1) * (0 + 2)))) * (R.ofQ (qn E') * (R.ofQ (qn 6) * r)))
      (R.ofQ (qn (24 * (Kk + 1) * E * E')) * r) :=
  RE.eqv [r] (e1 := .mul (.const (qn (2 * E * ((Kk + 1) * (0 + 2))))) (.mul (.const (qn E')) (.mul (.const (qn 6)) (.var 0))))
    (e2 := .mul (.const (qn (24 * (Kk + 1) * E * E'))) (.var 0)) fun v => rst_re10 (v 0) Kk E E'

theorem Hth_decay {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) {φ : Q} {Kk : Nat} (hc : CosLow φ Kk)
    (hφ : Q.Le 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb)) :
    ∀ n (z : C), R.Le (R.ofQ (qn n)) z.re → R.Le (R.ofQ 0) z.im → R.Le z.im (R.ofQ φ) →
      R.Le (n1 (Hth w φ hc hφ z)) (R.ofQ (qn (KsTh S Kk Bb)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  intro n z hn _ _
  let u := clS φ z
  have hu0 : R.Le (R.ofQ 0) u.re := R.rpos_nonneg _
  have hu1 : R.Le (R.ofQ 0) u.im := R.clampQ_lo _ _ _
  have hu2 : R.Le u.im (R.ofQ φ) := R.clampQ_hi hφ _
  have hnu : R.Le (R.ofQ (qn n)) u.re := R.le_trans hn (R.le_rpos _)
  have hS0 : R.Le (R.ofQ 0) (R.ofQ (qn S)) := R.ofQ_le (Q.ofNat_nonneg _)
  -- the exponential factor: `‖e^{wu}‖ ≤ 2 e^{S Re u} e^{Sφ} ≤ 2 e^{S Re u} eB(S Bb)`
  have hE : R.Le (n1 (cexp (w * u))) (R.ofQ (qn 2) * (R.exp (R.ofQ (qn S) * u.re) * R.ofQ (qn (eB (S * Bb))))) := by
    refine R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) ?_)
    refine R.le_trans (R.exp_mono (re_wu_le hS hu0 hu1 hu2)) (R.le_trans (R.le_of_eqv (R.exp_add _ _)) ?_)
    refine R.mul_le_mul_left (R.exp_nonneg _) (R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_left hS0 (R.ofQ_le hbB))
      (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))) ?_)
    exact R.le_of_eqv_of_le (R.exp_respects (R.ofQ_eqv (rst_qmul S Bb)))
      (exp_le_eB (S * Bb))
  have hP := Psi_strip hc (clS_DK hc hφ z) hu0 (R.le_refl _) hu1 hu2
  have hA := exp_absorb (S := S) (Kk := Kk) hu0
  have hEn : R.Le (R.exp (-u.re)) (R.exp (-R.ofQ (qn n))) := R.exp_mono (R.neg_le_neg hnu)
  have hE0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (qn S) * u.re) * R.ofQ (qn (eB (S * Bb)))) :=
    R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (Q.ofNat_nonneg _))
  have hP0 : R.Le (R.ofQ 0) ((decF Kk u.re * R.ofQ (qn (Kk + 1))) * R.ofQ (qn (0 + 2))) :=
    R.mul_nonneg (R.mul_nonneg (decF_nonneg _ _) (R.ofQ_le (Q.ofNat_nonneg _))) (R.ofQ_le (Q.ofNat_nonneg _))
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hE hP (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hE0) (n1_nonneg _)) ?_)
  -- regroup: `2 eB(S Bb) (Kk+1) 2 · [e^{S Re u} decF] ≤ … · eB(A) e^{−Re u}`
  have hC0 : R.Le (R.ofQ 0) (R.ofQ (qn (2 * eB (S * Bb) * ((Kk + 1) * (0 + 2))))) := R.ofQ_le (Q.ofNat_nonneg _)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (qn S) * u.re), decF Kk u.re]
    (e1 := .mul (.mul (.const (qn 2)) (.mul (.var 0) (.const (qn (eB (S * Bb)))))) (.mul (.mul (.var 1) (.const (qn (Kk + 1)))) (.const (qn (0 + 2)))))
    (e2 := .mul (.const (qn (2 * eB (S * Bb) * ((Kk + 1) * (0 + 2))))) (.mul (.var 0) (.var 1))) fun v => rst_re9 (v 0) (v 1) Kk (eB (S * Bb)))) ?_
  refine R.le_trans (R.mul_le_mul_left hC0 (R.le_trans hA (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg (eB ((S + 1) * (S + 1) * (Kk + 1)))))
    (R.le_trans hEn (exp_neg_n_le n))))) (R.le_of_eqv ?_)
  exact rst_fin Kk (eB (S * Bb)) (eB ((S + 1) * (S + 1) * (Kk + 1))) _

end C

end TDLean.PureReal
