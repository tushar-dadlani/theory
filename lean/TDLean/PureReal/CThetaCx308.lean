/-
  TDLean.PureReal.CThetaCx308 -- **H233: the theta function on complex arguments, with no axioms at all** (the parts of
  `TDLean.Constructive.CxThetaCx` the height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave273.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaQuad
import TDLean.PureReal.CTermwise
import TDLean.PureReal.CMellin
import TDLean.PureReal.CRealPow
import TDLean.PureReal.CRSRotate308
import TDLean.PureReal.CArgSeg308
import TDLean.PureReal.CMisc308
import TDLean.PureReal.CEMBound308

set_option Elab.async false
set_option maxRecDepth 20000


namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

attribute [local irreducible] E1

/-- `λₙ = π(n+1)²`. -/
abbrev lamN (n : Nat) : R := R.exp (R.Lm n)

/-- The theta terms `exp(−λₙ eᵘ)`. -/
abbrev tmC (n : Nat) (u : C) : C := cexp (-(ofR (lamN n)) * cexp u)

/-- Their derivatives `−λₙ eᵘ exp(−λₙ eᵘ)`. -/
abbrev tdC (n : Nat) (u : C) : C := (-(ofR (lamN n)) * cexp u) * tmC n u

theorem thx_re1  (n : Nat) :
    Q.Eqv (qn (2 * ((n + 1) * (n + 1)))) ((2) * ((qn (n + 1)) * (qn (n + 1)))) := by pring

theorem lamN_ge (n : Nat) : R.Le (R.ofQ (qn (2 * ((n + 1) * (n + 1))))) (lamN n) :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qn (2 * ((n + 1) * (n + 1)))))
    (e2 := .mul (.const 2) (.mul (.const (qn (n + 1))) (.const (qn (n + 1))))) fun v => thx_re1 n))
    (R.mul_le_mul_right_r R.two_le_piM (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _)))))
    (R.le_of_eqv (R.eqv_symm (R.exp_Lm n)))

theorem thx_re2  (n : Nat) :
    Q.Eqv ((4) * ((qn (n + 1)) * (qn (n + 1)))) (qn (4 * ((n + 1) * (n + 1)))) := by pring

theorem lamN_le (n : Nat) : R.Le (lamN n) (R.ofQ (qn (4 * ((n + 1) * (n + 1))))) :=
  R.le_trans (R.le_of_eqv (R.exp_Lm n)) (R.le_trans (R.mul_le_mul_right_r R.pi_le_fourM
    (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 4) (.mul (.const (qn (n + 1))) (.const (qn (n + 1)))))
      (e2 := .const (qn (4 * ((n + 1) * (n + 1))))) fun v => thx_re2 n)))

theorem lamN_nonneg (n : Nat) : R.Le (R.ofQ 0) (lamN n) := R.exp_nonneg _

theorem re_negmul (a : R) (z : C) : R.Eqv (-(ofR a) * z).re (-(a * z.re)) :=
  RE.eqvQ [a, z.re, z.im] (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.neg (.const 0)) (.var 2))))
    (e2 := .neg (.mul (.var 0) (.var 1))) (by decide +kernel)

/-- `e^{−y} y^k ≤ kᵏ` for `y ≥ 0` (`k = 1, 2, 3, 4`), via `e^{y/k} ≥ y/k`. -/
theorem exp_neg_mul_self {y : R} (hy : R.Le (R.ofQ 0) y) : R.Le (R.exp (-y) * y) (R.ofQ 1) := by
  have h := R.le_exp_self hy
  have e : R.Eqv (R.exp (-y) * R.exp y) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqvQ [y] (e1 := .add (.neg (.var 0)) (.var 0))
      (e2 := .const 0) (by decide +kernel))) R.exp_zero)
  exact R.le_trans (R.mul_le_mul_left (R.exp_nonneg _) h) (R.le_of_eqv e)

theorem exp_half_sq (y : R) : R.Eqv (R.exp y) (R.exp (R.ofQ (invSucc 1) * y) * R.exp (R.ofQ (invSucc 1) * y)) :=
  R.eqv_trans (R.exp_respects (RE.eqvQ [y] (e1 := .var 0) (e2 := .add (.mul (.const (invSucc 1)) (.var 0))
    (.mul (.const (invSucc 1)) (.var 0))) (by decide +kernel))) (R.exp_add _ _)

theorem exp_neg_inv (y : R) : R.Eqv (R.exp (-y) * R.exp y) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqvQ [y] (e1 := .add (.neg (.var 0)) (.var 0))
    (e2 := .const 0) (by decide +kernel))) R.exp_zero)

/-- `e^{−y} y² ≤ 4`. -/
theorem exp_neg_sq {y : R} (hy : R.Le (R.ofQ 0) y) : R.Le (R.exp (-y) * (y * y)) (R.ofQ 4) := by
  have hh : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * y) := R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 1)) hy
  have h1 := R.le_exp_self hh
  have h2 := rmul_le2 h1 h1 (R.exp_nonneg _) hh
  have h3 : R.Le (R.ofQ (invSucc 1) * y * (R.ofQ (invSucc 1) * y)) (R.exp y) := R.le_trans h2 (R.le_of_eqv (R.eqv_symm (exp_half_sq y)))
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [R.exp (-y), y] (e1 := .mul (.var 0) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.const 4) (.mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const (invSucc 1)) (.var 1)))))
    (by decide +kernel))) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (by unfold Q.Le; decide))
      (R.mul_le_mul_left (R.exp_nonneg _) h3)) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (exp_neg_inv y))
        (RE.eqvQ [] (e1 := .mul (.const 4) (.const 1)) (e2 := .const 4) (by decide +kernel)))))

/-- `e^{−y} y³ ≤ 27`. -/
theorem exp_neg_cube {y : R} (hy : R.Le (R.ofQ 0) y) : R.Le (R.exp (-y) * (y * y * y)) (R.ofQ 27) := by
  have hh : R.Le (R.ofQ 0) (R.ofQ (invSucc 2) * y) := R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 2)) hy
  have h1 := R.le_exp_self hh
  have h2 := rmul_le2 (rmul_le2 h1 h1 (R.exp_nonneg _) hh) h1 (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)) hh
  have e3 : R.Eqv (R.exp (R.ofQ (invSucc 2) * y) * R.exp (R.ofQ (invSucc 2) * y) * R.exp (R.ofQ (invSucc 2) * y)) (R.exp y) :=
    R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_add _ _)) (R.eqv_refl _)) (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
      (R.exp_respects (RE.eqvQ [y] (e1 := .add (.add (.mul (.const (invSucc 2)) (.var 0)) (.mul (.const (invSucc 2)) (.var 0)))
        (.mul (.const (invSucc 2)) (.var 0))) (e2 := .var 0) (by decide +kernel))))
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [R.exp (-y), y] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 1)))
    (e2 := .mul (.const 27) (.mul (.var 0) (.mul (.mul (.mul (.const (invSucc 2)) (.var 1)) (.mul (.const (invSucc 2)) (.var 1)))
      (.mul (.const (invSucc 2)) (.var 1))))) (by decide +kernel)))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (by unfold Q.Le; decide)) (R.mul_le_mul_left (R.exp_nonneg _)
      (R.le_trans h2 (R.le_of_eqv e3)))) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (exp_neg_inv y))
        (RE.eqvQ [] (e1 := .mul (.const 27) (.const 1)) (e2 := .const 27) (by decide +kernel)))))

theorem rpow2 (n : Nat) : R.Eqv (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) (R.ofQ (invSucc n) * R.ofQ (invSucc n)) :=
  R.eqv_trans (R.exp_respects (RE.eqvQ [R.lnat n] (e1 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0)))
    (e2 := .add (.neg (.var 0)) (.neg (.var 0))) (by decide +kernel)))
    (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_neg_lnat n) (R.exp_neg_lnat n)))

theorem rem_alg (E W A Hh h : C) :
    Eqv (E * W + -E + -((A * E) * h)) (E * ((W + -(ofR (R.ofQ 1) + A * (Hh + -ofR (R.ofQ 1)))) + A * (Hh + -(ofR (R.ofQ 1) + h)))) :=
  ⟨RE.eqvQ [E.re, E.im, W.re, W.im, A.re, A.im, Hh.re, Hh.im, h.re, h.im]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 0)))
      (.neg (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.var 8))
        (.neg (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.var 9))))))
    (e2 := .add (.mul (.var 0) (.add (.add (.var 2) (.neg (.add (.const 1) (.add (.mul (.var 4) (.add (.var 6) (.neg (.const 1))))
        (.neg (.mul (.var 5) (.add (.var 7) (.neg (.const 0))))))))) (.add (.mul (.var 4) (.add (.var 6) (.neg (.add (.const 1) (.var 8)))))
        (.neg (.mul (.var 5) (.add (.var 7) (.neg (.add (.const 0) (.var 9)))))))))
      (.neg (.mul (.var 1) (.add (.add (.var 3) (.neg (.add (.const 0) (.add (.mul (.var 4) (.add (.var 7) (.neg (.const 0))))
        (.mul (.var 5) (.add (.var 6) (.neg (.const 1)))))))) (.add (.mul (.var 4) (.add (.var 7) (.neg (.add (.const 0) (.var 9)))))
        (.mul (.var 5) (.add (.var 6) (.neg (.add (.const 1) (.var 8))))))))))
    (by decide +kernel),
   RE.eqvQ [E.re, E.im, W.re, W.im, A.re, A.im, Hh.re, Hh.im, h.re, h.im]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 1)))
      (.neg (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.var 9))
        (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.var 8)))))
    (e2 := .add (.mul (.var 0) (.add (.add (.var 3) (.neg (.add (.const 0) (.add (.mul (.var 4) (.add (.var 7) (.neg (.const 0))))
        (.mul (.var 5) (.add (.var 6) (.neg (.const 1)))))))) (.add (.mul (.var 4) (.add (.var 7) (.neg (.add (.const 0) (.var 9)))))
        (.mul (.var 5) (.add (.var 6) (.neg (.add (.const 1) (.var 8))))))))
      (.mul (.var 1) (.add (.add (.var 2) (.neg (.add (.const 1) (.add (.mul (.var 4) (.add (.var 6) (.neg (.const 1))))
        (.neg (.mul (.var 5) (.add (.var 7) (.neg (.const 0))))))))) (.add (.mul (.var 4) (.add (.var 6) (.neg (.add (.const 1) (.var 8)))))
        (.neg (.mul (.var 5) (.add (.var 7) (.neg (.add (.const 0) (.var 9))))))))))
    (by decide +kernel)⟩

theorem ah_alg (A Hh : C) : Eqv (A * Hh) (A + A * (Hh + -ofR (R.ofQ 1))) :=
  ⟨RE.eqvQ [A.re, A.im, Hh.re, Hh.im] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
    (e2 := .add (.var 0) (.add (.mul (.var 0) (.add (.var 2) (.neg (.const 1)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.const 0)))))))
    (by decide +kernel),
   RE.eqvQ [A.re, A.im, Hh.re, Hh.im] (e1 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
    (e2 := .add (.var 1) (.add (.mul (.var 0) (.add (.var 3) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 2) (.neg (.const 1))))))
    (by decide +kernel)⟩

section Terms
variable {D : C → Prop} {Kk X : Nat} (hk : ∀ u, D u → R.Le (R.ofQ (invSucc Kk)) (cexp u).re)
  (hX : ∀ u, D u → R.Le (n1 (cexp u)) (R.ofQ (qn X)))

/-- `y = λₙκ`. -/
abbrev yN (Kk n : Nat) : R := lamN n * R.ofQ (invSucc Kk)

theorem yN_nonneg (Kk n : Nat) : R.Le (R.ofQ 0) (yN Kk n) := R.mul_nonneg (lamN_nonneg n) (R.ofQ_le (Q.invSucc_nonneg _))

include hk in
theorem tmC_bd {u : C} (hu : D u) (n : Nat) : R.Le (n1 (tmC n u)) (R.ofQ (qn 2) * R.exp (-(yN Kk n))) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_mono (R.le_trans
    (R.le_of_eqv (re_negmul _ _)) (R.neg_le_neg (R.mul_le_mul_left (lamN_nonneg n) (hk u hu))))))

/-- `(Kk+1)·λκ = λ`. -/
theorem thx_re3 (v0 : Q) (Kk : Nat) :
    Q.Eqv (((v0) * (invSucc Kk)) * (qn (Kk + 1))) ((v0) * (1)) := by pring

theorem yN_mul (Kk n : Nat) : R.Eqv (yN Kk n * R.ofQ (qn (Kk + 1))) (lamN n) :=
  R.eqv_trans (RE.eqv [lamN n] (e1 := .mul (.mul (.var 0) (.const (invSucc Kk))) (.const (qn (Kk + 1))))
    (e2 := .mul (.var 0) (.const 1)) fun v => thx_re3 (v 0) Kk) (RE.eqv [lamN n] (e1 := .mul (.var 0) (.const 1))
      (e2 := .var 0) fun v => by show Q.Eqv (v 0 * 1) (v 0); generalize v 0 = a; pring)

/-- `2(n+1)² ≤ (Kk+1)·y`. -/
theorem sq_le_y (Kk n : Nat) : R.Le (R.ofQ (qn (2 * ((n + 1) * (n + 1))))) (yN Kk n * R.ofQ (qn (Kk + 1))) :=
  R.le_trans (lamN_ge n) (R.le_of_eqv (R.eqv_symm (yN_mul Kk n)))

theorem thx_re4  (n : Nat) :
    Q.Eqv ((qn ((n + 1) * (n + 1))) * ((invSucc n) * (invSucc n))) (1) := by pring

theorem inv_sq_eqv (n : Nat) : R.Eqv (R.ofQ (qn ((n + 1) * (n + 1))) * (R.ofQ (invSucc n) * R.ofQ (invSucc n))) (R.ofQ 1) :=
  RE.eqv [] (e1 := .mul (.const (qn ((n + 1) * (n + 1)))) (.mul (.const (invSucc n)) (.const (invSucc n))))
    (e2 := .const 1) fun v => thx_re4 n

/-- Turn `A·(n+1)² ≤ B` into `A ≤ B/(n+1)²`. -/
theorem div_sq {A B : R} (n : Nat) (h : R.Le (A * R.ofQ (qn ((n + 1) * (n + 1)))) B) :
    R.Le A (B * (R.ofQ (invSucc n) * R.ofQ (invSucc n))) := by
  have hi : R.Le (R.ofQ 0) (R.ofQ (invSucc n) * R.ofQ (invSucc n)) := R.mul_self_nonneg _
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_right_r h hi)
  refine R.eqv_trans (RE.eqvQ [A] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) (by decide +kernel)) ?_
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (inv_sq_eqv n))) (RE.eqvQ [A, R.ofQ (qn ((n + 1) * (n + 1))),
    R.ofQ (invSucc n) * R.ofQ (invSucc n)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (by decide +kernel))

include hk in
/-- **`‖t_n(u)‖ ≤ (Kk+1)/(n+1)²`.** -/
theorem tmC_dbound {u : C} (hu : D u) : DBound (fun n => tmC n u) (Kk + 1) 0 := fun n => by
  refine R.le_trans (tmC_bd hk hu n) (R.le_trans (div_sq n ?_) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 n)))))
  have h1 := exp_neg_mul_self (yN_nonneg Kk n)
  have h2 := sq_le_y Kk n
  have e : R.Eqv (R.ofQ (qn 2) * R.exp (-yN Kk n) * R.ofQ (qn ((n + 1) * (n + 1))))
      (R.exp (-yN Kk n) * R.ofQ (qn (2 * ((n + 1) * (n + 1))))) :=
    RE.eqv [R.exp (-yN Kk n)] (e1 := .mul (.mul (.const (qn 2)) (.var 0)) (.const (qn ((n + 1) * (n + 1)))))
      (e2 := .mul (.var 0) (.const (qn (2 * ((n + 1) * (n + 1)))))) fun v => by show Q.Eqv (((qn 2) * (v 0)) * (qn ((n + 1) * (n + 1)))) ((v 0) * (qn (2 * ((n + 1) * (n + 1))))); generalize v 0 = v0; pring
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_left (R.exp_nonneg _) h2) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-yN Kk n), yN Kk n] (e1 := .mul (.var 0) (.mul (.var 1) (.const (qn (Kk + 1)))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.const (qn (Kk + 1)))) fun v => by show Q.Eqv ((v 0) * ((v 1) * (qn (Kk + 1)))) (((v 0) * (v 1)) * (qn (Kk + 1))); generalize v 0 = v0; generalize v 1 = v1; pring)) ?_
  exact R.le_trans (R.mul_le_mul_right_r h1 (R.ofQ_le (Q.ofNat_nonneg _))) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const 1) (.const (qn (Kk + 1)))) (e2 := .const (qn (Kk + 1))) fun v => by show Q.Eqv ((1) * (qn (Kk + 1))) (qn (Kk + 1)); pring))

theorem norm_lam_exp (n : Nat) (u : C) : R.Eqv (n1 (-(ofR (lamN n)) * cexp u)) (lamN n * n1 (cexp u)) :=
  R.eqv_trans (n1_respects (show Eqv (-(ofR (lamN n)) * cexp u) (ofR (-lamN n) * cexp u) from
    mul_respects ⟨R.eqv_refl _, RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel)⟩ (eqv_refl _)))
    (R.eqv_trans (norm_ofR_mulE _ _) (R.mul_respects (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg' (lamN_nonneg n)))
      (R.eqv_refl _)))

include hk hX in
theorem lamexp_bd {u : C} (hu : D u) (n : Nat) : R.Le (n1 (-(ofR (lamN n)) * cexp u)) (lamN n * R.ofQ (qn X)) :=
  R.le_trans (R.le_of_eqv (norm_lam_exp n u)) (R.mul_le_mul_left (lamN_nonneg n) (hX u hu))

include hk hX in
/-- **`‖t_n′(u)‖ ≤ 4X(Kk+1)²/(n+1)²`.** -/
theorem tdC_dbound {u : C} (hu : D u) : DBound (fun n => tdC n u) (4 * X * ((Kk + 1) * (Kk + 1))) 0 := fun n => by
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (lamexp_bd hk hX hu n) (tmC_bd hk hu n)
    (R.mul_nonneg (lamN_nonneg n) (R.ofQ_le (Q.ofNat_nonneg _))) (n1_nonneg _)) ?_)
  refine R.le_trans (div_sq n ?_) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 n))))
  have h1 := exp_neg_sq (yN_nonneg Kk n)
  have h2 := sq_le_y Kk n
  have hy := yN_nonneg Kk n
  have elam := yN_mul Kk n
  -- `λX·2e^{−y}·(n+1)² ≤ X(Kk+1)·y·e^{−y}·(Kk+1)y`
  have hA : R.Le (lamN n * R.ofQ (qn X) * (R.ofQ (qn 2) * R.exp (-yN Kk n)) * R.ofQ (qn ((n + 1) * (n + 1))))
      (R.ofQ (qn X) * R.exp (-yN Kk n) * lamN n * (yN Kk n * R.ofQ (qn (Kk + 1)))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [lamN n, R.exp (-yN Kk n)]
      (e1 := .mul (.mul (.mul (.var 0) (.const (qn X))) (.mul (.const (qn 2)) (.var 1))) (.const (qn ((n + 1) * (n + 1)))))
      (e2 := .mul (.mul (.mul (.const (qn X)) (.var 1)) (.var 0)) (.const (qn (2 * ((n + 1) * (n + 1))))))
      fun v => by show Q.Eqv ((((v 0) * (qn X)) * ((qn 2) * (v 1))) * (qn ((n + 1) * (n + 1)))) ((((qn X) * (v 1)) * (v 0)) * (qn (2 * ((n + 1) * (n + 1))))); generalize v 0 = v0; generalize v 1 = v1; pring)) (R.mul_le_mul_left ?_ h2)
    exact R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)) (lamN_nonneg n)
  refine R.le_trans hA (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg (X * ((Kk + 1) * (Kk + 1))))) h1)
    (R.le_of_eqv ?_)))
  · refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm elam)) (R.eqv_refl _)) ?_
    exact RE.eqv [R.exp (-yN Kk n), yN Kk n] (e1 := .mul (.mul (.mul (.const (qn X)) (.var 0)) (.mul (.var 1) (.const (qn (Kk + 1)))))
      (.mul (.var 1) (.const (qn (Kk + 1))))) (e2 := .mul (.const (qn (X * ((Kk + 1) * (Kk + 1))))) (.mul (.var 0) (.mul (.var 1) (.var 1))))
      fun v => by show Q.Eqv ((((qn X) * (v 0)) * ((v 1) * (qn (Kk + 1)))) * ((v 1) * (qn (Kk + 1)))) ((qn (X * ((Kk + 1) * (Kk + 1)))) * ((v 0) * ((v 1) * (v 1)))); generalize v 0 = v0; generalize v 1 = v1; pring
  · exact RE.eqv [] (e1 := .mul (.const (qn (X * ((Kk + 1) * (Kk + 1))))) (.const 4)) (e2 := .const (qn (4 * X * ((Kk + 1) * (Kk + 1)))))
      fun v => by show Q.Eqv ((qn (X * ((Kk + 1) * (Kk + 1)))) * (4)) (qn (4 * X * ((Kk + 1) * (Kk + 1)))); pring

theorem one_le_E1R : R.Le (R.ofQ 1) (R.ofQ (qn E1)) :=
  R.ofQ_le (Q.le_trans (by decide : Q.Le 1 (qn 1)) (mq_le_of one_le_E1))

theorem le_of_sub_nonpos' {x c : R} (h : R.Le (x + -c) (R.ofQ 0)) : R.Le x c :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [x, c] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (by decide +kernel)))
    (R.le_trans (R.add_le_add h (R.le_refl c)) (R.le_of_eqv (RE.eqvQ [c] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (by decide +kernel))))

theorem exp_le_E1_of {x : R} (hx : R.Le x (R.ofQ 1)) : R.Le (R.exp x) (R.ofQ (qn E1)) :=
  R.le_trans (R.exp_mono hx) exp_one_le_E1

theorem sq_ge_self {x : R} (hx : R.Le (R.ofQ 1) x) : R.Le x (x * x) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [x] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) (by decide +kernel)))
    (R.mul_le_mul_left (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hx) hx)

theorem e3_le (e : Nat) : Q.Le (qn (e * e * e)) (qn (6 * e * e * e)) :=
  mq_le_of (Nat.mul_le_mul_right e (Nat.mul_le_mul_right e (Nat.le_mul_of_pos_left e (by decide : 0 < 6))))

theorem e2_le (e : Nat) (h : 0 < e) : Q.Le (qn (6 * e * e)) (qn (6 * e * e * e)) := mq_le_of (Nat.le_mul_of_pos_right _ h)

theorem thx_re5 (v0 v1 v2 : Q) (e : Nat) :
    Q.Eqv (((qn 2) * (v0)) * (((invSucc 1) * (((((v1) * (qn e)) * (v2)) * (((v1) * (qn e)) * (v2))) * (qn e))) + ((v1) * ((invSucc 1) * (((v2) * (v2)) * (qn e)))))) ((((v2) * (v2)) * ((v0) * (((qn (e * e * e)) * ((v1) * (v1))) + ((qn e) * (v1))))) + (0)) := by pring

theorem thx_re6 (v0 v1 v2 : Q) :
    Q.Eqv ((((qn 2) * (v0)) + ((qn 2) * (v0))) + (((v1) * ((qn 2) * (v0))) * (v2))) ((v0) * (((4) * (1)) + ((2) * ((v1) * (v2))))) := by pring

theorem thx_re7 (v0 v1 v2 : Q) (e : Nat) :
    Q.Eqv ((v0) * (((4) * ((((v1) * (qn e)) * (v2)) * (((v1) * (qn e)) * (v2)))) + ((2) * ((((v1) * (qn e)) * (v2)) * (((v1) * (qn e)) * (v2)))))) (((v2) * (v2)) * ((v0) * ((qn (6 * e * e)) * ((v1) * (v1))))) := by pring

theorem thx_re8 (v0 : Q) (e : Nat) :
    Q.Eqv ((qn (6 * e * e)) * (v0)) (((qn (6 * e * e)) * (v0)) + (0)) := by pring

include hk hX in
/-- **The remainder of one term**: `‖t_n(u+h) − t_n(u) − t_n′(u)h‖ ≤ ‖h‖² e^{−y}(6E₁³a² + E₁a)`, `a = λₙX`. -/
theorem tm_rem1 {u h : C} (hu : D u) (huh : D (u + h)) (hh : R.Le (n1 h) (R.ofQ 1)) (n : Nat) :
    R.Le (n1 (tmC n (u + h) + -tmC n u + -(tdC n u * h)))
      (n1 h * n1 h * (R.exp (-yN Kk n) * (R.ofQ (qn (6 * E1 * E1 * E1)) * ((lamN n * R.ofQ (qn X)) * (lamN n * R.ofQ (qn X))) +
        R.ofQ (qn E1) * (lamN n * R.ofQ (qn X))))) := by
  have hn := n1_nonneg h
  have ha0 : R.Le (R.ofQ 0) (lamN n * R.ofQ (qn X)) := R.mul_nonneg (lamN_nonneg n) (R.ofQ_le (Q.ofNat_nonneg _))
  have hey := R.exp_nonneg (-yN Kk n)
  have hE1 := one_le_E1R
  have hE10 : R.Le (R.ofQ 0) (R.ofQ (qn E1)) := R.ofQ_le (Q.ofNat_nonneg _)
  have hA := lamexp_bd hk hX hu n
  have hE := tmC_bd hk hu n
  have hE' := tmC_bd hk huh n
  -- the target constant as `‖h‖²·T`
  have hT0 : R.Le (R.ofQ 0) (R.ofQ (qn (6 * E1 * E1 * E1)) * ((lamN n * R.ofQ (qn X)) * (lamN n * R.ofQ (qn X)))) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.mul_self_nonneg _)
  refine R.le_cases (lamN n * R.ofQ (qn X) * R.ofQ (qn E1) * n1 h + -R.ofQ 1) (fun hc => ?_) (fun hc => ?_)
  · -- `‖w‖ ≤ 1`: the expansion
    have hc' : R.Le (lamN n * R.ofQ (qn X) * R.ofQ (qn E1) * n1 h) (R.ofQ 1) := le_of_sub_nonpos' hc
    have eA : Eqv (-(ofR (lamN n)) * cexp (u + h)) ((-(ofR (lamN n)) * cexp u) + (-(ofR (lamN n)) * cexp u) * (cexp h + -ofR (R.ofQ 1))) :=
      eqv_trans (mul_respects (eqv_refl _) (cexp_add u h)) (eqv_trans (bc_assoc _ _ _) (ah_alg _ _))
    have et : Eqv (tmC n (u + h)) (tmC n u * cexp ((-(ofR (lamN n)) * cexp u) * (cexp h + -ofR (R.ofQ 1)))) :=
      eqv_trans (cexp_respects eA) (cexp_add _ _)
    have er := eqv_trans (add_respects (add_respects et (eqv_refl _)) (eqv_refl _))
      (rem_alg (tmC n u) (cexp ((-(ofR (lamN n)) * cexp u) * (cexp h + -ofR (R.ofQ 1)))) (-(ofR (lamN n)) * cexp u) (cexp h) h)
    have nX2 : R.Le (n1 (cexp h + -(ofR (R.ofQ 1) + h))) (R.ofQ (invSucc 1) * (n1 h * n1 h * R.ofQ (qn E1))) :=
      R.le_trans (exp_rem1 h) (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (R.mul_le_mul_left (R.mul_self_nonneg _)
        (exp_le_E1_of hh)))
    have nH1 : R.Le (n1 (cexp h + -ofR (R.ofQ 1))) (n1 h * R.ofQ (qn E1)) :=
      R.le_trans (exp_rem0 h) (R.mul_le_mul_left hn (exp_le_E1_of hh))
    have nw : R.Le (n1 ((-(ofR (lamN n)) * cexp u) * (cexp h + -ofR (R.ofQ 1)))) (lamN n * R.ofQ (qn X) * R.ofQ (qn E1) * n1 h) :=
      R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hA nH1 ha0 (n1_nonneg _)) (R.le_of_eqv (RE.eqv
        [lamN n * R.ofQ (qn X), n1 h] (e1 := .mul (.var 0) (.mul (.var 1) (.const (qn E1))))
        (e2 := .mul (.mul (.var 0) (.const (qn E1))) (.var 1)) fun v => by
          show Q.Eqv (v 0 * (v 1 * qn E1)) (v 0 * qn E1 * v 1); generalize v 0 = a; generalize v 1 = b; generalize qn E1 = e; pring)))
    have hb0 : R.Le (R.ofQ 0) (lamN n * R.ofQ (qn X) * R.ofQ (qn E1) * n1 h) := R.le_trans (n1_nonneg _) nw
    have nX1 := R.le_trans (exp_rem1 ((-(ofR (lamN n)) * cexp u) * (cexp h + -ofR (R.ofQ 1))))
      (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1))
      (rmul_le2 (rmul_le2 nw nw hb0 (n1_nonneg _)) (exp_le_E1_of (R.le_trans nw hc')) (R.mul_nonneg hb0 hb0) (R.exp_nonneg _)))
    refine R.le_trans (R.le_of_eqv (n1_respects er)) (R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hE
      (R.le_trans (n1_add_le _ _) (R.add_le_add nX1 (R.le_trans (n1_mul_le _ _) (rmul_le2 hA nX2 ha0 (n1_nonneg _)))))
      (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hey) (n1_nonneg _)) ?_))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-yN Kk n), lamN n * R.ofQ (qn X), n1 h]
      (e1 := .mul (.mul (.const (qn 2)) (.var 0)) (.add (.mul (.const (invSucc 1)) (.mul (.mul (.mul (.mul (.var 1) (.const (qn E1))) (.var 2))
        (.mul (.mul (.var 1) (.const (qn E1))) (.var 2))) (.const (qn E1)))) (.mul (.var 1) (.mul (.const (invSucc 1))
        (.mul (.mul (.var 2) (.var 2)) (.const (qn E1)))))))
      (e2 := .add (.mul (.mul (.var 2) (.var 2)) (.mul (.var 0) (.add (.mul (.const (qn (E1 * E1 * E1))) (.mul (.var 1) (.var 1)))
        (.mul (.const (qn E1)) (.var 1))))) (.const 0)) fun v => thx_re5 (v 0) (v 1) (v 2) E1)) ?_
    refine R.le_trans (R.add_le_add (R.mul_le_mul_left (R.mul_self_nonneg _) (R.mul_le_mul_left hey (R.add_le_add
      (R.mul_le_mul_right_r (R.ofQ_le (e3_le E1)) (R.mul_self_nonneg _)) (R.le_refl _)))) (R.le_refl _)) ?_
    exact R.le_of_eqv (R.add_zero0 _)
  · -- `‖w‖` large: the crude bound
    have hx1 : R.Le (R.ofQ 1) (lamN n * R.ofQ (qn X) * R.ofQ (qn E1) * n1 h) := R.le_of_sub_nonneg hc
    have hxx := sq_ge_self hx1
    have h1xx := R.le_trans hx1 hxx
    have hah : R.Le (lamN n * R.ofQ (qn X) * n1 h) (lamN n * R.ofQ (qn X) * R.ofQ (qn E1) * n1 h) := by
      refine R.le_trans (R.le_of_eqv (RE.eqvQ [lamN n * R.ofQ (qn X), n1 h] (e1 := .mul (.var 0) (.var 1))
        (e2 := .mul (.mul (.var 0) (.const 1)) (.var 1)) (by decide +kernel))) ?_
      exact R.mul_le_mul_right_r (R.mul_le_mul_left ha0 hE1) hn
    have hdC : R.Le (n1 (tdC n u * h)) ((lamN n * R.ofQ (qn X)) * (R.ofQ (qn 2) * R.exp (-yN Kk n)) * n1 h) :=
      R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r (R.le_trans (n1_mul_le _ _) (rmul_le2 hA hE ha0 (n1_nonneg _))) hn)
    have s1 : R.Le (n1 (tmC n (u + h) + -tmC n u + -(tdC n u * h)))
        (R.ofQ (qn 2) * R.exp (-yN Kk n) + R.ofQ (qn 2) * R.exp (-yN Kk n) +
          (lamN n * R.ofQ (qn X)) * (R.ofQ (qn 2) * R.exp (-yN Kk n)) * n1 h) :=
      R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add hE' (R.le_of_eqv_of_le
        (n1_neg _) hE))) (R.le_of_eqv_of_le (n1_neg _) hdC))
    have hey0 := hey
    have s2 : R.Le (R.ofQ (qn 2) * R.exp (-yN Kk n) + R.ofQ (qn 2) * R.exp (-yN Kk n) +
          (lamN n * R.ofQ (qn X)) * (R.ofQ (qn 2) * R.exp (-yN Kk n)) * n1 h)
        (R.exp (-yN Kk n) * (R.ofQ 4 * ((lamN n * R.ofQ (qn X) * R.ofQ (qn E1) * n1 h) *
          (lamN n * R.ofQ (qn X) * R.ofQ (qn E1) * n1 h)) + R.ofQ 2 * ((lamN n * R.ofQ (qn X) * R.ofQ (qn E1) * n1 h) *
          (lamN n * R.ofQ (qn X) * R.ofQ (qn E1) * n1 h)))) := by
      have e : R.Eqv (R.ofQ (qn 2) * R.exp (-yN Kk n) + R.ofQ (qn 2) * R.exp (-yN Kk n) +
          (lamN n * R.ofQ (qn X)) * (R.ofQ (qn 2) * R.exp (-yN Kk n)) * n1 h)
          (R.exp (-yN Kk n) * (R.ofQ 4 * R.ofQ 1 + R.ofQ 2 * (lamN n * R.ofQ (qn X) * n1 h))) :=
        RE.eqv [R.exp (-yN Kk n), lamN n * R.ofQ (qn X), n1 h]
          (e1 := .add (.add (.mul (.const (qn 2)) (.var 0)) (.mul (.const (qn 2)) (.var 0))) (.mul (.mul (.var 1) (.mul (.const (qn 2)) (.var 0))) (.var 2)))
          (e2 := .mul (.var 0) (.add (.mul (.const 4) (.const 1)) (.mul (.const 2) (.mul (.var 1) (.var 2))))) fun v => thx_re6 (v 0) (v 1) (v 2)
      refine R.le_trans (R.le_of_eqv e) (R.mul_le_mul_left hey (R.add_le_add (R.mul_le_mul_left (R.ofQ_le (by unfold Q.Le; decide)) h1xx)
        (R.mul_le_mul_left (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans hah hxx))))
    refine R.le_trans s1 (R.le_trans s2 (R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-yN Kk n), lamN n * R.ofQ (qn X), n1 h]
      (e1 := .mul (.var 0) (.add (.mul (.const 4) (.mul (.mul (.mul (.var 1) (.const (qn E1))) (.var 2)) (.mul (.mul (.var 1) (.const (qn E1))) (.var 2))))
        (.mul (.const 2) (.mul (.mul (.mul (.var 1) (.const (qn E1))) (.var 2)) (.mul (.mul (.var 1) (.const (qn E1))) (.var 2))))))
      (e2 := .mul (.mul (.var 2) (.var 2)) (.mul (.var 0) (.mul (.const (qn (6 * E1 * E1))) (.mul (.var 1) (.var 1)))))
      fun v => thx_re7 (v 0) (v 1) (v 2) E1)) ?_))
    refine R.mul_le_mul_left (R.mul_self_nonneg _) (R.mul_le_mul_left hey ?_)
    have hb1 : R.Le (R.ofQ (qn (6 * E1 * E1)) * ((lamN n * R.ofQ (qn X)) * (lamN n * R.ofQ (qn X))))
        (R.ofQ (qn (6 * E1 * E1 * E1)) * ((lamN n * R.ofQ (qn X)) * (lamN n * R.ofQ (qn X)))) :=
      R.mul_le_mul_right_r (R.ofQ_le (e2_le E1 E1_pos)) (R.mul_self_nonneg _)
    exact R.le_trans hb1 (le_add_nn (R.mul_nonneg hE10 ha0))

/-- The remainder constant `K₂ = 81E₁³X²(Kk+1)³ + 2E₁X(Kk+1)²`. -/
abbrev tK2 (Kk X : Nat) : Nat := 81 * (E1 * E1 * E1) * (X * X) * ((Kk + 1) * (Kk + 1) * (Kk + 1)) + 2 * E1 * X * ((Kk + 1) * (Kk + 1))

theorem thx_re9  (n : Nat) :
    Q.Eqv (qn ((n + 1) * (n + 1))) ((invSucc 1) * (qn (2 * ((n + 1) * (n + 1))))) := by pring

theorem thx_re10 (v0 v1 : Q) (Kk X : Nat) (e : Nat) :
    Q.Eqv (((v0) * (((qn (6 * e * e * e)) * ((((v1) * (qn (Kk + 1))) * (qn X)) * (((v1) * (qn (Kk + 1))) * (qn X)))) + ((qn e) * (((v1) * (qn (Kk + 1))) * (qn X))))) * ((invSucc 1) * ((v1) * (qn (Kk + 1))))) (((qn (3 * (e * e * e) * (X * X) * ((Kk + 1) * (Kk + 1) * (Kk + 1)))) * ((v0) * (((v1) * (v1)) * (v1)))) + ((invSucc 1 * qn (e * X * ((Kk + 1) * (Kk + 1)))) * ((v0) * ((v1) * (v1))))) := by pring

theorem thx_re11  (X Kk : Nat) (e : Nat) :
    Q.Eqv (((qn (3 * (e * e * e) * (X * X) * ((Kk + 1) * (Kk + 1) * (Kk + 1)))) * (27)) + ((invSucc 1 * qn (e * X * ((Kk + 1) * (Kk + 1)))) * (4))) (qn (81 * (e * e * e) * (X * X) * ((Kk + 1) * (Kk + 1) * (Kk + 1)) + 2 * e * X * ((Kk + 1) * (Kk + 1)))) := by pring

theorem rem_coef (Kk X n : Nat) :
    R.Le (R.exp (-yN Kk n) * (R.ofQ (qn (6 * E1 * E1 * E1)) * ((lamN n * R.ofQ (qn X)) * (lamN n * R.ofQ (qn X))) +
        R.ofQ (qn E1) * (lamN n * R.ofQ (qn X))))
      (R.ofQ (qn (tK2 Kk X)) * (R.ofQ (invSucc n) * R.ofQ (invSucc n))) := by
  refine div_sq n ?_
  have hy := yN_nonneg Kk n
  have hsq : R.Le (R.ofQ (qn ((n + 1) * (n + 1)))) (R.ofQ (invSucc 1) * (yN Kk n * R.ofQ (qn (Kk + 1)))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qn ((n + 1) * (n + 1))))
      (e2 := .mul (.const (invSucc 1)) (.const (qn (2 * ((n + 1) * (n + 1)))))) fun v => thx_re9 n))
      (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (sq_le_y Kk n))
  have hT0 : R.Le (R.ofQ 0) (R.exp (-yN Kk n) * (R.ofQ (qn (6 * E1 * E1 * E1)) * ((lamN n * R.ofQ (qn X)) * (lamN n * R.ofQ (qn X))) +
        R.ofQ (qn E1) * (lamN n * R.ofQ (qn X)))) :=
    R.mul_nonneg (R.exp_nonneg _) (R.add_nn (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.mul_self_nonneg _))
      (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.mul_nonneg (lamN_nonneg n) (R.ofQ_le (Q.ofNat_nonneg _)))))
  refine R.le_trans (R.mul_le_mul_left hT0 hsq) ?_
  have el := R.eqv_symm (yN_mul Kk n)
  have e : R.Eqv (R.exp (-yN Kk n) * (R.ofQ (qn (6 * E1 * E1 * E1)) * ((lamN n * R.ofQ (qn X)) * (lamN n * R.ofQ (qn X))) +
        R.ofQ (qn E1) * (lamN n * R.ofQ (qn X))) * (R.ofQ (invSucc 1) * (yN Kk n * R.ofQ (qn (Kk + 1)))))
      (R.ofQ (qn (3 * (E1 * E1 * E1) * (X * X) * ((Kk + 1) * (Kk + 1) * (Kk + 1)))) * (R.exp (-yN Kk n) * (yN Kk n * yN Kk n * yN Kk n)) +
        R.ofQ (invSucc 1 * qn (E1 * X * ((Kk + 1) * (Kk + 1)))) * (R.exp (-yN Kk n) * (yN Kk n * yN Kk n))) := by
    refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _)
      (R.mul_respects (R.mul_respects el (R.eqv_refl _)) (R.mul_respects el (R.eqv_refl _))))
      (R.mul_respects (R.eqv_refl _) (R.mul_respects el (R.eqv_refl _))))) (R.eqv_refl _)) ?_
    exact RE.eqv [R.exp (-yN Kk n), yN Kk n] (e1 := .mul (.mul (.var 0) (.add (.mul (.const (qn (6 * E1 * E1 * E1)))
      (.mul (.mul (.mul (.var 1) (.const (qn (Kk + 1)))) (.const (qn X))) (.mul (.mul (.var 1) (.const (qn (Kk + 1)))) (.const (qn X)))))
      (.mul (.const (qn E1)) (.mul (.mul (.var 1) (.const (qn (Kk + 1)))) (.const (qn X))))))
      (.mul (.const (invSucc 1)) (.mul (.var 1) (.const (qn (Kk + 1))))))
      (e2 := .add (.mul (.const (qn (3 * (E1 * E1 * E1) * (X * X) * ((Kk + 1) * (Kk + 1) * (Kk + 1))))) (.mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 1))))
        (.mul (.const (invSucc 1 * qn (E1 * X * ((Kk + 1) * (Kk + 1))))) (.mul (.var 0) (.mul (.var 1) (.var 1)))))
      fun v => thx_re10 (v 0) (v 1) Kk X E1
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.add_le_add (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (exp_neg_cube hy))
    (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg 1) (Q.ofNat_nonneg _))) (exp_neg_sq hy))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.mul (.const (qn (3 * (E1 * E1 * E1) * (X * X) * ((Kk + 1) * (Kk + 1) * (Kk + 1))))) (.const 27))
      (.mul (.const (invSucc 1 * qn (E1 * X * ((Kk + 1) * (Kk + 1))))) (.const 4)))
    (e2 := .const (qn (tK2 Kk X))) fun v => thx_re11 X Kk E1

include hk hX in
/-- **The remainder of one term**, summable: `≤ ‖h‖² K₂ (n+1)^{−2}` for `‖h‖ ≤ 1`. -/
theorem tmC_rem (n : Nat) (u h : C) (hu : D u) (huh : D (u + h)) (hh : R.Le (n1 h) (R.ofQ (invSucc 0))) :
    R.Le (n1 (tmC n (u + h) + -tmC n u + -(tdC n u * h)))
      ((n1 h * n1 h * R.ofQ (qn (tK2 Kk X))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  have hh1 : R.Le (n1 h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (by unfold Q.Le invSucc; decide))
  refine R.le_trans (tm_rem1 hk hX hu huh hh1 n) (R.le_trans (R.mul_le_mul_left (R.mul_self_nonneg _) (rem_coef Kk X n))
    (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 n)))
  exact RE.eqv [n1 h, R.ofQ (invSucc n) * R.ofQ (invSucc n)] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (qn (tK2 Kk X))) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (qn (tK2 Kk X)))) (.var 1)) fun v => by show Q.Eqv (((v 0) * (v 0)) * ((qn (tK2 Kk X)) * (v 1))) ((((v 0) * (v 0)) * (qn (tK2 Kk X))) * (v 1)); generalize v 0 = v0; generalize v 1 = v1; pring

/-- **`ψ(eᵘ) = Σ exp(−λₙeᵘ)`.** -/
abbrev psiC (u : C) (hu : D u) : C := sF (D := D) tmC (fun u hu => tmC_dbound hk hu) u hu

/-- **`(ψ(eᵘ))′ = Σ −λₙeᵘ exp(−λₙeᵘ)`.** -/
abbrev psiC' (u : C) (hu : D u) : C := sF' (D := D) tdC (fun u hu => tdC_dbound hk hX hu) u hu

include hk hX in
theorem psiC_hasDeriv : HasDerivOnD D (psiC hk) (psiC' hk hX) (fun k => tK2 Kk X * (0 + 2) * (k + 1) + 0) :=
  series_hasDeriv tmC tdC (fun u hu => tmC_dbound hk hu) (fun u hu => tdC_dbound hk hX hu) (tmC_rem hk hX)

end Terms

end C

end TDLean.PureReal
