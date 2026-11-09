/-
  TDLean.PureReal.CCountLog308 -- **H230: `Re ζ ≥ 1/4` on `Re s ≥ 2` and an explicit lower bound for `|ξ|` on the strip,
  with no axioms at all** (the parts of `TDLean.Constructive.CxCountLog` and `CxLowPt` the height-308 chain uses).

  * `|Re (n+1)^{−s}| ≤ (n+1)^{−2}` for `Re s ≥ 2` (`C.npow_re_abs_le`, `C.rpow_two_le`); the thirty-three first terms
    sum to less than `5/8` (`C.qsq33_le`, a rational check) and the rest of the Dirichlet series is at most `1/8`, so
    **`Re ζ_C(s) ≥ 1/4`** (`C.zeta_re_ge2`).
  * `n1 (ab) ≥ ½ αβ` from rational lower bounds `α ≤ n1 a`, `β ≤ n1 b` (`C.n1_mul_geQ`, through `|ab|² = |a|²|b|²` and
    `n1² ≤ 2|·|²`; the constructive square root step is replaced by `C.R.ge_of_sq_ge_q`), so **`|ξ(w)|` is bounded below**
    by the product of the lower bounds of its factors (`C.xi_low`, the constant `C.xiLowC` kept in product form).

  Guards: `TDLean/Audit/PureRealWave270.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaConj308
import TDLean.PureReal.CGamAll308
import TDLean.PureReal.CPolyApprox308
import TDLean.PureReal.CPoly
import TDLean.PureReal.CLogC
import TDLean.PureReal.CFejerPrep

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## `ζ` on `Re s ≥ 2` -/

/-- `|Re (n+1)^{−s}| ≤ (n+1)^{−Re s}`. -/
theorem npow_re_abs_le (s : C) (n : Nat) : R.Le (R.abs (npowN s n).re) (R.rpowNeg s.re n) := by
  have ea : R.Eqv (-(s * ofR (R.lnat n))).re (-(s.re * R.lnat n)) :=
    RE.eqv [s.re, s.im, R.lnat n] (e1 := .neg (.add (.mul (.var 0) (.var 2))
      (.neg (.mul (.var 1) (.const 0))))) (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by
        show Q.Eqv (-(v 0 * v 2 + -(v 1 * 0))) (-(v 0 * v 2)); generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  have he := R.exp_respects ea
  have hc : Eqv (npowN s n) (ofR (R.exp (-(s * ofR (R.lnat n))).re) * rot (-(s * ofR (R.lnat n))).im) := eqv_refl _
  have hre : R.Eqv (ofR (R.exp (-(s * ofR (R.lnat n))).re) * rot (-(s * ofR (R.lnat n))).im).re
      (R.exp (-(s * ofR (R.lnat n))).re * R.cos (-(s * ofR (R.lnat n))).im) :=
    RE.eqv [R.exp (-(s * ofR (R.lnat n))).re, R.cos (-(s * ofR (R.lnat n))).im, R.sin (-(s * ofR (R.lnat n))).im]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.var 0) (.var 1)) fun v => by
        show Q.Eqv (v 0 * v 1 + -(0 * v 2)) (v 0 * v 1); generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans hc.1 hre)) ?_
  exact R.le_trans (R.abs_mul_le_self (R.exp_nonneg _) (R.abs_cos_le_one _)) (R.le_of_eqv he)

/-- The rational `1/(n+1)²`. -/
abbrev qisq (n : Nat) : Q := invSucc n * invSucc n

theorem qsq_one (n : Nat) : Q.Eqv (qn ((n + 1) ^ 2) * qisq n) 1 := by
  have e : qn ((n + 1) ^ 2) = qn ((1 * (n + 1)) * (n + 1)) := rfl
  rw [e]
  refine Q.eqv_trans' (Q.mul_respects (Q.eqv_symm' (Q.qn_mul _ _)) (Q.eqv_refl' _)) ?_
  refine Q.eqv_trans' (Q.mul_respects (Q.mul_respects (Q.eqv_symm' (Q.qn_mul _ _)) (Q.eqv_refl' _)) (Q.eqv_refl' _)) ?_
  have h := qinv_qn n
  have h1 : Q.Eqv (qn 1) 1 := by decide
  show Q.Eqv (qn 1 * qn (n + 1) * qn (n + 1) * (invSucc n * invSucc n)) 1
  generalize qn (n + 1) = a at h ⊢; generalize invSucc n = i at h ⊢
  refine Q.eqv_trans' (show Q.Eqv (qn 1 * a * a * (i * i)) (qn 1 * ((i * a) * (i * a))) by generalize qn 1 = o; pring) ?_
  exact Q.eqv_trans' (Q.mul_respects h1 (Q.mul_respects h h)) (by decide)

theorem expneg_of {x : R} {n : Nat} (e1 : R.Eqv (R.exp x) (R.ofQ (qn ((n + 1) ^ 2)))) :
    R.Eqv (R.exp (-x)) (R.ofQ (qisq n)) := by
  have e2 := R.exp_mul_exp_neg x
  refine R.eqv_trans (RE.eqv [R.exp (-x)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
    show Q.Eqv (v 0) (v 0 * 1); generalize v 0 = a; pring) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm' (qsq_one n)))
    (R.eqv_symm (R.ofQ_mulE _ _)))) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm e1) (R.eqv_refl _))) ?_
  refine R.eqv_trans (RE.eqv [R.exp (-x), R.exp x, R.ofQ (qisq n)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun v => by
      show Q.Eqv (v 0 * (v 1 * v 2)) (v 1 * v 0 * v 2); generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring) ?_
  exact R.eqv_trans (R.mul_respects e2 (R.eqv_refl (R.ofQ (qisq n)))) (R.one_mulR (R.ofQ (qisq n)))

/-- `(n+1)^{−σ} ≤ 1/(n+1)²` for `σ ≥ 2`. -/
theorem rpow_two_le {σ : R} (h : R.Le (R.ofQ (qn 2)) σ) (n : Nat) : R.Le (R.rpowNeg σ n) (R.ofQ (qisq n)) :=
  R.le_trans (R.rpow_anti h n) (R.le_of_eqv (expneg_of (x := R.ofQ (qn 2) * R.lnat n) (R.exp_mul_lnat n 2)))

/-- `Σ_{n=1}^{N} 1/(n+1)²` as a rational. -/
def qsq : Nat → Q
  | 0 => 0
  | N + 1 => qsq N + qisq (N + 1)

theorem zsum_re_ge {s : C} (h2 : R.Le (R.ofQ (qn 2)) s.re) :
    ∀ N, R.Le (-R.ofQ (qsq N)) (zsum s N + -npowN s 0).re
  | 0 => R.le_of_eqv (RE.eqv [(npowN s 0).re] (e1 := .neg (.const 0))
      (e2 := .add (.var 0) (.neg (.var 0))) fun v => by show Q.Eqv (-0) (v 0 + -v 0); generalize v 0 = a; pring)
  | N + 1 => by
    have ih := zsum_re_ge h2 N
    have hb := R.le_trans (npow_re_abs_le s (N + 1)) (rpow_two_le h2 (N + 1))
    have e : R.Eqv (zsum s (N + 1) + -npowN s 0).re ((zsum s N + -npowN s 0).re + (npowN s (N + 1)).re) :=
      RE.eqv [(zsum s N).re, (npowN s (N + 1)).re, (npowN s 0).re]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
        (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun v => by
          show Q.Eqv (v 0 + v 1 + -v 2) (v 0 + -v 2 + v 1); generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
    have h3 : R.Le (-R.ofQ (qisq (N + 1))) (npowN s (N + 1)).re :=
      R.le_trans (R.neg_le_neg hb) (R.neg_abs_le_self' _)
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm e)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (qsq N + qisq (N + 1))))
        (e2 := .add (.neg (.const (qsq N))) (.neg (.const (qisq (N + 1))))) fun _ => by
          show Q.Eqv (-(qsq N + qisq (N + 1))) (-qsq N + -qisq (N + 1)); generalize qsq N = a; generalize qisq (N + 1) = b; pring)) ?_
    exact R.add_le_add ih h3

theorem qsq33_le : Q.Le (qsq 33) (invSucc 7 * qn 5) := by decide

/-- **`Re ζ_C(s) ≥ 1/4` for `Re s ≥ 2`.** -/
theorem zeta_re_ge2 {j S k : Nat} {s : C} (hs : CDom j S k s) (h2 : R.Le (R.ofQ (qn 2)) s.re) :
    R.Le (R.ofQ (invSucc 3)) (zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩).re := by
  have hs0 : ZHalf 0 s := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 0)))
    (e2 := .const (qn 2)) fun _ => by show Q.Eqv (1 + invSucc 0) (qn 2); decide)) h2
  have hz := zeta_eqv_zetaC hs0 hs.1.1 hs.1.2 ⟨k, hs.2⟩
  have hsp := zeta_spec hs0 15 33 (Nat.le_refl _)
  have hre := zsum_re_ge h2 33
  have h1 : R.Le (-R.ofQ (invSucc 15 + invSucc 15)) (zeta 0 s hs0 + -zsum s 33).re :=
    R.le_trans (R.neg_le_neg (R.le_trans (abs_re_le _) (R.le_of_eqv_of_le (n1_sub_comm _ _) hsp)))
      (R.neg_abs_le_self' _)
  have h3 : R.Eqv (npowN s 0).re (R.ofQ 1) := (npowN_zero s).1
  have e : R.Eqv (zeta 0 s hs0).re
      (((zeta 0 s hs0 + -zsum s 33).re + (zsum s 33 + -npowN s 0).re) + (npowN s 0).re) :=
    RE.eqv [(zeta 0 s hs0).re, (zsum s 33).re, (npowN s 0).re] (e1 := .var 0)
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (.var 2))
      fun v => by show Q.Eqv (v 0) (v 0 + -v 1 + (v 1 + -v 2) + v 2); generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  refine R.le_of_le_of_eqv ?_ hz.1
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm e)
  refine R.le_trans ?_ (R.add_le_add (R.add_le_add h1 hre) (R.le_of_eqv (R.eqv_symm h3)))
  refine R.le_trans (R.ofQ_le (q := -(invSucc 15 + invSucc 15) + -(invSucc 7 * qn 5) + 1) (by decide)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(invSucc 15 + invSucc 15) + -(invSucc 7 * qn 5) + 1))
    (e2 := .add (.add (.neg (.const (invSucc 15 + invSucc 15))) (.neg (.const (invSucc 7 * qn 5)))) (.const 1))
    fun _ => Q.eqv_refl' _)) ?_
  exact R.add_le_add (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le qsq33_le))) (R.le_refl _)

/-! ## Lower bounds of products -/

/-- **`q² ≤ y² ⇒ q ≤ y`** for rational `q > 0` and `y ≥ 0`. -/
theorem R.ge_of_sq_ge_q {y : R} {q : Q} (hq : Z.Lt 0 q.num) (hy : R.Le (R.ofQ 0) y)
    (h : R.Le (R.ofQ q * R.ofQ q) (y * y)) : R.Le (R.ofQ q) y :=
  R.le_of_le_imp fun hyq => by
    have h1 : R.Le (R.ofQ q * R.ofQ q) (R.ofQ q * y) :=
      R.le_trans h (R.le_trans (R.mul_le_mul_left hy hyq) (R.le_of_eqv (R.mul_comm _ _)))
    have h2 := R.mul_le_mul_left (R.ofQ_le (qinv_nonneg hq)) h1
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const q) (e2 := .mul (.const (Q.inv q hq)) (.mul (.const q) (.const q)))
      fun _ => qinv_cancel hq q) (R.le_of_le_of_eqv h2 (RE.eqv [y] (e1 := .mul (.const (Q.inv q hq)) (.mul (.const q) (.var 0)))
        (e2 := .var 0) fun v => Q.eqv_symm' (qinv_cancel hq (v 0))))

/-- `α ≤ n1 z` gives `α²/2 ≤ |z|²`. -/
theorem nsq_ge_of {z : C} {α : Q} (h0 : Q.Le 0 α) (h : R.Le (R.ofQ α) (n1 z)) :
    R.Le (R.ofQ (invSucc 1 * (α * α))) (normSq z) := by
  have hsq : R.Le (R.ofQ α * R.ofQ α) (n1 z * n1 z) := R.sq_le (R.ofQ_le h0) h
  have h2 := R.le_trans hsq (norm_sq_le_two z)
  have h3 := R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) h2
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const (invSucc 1 * (α * α))) (e2 := .mul (.const (invSucc 1)) (.mul (.const α) (.const α)))
      fun _ => Q.eqv_refl' _
  · exact RE.eqv [normSq z] (e1 := .mul (.const (invSucc 1)) (.mul (.const (qn 2)) (.var 0))) (e2 := .var 0) fun v => by
      show Q.Eqv (invSucc 1 * (qn 2 * v 0)) (v 0); generalize v 0 = a; pring

/-- **`n1 (ab) ≥ ½ αβ`** from rational lower bounds. -/
theorem n1_mul_geQ {a b : C} {α β : Q} (hα : Q.Le 0 α) (hβ : Q.Le 0 β) (hq : Z.Lt 0 (invSucc 1 * (α * β)).num)
    (ha : R.Le (R.ofQ α) (n1 a)) (hb : R.Le (R.ofQ β) (n1 b)) : R.Le (R.ofQ (invSucc 1 * (α * β))) (n1 (a * b)) := by
  refine R.ge_of_sq_ge_q hq (n1_nonneg _) (R.le_trans ?_ (normSq_le_sq _))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (normSq_mul a b)))
  have p := rmul_le2 (nsq_ge_of hα ha) (nsq_ge_of hβ hb) (normSq_nonneg _)
    (R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg 1) (Q.mul_nonneg hβ hβ)))
  refine R.le_trans (R.le_of_eqv ?_) p
  exact RE.eqv [] (e1 := .mul (.const (invSucc 1 * (α * β))) (.const (invSucc 1 * (α * β))))
    (e2 := .mul (.const (invSucc 1 * (α * α))) (.const (invSucc 1 * (β * β)))) fun _ => by
      show Q.Eqv (invSucc 1 * (α * β) * (invSucc 1 * (α * β))) (invSucc 1 * (α * α) * (invSucc 1 * (β * β)))
      generalize α = x; generalize β = y; generalize invSucc 1 = h; pring

/-- The lower bound of `C.xi_low`: `(1/16)·(1/4)(1/(k+1))(1/(m+1))(1/(G+1))(1/(e₃+1))`, kept in the product form of the
proof (the constructive statement multiplies it out). -/
abbrev xiLowC (k m G e3 : Nat) : Q :=
  invSucc 1 * ((invSucc 1 * (2 * (invSucc 1 * (invSucc 3 * invSucc k)))) *
    (invSucc 1 * ((invSucc 1 * (invSucc m * invSucc G)) * invSucc e3)))

theorem n1_two_ge : R.Le (R.ofQ 2) (n1 (ofR (R.ofQ 2))) :=
  R.le_of_eqv (R.eqv_symm (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (by decide)))))

/-- **`|ξ(w)|` from below** on the strip, by the lower bounds of its factors. -/
theorem xi_low {S e3 S3 k m : Nat} {w : C} (hw : FD 3 S k w)
    (hζ : LD e3 S3 (zetaC 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩))
    (hE : R.Le (R.ofQ (invSucc m)) (n1 (cexp (-(w * ofR R.lpi))))) :
    R.Le (R.ofQ (xiLowC k m (GLA S) e3)) (n1 (Xi w)) := by
  have hx := Xi_strip hw
  have hG : R.Le (R.ofQ (invSucc (GLA S))) (n1 (Gam 3 S w (FD_gd hw).1 (FD_gd hw).2)) :=
    norm_ge_of_normSq (gam_low_all hw.1 hw.2.1)
  have hwn : R.Le (R.ofQ (invSucc 3)) (n1 w) := FD_apart0 hw
  have hζn : R.Le (R.ofQ (invSucc e3)) (n1 (zetaC 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2
    ⟨k, (FD_cdom hw).2⟩)) := R.le_trans hζ.1 (R.le_trans (R.le_abs_self' _) (abs_re_le _))
  have i0 := Q.invSucc_nonneg
  have L1 := n1_mul_geQ (i0 3) (i0 k) (by exact (by decide : Z.Lt 0 (1 * (1 * 1)))) hwn hw.2.2
  have L2 := n1_mul_geQ (by decide) (Q.mul_nonneg (i0 1) (Q.mul_nonneg (i0 3) (i0 k))) (by exact (by decide : Z.Lt 0 (1 * (2 * (1 * (1 * 1)))))) n1_two_ge L1
  have R1 := n1_mul_geQ (i0 m) (i0 (GLA S)) (by exact (by decide : Z.Lt 0 (1 * (1 * 1)))) hE hG
  have R2 := n1_mul_geQ (Q.mul_nonneg (i0 1) (Q.mul_nonneg (i0 m) (i0 (GLA S)))) (i0 e3) (by exact (by decide : Z.Lt 0 (1 * (1 * (1 * 1) * 1)))) R1 hζn
  have F := n1_mul_geQ (Q.mul_nonneg (i0 1) (Q.mul_nonneg (by decide) (Q.mul_nonneg (i0 1) (Q.mul_nonneg (i0 3) (i0 k)))))
    (Q.mul_nonneg (i0 1) (Q.mul_nonneg (Q.mul_nonneg (i0 1) (Q.mul_nonneg (i0 m) (i0 (GLA S)))) (i0 e3))) (by exact (by decide : Z.Lt 0 (1 * (1 * (2 * (1 * (1 * 1))) * (1 * (1 * (1 * 1) * 1)))))) L2 R2
  exact R.le_of_le_of_eqv F (n1_respects (eqv_symm hx))

end C

end TDLean.PureReal
