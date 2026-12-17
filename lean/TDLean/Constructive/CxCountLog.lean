/-
  TDLean.Constructive.CxCountLog -- **toward the exact zero count: the continuous logarithm of `ξ` on the
  right half-plane at every height** (W576a).

  The asymptotic count `N_T` (CxNT) rests on the far-out Stirling data (`‖w‖ ≥ Z₀`); at a height like `51.5`
  nothing of it applies. The pieces assembled here work for every `w` with `Re w ≥ 1/4`:
  * the Stirling remainder `ρ_A` of W569 is uniformly continuous (`rhoA_close`, by the Lipschitz bound of its
    terms and the uniform tail, exactly as `rhoS_close`);
  * `ζ_C(s̄) = conj ζ_C(s)` (`zetaC_conj`, from `eta_conj` and the uniqueness of inverses) and `ζ_C` is real on
    the real axis (`zetaC_im_real`);
  * **`Re ζ(s) ≥ 1/4` for `Re s ≥ 2`** (`zeta_re_ge2`): `|Re (n+1)^{−s}| ≤ (n+1)^{−2}`, the thirty-three first
    terms sum to less than `5/8` (a rational check) and the Dirichlet tail is at most `1/8`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaSeg
import TDLean.Constructive.CxZetaRight
import TDLean.Constructive.CxStirCont
import TDLean.Constructive.CxGamAll
import TDLean.Constructive.CxXiConj
import TDLean.Constructive.CxLowPt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Continuity of the Stirling remainder `ρ_A` -/

/-- The partial-sum index for `ρ_A` to within `1/(k+1)`. -/
def rhoAN (j k : Nat) : Nat := dμ ((2 * j + 2) * (2 * j + 2)) 0 (2 * (2 * (2 * k + 1) + 1) + 1)
/-- The modulus of `ρ_A` on `‖w‖ ≤ S`. -/
def rhoAW (j S k : Nat) : Nat := (rhoAN j k + 1) * rkC j (S + (rhoAN j k + 1)) * (2 * k + 1 + 1)

/-- **`ρ_A` is uniformly continuous** on `Re w ≥ 1/(2j+2)`, `‖w‖ ≤ S`. -/
theorem rhoA_close {j S : Nat} {w w' : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm w') (R.ofQ (mq S))) (k : Nat) (h : R.Le (norm (w + -w')) (R.ofQ (invSucc (rhoAW j S k)))) :
    R.Le (norm (rhoA hd + -rhoA hd')) (R.ofQ (invSucc k)) := by
  unfold rhoAW at h
  refine dLim_close (rkS_dbound hd) (rkS_dbound hd') (N := rhoAN j k) (Nat.le_refl _) ?_
  refine R.le_trans (dsum_diff_le (rhoAN j k) fun n hn =>
    rk_lip (N := rhoAN j k + 1) hd hd' hS hS' (k := n) (by omega)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (w + -w')]
    (e1 := .mul (.const (mq (rhoAN j k + 1))) (.mul (.const (mq (rkC j (S + (rhoAN j k + 1))))) (.var 0)))
    (e2 := .mul (.const (mq ((rhoAN j k + 1) * rkC j (S + (rhoAN j k + 1))))) (.var 0)) fun v => by
      generalize rkC j (S + (rhoAN j k + 1)) = C; generalize rhoAN j k + 1 = N; qringc)) ?_
  exact small_mul h

/-! ## Conjugation of `ζ_C` -/

theorem conj_one : Eqv (conj (ofR (R.ofQ 1))) (ofR (R.ofQ 1)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp [show (0 : Q).num = 0 from rfl]⟩

/-- Apartness from `0` passes to the conjugate. -/
def apConj {z : Cx} (a : Apart0 z) : Apart0 (conj z) :=
  ⟨a.k, R.le_of_le_of_eqv a.bound (R.eqv_symm (norm_conj z))⟩

/-- **`conj (1/z) = 1/conj z`**, by the uniqueness of inverses. -/
theorem inv_conj {z : Cx} (a : Apart0 z) (a' : Apart0 (conj z)) : Eqv (conj (inv z a)) (inv (conj z) a') :=
  inv_unique (z := conj z) (eqv_trans (eqv_symm (conj_mul' _ _)) (eqv_trans (conj_resp (mul_inv z a)) conj_one))
    (mul_inv _ _)

theorem conj_sub_one (s : Cx) : Eqv (conj s + -ofR (R.ofQ 1)) (conj (s + -ofR (R.ofQ 1))) :=
  ⟨R.eqv_refl _, RE.eqv [s.im] (e1 := .add (.neg (.var 0)) (.neg (.const 0)))
    (e2 := .neg (.add (.var 0) (.neg (.const 0)))) fun v => by qringc⟩

/-- Apartness from `1` passes to the conjugate. -/
def apConj1 {s : Cx} (a : Apart s (ofR (R.ofQ 1))) : Apart (conj s) (ofR (R.ofQ 1)) :=
  ⟨a.k, R.le_of_le_of_eqv (R.le_of_le_of_eqv a.bound (R.eqv_symm (norm_conj _)))
    (R.eqv_symm (norm_respects (conj_sub_one s)))⟩

/-- **`ζ_C(s̄) = conj ζ_C(s)`.** -/
theorem zetaC_conj {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) (hs' : ZStrip j (conj s)) (hS' : R.Le (norm (conj s)) (R.ofQ (mq S)))
    (a' : Apart (conj s) (ofR (R.ofQ 1))) :
    Eqv (conj (zetaC j S s hs hS a)) (zetaC j S (conj s) hs' hS' a') :=
  eqv_trans (conj_add' _ _) (add_respects (eqv_trans (inv_conj a (apConj a))
    (inv_resp (eqv_symm (conj_sub_one s)) _ _)) (eta_conj hs hS hs' hS'))

/-- **`ζ_C` is real on the real axis.** -/
theorem zetaC_im_real {j S k : Nat} {s : Cx} (hs : CDom j S k s) (h0 : R.Eqv s.im (R.ofQ 0)) :
    R.Eqv (zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩).im (R.ofQ 0) := by
  have hc : Eqv (conj s) s := ⟨R.eqv_refl _, R.eqv_trans (R.neg_respects h0)
    (R.eqv_trans (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp [show (0 : Q).num = 0 from rfl]) (R.eqv_symm h0))⟩
  have hs' : CDom j S k (conj s) := CDom_respects (eqv_symm hc) hs
  have e := eqv_trans (zetaC_conj hs.1.1 hs.1.2 ⟨k, hs.2⟩ hs'.1.1 hs'.1.2 ⟨k, hs'.2⟩) (zetaC_resp hs' hs hc)
  exact eqv_zero_of_neg (R.eqv_symm e.2)

/-! ## `ζ` on `Re s ≥ 2` -/

/-- `|Re (n+1)^{−s}| ≤ (n+1)^{−Re s}`. -/
theorem npow_re_abs_le (s : Cx) (n : Nat) : R.Le (R.abs (npow s n).re) (R.rpowNeg s.re n) := by
  have ea : R.Eqv (-(s * ofR (R.lnat n))).re (-(s.re * R.lnat n)) :=
    RE.eqv [s.re, s.im, R.lnat n] (e1 := .neg (.add (.mul (.var 0) (.var 2))
      (.neg (.mul (.var 1) (.const 0))))) (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qringc
  have he := R.exp_respects ea
  change R.Le (R.abs (R.exp (-(s * ofR (R.lnat n))).re * R.cos (-(s * ofR (R.lnat n))).im)) _
  have h0 := R.exp_nonneg (-(s * ofR (R.lnat n))).re
  generalize (-(s * ofR (R.lnat n))).im = b
  generalize R.exp (-(s * ofR (R.lnat n))).re = E at he h0 ⊢
  exact R.le_trans (R.abs_mul_le_self h0 (R.abs_cos_le_one b)) (R.le_of_eqv he)

/-- The rational `1/(n+1)²`. -/
abbrev qisq (n : Nat) : Q := ⟨1, (n + 1) * (n + 1), Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)⟩

/-- `(n+1)^{−σ} ≤ 1/(n+1)²` for `σ ≥ 2`. -/
theorem rpow_two_le {σ : R} (h : R.Le (R.ofQ (mq 2)) σ) (n : Nat) : R.Le (R.rpowNeg σ n) (R.ofQ (qisq n)) := by
  refine R.le_trans (R.rpow_anti h n) (R.le_of_eqv ?_)
  have e1 := R.exp_mul_lnat n 2
  have e2 := R.exp_mul_exp_neg (R.ofQ (mq 2) * R.lnat n)
  have hq : Q.Eqv 1 (mq ((n + 1) ^ 2) * qisq n) := by
    unfold Q.Eqv mq ofInt qisq; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring
  unfold R.rpowNeg
  generalize R.ofQ (mq 2) * R.lnat n = x at e1 e2
  refine R.eqv_trans (RE.eqv [R.exp (-x)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.ofQ_eqv hq) (RE.eqv []
    (e1 := .const (mq ((n + 1) ^ 2) * qisq n)) (e2 := .mul (.const (mq ((n + 1) ^ 2))) (.const (qisq n)))
    fun v => Q.eqv_refl _))) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm e1) (R.eqv_refl _))) ?_
  refine R.eqv_trans (RE.eqv [R.exp (-x), R.exp x, R.ofQ (qisq n)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2))
    fun v => by qringc) ?_
  exact R.eqv_trans (R.mul_respects e2 (R.eqv_refl _)) (RE.eqv [R.ofQ (qisq n)]
    (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)

/-- `Σ_{n=1}^{N} 1/(n+1)²` as a rational. -/
def qsq : Nat → Q
  | 0 => 0
  | N + 1 => qsq N + qisq (N + 1)

theorem zsum_re_ge {s : Cx} (h2 : R.Le (R.ofQ (mq 2)) s.re) :
    ∀ N, R.Le (-R.ofQ (qsq N)) (zsum s N + -npow s 0).re
  | 0 => R.le_of_eqv (RE.eqv [(npow s 0).re] (e1 := .neg (.const 0))
      (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qringc)
  | N + 1 => by
    have ih := zsum_re_ge h2 N
    have hb := R.le_trans (npow_re_abs_le s (N + 1)) (rpow_two_le h2 (N + 1))
    have e : R.Eqv (zsum s (N + 1) + -npow s 0).re ((zsum s N + -npow s 0).re + (npow s (N + 1)).re) :=
      RE.eqv [(zsum s N).re, (npow s (N + 1)).re, (npow s 0).re]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
        (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun v => by qringc
    have h3 : R.Le (-R.ofQ (qisq (N + 1))) (npow s (N + 1)).re :=
      R.le_trans (R.neg_le_neg hb) (R.neg_abs_le_self' _)
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm e)
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.neg_respects (R.eqv_symm R.ofQ_add))
      (RE.eqv [R.ofQ (qsq N), R.ofQ (qisq (N + 1))] (e1 := .neg (.add (.var 0) (.var 1)))
        (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qringc))) ?_
    exact R.add_le_add ih h3

theorem qsq33_le : Q.Le (qsq 33) (invSucc 7 * mq 5) := by decide

/-- **`Re ζ_C(s) ≥ 1/4` for `Re s ≥ 2`.** -/
theorem zeta_re_ge2 {j S k : Nat} {s : Cx} (hs : CDom j S k s) (h2 : R.Le (R.ofQ (mq 2)) s.re) :
    R.Le (R.ofQ (invSucc 3)) (zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩).re := by
  have hs0 : ZHalf 0 s := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 0)))
    (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; decide)) h2
  have hz := zeta_eqv_zetaC hs0 hs.1.1 hs.1.2 ⟨k, hs.2⟩
  have hsp := zeta_spec hs0 15 33 (Nat.le_refl _)
  have hre := zsum_re_ge h2 33
  have h1 : R.Le (-R.ofQ (invSucc 15 + invSucc 15)) (zeta 0 s hs0 + -zsum s 33).re :=
    R.le_trans (R.neg_le_neg (R.le_trans (abs_re_le _) (R.le_of_eqv_of_le (norm_sub_comm _ _) hsp)))
      (R.neg_abs_le_self' _)
  have h3 : R.Eqv (npow s 0).re (R.ofQ 1) := (npow_zero s).1
  have e : R.Eqv (zeta 0 s hs0).re
      (((zeta 0 s hs0 + -zsum s 33).re + (zsum s 33 + -npow s 0).re) + (npow s 0).re) :=
    RE.eqv [(zeta 0 s hs0).re, (zsum s 33).re, (npow s 0).re] (e1 := .var 0)
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (.var 2))
      fun v => by qringc
  refine R.le_of_le_of_eqv ?_ hz.1
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm e)
  refine R.le_trans ?_ (R.add_le_add (R.add_le_add h1 hre) (R.le_of_eqv (R.eqv_symm h3)))
  refine R.le_trans (R.ofQ_le (q := -(invSucc 15 + invSucc 15) + -(invSucc 7 * mq 5) + 1) (by decide)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(invSucc 15 + invSucc 15) + -(invSucc 7 * mq 5) + 1))
    (e2 := .add (.add (.neg (.const (invSucc 15 + invSucc 15))) (.neg (.const (invSucc 7 * mq 5)))) (.const 1))
    fun v => by qrpr)) ?_
  exact R.add_le_add (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le qsq33_le))) (R.le_refl _)

/-! ## The continuous logarithm of `ξ` on the right half-plane -/

theorem xi_log_alg (A U B M C P Z : Cx) :
    Eqv ((ofR (R.ofQ 2) * (A * (U * B))) * ((M * (C * P)) * Z)) (((ofR (R.ofQ 2) * U) * C) * ((((A * B) * M) * P) * Z)) :=
  ⟨RE.eqv [(A).re, (A).im, (U).re, (U).im, (B).re, (B).im, (M).re, (M).im, (C).re, (C).im, (P).re, (P).im, (Z).re, (Z).im]
      (e1 := (.add (.mul (.add (.mul (.const 2) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))))) (.add (.mul (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 7) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.var 12)) (.neg (.mul (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 7) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.var 13))))) (.neg (.mul (.add (.mul (.const 2) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))) (.add (.mul (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 7) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.var 13)) (.mul (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 7) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.var 12)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.const 2) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 8)) (.neg (.mul (.add (.mul (.const 2) (.var 3)) (.mul (.const 0) (.var 2))) (.var 9)))) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 11)))) (.var 12)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 10))) (.var 13))))) (.neg (.mul (.add (.mul (.add (.mul (.const 2) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 9)) (.mul (.add (.mul (.const 2) (.var 3)) (.mul (.const 0) (.var 2))) (.var 8))) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 11)))) (.var 13)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 10))) (.var 12))))))) fun v => by qringc,
    RE.eqv [(A).re, (A).im, (U).re, (U).im, (B).re, (B).im, (M).re, (M).im, (C).re, (C).im, (P).re, (P).im, (Z).re, (Z).im]
      (e1 := (.add (.mul (.add (.mul (.const 2) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))))) (.add (.mul (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 7) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.var 13)) (.mul (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 7) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.var 12)))) (.mul (.add (.mul (.const 2) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))) (.add (.mul (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 7) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.var 12)) (.neg (.mul (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 7) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.var 13)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.const 2) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 8)) (.neg (.mul (.add (.mul (.const 2) (.var 3)) (.mul (.const 0) (.var 2))) (.var 9)))) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 11)))) (.var 13)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 10))) (.var 12)))) (.mul (.add (.mul (.add (.mul (.const 2) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 9)) (.mul (.add (.mul (.const 2) (.var 3)) (.mul (.const 0) (.var 2))) (.var 8))) (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 11)))) (.var 12)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.var 11)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.var 10))) (.var 13))))))) fun v => by qringc⟩
theorem lpi_sub_alg (w w2 L : Cx) : Eqv (-(w * L) + -(-(w2 * L))) ((w2 + -w) * L) :=
  ⟨RE.eqv [(w).re, (w).im, (w2).re, (w2).im, (L).re, (L).im]
      (e1 := (.add (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))))
      (e2 := (.add (.mul (.add (.var 2) (.neg (.var 0))) (.var 4)) (.neg (.mul (.add (.var 3) (.neg (.var 1))) (.var 5))))) fun v => by qringc,
    RE.eqv [(w).re, (w).im, (w2).re, (w2).im, (L).re, (L).im]
      (e1 := (.add (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.neg (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      (e2 := (.add (.mul (.add (.var 2) (.neg (.var 0))) (.var 5)) (.mul (.add (.var 3) (.neg (.var 1))) (.var 4)))) fun v => by qringc⟩
theorem six_sub_alg (a b c d e f a2 b2 c2 d2 e2 f2 : Cx) :
    Eqv ((((a + b) + c) + (d + e)) + f + -((((a2 + b2) + c2) + (d2 + e2)) + f2))
      ((((((a + -a2) + (b + -b2)) + (c + -c2)) + (d + -d2)) + (e + -e2)) + (f + -f2)) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im, (d).re, (d).im, (e).re, (e).im, (f).re, (f).im, (a2).re, (a2).im, (b2).re, (b2).im, (c2).re, (c2).im, (d2).re, (d2).im, (e2).re, (e2).im, (f2).re, (f2).im]
      (e1 := (.add (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4)) (.add (.var 6) (.var 8))) (.var 10)) (.neg (.add (.add (.add (.add (.var 12) (.var 14)) (.var 16)) (.add (.var 18) (.var 20))) (.var 22)))))
      (e2 := (.add (.add (.add (.add (.add (.add (.var 0) (.neg (.var 12))) (.add (.var 2) (.neg (.var 14)))) (.add (.var 4) (.neg (.var 16)))) (.add (.var 6) (.neg (.var 18)))) (.add (.var 8) (.neg (.var 20)))) (.add (.var 10) (.neg (.var 22))))) fun v => by qringc,
    RE.eqv [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im, (d).re, (d).im, (e).re, (e).im, (f).re, (f).im, (a2).re, (a2).im, (b2).re, (b2).im, (c2).re, (c2).im, (d2).re, (d2).im, (e2).re, (e2).im, (f2).re, (f2).im]
      (e1 := (.add (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5)) (.add (.var 7) (.var 9))) (.var 11)) (.neg (.add (.add (.add (.add (.var 13) (.var 15)) (.var 17)) (.add (.var 19) (.var 21))) (.var 23)))))
      (e2 := (.add (.add (.add (.add (.add (.add (.var 1) (.neg (.var 13))) (.add (.var 3) (.neg (.var 15)))) (.add (.var 5) (.neg (.var 17)))) (.add (.var 7) (.neg (.var 19)))) (.add (.var 9) (.neg (.var 21)))) (.add (.var 11) (.neg (.var 23))))) fun v => by qringc⟩

/-- **The continuous logarithm of `ξ(w)`** up to the constant `2ū·stirC`:
  `log w + log(u(w − ½)) − w log π + φ(w) + ρ_A(w) + log ζ(2w)`, for `Re w ≥ 1/(2j+2)` (no `Z₀`). -/
abbrev Lxa {j S e' S' e3 S3 k : Nat} (u w : Cx) (hw : FD (2 * j + 1) S k w) (h2 : LD e' S' (u * (w + -hf)))
    (hζ : LD e3 S3 (zetaC (2 * j + 1) (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) :
    Cx :=
  ((lgD (2 * j + 1) S w ⟨hw.1, hw.2.1⟩ + lgD e' S' (u * (w + -hf)) h2) + -(w * ofR R.lpi)) +
    (phk w hw.1 0 + rhoA hw.1) + lgD e3 S3 _ hζ

/-- **`ξ(w) = 2ū·C·e^{L(w)}`**, `C = stirC`. -/
theorem xi_log {j S e' S' e3 S3 k : Nat} {u ub w : Cx} (hu : Eqv (ub * u) (ofR (R.ofQ 1)))
    (hw : FD (2 * j + 1) S k w) (h2 : LD e' S' (u * (w + -hf)))
    (hζ : LD e3 S3 (zetaC (2 * j + 1) (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) :
    Eqv (Xi w) (((ofR (R.ofQ 2) * ub) * stirC) * exp (Lxa u w hw h2 hζ)) := by
  have hx := Xi_strip hw
  have hG := stirling_all hw.1 hw.2.1
  have ex1 := Cx.exp_log w (R.posBound_of_ge (2 * j + 1) hw.1)
  have ex2 := Cx.exp_log (u * (w + -hf)) (R.posBound_of_ge e' h2.1)
  have ex3 := Cx.exp_log _ (R.posBound_of_ge e3 hζ.1)
  have hH : Eqv (w + -hf) (ub * exp (lgD e' S' _ h2)) :=
    eqv_symm (eqv_trans (mul_respects (eqv_refl _) ex2) (eqv_trans (uass_alg _ _ _)
      (eqv_trans (mul_respects hu (eqv_refl _)) (one_mul_eqv' _))))
  have hL : Eqv (exp (Lxa u w hw h2 hζ))
      ((((exp (lgD (2 * j + 1) S w ⟨hw.1, hw.2.1⟩) * exp (lgD e' S' _ h2)) * exp (-(w * ofR R.lpi))) *
        exp (phk w hw.1 0 + rhoA hw.1)) * exp (lgD e3 S3 _ hζ)) :=
    eqv_trans (exp_add _ _) (mul_respects (eqv_trans (exp_add _ _) (mul_respects (eqv_trans (exp_add _ _)
      (mul_respects (exp_add _ _) (eqv_refl _))) (eqv_refl _))) (eqv_refl _))
  refine eqv_trans hx ?_
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (mul_respects (eqv_symm ex1) hH))
    (mul_respects (mul_respects (eqv_refl _) hG) (eqv_symm ex3))) ?_
  exact eqv_trans (xi_log_alg (exp (lgD (2 * j + 1) S w ⟨hw.1, hw.2.1⟩)) ub (exp (lgD e' S' _ h2))
    (exp (-(w * ofR R.lpi))) stirC (exp (phk w hw.1 0 + rhoA hw.1)) (exp (lgD e3 S3 _ hζ)))
    (mul_respects (eqv_refl _) (eqv_symm hL))

/-- The Lipschitz constant of the `log ζ(2w)` term. -/
def zlC (j S e3 S3 k : Nat) : Nat := lgK e3 S3 * zLip (2 * j + 1) (S + S) k * 2
/-- The sum of the Lipschitz constants of the five Lipschitz terms of `L`. -/
def LxaC (j S e' S' e3 S3 k : Nat) : Nat := lgK (2 * j + 1) S + lgK e' S' + 4 + phC j S + zlC j S e3 S3 k
/-- The modulus of `L`: a step of `1/(W+1)` moves `L` by at most `1/2`. -/
def LxaW (j S e' S' e3 S3 k : Nat) : Nat := LxaC j S e' S' e3 S3 k * 12 + rhoAW j S 11 + (16 * j + 16)

/-- **`L` moves by at most `1/2`** over a step of size `1/(W+1)`. -/
theorem Lxa_close {j S e' S' e3 S3 k : Nat} {u w w' : Cx} (hU : R.Le (norm u) (R.ofQ (mq 1)))
    (hw : FD (2 * j + 1) S k w) (hw' : FD (2 * j + 1) S k w')
    (h2 : LD e' S' (u * (w + -hf))) (h2' : LD e' S' (u * (w' + -hf)))
    (hζ : LD e3 S3 (zetaC (2 * j + 1) (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩))
    (hζ' : LD e3 S3 (zetaC (2 * j + 1) (S + S) (w' + w') (FD_cdom hw').1.1 (FD_cdom hw').1.2 ⟨k, (FD_cdom hw').2⟩))
    (h : R.Le (norm (w + -w')) (R.ofQ (invSucc (LxaW j S e' S' e3 S3 k)))) :
    R.Le (norm (Lxa u w hw h2 hζ + -Lxa u w' hw' h2' hζ')) (R.ofQ (invSucc 1)) := by
  have h12 : ∀ C : Nat, C ≤ LxaC j S e' S' e3 S3 k →
      R.Le (R.ofQ (mq C) * norm (w + -w')) (R.ofQ (invSucc 11)) := fun C hC =>
    small_mul (R.le_trans h (R.ofQ_le (invSucc_anti (by
      unfold LxaW; generalize LxaC j S e' S' e3 S3 k = A at hC ⊢; omega))))
  have hA := R.le_trans (lg_lip ⟨hw'.1, hw'.2.1⟩ ⟨hw.1, hw.2.1⟩) (h12 _ (by
    unfold LxaC; omega))
  have hUd : R.Le (norm (u * (w + -hf) + -(u * (w' + -hf)))) (norm (w + -w')) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (usub_alg _ _ _) (mul_respects (eqv_refl _) (sc_shift_alg _ _ _))))
      (R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (R.mul_le_mul_nonneg hU (norm_nonneg _))
        (RE.eqv [norm (w + -w')] (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0) fun v => by qringc)))
  have hB := R.le_trans (R.le_trans (lg_lip h2' h2) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hUd))
    (h12 _ (by unfold LxaC; omega))
  have hC := R.le_trans (R.le_of_eqv_of_le (norm_respects (lpi_sub_alg _ _ _)) (R.le_trans (norm_mul_le _ _)
    (R.le_of_le_of_eqv (R.mul_le_mul_left' (norm_nonneg _) norm_lpi_le) (R.eqv_trans
      (R.mul_respects (norm_sub_comm _ _) (R.eqv_refl _)) (RE.eqv [norm (w + -w')]
      (e1 := .mul (.var 0) (.const (mq 4))) (e2 := .mul (.const (mq 4)) (.var 0)) fun v => by qringc)))))
    (h12 4 (by unfold LxaC; omega))
  have hD := R.le_trans (phk_lip hw.1 hw'.1 hw.2.1 hw'.2.1) (h12 _ (by unfold LxaC; omega))
  have hE := rhoA_close hw.1 hw'.1 hw.2.1 hw'.2.1 11 (R.le_trans h (R.ofQ_le (invSucc_anti
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))))
  -- the `ζ` term
  have hd2 : R.Le (norm ((w + w) + -(w' + w'))) (norm (w + -w') + norm (w + -w')) :=
    R.le_of_eqv_of_le (norm_respects (twosub_alg _ _)) (norm_add_le _ _)
  have hW : Q.Le (invSucc (LxaW j S e' S' e3 S3 k)) (invSucc (2 * (4 * (2 * j + 1) + 3) + 1)) :=
    invSucc_anti (by unfold LxaW; generalize LxaC j S e' S' e3 S3 k = A; generalize rhoAW j S 11 = B; omega)
  have hh : R.Le (norm ((w + w) + -(w' + w'))) (R.ofQ (invSucc (4 * (2 * j + 1) + 3))) :=
    R.le_trans hd2 (R.le_trans (R.add_le_add (R.le_trans h (R.ofQ_le hW)) (R.le_trans h (R.ofQ_le hW)))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double (4 * (2 * j + 1) + 3))))))
  have Cs := FD_cdom hw'
  have Ct := FD_cdom hw
  have Csh := CDom_respects (twice_alg w' w) Ct
  have hz := zetaC_lip Cs Csh hh
  have hzt : Eqv (zetaC (2 * j + 1) (S + S) _ Ct.1.1 Ct.1.2 ⟨k, Ct.2⟩)
      (zetaC (2 * j + 1) (S + S) _ Csh.1.1 Csh.1.2 ⟨k, Csh.2⟩) :=
    zetaC_resp Ct Csh (twice_alg _ _)
  have hF : R.Le (norm (lgD e3 S3 _ hζ + -lgD e3 S3 _ hζ')) (R.ofQ (invSucc 11)) := by
    refine R.le_trans (lg_lip hζ' hζ) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_of_eqv_of_le (norm_respects (add_respects hzt (eqv_refl _))) hz)) ?_)
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hd2)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (w + -w')]
      (e1 := .mul (.const (mq (lgK e3 S3))) (.mul (.const (mq (zLip (2 * j + 1) (S + S) k))) (.add (.var 0) (.var 0))))
      (e2 := .mul (.const (mq (lgK e3 S3 * zLip (2 * j + 1) (S + S) k * 2))) (.var 0)) fun v => by
        generalize lgK e3 S3 = A; generalize zLip (2 * j + 1) (S + S) k = B; qringc)) ?_
    exact h12 _ (by unfold LxaC zlC; omega)
  refine R.le_of_eqv_of_le (norm_respects (six_sub_alg _ _ _ _ _ _ _ _ _ _ _ _)) ?_
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add hA hB)) hC)) hD)) hE)) hF) ?_)
  exact R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.add (.add (.add (.const (invSucc 11)) (.const (invSucc 11)))
    (.const (invSucc 11))) (.const (invSucc 11))) (.const (invSucc 11))) (.const (invSucc 11)))
    (e2 := .const (invSucc 1)) fun v => by simp only [RE.ev]; decide)

/-- `‖ρ_A(w)‖ ≤ 2(2j+2)²`. -/
theorem rhoA_bd {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    R.Le (norm (rhoA hd)) (R.ofQ (mq (2 * ((2 * j + 2) * (2 * j + 2))))) :=
  R.le_trans (dLim_norm_real (rkS_dbound hd) (R.ofQ_le (ofInt_nonneg _)) (rkS_dbound hd))
    (R.le_of_eqv (R.eqv_trans (mq_mul _ _) (R.ofQ_eqv (by
      generalize (2 * j + 2) * (2 * j + 2) = K; unfold Q.Eqv mq ofInt; push_cast; iring))))

/-- The bound on `‖L‖`. -/
def BLa (j S e' S' e3 S3 : Nat) : Nat :=
  lgK (2 * j + 1) S * (S + 1) + lgK e' S' * (S' + 1) + S * 4 +
    ((S + 1 + 1) * (lgK (2 * j + 1) (S + 1) * (S + 1 + 1)) + (S + 1) + 2 * ((2 * j + 2) * (2 * j + 2))) +
    lgK e3 S3 * (S3 + 1)

/-- **`‖L‖ ≤ BLa`.** -/
theorem Lxa_bd {j S e' S' e3 S3 k : Nat} {u w : Cx} (hS1 : 1 ≤ S) (hS1' : 1 ≤ S') (hS3 : 1 ≤ S3)
    (hw : FD (2 * j + 1) S k w) (h2 : LD e' S' (u * (w + -hf)))
    (hζ : LD e3 S3 (zetaC (2 * j + 1) (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) :
    R.Le (norm (Lxa u w hw h2 hζ)) (R.ofQ (mq (BLa j S e' S' e3 S3))) := by
  have ha := lgD_bdN (⟨hw.1, hw.2.1⟩ : LD (2 * j + 1) S w) hS1
  have hb := lgD_bdN h2 hS1'
  have hz := lgD_bdN hζ hS3
  have hc : R.Le (norm (-(w * ofR R.lpi))) (R.ofQ (mq (S * 4))) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hw.2.1 norm_lpi_le
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (mq_mul _ _))))
  have h0 := wk_LD hw.1 hw.2.1 (k := 0) (N := 1) (Nat.zero_le _)
  have hl0 := lgD_bdN h0 (Nat.le_add_left 1 S)
  have hX : R.Le (norm (wk w 0 + -ofR (R.ofQ qhalf))) (R.ofQ (mq (S + 1 + 1))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h0.2 (R.le_of_eqv_of_le (norm_neg _) norm_half_le))
      (R.le_of_eqv (mq_addR _ _)))
  have hp : R.Le (norm (phk w hw.1 0)) (R.ofQ (mq ((S + 1 + 1) * (lgK (2 * j + 1) (S + 1) * (S + 1 + 1)) + (S + 1)))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _) (R.le_trans
      (rmul_le2 hX hl0 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (mq_mul _ _))))
      (R.le_of_eqv_of_le (norm_neg _) h0.2)) (R.le_of_eqv (mq_addR _ _)))
  have hd : R.Le (norm (phk w hw.1 0 + rhoA hw.1)) (R.ofQ (mq ((S + 1 + 1) * (lgK (2 * j + 1) (S + 1) * (S + 1 + 1)) +
      (S + 1) + 2 * ((2 * j + 2) * (2 * j + 2))))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hp (rhoA_bd hw.1)) (R.le_of_eqv (mq_addR _ _)))
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ha hb)
    (R.le_of_eqv (mq_addR _ _)))) hc)) hd)) hz) ?_)
  exact R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_trans (R.add_respects (mq_addR _ _) (R.eqv_refl _))
    (mq_addR _ _)) (R.eqv_refl _)) (mq_addR _ _))

/-! ## A lower bound for `|ξ|` from the factorisation -/

/-- **`|ξ(w)| ≥ (1/16)(1/4)(1/(k+1))(1/(m+1))(1/(GLA S + 1))(1/(e₃+1))`** when `Re w ≥ 1/4`, `‖w − ½‖ ≥ 1/(k+1)`,
  `‖e^{−w log π}‖ ≥ 1/(m+1)` and `Re ζ(2w) ≥ 1/(e₃+1)`. -/
theorem xi_low {S e3 S3 k m : Nat} {w : Cx} (hw : FD 3 S k w)
    (hζ : LD e3 S3 (zetaC 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩))
    (hE : R.Le (R.ofQ (invSucc m)) (norm (exp (-(w * ofR R.lpi))))) :
    R.Le (R.ofQ (invSucc 15 * (invSucc 3 * (invSucc k * (invSucc m * (invSucc (GLA S) * invSucc e3))))))
      (norm (Xi w)) := by
  have hx := Xi_strip hw
  have hG : R.Le (R.ofQ (invSucc (GLA S))) (norm (Gam 3 S w (FD_gd hw).1 (FD_gd hw).2)) :=
    norm_ge_of_normSq (gam_low_all hw.1 hw.2.1)
  have hwn : R.Le (R.ofQ (invSucc 3)) (norm w) := R.le_trans hw.1 (re_le_norm w)
  have hζn : R.Le (R.ofQ (invSucc e3)) (norm (zetaC 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2
    ⟨k, (FD_cdom hw).2⟩)) := R.le_trans hζ.1 (re_le_norm _)
  have hk : R.Le (R.ofQ (invSucc k)) (norm (w + -hf)) := hw.2.2
  have h2n : R.Le (R.ofQ 2) (norm (ofR (R.ofQ 2))) :=
    R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg 2)))))
  have nn : ∀ q : Q, Q.Le 0 q → R.Le (R.ofQ 0) (R.ofQ q) := fun q hq => R.ofQ_le hq
  have q3 := invSucc_nonneg 3
  have qk := invSucc_nonneg k
  have qm := invSucc_nonneg m
  have qG := invSucc_nonneg (GLA S)
  have qe := invSucc_nonneg e3
  have q1 := invSucc_nonneg 1
  have L1 := rmul_le2 hwn hk (norm_nonneg _) (nn _ qk)
  have L2 := R.le_trans (R.mul_le_mul_left' (nn _ q1) L1) (norm_mul_ge w (w + -hf))
  have L3 := rmul_le2 h2n L2 (norm_nonneg _) (nn _ (Q.mul_nonneg q1 (Q.mul_nonneg q3 qk)))
  have L4 := R.le_trans (R.mul_le_mul_left' (nn _ q1) L3) (norm_mul_ge _ _)
  have R1 := rmul_le2 hE hG (norm_nonneg _) (nn _ qG)
  have R2 := R.le_trans (R.mul_le_mul_left' (nn _ q1) R1) (norm_mul_ge _ _)
  have R3 := rmul_le2 R2 hζn (norm_nonneg _) (nn _ qe)
  have R4 := R.le_trans (R.mul_le_mul_left' (nn _ q1) R3) (norm_mul_ge _ _)
  have F := rmul_le2 L4 R4 (norm_nonneg _) (nn _ (Q.mul_nonneg q1 (Q.mul_nonneg (Q.mul_nonneg q1
    (Q.mul_nonneg qm qG)) qe)))
  have hfin := R.le_trans (R.mul_le_mul_left' (nn _ q1) F) (R.le_of_le_of_eqv (norm_mul_ge _ _)
    (norm_respects (eqv_symm hx)))
  refine R.le_trans (R.le_of_eqv ?_) hfin
  refine R.eqv_trans ?_ (R.eqv_symm (R.mul_respects (R.eqv_refl _) (R.mul_respects
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))))
    (R.eqv_refl _))))
  exact RE.eqv [] (e1 := .const (invSucc 15 * (invSucc 3 * (invSucc k * (invSucc m * (invSucc (GLA S) * invSucc e3))))))
    (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.const (invSucc 1)) (.mul (.const 2) (.mul (.const (invSucc 1))
      (.mul (.const (invSucc 3)) (.const (invSucc k)))))) (.mul (.const (invSucc 1)) (.mul (.mul (.const (invSucc 1))
      (.mul (.const (invSucc m)) (.const (invSucc (GLA S))))) (.const (invSucc e3))))))
    fun v => by generalize GLA S = G; qrpr

end Cx

end TDLean.Constructive
