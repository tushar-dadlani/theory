/-
  TDLean.PureReal.CSeriesDeriv -- **H10: termwise differentiation of power series, with no axioms at all** (the port of
  `TDLean.Constructive.CxSeriesDeriv`).

  For coefficients of `exp` type (`n1 aₙ ≤ B/n!`), **`(Σ aₙ zⁿ)' = Σ (n+1) aₙ₊₁ zⁿ`** on `n1 z ≤ M`
  (`C.psum_hasDeriv`):
  * `Pₙ₊₁ = (z+h)ⁿ⁺¹ − zⁿ⁺¹ − (n+1) zⁿ h` satisfies `Pₙ₊₂ = (z+h) Pₙ₊₁ + (n+1) zⁿ h²`, so
    `n1 Pₙ₊₁ ≤ (2T)ⁿ⁺¹ (n1 h)²` for `n1 z, n1 (z + h) ≤ T` (`C.powRem_bound`; `(ab)ⁿ = aⁿbⁿ` by induction and
    `nring`, since `Nat.mul_pow` carries `propext`);
  * the remainder of the partial sums is at most `B T_{N+1}(2T) (n1 h)²`, uniformly in `N` (`C.psumRem_bound`);
  * letting `N` grow, the remainder of the sums is at most `B C (n1 h)²` (`C.psum_rem`).

  Guards: `TDLean/Audit/PureRealWave48.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CSeries

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem nat_mul_pow (a b : Nat) : ∀ n, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    show (a * b) ^ n * (a * b) = a ^ n * a * (b ^ n * b)
    rw [nat_mul_pow a b n]; generalize a ^ n = p; generalize b ^ n = q; nring

theorem nat_step (T n : Nat) (hT : 1 ≤ T) : T * (2 * T) ^ (n + 1) + (n + 1) * T ^ n ≤ (2 * T) ^ (n + 2) := by
  have h3 : (n + 1) * T ^ n ≤ 2 ^ (n + 1) * T ^ (n + 2) :=
    Nat.mul_le_mul (C.nat_le_two_pow (n + 1)) (Nat.pow_le_pow_right hT (Nat.le_add_right n 2))
  have e1 : T * (2 * T) ^ (n + 1) = 2 ^ (n + 1) * T ^ (n + 2) := by
    rw [nat_mul_pow]; show T * (2 ^ (n + 1) * T ^ (n + 1)) = 2 ^ (n + 1) * (T ^ (n + 1) * T)
    generalize 2 ^ (n + 1) = p; generalize T ^ (n + 1) = q; nring
  have e2 : (2 * T) ^ (n + 2) = 2 ^ (n + 1) * T ^ (n + 2) + 2 ^ (n + 1) * T ^ (n + 2) := by
    rw [nat_mul_pow]; show 2 ^ (n + 1) * 2 * T ^ (n + 2) = _
    generalize 2 ^ (n + 1) = p; generalize T ^ (n + 2) = q; nring
  rw [e1, e2]
  exact Nat.add_le_add_left h3 _

namespace C

/-- The natural number `n` in `ℂ`. -/
def natC (n : Nat) : C := ofR (R.ofQ (qn n))

theorem n1_natC (n : Nat) : R.Le (n1 (natC n)) (R.ofQ (qn n)) :=
  R.le_of_eqv_of_le (n1_ofR _) (R.abs_ofQ_le (Q.le_of_eqv (Q.abs_of_nonneg (Q.ofNat_nonneg _))))

theorem natC_succ (n : Nat) : Eqv (natC (n + 1)) (natC n + ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .const (qn (n + 1))) (e2 := .add (.const (qn n)) (.const 1)) fun _ =>
      show Q.Eqv (qn (n + 1)) (qn n + 1) by pring,
    RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by decide⟩

/-- `Pₙ₊₁ = (z+h)ⁿ⁺¹ − zⁿ⁺¹ − (n+1) zⁿ h`. -/
def powRem (z h : C) (n : Nat) : C := pow (z + h) (n + 1) + -pow z (n + 1) + -((natC (n + 1) * pow z n) * h)

def prRecL : CE := .add (.add (.mul (.var 0) (.add (.var 2) (.var 3))) (.neg (.mul (.mul (.var 1) (.var 2)) (.var 2))))
  (.neg (.mul (.mul (.add (.var 4) (.ofQ 1)) (.mul (.var 1) (.var 2))) (.var 3)))
def prRecR : CE := .add (.mul (.add (.var 2) (.var 3)) (.add (.add (.var 0) (.neg (.mul (.var 1) (.var 2))))
  (.neg (.mul (.mul (.var 4) (.var 1)) (.var 3))))) (.mul (.mul (.var 4) (.var 1)) (.mul (.var 3) (.var 3)))

theorem powRem_rec_alg (w y z h c : C) :
    Eqv (w * (z + h) + -((y * z) * z) + -(((c + ofR (R.ofQ 1)) * (y * z)) * h))
      ((z + h) * (w + -(y * z) + -((c * y) * h)) + (c * y) * (h * h)) := by
  have e : Eqv (prRecL.toC [w, y, z, h, c]) (prRecR.toC [w, y, z, h, c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- **`Pₙ₊₂ = (z+h) Pₙ₊₁ + (n+1) zⁿ h²`.** -/
theorem powRem_succ (z h : C) (n : Nat) :
    Eqv (powRem z h (n + 1)) ((z + h) * powRem z h n + (natC (n + 1) * pow z n) * (h * h)) := by
  show Eqv (pow (z + h) (n + 1) * (z + h) + -((pow z n * z) * z) + -((natC (n + 1 + 1) * (pow z n * z)) * h)) _
  exact eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (mul_respects
    (natC_succ (n + 1)) (eqv_refl _)) (eqv_refl _)))) (powRem_rec_alg _ _ _ _ _)

def prZeroL : CE := .add (.add (.mul (.ofQ 1) (.add (.var 0) (.var 1))) (.neg (.mul (.ofQ 1) (.var 0))))
  (.neg (.mul (.mul (.ofQ 1) (.ofQ 1)) (.var 1)))

theorem powRem_zero (z h : C) : Eqv (powRem z h 0) (ofR (R.ofQ 0)) := by
  have e : Eqv (prZeroL.toC [z, h]) ((CE.ofQ 0).toC [z, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact eqv_trans (add_respects (add_respects (eqv_refl _) (eqv_refl _)) (neg_respects (mul_respects (mul_respects
    (show Eqv (natC 1) (ofR (R.ofQ 1)) from ⟨R.ofQ_eqv (show Q.Eqv (qn 1) 1 by decide), R.eqv_refl _⟩) (eqv_refl _))
    (eqv_refl _)))) e

theorem sq_nonneg_n1 (h : C) : R.Le (R.ofQ 0) (n1 h * n1 h) := R.mul_nonneg (n1_nonneg h) (n1_nonneg h)

/-- **`n1 Pₙ₊₁ ≤ (2T)ⁿ⁺¹ (n1 h)²`** for `n1 z, n1 (z + h) ≤ T`, `T ≥ 1`. -/
theorem powRem_bound {z h : C} {T : Nat} (hT : 1 ≤ T) (hz : R.Le (n1 z) (R.ofQ (qn T)))
    (hzh : R.Le (n1 (z + h)) (R.ofQ (qn T))) :
    ∀ n, R.Le (n1 (powRem z h n)) (R.ofQ (qn ((2 * T) ^ (n + 1))) * (n1 h * n1 h))
  | 0 => R.le_of_eqv_of_le (n1_zero_eqv (powRem_zero z h)) (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (sq_nonneg_n1 h))
  | n + 1 => by
    have ih := powRem_bound hT hz hzh n
    have t1 := R.le_trans (n1_mul_le_ofQ hzh) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) ih)
    have cy : R.Le (n1 (natC (n + 1) * pow z n)) (R.ofQ (qn ((n + 1) * T ^ n))) :=
      R.le_trans (n1_mul_le_of (n1_natC _) (pow_bound hz n)) (R.le_of_eqv (R.ofQ_eqv
        (show Q.Eqv (qn (n + 1) * qn (T ^ n)) (qn ((n + 1) * T ^ n)) by generalize T ^ n = p; pring)))
    have t2 := R.le_trans (n1_mul_le_ofQ cy) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (n1_mul_le h h))
    refine R.le_of_eqv_of_le (n1_respects (powRem_succ z h n)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add t1 t2) ?_))
    have hn := sq_nonneg_n1 h
    generalize n1 h * n1 h = η at hn ⊢
    refine R.le_trans (R.le_of_eqv (RE.eqv [η]
      (e1 := .add (.mul (.const (qn T)) (.mul (.const (qn ((2 * T) ^ (n + 1)))) (.var 0))) (.mul (.const (qn ((n + 1) * T ^ n))) (.var 0)))
      (e2 := .mul (.const (qn (T * (2 * T) ^ (n + 1) + (n + 1) * T ^ n))) (.var 0)) fun v => by
        show Q.Eqv (qn T * (qn ((2 * T) ^ (n + 1)) * v 0) + qn ((n + 1) * T ^ n) * v 0)
          (qn (T * (2 * T) ^ (n + 1) + (n + 1) * T ^ n) * v 0)
        generalize v 0 = x; generalize (2 * T) ^ (n + 1) = p; generalize T ^ n = q; pring))
      (R.mul_le_mul_right_ofQ (Q.ofZ_le (Z.ofNat_le (nat_step T n hT))) hn)

/-! ### The remainder of the partial sums -/

/-- The termwise derivative's coefficients `(n+1) aₙ₊₁`. -/
def dCoeffs (a : Nat → C) (n : Nat) : C := natC (n + 1) * a (n + 1)

/-- `S_{N+1}(z+h) − S_{N+1}(z) − S'_N(z) h`. -/
def psumRem (a : Nat → C) (z h : C) (N : Nat) : C :=
  psumN a (z + h) (N + 1) + -psumN a z (N + 1) + -(psumN (dCoeffs a) z N * h)

def dstepL : CE := .add (.add (.add (.var 0) (.mul (.var 3) (.var 4))) (.neg (.add (.var 1) (.mul (.var 3) (.var 5)))))
  (.neg (.mul (.add (.var 2) (.mul (.mul (.var 8) (.var 3)) (.var 6))) (.var 7)))
def dstepR : CE := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 7))))
  (.mul (.var 3) (.add (.add (.var 4) (.neg (.var 5))) (.neg (.mul (.mul (.var 8) (.var 6)) (.var 7)))))

theorem dstep_alg (s1h s1 sp a2 X Y Yp hh cc : C) :
    Eqv (s1h + a2 * X + -(s1 + a2 * Y) + -((sp + cc * a2 * Yp) * hh))
      ((s1h + -s1 + -(sp * hh)) + a2 * (X + -Y + -((cc * Yp) * hh))) := by
  have e : Eqv (dstepL.toC [s1h, s1, sp, a2, X, Y, Yp, hh, cc]) (dstepR.toC [s1h, s1, sp, a2, X, Y, Yp, hh, cc]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def dbaseL : CE := .add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (.neg (.add (.mul (.var 0) (.var 1))
  (.mul (.var 2) (.var 4))))) (.neg (.mul (.mul (.mul (.var 7) (.var 2)) (.var 5)) (.var 6)))
def dbaseR : CE := .mul (.var 2) (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.mul (.var 7) (.var 5)) (.var 6))))

theorem dbase_alg (a0 p0 a1 X Y q0 h c : C) :
    Eqv (a0 * p0 + a1 * X + -(a0 * p0 + a1 * Y) + -(((c * a1) * q0) * h)) (a1 * (X + -Y + -((c * q0) * h))) := by
  have e : Eqv (dbaseL.toC [a0, p0, a1, X, Y, q0, h, c]) (dbaseR.toC [a0, p0, a1, X, Y, q0, h, c]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem psumRem_zero (a : Nat → C) (z h : C) : Eqv (psumRem a z h 0) (a 1 * powRem z h 0) :=
  dbase_alg _ _ _ _ _ _ _ _

theorem psumRem_succ (a : Nat → C) (z h : C) (N : Nat) :
    Eqv (psumRem a z h (N + 1)) (psumRem a z h N + a (N + 2) * powRem z h (N + 1)) :=
  dstep_alg _ _ _ _ _ _ _ _ _

/-- **A term**: `n1 (aₙ₊₁ Pₙ₊₁) ≤ B (2T)ⁿ⁺¹/(n+1)! (n1 h)²`. -/
theorem rem_term {a : Nat → C} {B : Nat} (hA : ExpCoeffs a B) {z h : C} {T : Nat} (hT : 1 ≤ T)
    (hz : R.Le (n1 z) (R.ofQ (qn T))) (hzh : R.Le (n1 (z + h)) (R.ofQ (qn T))) (n : Nat) :
    R.Le (n1 (a (n + 1) * powRem z h n)) (R.ofQ (qn B * tm (qn (2 * T)) (n + 1)) * (n1 h * n1 h)) := by
  refine R.le_trans (n1_mul_le_ofQ (hA _)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _)
    (tm_nonneg 1 _))) (powRem_bound hT hz hzh n)) ?_)
  have hn := sq_nonneg_n1 h
  generalize n1 h * n1 h = η at hn ⊢
  refine R.le_of_eqv (RE.eqv [η] (e1 := .mul (.const (qn B * tm (qn 1) (n + 1))) (.mul (.const (qn ((2 * T) ^ (n + 1)))) (.var 0)))
    (e2 := .mul (.const (qn B * tm (qn (2 * T)) (n + 1))) (.var 0)) fun v => ?_)
  show Q.Eqv (qn B * tm (qn 1) (n + 1) * (qn ((2 * T) ^ (n + 1)) * v 0)) (qn B * tm (qn (2 * T)) (n + 1) * v 0)
  refine Q.eqv_trans' ?_ (Q.mul_respects (Q.mul_respects (Q.eqv_refl' _) (tm_scale_nat (2 * T) (n + 1))) (Q.eqv_refl' _))
  generalize v 0 = x; generalize tm (qn 1) (n + 1) = U; generalize qn ((2 * T) ^ (n + 1)) = p; generalize qn B = b; pring

/-- **The remainder of the partial sums**: `n1 (S_{N+1}(z+h) − S_{N+1}(z) − S'_N(z) h) ≤ B T_{N+1}(2T) (n1 h)²`. -/
theorem psumRem_bound {a : Nat → C} {B : Nat} (hA : ExpCoeffs a B) {z h : C} {T : Nat}
    (hT : 1 ≤ T) (hz : R.Le (n1 z) (R.ofQ (qn T))) (hzh : R.Le (n1 (z + h)) (R.ofQ (qn T))) :
    ∀ N, R.Le (n1 (psumRem a z h N)) (R.ofQ (qn B * tay (qn (2 * T)) (N + 1)) * (n1 h * n1 h))
  | 0 => R.le_of_eqv_of_le (n1_respects (psumRem_zero a z h)) (R.le_trans (rem_term hA hT hz hzh 0)
      (R.mul_le_mul_right_ofQ (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (tm_le_tay _ _)) (sq_nonneg_n1 h)))
  | N + 1 => by
    refine R.le_of_eqv_of_le (n1_respects (psumRem_succ a z h N)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add (psumRem_bound hA hT hz hzh N) (rem_term hA hT hz hzh (N + 1))) ?_))
    have hn := sq_nonneg_n1 h
    generalize n1 h * n1 h = η at hn ⊢
    exact R.le_of_eqv (RE.eqv [η]
      (e1 := .add (.mul (.const (qn B * tay (qn (2 * T)) (N + 1))) (.var 0)) (.mul (.const (qn B * tm (qn (2 * T)) (N + 1 + 1))) (.var 0)))
      (e2 := .mul (.const (qn B * tay (qn (2 * T)) (N + 1 + 1))) (.var 0)) fun v => by
        show Q.Eqv (qn B * tay (qn (2 * T)) (N + 1) * v 0 + qn B * tm (qn (2 * T)) (N + 1 + 1) * v 0)
          (qn B * (tay (qn (2 * T)) (N + 1) + tm (qn (2 * T)) (N + 1 + 1)) * v 0)
        generalize v 0 = x; generalize tay (qn (2 * T)) (N + 1) = A; generalize tm (qn (2 * T)) (N + 1 + 1) = U
        generalize qn B = b; pring)

/-! ### Termwise differentiation -/

/-- **The termwise derivative's coefficients are of `exp` type**: `n1 ((n+1) aₙ₊₁) ≤ B/n!`. -/
theorem dCoeffs_exp {a : Nat → C} {B : Nat} (hA : ExpCoeffs a B) : ExpCoeffs (dCoeffs a) B :=
  fun n => R.le_trans (n1_mul_le_of (n1_natC _) (hA (n + 1))) (R.le_of_eqv (R.ofQ_eqv (by
    show Q.Eqv (qn (n + 1) * (qn B * (tm (qn 1) n * qn 1 * invSucc n))) (qn B * tm (qn 1) n)
    generalize tm (qn 1) n = U; generalize qn B = b; pring)))

def remSplitL : CE := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 6)))
def remSplitR : CE := .add (.add (.add (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.var 5) (.var 6))))
  (.add (.var 0) (.neg (.var 3)))) (.neg (.add (.var 1) (.neg (.var 4))))) (.neg (.mul (.add (.var 2) (.neg (.var 5))) (.var 6)))

theorem rem_split_alg (Fzh Fz Fp S1h S1 Sp h : C) :
    Eqv (Fzh + -Fz + -(Fp * h)) ((S1h + -S1 + -(Sp * h)) + (Fzh + -S1h) + -(Fz + -S1) + -((Fp + -Sp) * h)) := by
  have e : Eqv (remSplitL.toC [Fzh, Fz, Fp, S1h, S1, Sp, h]) (remSplitR.toC [Fzh, Fz, Fp, S1h, S1, Sp, h]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- **The remainder of a power series**: `n1 (F(z+h) − F z − F'(z) h) ≤ B C (n1 h)²` for `n1 z, n1 h ≤ M`,
`C = Cbd (4M)`, with `F' = Σ (n+1) aₙ₊₁ zⁿ`. -/
theorem psum_rem {a : Nat → C} {B : Nat} (hA : ExpCoeffs a B) {M : Nat} (hM : 1 ≤ M) {z h : C}
    (hz : R.Le (n1 z) (R.ofQ (qn M))) (hh : R.Le (n1 h) (R.ofQ (qn M))) :
    R.Le (n1 (psum a B hA (z + h) + -psum a B hA z + -(psum (dCoeffs a) B (dCoeffs_exp hA) z * h)))
      (R.ofQ (qn B * qn (Cbd (2 * (2 * M)))) * (n1 h * n1 h)) := by
  have hM2 : M ≤ 2 * M := Nat.le_mul_of_pos_left M (by decide)
  have hz2 : R.Le (n1 z) (R.ofQ (qn (2 * M))) := R.le_mq hz hM2
  have hzh : R.Le (n1 (z + h)) (R.ofQ (qn (2 * M))) :=
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hz hh) (R.le_of_eqv (R.eqv_trans R.ofQ_add
      (R.ofQ_eqv (show Q.Eqv (qn M + qn M) (qn (2 * M)) by pring)))))
  refine R.le_of_le_add_small (c := 4 + 2 * M) fun n => ?_
  generalize hN : psumμ B (cxM (z + h)) n + psumμ B (cxM z) n = N
  have e1 := psum_spec hA (z + h) n (N + 1) (hN ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
  have e2 := psum_spec hA z n (N + 1) (hN ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))
  have e3 := psum_spec (dCoeffs_exp hA) z n N (hN ▸ Nat.le_add_left _ _)
  have D := R.le_trans (psumRem_bound hA (Nat.le_trans hM hM2) hz2 hzh N) (R.mul_le_mul_right_ofQ
    (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (tay_le_Cbd _ _)) (sq_nonneg_n1 h))
  have t3 := R.le_trans (n1_mul_le_ofQ (R.le_of_eqv_of_le (n1_sub_comm _ _) e3))
    (R.mul_le_mul_left (R.ofQ_le (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))) hh)
  refine R.le_of_eqv_of_le (n1_respects (rem_split_alg _ _ _ _ _ _ _)) (R.le_trans
    (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add
      (R.le_trans (n1_add_le _ _) (R.add_le_add D (R.le_of_eqv_of_le (n1_sub_comm _ _) e1)))
      (R.le_of_eqv_of_le (n1_neg _) (R.le_of_eqv_of_le (n1_sub_comm _ _) e2))))
      (R.le_of_eqv_of_le (n1_neg _) t3)) ?_))
  have hn := sq_nonneg_n1 h
  generalize n1 h * n1 h = η at hn D ⊢
  exact R.le_of_eqv (RE.eqv [η]
    (e1 := .add (.add (.add (.mul (.const (qn B * qn (Cbd (2 * (2 * M))))) (.var 0)) (.const (invSucc n + invSucc n)))
      (.const (invSucc n + invSucc n))) (.mul (.const (invSucc n + invSucc n)) (.const (qn M))))
    (e2 := .add (.mul (.const (qn B * qn (Cbd (2 * (2 * M))))) (.var 0)) (.const (qn (4 + 2 * M) * invSucc n))) fun v => by
      show Q.Eqv (qn B * qn (Cbd (2 * (2 * M))) * v 0 + (invSucc n + invSucc n) + (invSucc n + invSucc n) +
          (invSucc n + invSucc n) * qn M)
        (qn B * qn (Cbd (2 * (2 * M))) * v 0 + qn (4 + 2 * M) * invSucc n)
      generalize v 0 = x; generalize qn B * qn (Cbd (2 * (2 * M))) = K; generalize invSucc n = e; pring)

/-- **Termwise differentiation**: `(Σ aₙ zⁿ)' = Σ (n+1) aₙ₊₁ zⁿ` on `n1 z ≤ M`, with the modulus `ω k = B C (k+1)`,
`C = Cbd (4M)`. -/
theorem psum_hasDeriv {a : Nat → C} {B : Nat} (hA : ExpCoeffs a B) {M : Nat} (hM : 1 ≤ M) :
    HasDerivOn (psum a B hA) (psum (dCoeffs a) B (dCoeffs_exp hA)) M (fun k => B * Cbd (2 * (2 * M)) * (k + 1)) := by
  intro k z h hz hh hs
  have hn := n1_nonneg h
  have hsq : R.Le (n1 h * n1 h) (R.ofQ (invSucc (B * Cbd (2 * (2 * M)) * (k + 1))) * n1 h) :=
    R.le_of_eqv_of_le (R.mul_comm _ _) (R.mul_le_mul_left hn hs) |> fun t => R.le_trans t (R.le_of_eqv (R.mul_comm _ _))
  refine R.le_trans (psum_rem hA hM hz hh) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg
    (Q.ofNat_nonneg _) (Q.ofNat_nonneg _))) hsq) ?_)
  generalize n1 h = η at hn ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [η]
    (e1 := .mul (.const (qn B * qn (Cbd (2 * (2 * M))))) (.mul (.const (invSucc (B * Cbd (2 * (2 * M)) * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (qn (B * Cbd (2 * (2 * M))) * invSucc (B * Cbd (2 * (2 * M)) * (k + 1)))) (.var 0)) fun v => by
      show Q.Eqv (qn B * qn (Cbd (2 * (2 * M))) * (invSucc (B * Cbd (2 * (2 * M)) * (k + 1)) * v 0))
        (qn (B * Cbd (2 * (2 * M))) * invSucc (B * Cbd (2 * (2 * M)) * (k + 1)) * v 0)
      generalize v 0 = x; generalize invSucc (B * Cbd (2 * (2 * M)) * (k + 1)) = i; generalize Cbd (2 * (2 * M)) = c; pring))
    (R.mul_le_mul_right_ofQ (Q.ofNat_mul_invSucc_le (Nat.le_succ _)) hn)

end C

end TDLean.PureReal
