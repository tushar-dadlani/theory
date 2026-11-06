/-
  TDLean.PureReal.CSeries -- **H9: limits in `ℂ` and power series of `exp` type, with no axioms at all** (the port of
  `TDLean.Constructive.CxSeries`).

  * **`C.CauchySeq`**: complex numbers `zᵢ` with a modulus `μ` (`n1 (zᵢ − zⱼ) ≤ 1/(k+1)` from `μ k` on);
    **`C.CauchySeq.lim`** takes the limit part by part, within `2/(k+1)` from `μ k` on (`C.CauchySeq.lim_spec`);
    limits of equal sequences are equal (`C.CauchySeq.lim_eqv`).
  * **`C.psum a z = Σ aₙ zⁿ`** for coefficients with `n1 aₙ ≤ B/n!` (`C.ExpCoeffs`, convergent on all of `ℂ`): the
    partial sums satisfy `n1 (S_L − S_K) ≤ B Mᴷ/K!` for `n1 z ≤ M`, `2M ≤ K ≤ L` (`C.psum_close`), which gives the
    modulus; `psum` respects equality and the partial sums approximate it (`C.psum_spec`).

  Guards: `TDLean/Audit/PureRealWave47.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CHolo

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- `|x − y| ≤ 1/(k+1)` from `Near k x y`. -/
theorem R.abs_le_of_near {x y : R} {k : Nat} (h : R.Near k x y) : R.Le (R.abs (x + -y)) (R.ofQ (invSucc k)) := by
  have h1 := R.add_le_add (R.le_of_near h) (R.le_refl (-y))
  have h2 := R.add_le_add (R.le_of_near (R.near_symm h)) (R.le_refl (-y + -R.ofQ (invSucc k)))
  have up : R.Le (x + -y) (R.ofQ (invSucc k)) := R.le_of_le_of_eqv h1
    (RE.eqv [y] (e1 := .add (.add (.var 0) (.const (invSucc k))) (.neg (.var 0))) (e2 := .const (invSucc k)) fun v => by
      show Q.Eqv (v 0 + invSucc k + -v 0) (invSucc k)
      generalize v 0 = b; generalize invSucc k = i; pring)
  have lo : R.Le (R.ofQ (-invSucc k)) (x + -y) := R.le_of_eqv_of_le
    (RE.eqv [y] (e1 := .const (-invSucc k)) (e2 := .add (.var 0) (.add (.neg (.var 0)) (.neg (.const (invSucc k))))) fun v => by
      show Q.Eqv (-invSucc k) (v 0 + (-v 0 + -invSucc k))
      generalize v 0 = b; generalize invSucc k = i; pring)
    (R.le_of_le_of_eqv h2 (RE.eqv [x, y] (e1 := .add (.add (.var 0) (.const (invSucc k))) (.add (.neg (.var 1)) (.neg (.const (invSucc k)))))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by
        show Q.Eqv (v 0 + invSucc k + (-v 1 + -invSucc k)) (v 0 + -v 1)
        generalize v 0 = a; generalize v 1 = b; generalize invSucc k = i; pring))
  exact R.abs_le_of_two lo up

namespace C

/-! ### Limits in `ℂ` -/

/-- **A Cauchy sequence in `ℂ`**, with its modulus as data. -/
structure CauchySeq where
  zs : Nat → C
  μ : Nat → Nat
  cauchy : ∀ k i j, μ k ≤ i → μ k ≤ j → R.Le (n1 (zs i + -zs j)) (R.ofQ (invSucc k))

namespace CauchySeq

def reSeq (s : CauchySeq) : TDLean.PureReal.CauchySeq where
  xs i := (s.zs i).re
  μ := s.μ
  cauchy k i j hi hj := R.near_of_abs (R.le_trans (re_le_n1 (s.zs i + -s.zs j)) (s.cauchy k i j hi hj))

def imSeq (s : CauchySeq) : TDLean.PureReal.CauchySeq where
  xs i := (s.zs i).im
  μ := s.μ
  cauchy k i j hi hj := R.near_of_abs (R.le_trans (im_le_n1 (s.zs i + -s.zs j)) (s.cauchy k i j hi hj))

/-- **The limit**, part by part. -/
def lim (s : CauchySeq) : C := ⟨s.reSeq.lim, s.imSeq.lim⟩

/-- **The limit is the limit**: from `μ k` on, `n1 (zᵢ − lim) ≤ 2/(k+1)`. -/
theorem lim_spec (s : CauchySeq) (k i : Nat) (hi : s.μ k ≤ i) :
    R.Le (n1 (s.zs i + -s.lim)) (R.ofQ (invSucc k + invSucc k)) :=
  R.le_trans (R.add_le_add (R.abs_le_of_near (s.reSeq.lim_spec k i hi)) (R.abs_le_of_near (s.imSeq.lim_spec k i hi)))
    (R.le_of_eqv R.ofQ_add)

end CauchySeq

/-- `n1 z ≤ 0` gives `z = 0`. -/
theorem eqv_zero_of_n1 {z : C} (h : R.Le (n1 z) (R.ofQ 0)) : Eqv z (ofR (R.ofQ 0)) :=
  ⟨R.eqv_zero_of_abs_le (R.le_trans (re_le_n1 z) h), R.eqv_zero_of_abs_le (R.le_trans (im_le_n1 z) h)⟩

def subbackR : CE := .add (.add (.var 0) (.neg (.var 1))) (.var 1)

/-- `n1 (z − w) ≤ 0` gives `z = w`. -/
theorem eqv_of_n1_sub {z w : C} (h : R.Le (n1 (z + -w)) (R.ofQ 0)) : Eqv z w := by
  have e : Eqv ((CE.var 0).toC [z, w]) (subbackR.toC [z, w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact eqv_trans e (eqv_trans (add_respects (eqv_zero_of_n1 h) (eqv_refl w)) (zero_add' w))

def ssL : CE := .add (.var 0) (.neg (.var 2))
def ssR : CE := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))

theorem sub_split_eqv (a b c : C) : Eqv (a + -c) ((a + -b) + (b + -c)) := by
  have e : Eqv (ssL.toC [a, b, c]) (ssR.toC [a, b, c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def negsubL : CE := .neg (.add (.var 0) (.neg (.var 1)))
def negsubR : CE := .add (.var 1) (.neg (.var 0))

theorem n1_sub_comm (a b : C) : R.Eqv (n1 (a + -b)) (n1 (b + -a)) := by
  have e : Eqv (negsubL.toC [a, b]) (negsubR.toC [a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact R.eqv_trans (R.eqv_symm (n1_neg _)) (n1_respects e)

/-- **Limits of equal sequences are equal.** -/
theorem CauchySeq.lim_eqv (s t : CauchySeq) (h : ∀ i, Eqv (s.zs i) (t.zs i)) : Eqv s.lim t.lim := by
  have bnd : ∀ k, R.Le (n1 (s.lim + -t.lim)) (R.ofQ (qn 4 * invSucc k)) := fun k => by
    have a := s.lim_spec k (s.μ k + t.μ k) (Nat.le_add_right _ _)
    have b := t.lim_spec k (s.μ k + t.μ k) (Nat.le_add_left _ _)
    refine R.le_of_eqv_of_le (n1_respects (sub_split_eqv _ (s.zs (s.μ k + t.μ k)) _))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (n1_sub_comm _ _) a)
        (R.le_of_eqv_of_le (n1_respects (add_respects (h _) (eqv_refl _))) b)) (R.le_of_eqv (R.eqv_trans R.ofQ_add
          (R.ofQ_eqv (by generalize invSucc k = i; pring))))))
  generalize s.lim = A at bnd ⊢
  generalize t.lim = B at bnd ⊢
  exact ⟨R.eqv_of_small 4 fun k => R.le_trans (re_le_n1 (A + -B)) (bnd k),
    R.eqv_of_small 4 fun k => R.le_trans (im_le_n1 (A + -B)) (bnd k)⟩

/-! ### Power series -/

/-- `zⁿ`. -/
def pow (z : C) : Nat → C
  | 0 => ofR (R.ofQ 1)
  | n + 1 => pow z n * z

/-- The partial sums `Σ_{n ≤ N} aₙ zⁿ`. -/
def psumN (a : Nat → C) (z : C) : Nat → C
  | 0 => a 0 * pow z 0
  | N + 1 => psumN a z N + a (N + 1) * pow z (N + 1)

theorem pow_respects {z z' : C} (h : Eqv z z') : ∀ n, Eqv (pow z n) (pow z' n)
  | 0 => eqv_refl _
  | n + 1 => mul_respects (pow_respects h n) h

theorem psumN_respects (a : Nat → C) {z z' : C} (h : Eqv z z') : ∀ N, Eqv (psumN a z N) (psumN a z' N)
  | 0 => mul_respects (eqv_refl _) (pow_respects h 0)
  | N + 1 => add_respects (psumN_respects a h N) (mul_respects (eqv_refl _) (pow_respects h _))

/-- **`n1 (zⁿ) ≤ Mⁿ`** for `n1 z ≤ M`. -/
theorem pow_bound {z : C} {M : Nat} (hz : R.Le (n1 z) (R.ofQ (qn M))) : ∀ n, R.Le (n1 (pow z n)) (R.ofQ (qn (M ^ n)))
  | 0 => R.le_of_eqv_of_le n1_ofR_one (R.ofQ_le (show Q.Le 1 (qn 1) by decide))
  | n + 1 => R.le_trans (n1_mul_le_ofQ (pow_bound hz n)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hz)
      (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (qn (M ^ n) * qn M) (qn (M ^ n * M)) by
        generalize M ^ n = p; pring)))))

/-- Coefficients of `exp` type: `n1 aₙ ≤ B/n!`. -/
def ExpCoeffs (a : Nat → C) (B : Nat) : Prop := ∀ n, R.Le (n1 (a n)) (R.ofQ (qn B * tm (qn 1) n))

theorem tm_scale_nat (M : Nat) : ∀ n, Q.Eqv (qn (M ^ n) * tm (qn 1) n) (tm (qn M) n)
  | 0 => show Q.Eqv (qn 1 * 1) 1 by decide
  | n + 1 => by
    show Q.Eqv (qn (M ^ n * M) * (tm (qn 1) n * qn 1 * invSucc n)) (tm (qn M) n * qn M * invSucc n)
    refine Q.eqv_trans' ?_ (Q.mul_respects (Q.mul_respects (tm_scale_nat M n) (Q.eqv_refl' _)) (Q.eqv_refl' _))
    generalize M ^ n = p; generalize tm (qn 1) n = t; generalize invSucc n = i; pring

/-- **The terms**: `n1 (aₙ zⁿ) ≤ B Mⁿ/n!`. -/
theorem term_bound {a : Nat → C} {B M : Nat} (hA : ExpCoeffs a B) {z : C} (hz : R.Le (n1 z) (R.ofQ (qn M))) (n : Nat) :
    R.Le (n1 (a n * pow z n)) (R.ofQ (qn B * tm (qn M) n)) :=
  R.le_trans (n1_mul_le_ofQ (hA n)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) (tm_nonneg 1 n)))
    (pow_bound hz n)) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (Q.eqv_trans'
      (show Q.Eqv (qn B * tm (qn 1) n * qn (M ^ n)) (qn B * (qn (M ^ n) * tm (qn 1) n)) by
        generalize qn B = b; generalize tm (qn 1) n = t; generalize qn (M ^ n) = p; pring)
      (Q.mul_respects (Q.eqv_refl' _) (tm_scale_nat M n)))))))

def pstepL : CE := .add (.add (.var 0) (.var 2)) (.neg (.var 1))
def pstepR : CE := .add (.add (.var 0) (.neg (.var 1))) (.var 2)

theorem psum_step_eqv (S T t : C) : Eqv ((S + t) + -T) ((S + -T) + t) := by
  have e : Eqv (pstepL.toC [S, T, t]) (pstepR.toC [S, T, t]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def subselfL : CE := .add (.var 0) (.neg (.var 0))

/-- **The tail**: `n1 (S_{K+d} − S_K) ≤ B (T_{K+d}(M) − T_K(M))`. -/
theorem psum_tail {a : Nat → C} {B M : Nat} (hA : ExpCoeffs a B) {z : C} (hz : R.Le (n1 z) (R.ofQ (qn M))) (K : Nat) :
    ∀ d, R.Le (n1 (psumN a z (K + d) + -psumN a z K)) (R.ofQ (qn B * (tay (qn M) (K + d) + -tay (qn M) K)))
  | 0 => by
    have e : Eqv (subselfL.toC [psumN a z K]) ((CE.ofQ 0).toC [psumN a z K]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact R.le_of_eqv_of_le (n1_zero_eqv e) (R.ofQ_le (Q.le_of_eqv (by generalize tay (qn M) K = T; pring)))
  | d + 1 => by
    refine R.le_of_eqv_of_le (n1_respects (psum_step_eqv _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add (psum_tail hA hz K d) (term_bound hA hz _)) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_)))))
    show Q.Eqv _ (qn B * ((tay (qn M) (K + d) + tm (qn M) (K + d + 1)) + -tay (qn M) K))
    generalize tay (qn M) (K + d) = A; generalize tm (qn M) (K + d + 1) = T; generalize tay (qn M) K = D
    generalize qn B = b; pring

/-- `n1 (S_L − S_K) ≤ B Mᴷ/K!` for `2M ≤ K ≤ L`. -/
theorem psum_close {a : Nat → C} {B M : Nat} (hA : ExpCoeffs a B) {z : C} (hz : R.Le (n1 z) (R.ofQ (qn M)))
    {K L : Nat} (hK : 2 * M ≤ K) (hKL : K ≤ L) : R.Le (n1 (psumN a z L + -psumN a z K)) (R.ofQ (qn B * tm (qn M) K)) := by
  obtain ⟨d, rfl⟩ := le_split hKL
  exact R.le_trans (psum_tail hA hz K d) (R.ofQ_le (Q.mul_le_mul_left' (Q.ofNat_nonneg _)
    (Q.le_trans (Q.le_abs_self _) (tay_close (Q.le_of_eqv (Q.abs_of_nonneg (Q.ofNat_nonneg M))) hK (Nat.le_add_right K d)))))

/-- The modulus of the partial sums: `μ k = deg M (B (k+1))`. -/
def psumμ (B M k : Nat) : Nat := deg M (B * (k + 1))

theorem psum_err {B M k K : Nat} (hK : psumμ B M k ≤ K) : Q.Le (qn B * tm (qn M) K) (invSucc k) := by
  obtain ⟨d, rfl⟩ := le_split hK
  refine Q.le_trans (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.le_trans (tm_anti (le_deg _ _) d) (tm_deg_le _ _)))
    (Q.ofNat_mul_invSucc_le (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ 1))))

/-- The partial sums as a Cauchy sequence, for `n1 z ≤ M`. -/
def psumSeq (a : Nat → C) (B M : Nat) (hA : ExpCoeffs a B) (z : C) (hz : R.Le (n1 z) (R.ofQ (qn M))) : CauchySeq where
  zs := psumN a z
  μ := psumμ B M
  cauchy k i j hi hj := by
    cases Nat.decLe j i with
    | isTrue h => exact R.le_trans (psum_close hA hz (Nat.le_trans (le_deg _ _) hj) h) (R.ofQ_le (psum_err hj))
    | isFalse h =>
      exact R.le_of_eqv_of_le (n1_sub_comm _ _) (R.le_trans (psum_close hA hz
        (Nat.le_trans (le_deg _ _) hi) (Nat.le_of_lt (Nat.lt_of_not_le h))) (R.ofQ_le (psum_err hi)))

/-- **`Σ aₙ zⁿ`**, for coefficients of `exp` type, on all of `ℂ`. -/
def psum (a : Nat → C) (B : Nat) (hA : ExpCoeffs a B) (z : C) : C :=
  (psumSeq a B (cxM z) hA z (n1_le_cxM z)).lim

/-- **The partial sums approximate the sum**: `n1 (S_N − Σ) ≤ 2/(k+1)` from `μ k` on. -/
theorem psum_spec {a : Nat → C} {B : Nat} (hA : ExpCoeffs a B) (z : C) (k N : Nat) (hN : psumμ B (cxM z) k ≤ N) :
    R.Le (n1 (psumN a z N + -psum a B hA z)) (R.ofQ (invSucc k + invSucc k)) :=
  (psumSeq a B (cxM z) hA z (n1_le_cxM z)).lim_spec k N hN

/-- **`Σ aₙ zⁿ` respects equality.** -/
theorem psum_respects {a : Nat → C} {B : Nat} (hA : ExpCoeffs a B) {z z' : C} (h : Eqv z z') :
    Eqv (psum a B hA z) (psum a B hA z') :=
  CauchySeq.lim_eqv _ _ (psumN_respects a h)

end C

end TDLean.PureReal
