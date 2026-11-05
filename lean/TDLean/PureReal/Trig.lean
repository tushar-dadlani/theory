/-
  TDLean.PureReal.Trig -- **C2: `cos` and `sin` on the reals with no axioms at all.**

  One construction for every power series with bounded coefficients, then two instances.
  * **Signed Taylor sums** `tys c q K = Σ_{k ≤ K} c k · q^k/k!` with `|c k| ≤ 1` (`CB c`): every bound
    of `exp` carries over with `M^k/k!` as the majorant — the tail bound (`tys_close`), the
    Lipschitz bound (`tys_lip`), the size bound (`abs_tys_le_Cbd`);
  * **`R.ser c x`**, read like `R.exp` (degree `deg M n`, index `expIdx M n`, `M = bound x`): regular,
    respects equality, `ser c 0 = c 0`, bounded on `[−M, M]`;
  * **the coefficients of the rotation**: `cs k = iᵏ` as a pair of rationals, by `cs 0 = (1, 0)` and
    `cs (k+1) = i · cs k = (−im, re)` (no `k mod 4`, whose lemmas use `propext`);
  * **`R.cos = ser (re ∘ cs)`, `R.sin = ser (im ∘ cs)`**: `cos 0 = 1`, `sin 0 = 0`, both respect
    equality and are bounded on every `[−M, M]`.

  The derivatives (`cos' = −sin`, `sin' = cos`) and `cos² + sin² = 1` come next (C3, C4).

  Guards: `TDLean/Audit/PureRealWave10.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.ExpDeriv
import TDLean.PureReal.Complex

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Signed Taylor sums -/

/-- `Σ_{k ≤ K} c k · q^k/k!`. -/
def tys (c : Nat → Q) (q : Q) : Nat → Q
  | 0 => c 0 * tm q 0
  | K + 1 => tys c q K + c (K + 1) * tm q (K + 1)

/-- Coefficients bounded by `1`. -/
def CB (c : Nat → Q) : Prop := ∀ k, Q.Le (Q.abs (c k)) 1

theorem abs_ctm_le {c : Nat → Q} (hc : CB c) {q : Q} {M : Nat} (hq : Q.Le (Q.abs q) (qn M)) (k : Nat) :
    Q.Le (Q.abs (c k * tm q k)) (tm (qn M) k) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
    (Q.le_of_le_of_eqv (Q.mul_le_mul (Q.abs_nonneg _) (hc k) (Q.abs_nonneg _) (abs_tm_le hq k)) (by pring))

/-- `|S_{K+d}(q) − S_K(q)| + T_K(M) ≤ T_{K+d}(M)` for `|q| ≤ M`. -/
theorem abs_tys_sub_le {c : Nat → Q} (hc : CB c) {q : Q} {M : Nat} (hq : Q.Le (Q.abs q) (qn M)) (K : Nat) :
    ∀ d, Q.Le (Q.abs (tys c q (K + d) - tys c q K) + tay (qn M) K) (tay (qn M) (K + d))
  | 0 => Q.le_of_le_of_eqv (Q.add_le_add (Q.abs_sub_self_le (Q.le_refl 0)) (Q.le_refl _)) (Q.zero_add _)
  | d + 1 => by
    have e : Q.Eqv (tys c q (K + d) + c (K + d + 1) * tm q (K + d + 1) - tys c q K)
        ((tys c q (K + d) - tys c q K) + c (K + d + 1) * tm q (K + d + 1)) := by pring
    have s1 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects e)) (Q.abs_add_le _ _)
    exact Q.le_trans (Q.le_of_le_of_eqv (Q.add_le_add s1 (Q.le_refl _)) (by pring))
      (Q.add_le_add (abs_tys_sub_le hc hq K d) (abs_ctm_le hc hq (K + d + 1)))

/-- **The tail bound**: `|S_L(q) − S_K(q)| ≤ M^K/K!` for `2M ≤ K ≤ L` and `|q| ≤ M`. -/
theorem tys_close {c : Nat → Q} (hc : CB c) {q : Q} {M : Nat} (hq : Q.Le (Q.abs q) (qn M)) {K L : Nat}
    (hK : 2 * M ≤ K) (hKL : K ≤ L) : Q.Le (Q.abs (tys c q L - tys c q K)) (tm (qn M) K) := by
  have w := TDLean.Factor.Pure.add_sub_of_le' hKL
  generalize L - K = d at w
  subst w
  have a := abs_tys_sub_le hc hq K d
  have b := Q.le_trans (Q.le_add_of_nonneg_right (tm_nonneg M (K + d))) (tay_tail hK d)
  exact Q.le_of_add_le_add_right (Q.le_of_le_of_eqv (Q.le_trans a b) (Q.add_comm _ _))

/-- `|c(k+1)a^{k+1}/(k+1)! − c(k+1)b^{k+1}/(k+1)!| ≤ (M^k/k!)|a − b|`. -/
theorem abs_ctm_sub {c : Nat → Q} (hc : CB c) {a b : Q} {M : Nat} (ha : Q.Le (Q.abs a) (qn M))
    (hb : Q.Le (Q.abs b) (qn M)) (k : Nat) :
    Q.Le (Q.abs (c (k + 1) * tm a (k + 1) - c (k + 1) * tm b (k + 1))) (tm (qn M) k * Q.abs (a - b)) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' <| Q.eqv_trans' (Q.abs_respects (show Q.Eqv (c (k + 1) * tm a (k + 1) - c (k + 1) * tm b (k + 1))
      (c (k + 1) * (tm a (k + 1) - tm b (k + 1))) by pring)) (Q.abs_mul _ _))
    (Q.le_of_le_of_eqv (Q.mul_le_mul (Q.abs_nonneg _) (hc _) (Q.abs_nonneg _) (abs_tm_sub ha hb k)) (by pring))

theorem abs_tys_sub_lip {c : Nat → Q} (hc : CB c) {a b : Q} {M : Nat} (ha : Q.Le (Q.abs a) (qn M))
    (hb : Q.Le (Q.abs b) (qn M)) :
    ∀ K, Q.Le (Q.abs (tys c a (K + 1) - tys c b (K + 1))) (tay (qn M) K * Q.abs (a - b))
  | 0 => Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (show Q.Eqv (tys c a (0 + 1) - tys c b (0 + 1))
      (c (0 + 1) * tm a (0 + 1) - c (0 + 1) * tm b (0 + 1)) by pring))) (abs_ctm_sub hc ha hb 0)
  | K + 1 => by
    have s := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (show Q.Eqv (tys c a (K + 1 + 1) - tys c b (K + 1 + 1))
      ((tys c a (K + 1) - tys c b (K + 1)) + (c (K + 2) * tm a (K + 2) - c (K + 2) * tm b (K + 2))) by pring)))
      (Q.abs_add_le _ _)
    exact Q.le_trans s (Q.le_of_le_of_eqv
      (Q.add_le_add (abs_tys_sub_lip hc ha hb K) (abs_ctm_sub hc ha hb (K + 1))) (by pring))

/-- **The Lipschitz bound**: `|S_K(a) − S_K(b)| ≤ C|a − b|` for `|a|, |b| ≤ M`, every `K`. -/
theorem tys_lip {c : Nat → Q} (hc : CB c) {a b : Q} {M : Nat} (ha : Q.Le (Q.abs a) (qn M))
    (hb : Q.Le (Q.abs b) (qn M)) :
    ∀ K, Q.Le (Q.abs (tys c a K - tys c b K)) (qn (Cbd M) * Q.abs (a - b))
  | 0 => Q.abs_sub_self_le (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.abs_nonneg _))
  | K + 1 => Q.le_trans (abs_tys_sub_lip hc ha hb K)
      (Q.mul_le_mul (tay_nonneg M K) (tay_le_Cbd M K) (Q.abs_nonneg _) (Q.le_refl _))

theorem abs_tys_le {c : Nat → Q} (hc : CB c) {q : Q} {M : Nat} (hq : Q.Le (Q.abs q) (qn M)) :
    ∀ K, Q.Le (Q.abs (tys c q K)) (tay (qn M) K)
  | 0 => abs_ctm_le hc hq 0
  | K + 1 => Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (abs_tys_le hc hq K) (abs_ctm_le hc hq _))

theorem abs_tys_le_Cbd {c : Nat → Q} (hc : CB c) {q : Q} {M : Nat} (hq : Q.Le (Q.abs q) (qn M)) (K : Nat) :
    Q.Le (Q.abs (tys c q K)) (qn (Cbd M)) :=
  Q.le_trans (abs_tys_le hc hq K) (tay_le_Cbd M K)

/-! ### The series on the reals -/

/-- **A power series with bounded coefficients on the reals**: `(ser c x)ₙ = S_{K n}(x_{p n})`, read
like `R.exp`. -/
def R.ser (c : Nat → Q) (hc : CB c) (x : R) : R where
  seq n := tys c (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) n)
  reg m n := by
    have hu := R.bound_spec x (expIdx (R.bound x) m)
    have hv := R.bound_spec x (expIdx (R.bound x) n)
    have t1 := Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tys_close hc hu (le_deg _ m) (Nat.le_add_right (deg (R.bound x) m) (deg (R.bound x) n))))
      (tm_deg_le _ m)
    have t2 := Q.le_trans (tys_lip hc hu hv (deg (R.bound x) m + deg (R.bound x) n))
      (Q.le_of_le_of_eqv (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) (Q.abs_nonneg _) (x.reg _ _))
        (Q.mul_add _ _ _))
    have t2' := Q.le_trans t2 (Q.add_le_add (lip_idx _ m) (lip_idx _ n))
    have t3 := Q.le_trans
      (tys_close hc hv (le_deg _ n) (Nat.le_add_left (deg (R.bound x) n) (deg (R.bound x) m)))
      (tm_deg_le _ n)
    have tri := Q.le_of_eqv_of_le
      (Q.eqv_symm' (Q.abs_respects (Q.sub_split3
        (tys c (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m))
        (tys c (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m + deg (R.bound x) n))
        (tys c (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) m + deg (R.bound x) n))
        (tys c (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) n)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    exact Q.le_of_le_of_eqv (Q.le_trans tri (Q.add_le_add t1 (Q.add_le_add t2' t3)))
      (Q.eqv_trans' (by pring) (Q.add_respects (Q.invSucc_double m) (Q.invSucc_double n)))

/-- **The series respects equality**, by Bishop's criterion with `N j = 8C(j+1)`. -/
theorem R.ser_respects {c : Nat → Q} (hc : CB c) {x x' : R} (hx : R.Eqv x x') :
    R.Eqv (R.ser c hc x) (R.ser c hc x') :=
  R.eqv_of_eventually _ _ (fun j => 8 * Cbd (R.bound x + R.bound x') * (j + 1)) fun j m hm => by
    show Q.Le (Q.abs (tys c (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m) -
      tys c (x'.seq (expIdx (R.bound x') m)) (deg (R.bound x') m))) (invSucc j)
    have hm' : 8 * Cbd (R.bound x + R.bound x') * (j + 1) ≤ m := hm
    have hC : 1 ≤ Cbd (R.bound x + R.bound x') := Q.ceilQ_pos _
    generalize hCdef : Cbd (R.bound x + R.bound x') = C at hC hm'
    have hu := R.bound_spec x (expIdx (R.bound x) m)
    have hu' := R.bound_spec x' (expIdx (R.bound x') m)
    have hu2 : Q.Le (Q.abs (x.seq (expIdx (R.bound x) m))) (qn (R.bound x + R.bound x')) :=
      Q.le_trans hu (Q.ofZ_le (Z.ofNat_le (Nat.le_add_right _ _)))
    have hu2' : Q.Le (Q.abs (x'.seq (expIdx (R.bound x') m))) (qn (R.bound x + R.bound x')) :=
      Q.le_trans hu' (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left _ _)))
    have t1 := Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tys_close hc hu (le_deg _ m) (Nat.le_add_right (deg (R.bound x) m) (deg (R.bound x') m))))
      (tm_deg_le _ m)
    have t3 := Q.le_trans
      (tys_close hc hu' (le_deg _ m) (Nat.le_add_left (deg (R.bound x') m) (deg (R.bound x) m)))
      (tm_deg_le _ m)
    have h8 : 4 * C * (2 * j + 1 + 1) ≤ m + 1 := by
      rw [show 4 * C * (2 * j + 1 + 1) = 8 * C * (j + 1) by nring]
      exact Nat.le_succ_of_le hm'
    have hm2 : 2 * j + 1 ≤ m := by
      have h1 : 2 * j + 1 ≤ 8 * C * (j + 1) := by
        have := Nat.mul_le_mul_right (j + 1) (Nat.mul_le_mul_left 8 hC)
        rw [show 8 * 1 * (j + 1) = 2 * j + 1 + (6 * j + 7) by nring] at this
        exact Nat.le_trans (Nat.le_add_right _ _) this
      exact Nat.le_trans h1 hm'
    have t2 := tys_lip hc hu2 hu2' (deg (R.bound x) m + deg (R.bound x') m)
    rw [hCdef] at t2
    have t2b := Q.le_trans (Q.le_trans t2 (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
      (Q.abs_nonneg _) (R.cross_close hx (le_expIdx _ m) (le_expIdx _ m))))
      (Q.le_of_le_of_eqv (Q.le_refl _) (err4_eqv C m))
    have t2c := Q.le_trans t2b (Q.ofNat_mul_invSucc_le h8)
    have tri := Q.le_of_eqv_of_le
      (Q.eqv_symm' (Q.abs_respects (Q.sub_split3
        (tys c (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m))
        (tys c (x.seq (expIdx (R.bound x) m)) (deg (R.bound x) m + deg (R.bound x') m))
        (tys c (x'.seq (expIdx (R.bound x') m)) (deg (R.bound x) m + deg (R.bound x') m))
        (tys c (x'.seq (expIdx (R.bound x') m)) (deg (R.bound x') m)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    have tot := Q.le_of_le_of_eqv (Q.le_trans tri (Q.add_le_add t1 (Q.add_le_add t2c t3)))
      (Q.eqv_trans' (show Q.Eqv (invSucc (2 * m + 1) + (invSucc (2 * j + 1) + invSucc (2 * m + 1)))
        ((invSucc (2 * m + 1) + invSucc (2 * m + 1)) + invSucc (2 * j + 1)) by pring)
        (Q.add_respects (Q.invSucc_double m) (Q.eqv_refl' _)))
    exact Q.le_of_le_of_eqv (Q.le_trans tot (Q.add_le_add (Q.invSucc_anti hm2) (Q.le_refl _)))
      (Q.invSucc_double j)

theorem tys_zero (c : Nat → Q) : ∀ K, Q.Eqv (tys c 0 K) (c 0)
  | 0 => by show Q.Eqv (c 0 * tm 0 0) (c 0); pring
  | K + 1 => Q.eqv_trans' (Q.add_respects (tys_zero c K) (show Q.Eqv (c (K + 1) * tm 0 (K + 1)) 0 by pring)) (by pring)

/-- **The series at `0` is its constant coefficient.** -/
theorem R.ser_zero {c : Nat → Q} (hc : CB c) : R.Eqv (R.ser c hc (R.ofQ 0)) (R.ofQ (c 0)) := fun n =>
  Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm' (tys_zero c _)) (Q.eqv_refl' _)))
    (Q.abs_sub_self_le (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

/-- **The series is bounded** on `[−M, M]` by `Cbd (M + 2)`. -/
theorem R.ser_bounded {c : Nat → Q} (hc : CB c) (M : Nat) :
    ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (R.abs (R.ser c hc y)) (R.ofQ (qn (Cbd (M + 2)))) :=
  fun _ hy n => Q.le_trans (abs_tys_le_Cbd hc (read_le hy _) _)
    (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

/-! ### The rotation: `cos` and `sin` -/

/-- **`iᵏ` as a pair of rationals**: `cs 0 = (1, 0)`, `cs (k+1) = i · cs k = (−im, re)`. -/
def cs : Nat → Q × Q
  | 0 => (1, 0)
  | k + 1 => (-(cs k).2, (cs k).1)

/-- The coefficients of `cos`: `1, 0, −1, 0, …`. -/
def cosC (k : Nat) : Q := (cs k).1
/-- The coefficients of `sin`: `0, 1, 0, −1, …`. -/
def sinC (k : Nat) : Q := (cs k).2

theorem cs_bound : ∀ k, Q.Le (Q.abs (cs k).1) 1 ∧ Q.Le (Q.abs (cs k).2) 1
  | 0 => ⟨by decide, by decide⟩
  | k + 1 => ⟨Q.le_of_eqv_of_le (Q.abs_neg _) (cs_bound k).2, (cs_bound k).1⟩

theorem cosC_bd : CB cosC := fun k => (cs_bound k).1
theorem sinC_bd : CB sinC := fun k => (cs_bound k).2

/-- The shift of the coefficients is multiplication by `i`: `cos` coefficients shift to `−sin`'s,
`sin` coefficients to `cos`'s (the derivatives, C3). -/
theorem cosC_succ (k : Nat) : cosC (k + 1) = -sinC k := rfl
theorem sinC_succ (k : Nat) : sinC (k + 1) = cosC k := rfl

/-- **`cos`**. -/
def R.cos (x : R) : R := R.ser cosC cosC_bd x
/-- **`sin`**. -/
def R.sin (x : R) : R := R.ser sinC sinC_bd x

theorem R.cos_respects {x x' : R} (h : R.Eqv x x') : R.Eqv (R.cos x) (R.cos x') := R.ser_respects _ h
theorem R.sin_respects {x x' : R} (h : R.Eqv x x') : R.Eqv (R.sin x) (R.sin x') := R.ser_respects _ h

/-- **`cos 0 = 1`.** -/
theorem R.cos_zero : R.Eqv (R.cos (R.ofQ 0)) (R.ofQ 1) := R.ser_zero cosC_bd
/-- **`sin 0 = 0`.** -/
theorem R.sin_zero : R.Eqv (R.sin (R.ofQ 0)) (R.ofQ 0) := R.ser_zero sinC_bd

theorem R.cos_bounded (M : Nat) :
    ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (R.abs (R.cos y)) (R.ofQ (qn (Cbd (M + 2)))) :=
  R.ser_bounded cosC_bd M
theorem R.sin_bounded (M : Nat) :
    ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (R.abs (R.sin y)) (R.ofQ (qn (Cbd (M + 2)))) :=
  R.ser_bounded sinC_bd M

end TDLean.PureReal
