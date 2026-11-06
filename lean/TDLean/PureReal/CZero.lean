/-
  TDLean.PureReal.CZero -- **H16: apartness from zero with a rate, and `1/z`, with no axioms at all** (the parts of
  `TDLean.Constructive.CxZero` and `CxZetaPole` the RH chain uses).

  * **Apart from zero** (`C.Apart0 z`) is data: a rate `k` with `n1 z ≥ 1/(k+1)`; `C.Apart z w` is `C.Apart0 (z − w)`.
  * `n1 z ≥ 1/(k+1)` gives `|z|² ≥ 1/(2(k+1)²)` (`C.normSq_lower`, from `(A + B)² ≤ 2(A² + B²)`), so the positivity
    data of `|z|²` (`C.normSqPB`, by `R.posBound_of_ge`) and **`1/z`** (`C.invA`, the reciprocal `C.inv` of the tower),
    with `z · (1/z) = 1` (`C.mul_invA`) and the bound **`n1 (1/z) ≤ 2(k+1)`** in the rate alone (`C.n1_invA_le`).
  * `exp z · exp (−z) = 1` (`C.exp_mul_exp_neg'`) and `1 ≤ X(B+1)` gives `X ≥ 1/(B+1)` (`R.lower_of_mul_ge`).

  Guards: `TDLean/Audit/PureRealWave54.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CCauchyPrep

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- **A lower bound gives positivity data**: `w ≥ 1/(e+1)` gives `wₘ ≥ 1/(2e+2)` from `m = 4e+3` on. -/
def R.posBound_of_ge {w : R} (e : Nat) (h : R.Le (R.ofQ (invSucc e)) w) : R.PosBound w where
  K := 4 * e + 3
  c := 2 * e + 1
  bound m hm := by
    have a : Q.Le (invSucc e) (w.seq m + (invSucc m + invSucc m)) := h m
    have hm' : 2 * (2 * e + 1) + 1 ≤ m := Nat.le_trans (Nat.le_of_eq (show 2 * (2 * e + 1) + 1 = 4 * e + 3 by nring)) hm
    have b : Q.Le (invSucc m + invSucc m) (invSucc (2 * e + 1)) :=
      Q.le_trans (Q.add_le_add (Q.invSucc_anti hm') (Q.invSucc_anti hm')) (Q.le_of_eqv (Q.invSucc_double _))
    have c := Q.le_trans a (Q.add_le_add (Q.le_refl _) b)
    have d := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.invSucc_double e)) c
    exact Q.le_of_add_le_add_right d

/-- `1 ≤ X (B+1)` gives `X ≥ 1/(B+1)`. -/
theorem R.lower_of_mul_ge {X : R} {B : Nat} (h : R.Le (R.ofQ 1) (X * R.ofQ (qn (B + 1)))) : R.Le (R.ofQ (invSucc B)) X :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc B)) (e2 := .mul (.const (invSucc B)) (.const 1)) fun _ =>
    show Q.Eqv (invSucc B) (invSucc B * 1) by generalize invSucc B = i; pring)
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg B)) h) (R.le_of_eqv (RE.eqv [X]
      (e1 := .mul (.const (invSucc B)) (.mul (.var 0) (.const (qn (B + 1))))) (e2 := .var 0) fun v => by
        show Q.Eqv (invSucc B * (v 0 * qn (B + 1))) (v 0)
        generalize v 0 = u; pring)))

theorem Q.abs_le_add_of {a e : Q} (h : Q.Le 0 (a + e)) (he : Q.Le 0 e) : Q.Le (Q.abs a) (a + (e + e)) := by
  have h1 : Q.Le a (0 + (a + (e + e))) := Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.add_nonneg he he))
    (show Q.Eqv (a + (e + e)) (0 + (a + (e + e))) by generalize a = x; generalize e = y; pring)
  have h2 : Q.Le 0 (a + (a + (e + e))) := Q.le_trans (Q.add_nonneg h h) (Q.le_of_eqv
    (show Q.Eqv ((a + e) + (a + e)) (a + (a + (e + e))) by generalize a = x; generalize e = y; pring))
  exact Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (a - 0) a by generalize a = x; pring)) (Q.abs_sub_le_of h1 h2)

/-- **`|x| = x` for `x ≥ 0`.** -/
theorem R.abs_of_nonneg' {x : R} (hx : R.Le (R.ofQ 0) x) : R.Eqv (R.abs x) x :=
  R.le_antisymm (R.le_of_eventually _ _ (fun j => 4 * j + 3) fun j m hm => by
    have h0 : Q.Le 0 (x.seq m + (invSucc m + invSucc m)) := hx m
    have hb : Q.Le ((invSucc m + invSucc m) + (invSucc m + invSucc m)) (invSucc j) :=
      Q.le_trans (Q.le_of_eqv (show Q.Eqv ((invSucc m + invSucc m) + (invSucc m + invSucc m)) (qn 4 * invSucc m) by
        generalize invSucc m = i; pring)) (Q.ofNat_mul_invSucc_le (Nat.le_trans (Nat.le_of_eq (show 4 * (j + 1) = 4 * j + 3 + 1 by nring)) (Nat.succ_le_succ hm)))
    exact Q.le_trans (Q.abs_le_add_of h0 (Q.two_inv_nonneg m)) (Q.add_le_add (Q.le_refl _) hb)) (R.le_abs_self' x)

namespace C

/-! ### Apartness from zero -/

/-- `z` is **apart from `0`**: a rate `k` with `n1 z ≥ 1/(k+1)`, as data. -/
structure Apart0 (z : C) where
  k : Nat
  bound : R.Le (R.ofQ (invSucc k)) (n1 z)

/-- `z` and `w` are apart: `z − w` is apart from `0`. -/
def Apart (z w : C) : Type := Apart0 (z + -w)

/-- Apartness respects equality. -/
def Apart0.congr {z w : C} (a : Apart0 z) (h : Eqv z w) : Apart0 w := ⟨a.k, R.le_of_le_of_eqv a.bound (n1_respects h)⟩

/-! ### `1/z` -/

theorem abs_sq_eqv (c : R) : R.Eqv (R.abs c * R.abs c) (c * c) :=
  RE.eqv [c] (e1 := .mul (.abs (.var 0)) (.abs (.var 0))) (e2 := .mul (.var 0) (.var 0)) fun v => by
    show Q.Eqv (Q.abs (v 0) * Q.abs (v 0)) (v 0 * v 0)
    exact Q.eqv_trans' (Q.eqv_symm' (Q.abs_mul _ _)) (Q.abs_of_nonneg (Q.sq_nonneg _))

theorem sq_le_two_sq (A B : R) : R.Le ((A + B) * (A + B)) ((A * A + B * B) + (A * A + B * B)) :=
  R.le_of_eqv_of_le (RE.eqv [A, B] (e1 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
    (e2 := .add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.const 0)) fun v => by
      show Q.Eqv ((v 0 + v 1) * (v 0 + v 1)) ((v 0 + v 1) * (v 0 + v 1) + 0)
      generalize v 0 = a; generalize v 1 = b; pring)
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.sq_nonneg (A + -B))) (RE.eqv [A, B]
      (e1 := .add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))))
      (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) fun v => by
        show Q.Eqv ((v 0 + v 1) * (v 0 + v 1) + (v 0 + -v 1) * (v 0 + -v 1)) ((v 0 * v 0 + v 1 * v 1) + (v 0 * v 0 + v 1 * v 1))
        generalize v 0 = a; generalize v 1 = b; pring))

theorem rate_sq_le (k : Nat) : Q.Le (invSucc (2 * k * k + 4 * k + 1)) (invSucc 1 * (invSucc k * invSucc k)) :=
  Q.le_of_eqv (by pring)

/-- **`|z|² ≥ 1/(2(k+1)²)`** for `n1 z = |re| + |im| ≥ 1/(k+1)`. -/
theorem normSq_lower {z : C} (a : Apart0 z) : R.Le (R.ofQ (invSucc (2 * a.k * a.k + 4 * a.k + 1))) (normSq z) := by
  have hAB : R.Le (R.ofQ (invSucc a.k)) (R.abs z.re + R.abs z.im) := a.bound
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (invSucc a.k)) := R.ofQ_le (Q.invSucc_nonneg _)
  have s1 := R.mul_le_mul_both hc0 hAB hc0 hAB
  have s2 := R.le_of_le_of_eqv (R.le_trans s1 (sq_le_two_sq _ _)) (R.add_respects
    (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)) (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)))
  have s3 := R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) s2
  show R.Le _ (z.re * z.re + z.im * z.im)
  generalize z.re * z.re + z.im * z.im = N at s3 ⊢
  refine R.le_trans (R.ofQ_le (rate_sq_le a.k)) (R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans
    (R.mul_respects (R.eqv_refl _) (R.ofQ_mulE _ _)) (R.ofQ_mulE _ _)))) (R.le_trans s3 (R.le_of_eqv (RE.eqv [N]
      (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by
        show Q.Eqv (invSucc 1 * (v 0 + v 0)) (v 0)
        generalize v 0 = u; pring))))

/-- The positivity data of `|z|²`. -/
def normSqPB {z : C} (a : Apart0 z) : CApart z := R.posBound_of_ge _ (normSq_lower a)

/-- **`1/z`**, for `z` apart from `0` with a rate. -/
def invA (z : C) (a : Apart0 z) : C := inv z (normSqPB a)

/-- **`z · (1/z) = 1`.** -/
theorem mul_invA (z : C) (a : Apart0 z) : Eqv (z * invA z a) (ofR (R.ofQ 1)) := mul_inv z (normSqPB a)

theorem n1_conj (z : C) : R.Eqv (n1 (conj z)) (n1 z) := R.add_respects (R.eqv_refl _) (R.abs_neg_eqv _)

/-- **`n1 (1/z) ≤ 2(k+1)`**, in the rate alone. -/
theorem n1_invA_le (z : C) (a : Apart0 z) : R.Le (n1 (invA z a)) (R.ofQ (qn (2 * (a.k + 1)))) := by
  have hI := R.inv_nonneg (normSqPB a)
  have hNI : R.Eqv (normSq z * R.inv (normSq z) (normSqPB a)) (R.ofQ 1) := R.mul_inv (normSq z) (normSqPB a)
  have hc : R.Le (R.ofQ (invSucc a.k)) (R.abs z.re + R.abs z.im) := a.bound
  have hX2 := R.le_of_le_of_eqv (sq_le_two_sq (R.abs z.re) (R.abs z.im)) (R.add_respects
    (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)) (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)))
  have hX0 : R.Le (R.ofQ 0) (R.abs z.re + R.abs z.im) := n1_nonneg z
  have hn : R.Le (n1 (invA z a)) ((R.abs z.re + R.abs z.im) * R.inv (normSq z) (normSqPB a)) :=
    R.le_trans (n1_mul_le _ _) (R.le_of_le_of_eqv (R.le_refl _) (R.mul_respects (n1_conj z)
      (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' hI))))
  refine R.le_trans hn ?_
  generalize R.inv (normSq z) (normSqPB a) = I at hI hNI ⊢
  unfold normSq at hNI
  generalize z.re * z.re + z.im * z.im = N at hNI hX2
  generalize R.abs z.re + R.abs z.im = X at hc hX2 hX0 ⊢
  generalize a.k = k at hc ⊢
  have hXI := R.mul_nonneg hX0 hI
  have h1 : R.Le (X * I * R.ofQ (invSucc k)) (R.ofQ 2) :=
    R.le_trans (R.mul_le_mul_left hXI hc) (R.le_trans (R.le_of_eqv (RE.eqv [X, I]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 0)) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) fun v => by
        show Q.Eqv (v 0 * v 1 * v 0) (v 0 * v 0 * v 1)
        generalize v 0 = a; generalize v 1 = b; pring))
      (R.le_trans (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hI hX2) (R.mul_comm _ _)))
        (R.le_of_eqv (R.eqv_trans (RE.eqv [N, I] (e1 := .mul (.add (.var 0) (.var 0)) (.var 1))
            (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) fun v => by
              show Q.Eqv ((v 0 + v 0) * v 1) (v 0 * v 1 + v 0 * v 1)
              generalize v 0 = a; generalize v 1 = b; pring)
          (R.eqv_trans (R.add_respects hNI hNI) (RE.eqv [] (e1 := .add (.const 1) (.const 1)) (e2 := .const 2) fun _ =>
            show Q.Eqv (1 + 1) 2 by decide))))))
  refine R.le_of_eqv_of_le (RE.eqv [X * I] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.const (invSucc k))) (.const (qn (k + 1)))) fun v => by
      show Q.Eqv (v 0) (v 0 * invSucc k * qn (k + 1))
      generalize v 0 = x; pring) ?_
  refine R.le_trans (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) h1)
    (R.mul_comm _ _))) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by pring))))

theorem exp_mul_exp_neg' (z : C) : Eqv (cexp z * cexp (-z)) (ofR (R.ofQ 1)) := cexp_mul_neg z

end C

end TDLean.PureReal
