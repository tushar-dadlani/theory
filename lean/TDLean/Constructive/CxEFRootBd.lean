/-
  TDLean.Constructive.CxEFRootBd -- **EF5a: roots of a monic polynomial are bounded by its coefficients**.

  If every coefficient of a monic `p` has `‖aₖ‖ ≤ A`, then `‖p(x)‖ ≥ 1` once `‖x‖ ≥ 4(A+1)` (`Cx.horner_low`), by
  induction along Horner's scheme `p(x) = a₀ + x·q(x)`: `‖x q(x)‖ ≥ ‖x‖‖q(x)‖/2 ≥ 2(A+1)` (via `normSq`, exactly
  multiplicative) and `‖a₀‖ ≤ A`. So every root has `‖z‖ ≤ 4(A+1)`, whatever the degree (`Cx.root_le`), and with
  the computable coefficient bound `Cx.pBd` every root of `pfactor` is bounded by data (`Cx.pfactor_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFLogd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`‖xy‖ ≥ ‖x‖ ‖y‖/2`** in the form needed: `‖x‖ ≥ R₀`, `‖y‖ ≥ 1` give `‖xy‖ ≥ R₀/2`. -/
theorem norm_mul_low {x y : Cx} {R0 : Nat} (hR0 : 1 ≤ R0) (hx : R.Le (R.ofQ (mq R0)) (norm x))
    (hy : R.Le (R.ofQ 1) (norm y)) : R.Le (R.ofQ (mq R0 * invSucc 1)) (norm (x * y)) := by
  have h0 : Q.Le 0 (mq R0) := ofInt_nonneg _
  have h1 : Q.Le 0 1 := by unfold Q.Le; decide
  have a1 := rmul_le2 hx hx (norm_nonneg _) (R.ofQ_le h0)
  have a2 := rmul_le2 hy hy (norm_nonneg _) (R.ofQ_le h1)
  have a12 := rmul_le2 a1 a2 (R.mul_nonneg (norm_nonneg x) (norm_nonneg x)) (R.mul_nonneg (R.ofQ_le h1) (R.ofQ_le h1))
  have b := rmul_le2 (norm_sq_le_two x) (norm_sq_le_two y) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (normSq_nonneg x))
    (R.mul_nonneg (norm_nonneg y) (norm_nonneg y))
  have c := R.le_of_eqv_of_le (R.eqv_symm (normSq_mul x y)) (normSq_le_norm_sq (x * y))
  have s1 : R.Le (R.ofQ (mq R0) * R.ofQ (mq R0) * (R.ofQ 1 * R.ofQ 1)) (R.ofQ (mq 4) * (norm (x * y) * norm (x * y))) :=
    R.le_trans a12 (R.le_trans b (R.le_trans (R.le_of_eqv (RE.eqv [normSq x, normSq y]
      (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
      (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 1))) fun v => by qrpr)) (R.mul_le_mul_ofQ (ofInt_nonneg 4) c)))
  have hq : 0 < (mq R0 * invSucc 1).num := by
    show (0 : Int) < ((R0 : Nat) : Int) * 1; omega
  refine R.ge_of_sq_ge_q hq (norm_nonneg _) (R.le_trans (R.le_of_eqv ?_)
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 3) s1) (R.le_of_eqv ?_)))
  · exact RE.eqv [] (e1 := .mul (.const (mq R0 * invSucc 1)) (.const (mq R0 * invSucc 1)))
      (e2 := .mul (.const (invSucc 3)) (.mul (.mul (.const (mq R0)) (.const (mq R0))) (.mul (.const 1) (.const 1))))
      fun v => by qrpr
  · exact RE.eqv [norm (x * y)] (e1 := .mul (.const (invSucc 3)) (.mul (.const (mq 4)) (.mul (.var 0) (.var 0))))
      (e2 := .mul (.var 0) (.var 0)) fun v => by qrpr

theorem horner_base (a x : Cx) : Eqv (peval [a] x) a :=
  ⟨RE.eqv [a.re, x.re, x.im] (e1 := .add (.var 0) (.add (.mul (.var 1) (.const 0)) (.neg (.mul (.var 2) (.const 0)))))
    (e2 := .var 0) fun v => by qrpr,
   RE.eqv [a.im, x.re, x.im] (e1 := .add (.var 0) (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.const 0))))
    (e2 := .var 0) fun v => by qrpr⟩

theorem aw_alg (a w : Cx) : Eqv (a + w + -w) a :=
  ⟨RE.eqv [a.re, w.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qrpr,
   RE.eqv [a.im, w.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qrpr⟩

theorem norm_one_eqv : R.Eqv (norm (ofR (R.ofQ 1))) (R.ofQ 1) :=
  R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))

/-- **Horner's lower bound**: a monic `p` with coefficients `‖aₖ‖ ≤ A` has `‖p(x)‖ ≥ 1` for `‖x‖ ≥ 4(A+1)`. -/
theorem horner_low {A : Nat} {x : Cx} (hx : R.Le (R.ofQ (mq (4 * (A + 1)))) (norm x)) :
    ∀ (n : Nat) (p : List Cx), p.length = n + 1 → Eqv (pcoef p n) (ofR (R.ofQ 1)) →
      (∀ k, R.Le (norm (pcoef p k)) (R.ofQ (mq A))) → R.Le (R.ofQ 1) (norm (peval p x))
  | 0, [a], _, hl, _ => R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects (eqv_trans (horner_base a x) hl)) norm_one_eqv))
  | 0, [], h, _, _ => absurd h (by simp only [List.length_nil]; omega)
  | 0, _ :: _ :: _, h, _, _ => absurd h (by simp only [List.length_cons]; omega)
  | _ + 1, [], h, _, _ => absurd h (by simp only [List.length_nil]; omega)
  | n + 1, a :: q, hlen, hl, hA => by
    have hq : q.length = n + 1 := by simp only [List.length_cons] at hlen; omega
    have ih := horner_low hx n q hq hl fun k => hA (k + 1)
    have hxq := norm_mul_low (by omega) hx ih
    have ha : R.Le (norm a) (R.ofQ (mq A)) := hA 0
    have low := sub_le_norm (a := a + x * peval q x) (b := x * peval q x) (e := norm a)
      (R.le_of_eqv (norm_respects (aw_alg a _)))
    refine R.le_trans ?_ low
    refine R.le_trans (R.ofQ_le (q := mq (4 * (A + 1)) * invSucc 1 + -mq A) ?_)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (4 * (A + 1)) * invSucc 1 + -mq A))
        (e2 := .add (.const (mq (4 * (A + 1)) * invSucc 1)) (.neg (.const (mq A)))) fun _ => Q.eqv_refl _))
        (R.add_le_add hxq (R.neg_le_neg ha)))
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

/-- **Every root of a monic `p` has `‖z‖ ≤ 4(A+1)`**, `A` a bound for the coefficients. -/
theorem root_le {n A : Nat} {p : List Cx} (hlen : p.length = n + 1) (hl : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hA : ∀ k, R.Le (norm (pcoef p k)) (R.ofQ (mq A))) {z : Cx} (hz : Eqv (peval p z) (ofR (R.ofQ 0))) :
    R.Le (norm z) (R.ofQ (mq (4 * (A + 1)))) :=
  R.le_of_le_imp fun h => by
    have h1 := R.le_of_le_of_eqv (horner_low h n p hlen hl hA) (norm_zero_eqv hz)
    exact absurd (R.ofQ_le_reflect h1) (by unfold Q.Le; decide)

/-- A computable bound for all coefficients. -/
def pBd : List Cx → Nat
  | [] => 0
  | a :: p => cxM a + pBd p

theorem pcoef_le_pBd : ∀ (p : List Cx) (k : Nat), R.Le (norm (pcoef p k)) (R.ofQ (mq (pBd p)))
  | [], _ => zero_le_mq0
  | a :: p, 0 => R.le_trans (norm_le_cxM a) (mq_cast_le (Nat.le_add_right _ _))
  | a :: p, k + 1 => R.le_trans (pcoef_le_pBd p k) (mq_cast_le (Nat.le_add_left _ _))

/-- **The roots of `pfactor` are bounded by data.** -/
theorem pfactor_le {n : Nat} {p : List Cx} (hlen : p.length = n + 1) (hl : Eqv (pcoef p n) (ofR (R.ofQ 1))) :
    ∀ z ∈ (pfactor n p hlen hl).1, R.Le (norm z) (R.ofQ (mq (4 * (pBd p + 1)))) :=
  fun z hz => root_le hlen hl (pcoef_le_pBd p) (pfactor_root hlen hl hz)

end Cx

end TDLean.Constructive
