/-
  TDLean.Constructive.CxPolyLow -- **square-root-free estimates for polynomials off their roots**.

  * `x² ≤ q² ⇒ x ≤ q` for `x ≥ 0` and rational `q > 0` (`R.le_of_sq_le_q`).
  * On `|w|² = R²`: `|a|² ≤ ρ² < R²` gives `|w − a|² ≥ (R − ρ)²`, and `|a|² ≥ ρ'² > R²` gives
    `|w − a|² ≥ (ρ' − R)²` (`Cx.dist_circ_in`, `Cx.dist_circ_out`), from
    `st|w − a|² = |sw − ta|² + (t − s)(s|w|² − t|a|²)` (`Cx.pl_lam`), with no square roots.
  * `|a|² ≥ c > 0` gives apartness (`Cx.apart_of_normSq`), and the far factors normalise:
    `Π_{L'}(x − a) = Π_{L'}(−a) · Π_{L'}(1 − x/a)` (`Cx.prodLin_norm`), with `‖x/a‖ ≤ q` when
    `2|x|² ≤ q² c` (`Cx.norm_div_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJensenCirc
import TDLean.Core.Ring
-- Kept: `TDLean.Factor.Flow` uses Mathlib's `ring` and reaches Mathlib only through this module.
import Mathlib.Tactic.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem pl_lam (s t : R) (w a : Cx) :
    R.Eqv (s * t * normSq (w + -a)) (normSq (ofR s * w + -(ofR t * a)) + (t + -s) * (s * normSq w + -(t * normSq a))) :=
  RE.eqv [w.re, w.im, a.re, a.im, s, t]
    (e1 := (.mul (.mul (.var 4) (.var 5)) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 2)))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.neg (.var 3)))))))
    (e2 := (.add (.add (.mul (.add (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.add (.mul (.var 5) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))) (.add (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.add (.mul (.var 5) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))) (.mul (.add (.add (.mul (.var 4) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.add (.mul (.var 5) (.var 3)) (.mul (.const 0) (.var 2))))) (.add (.add (.mul (.var 4) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.add (.mul (.var 5) (.var 3)) (.mul (.const 0) (.var 2))))))) (.mul (.add (.var 5) (.neg (.var 4))) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (.neg (.mul (.var 5) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))))))) fun v => by qringc
theorem pl_fac (x a b : Cx) : Eqv ((ofR (R.ofQ 0) + -a) * (ofR (R.ofQ 1) + -(x * b))) (x + -a + -(x * (ofR (R.ofQ 1) + -(a * b)))) :=
  ⟨RE.eqv [a.re, a.im, x.re, x.im, b.re, b.im]
    (e1 := (.add (.mul (.add (.const 0) (.neg (.var 0))) (.add (.const 1) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.add (.const 0) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))))
    (e2 := (.add (.add (.var 2) (.neg (.var 0))) (.neg (.add (.mul (.var 2) (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))) (.neg (.mul (.var 3) (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [a.re, a.im, x.re, x.im, b.re, b.im]
    (e1 := (.add (.mul (.add (.const 0) (.neg (.var 0))) (.add (.const 0) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.mul (.add (.const 0) (.neg (.var 1))) (.add (.const 1) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))))
    (e2 := (.add (.add (.var 3) (.neg (.var 1))) (.neg (.add (.mul (.var 2) (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))) (.mul (.var 3) (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem pl_fac2 (x a : Cx) : Eqv (x + -a + -(x * (ofR (R.ofQ 1) + -ofR (R.ofQ 1)))) (x + -a) :=
  ⟨RE.eqv [x.re, x.im, a.re, a.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 0) (.add (.const 1) (.neg (.const 1)))) (.neg (.mul (.var 1) (.add (.const 0) (.neg (.const 0)))))))))
    (e2 := (.add (.var 0) (.neg (.var 2)))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [x.re, x.im, a.re, a.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 0) (.add (.const 0) (.neg (.const 0)))) (.mul (.var 1) (.add (.const 1) (.neg (.const 1))))))))
    (e2 := (.add (.var 1) (.neg (.var 3)))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem pl_4 (A P B C : Cx) : Eqv ((A * P) * (B * C)) ((A * B) * (P * C)) :=
  ⟨RE.eqv [A.re, A.im, P.re, P.im, B.re, B.im, C.re, C.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [A.re, A.im, P.re, P.im, B.re, B.im, C.re, C.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))) fun v => by first | qr2 | qrh2 | qringc⟩

theorem qmul_inv {q : Q} (h : 0 < q.num) : Q.Eqv (q * Q.inv q h) 1 := by
  unfold Q.Eqv Q.inv
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; rw [Int.toNat_of_nonneg (Int.le_of_lt h)]; iring

theorem qinv_cancel {q : Q} (h : 0 < q.num) (a : Q) : Q.Eqv a (Q.inv q h * (q * a)) := by
  unfold Q.Eqv Q.inv; simp only [mul_num, mul_den]; push_cast; rw [Int.toNat_of_nonneg (Int.le_of_lt h)]; iring

theorem qinv_nonneg {q : Q} (h : 0 < q.num) : Q.Le 0 (Q.inv q h) := by
  unfold Q.Le Q.inv; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

/-- **`x² ≤ q² ⇒ x ≤ q`** for rational `q > 0`. -/
theorem R.le_of_sq_le_q {x : R} {q : Q} (hq : 0 < q.num) (hx : R.Le (R.ofQ 0) x)
    (h : R.Le (x * x) (R.ofQ q * R.ofQ q)) : R.Le x (R.ofQ q) :=
  R.le_of_le_imp fun hqx => by
    have h1 : R.Le (R.ofQ q * x) (R.ofQ q * R.ofQ q) := R.le_trans (R.mul_le_mul_nonneg hqx hx) h
    have h2 := R.mul_le_mul_left' (R.ofQ_le (qinv_nonneg hq)) h1
    refine R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const (Q.inv q hq)) (.mul (.const q) (.var 0)))
      fun v => ?_) (R.le_of_le_of_eqv h2 (RE.eqv [] (e1 := .mul (.const (Q.inv q hq)) (.mul (.const q) (.const q)))
        (e2 := .const q) fun v => ?_))
    · simp only [RE.ev]; exact qinv_cancel hq _
    · simp only [RE.ev]; exact Q.eqv_symm (qinv_cancel hq q)

/-- Cancel a positive rational factor. -/
theorem cancel_qmul {q : Q} (hq : 0 < q.num) {x y : R} (h : R.Le (R.ofQ q * x) (R.ofQ q * y)) : R.Le x y := by
  have h2 := R.mul_le_mul_left' (R.ofQ_le (qinv_nonneg hq)) h
  exact R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const (Q.inv q hq)) (.mul (.const q) (.var 0)))
    fun v => by simp only [RE.ev]; exact qinv_cancel hq _) (R.le_of_le_of_eqv h2 (RE.eqv [y]
      (e1 := .mul (.const (Q.inv q hq)) (.mul (.const q) (.var 0))) (e2 := .var 0)
      fun v => by simp only [RE.ev]; exact Q.eqv_symm (qinv_cancel hq _)))

theorem ofQ_mulE (a b : Q) : R.Eqv (R.ofQ a * R.ofQ b) (R.ofQ (a * b)) :=
  RE.eqv [] (e1 := .mul (.const a) (.const b)) (e2 := .const (a * b)) fun _ => Q.eqv_refl _

theorem qmul_pos {a b : Q} (ha : 0 < a.num) (hb : 0 < b.num) : 0 < (a * b).num := by
  simp only [mul_num]; exact Int.mul_pos ha hb

/-- **Inside the circle**: `|w|² = R²`, `|a|² ≤ ρ² ≤ R²` give `|w − a|² ≥ (R − ρ)²`. -/
theorem dist_circ_in {w a : Cx} {Rq ρ : Q} (hρ : 0 < ρ.num) (hR : 0 < Rq.num) (hρR : R.Le (R.ofQ ρ) (R.ofQ Rq))
    (hw : R.Eqv (normSq w) (R.ofQ Rq * R.ofQ Rq)) (ha : R.Le (normSq a) (R.ofQ ρ * R.ofQ ρ)) :
    R.Le ((R.ofQ Rq + -R.ofQ ρ) * (R.ofQ Rq + -R.ofQ ρ)) (normSq (w + -a)) := by
  have hd := R.sub_nonneg hρR
  have hR0 : R.Le (R.ofQ 0) (R.ofQ Rq) := R.ofQ_le (by unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)
  have hin : R.Le (R.ofQ ρ * (R.ofQ Rq * R.ofQ Rq) + -(R.ofQ Rq * (R.ofQ ρ * R.ofQ ρ)))
      (R.ofQ ρ * normSq w + -(R.ofQ Rq * normSq a)) :=
    R.add_le_add (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hw)))
      (R.neg_le_neg (R.mul_le_mul_left' hR0 ha))
  have key : R.Le (R.ofQ ρ * R.ofQ Rq * ((R.ofQ Rq + -R.ofQ ρ) * (R.ofQ Rq + -R.ofQ ρ)))
      (R.ofQ ρ * R.ofQ Rq * normSq (w + -a)) := by
    refine R.le_trans ?_ (R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [(R.ofQ Rq + -R.ofQ ρ) *
      (R.ofQ ρ * normSq w + -(R.ofQ Rq * normSq a))] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc))
      (R.add_le_add (normSq_nn _) (R.le_refl _))) (R.eqv_symm (pl_lam _ _ w a)))
    refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' hd hin)
    exact RE.eqv [] (e1 := .mul (.mul (.const ρ) (.const Rq)) (.mul (.add (.const Rq) (.neg (.const ρ)))
      (.add (.const Rq) (.neg (.const ρ)))))
      (e2 := .mul (.add (.const Rq) (.neg (.const ρ))) (.add (.mul (.const ρ) (.mul (.const Rq) (.const Rq)))
        (.neg (.mul (.const Rq) (.mul (.const ρ) (.const ρ)))))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
  exact cancel_qmul (qmul_pos hρ hR) (R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm (ofQ_mulE _ _)) (R.eqv_refl _))
    (R.le_of_le_of_eqv key (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _))))

/-- **Outside the circle**: `|w|² = R²`, `|a|² ≥ ρ'² ≥ R²` give `|w − a|² ≥ (ρ' − R)²`. -/
theorem dist_circ_out {w a : Cx} {Rq ρ : Q} (hρ : 0 < ρ.num) (hR : 0 < Rq.num) (hRρ : R.Le (R.ofQ Rq) (R.ofQ ρ))
    (hw : R.Eqv (normSq w) (R.ofQ Rq * R.ofQ Rq)) (ha : R.Le (R.ofQ ρ * R.ofQ ρ) (normSq a)) :
    R.Le ((R.ofQ ρ + -R.ofQ Rq) * (R.ofQ ρ + -R.ofQ Rq)) (normSq (w + -a)) := by
  have hd := R.sub_nonneg hRρ
  have hR0 : R.Le (R.ofQ 0) (R.ofQ Rq) := R.ofQ_le (by unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)
  have hin : R.Le (R.ofQ Rq * (R.ofQ ρ * R.ofQ ρ) + -(R.ofQ ρ * (R.ofQ Rq * R.ofQ Rq)))
      (R.ofQ Rq * normSq a + -(R.ofQ ρ * normSq w)) :=
    R.add_le_add (R.mul_le_mul_left' hR0 ha) (R.le_of_eqv (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hw))))
  have key : R.Le (R.ofQ ρ * R.ofQ Rq * ((R.ofQ ρ + -R.ofQ Rq) * (R.ofQ ρ + -R.ofQ Rq)))
      (R.ofQ ρ * R.ofQ Rq * normSq (w + -a)) := by
    refine R.le_trans ?_ (R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [(R.ofQ ρ + -R.ofQ Rq) *
      (R.ofQ Rq * normSq a + -(R.ofQ ρ * normSq w)), normSq w, normSq a] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => by qringc))
      (R.add_le_add (normSq_nn _) (R.le_of_eqv (RE.eqv [normSq w, normSq a]
        (e1 := .mul (.add (.const ρ) (.neg (.const Rq))) (.add (.mul (.const Rq) (.var 1)) (.neg (.mul (.const ρ) (.var 0)))))
        (e2 := .mul (.add (.const Rq) (.neg (.const ρ))) (.add (.mul (.const ρ) (.var 0)) (.neg (.mul (.const Rq) (.var 1)))))
        fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring)))) (R.eqv_symm (pl_lam _ _ w a)))
    refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' hd hin)
    exact RE.eqv [] (e1 := .mul (.mul (.const ρ) (.const Rq)) (.mul (.add (.const ρ) (.neg (.const Rq)))
      (.add (.const ρ) (.neg (.const Rq)))))
      (e2 := .mul (.add (.const ρ) (.neg (.const Rq))) (.add (.mul (.const Rq) (.mul (.const ρ) (.const ρ)))
        (.neg (.mul (.const ρ) (.mul (.const Rq) (.const Rq)))))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
  exact cancel_qmul (qmul_pos hρ hR) (R.le_of_eqv_of_le (R.mul_respects (R.eqv_symm (ofQ_mulE _ _)) (R.eqv_refl _))
    (R.le_of_le_of_eqv key (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _))))

theorem prodLin_circ_low {w : Cx} {g2 : R} (hg : R.Le (R.ofQ 0) g2) : ∀ L : List Cx,
    (∀ a, a ∈ L → R.Le g2 (normSq (w + -a))) → R.Le (R.pw g2 L.length) (normSq (prodLin L w))
  | [], _ => R.le_of_le_of_eqv (R.le_refl _) (R.eqv_symm (R.eqv_trans (jc_nsofR _) (RE.eqv []
      (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by first | qr2 | qrh2 | qringc)))
  | a :: L, h => R.le_of_le_of_eqv (R.le_of_eqv_of_le (R.mul_comm _ _) (rmul_le2 (h a List.mem_cons_self)
      (prodLin_circ_low hg L (fun b hb => h b (List.mem_cons_of_mem _ hb))) (normSq_nn _) (R.pw_nonneg hg _)))
      (R.eqv_symm (normSq_mul _ _))

/-- `|a|² ≥ 1/(k+1)` gives apartness. -/
def apart_of_normSq {a : Cx} {k : Nat} (hk : R.Le (R.ofQ (invSucc k)) (normSq a)) : Apart0 a :=
  ⟨k, R.le_of_le_imp fun h => by
    have h1 : R.Le (norm a) (R.ofQ 1) := R.le_trans h (R.ofQ_le (invSucc_le_one k))
    exact R.le_trans hk (R.le_trans (normSq_le_norm_sq a) (R.le_of_le_of_eqv (R.mul_le_mul_left' (norm_nonneg _) h1)
      (RE.eqv [norm a] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc)))⟩

/-- The inverses of the far roots. -/
def invL (k : Nat) : (L : List Cx) → (∀ a, a ∈ L → R.Le (R.ofQ (invSucc k)) (normSq a)) → List Cx
  | [], _ => []
  | a :: L, h => inv a (apart_of_normSq (h a List.mem_cons_self)) :: invL k L (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem invL_length (k : Nat) : ∀ (L : List Cx) h, (invL k L h).length = L.length
  | [], _ => rfl
  | _ :: L, h => by show (invL k L _).length + 1 = L.length + 1; rw [invL_length k L]

theorem invL_forall {k : Nat} {P : Cx → Prop} : ∀ (L : List Cx) h,
    (∀ a (ha : a ∈ L) (ap : Apart0 a), P (inv a ap)) → ∀ b, b ∈ invL k L h → P b
  | [], _, _, _, hb => absurd hb (List.not_mem_nil)
  | a :: L, h, hP, b, hb => by
    rcases List.mem_cons.mp hb with e | e
    · subst e; exact hP a List.mem_cons_self _
    · exact invL_forall L _ (fun a' ha' ap => hP a' (List.mem_cons_of_mem _ ha') ap) b e

/-- **Normalising the far factors**: `Π(x − a) = Π(−a) · Π(1 − x/a)`. -/
theorem prodLin_norm (k : Nat) (x : Cx) : ∀ (L : List Cx) h,
    Eqv (prodLin L x) (prodLin L (ofR (R.ofQ 0)) * prodL (invL k L h) x)
  | [], _ => eqv_symm (one_mul_eqv' _)
  | a :: L, h => by
    have ih := prodLin_norm k x L (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine eqv_symm (eqv_trans (pl_4 _ _ _ _) (mul_respects ?_ (eqv_symm ih)))
    exact eqv_trans (pl_fac _ _ _) (eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _)
      (add_respects (eqv_refl _) (neg_respects (mul_inv a _)))))) (pl_fac2 _ _))

/-- `‖u/a‖ ≤ q` when `|a|² ≥ c` and `2|u|² ≤ q²c`. -/
theorem norm_div_le {u a : Cx} (ap : Apart0 a) {c q : Q} (hc : 0 < c.num) (hq : 0 < q.num)
    (ha : R.Le (R.ofQ c) (normSq a)) (hu : R.Le (R.ofQ (mq 2) * normSq u) (R.ofQ q * R.ofQ q * R.ofQ c)) :
    R.Le (norm (u * inv a ap)) (R.ofQ q) := by
  have hab : R.Eqv (normSq a * normSq (inv a ap)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (normSq_mul _ _)) (R.eqv_trans (normSq_respects (mul_inv a ap))
      (R.eqv_trans (jc_nsofR _) (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by
        first | qr2 | qrh2 | qringc)))
  have hb := normSq_nn (inv a ap)
  have hus := normSq_nn u
  have h1 : R.Le (R.ofQ c * normSq (u * inv a ap)) (normSq u) := by
    refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (normSq_mul _ _)) (R.le_trans (R.le_of_eqv (RE.eqv
      [normSq u, normSq (inv a ap)] (e1 := .mul (.const c) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.var 0) (.mul (.const c) (.var 1))) fun v => by qringc)) (R.le_trans (R.mul_le_mul_left' hus
        (R.mul_le_mul_nonneg ha hb)) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) hab)
          (RE.eqv [normSq u] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc)))))
  have h2 := norm_sq_le_two (u * inv a ap)
  have h3 : R.Le (R.ofQ c * (norm (u * inv a ap) * norm (u * inv a ap))) (R.ofQ c * (R.ofQ q * R.ofQ q)) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)) h2) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [normSq (u * inv a ap)] (e1 := .mul (.const c) (.mul (.const (mq 2)) (.var 0)))
      (e2 := .mul (.const (mq 2)) (.mul (.const c) (.var 0))) fun v => by qringc))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h1) (R.le_trans hu (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .mul (.mul (.const q) (.const q)) (.const c)) (e2 := .mul (.const c) (.mul (.const q) (.const q)))
      fun v => by qringc
  exact R.le_of_sq_le_q hq (norm_nonneg _) (cancel_qmul hc h3)

end Cx

end TDLean.Constructive
