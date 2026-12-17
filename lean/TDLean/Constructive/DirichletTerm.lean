/-
  TDLean.Constructive.DirichletTerm -- the terms `n^{-s}` of a Dirichlet series.

  * **`exp` inequalities from the comparison MVI** (`R.mean_value_cmp` only needs `|F'| ≤ G'`
    to the right of `x`): `exp` is monotone (`F` constant, `G = exp ≥ 0`); `1 + t ≤ exp t` for
    `t ≥ 0` (`F = id`, `G = exp ≥ 1` there); `1 − s ≤ exp (−s)` for `s ≥ 0`
    (`F = exp (−·)`, `G = id`). `log` reflects `≤` (`R.le_of_exp_le`).
  * `R.lnat n = log (n+1)`: `exp (lnat n) = n+1`, `exp (−lnat n) = 1/(n+1)`, monotone, `≥ 0`,
    and **the gap** `log (n+2) − log (n+1) ≥ 1/(n+2)` (`R.lnat_gap`).
  * `R.rpowNeg σ n = (n+1)^{−σ}` and **the telescoping bound**
    `δ (n+2)^{−1−δ} ≤ (n+1)^{−δ} − (n+2)^{−δ}` for `δ ≥ 0` (`R.rpow_telescope`), from
    `e^{δL} ≥ 1 + δL` and the gap. This is the estimate that makes `Σ n^{−σ}` converge for
    `σ > 1`.
  * **`Cx.npow s n = (n+1)^{−s} = exp (−s log (n+1))`**: `1^{−s} = 1`, and
    `‖(n+1)^{−s}‖ ≤ 2 (n+1)^{−Re s}` (`Cx.norm_npow_le`), using `|cos|, |sin| ≤ 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZero
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Order helpers -/

theorem R.le_of_posBound {x : R} (h : R.PosBound x) : R.Le (R.ofQ (invSucc h.c)) x :=
  R.le_of_eventually _ _ (fun _ => h.K) fun j m hm =>
    Q.le_trans (h.bound m hm) (Q.le_add_of_nonneg_right (invSucc_nonneg j))

theorem R.exp_nonneg (x : R) : R.Le (R.ofQ 0) (R.exp x) :=
  R.le_trans (R.ofQ_le (invSucc_nonneg _)) (R.le_of_posBound (R.expPosBound x))

theorem R.not_lt_of_le {x y : R} (h : R.Le y x) (l : R.Lt x y) : False :=
  Q.not_lt_of_le (h l.n) l.witness

/-- From `0 ≤ b − a`, `a ≤ b`. -/
theorem R.le_of_sub_nonneg {a b : R} (h : R.Le (R.ofQ 0) (b + -a)) : R.Le a b :=
  R.le_of_eqv_of_le (RE.eqv [a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl a) h) (RE.eqv [a, b]
      (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qring))

theorem R.abs_zero_le_zero : R.Le (R.abs (R.ofQ 0)) (R.ofQ 0) :=
  R.abs_ofQ_le (by unfold Q.Le; decide)

/-- A domain `[−M, M]` holding both points. -/
def R.dom2 (x y : R) : Nat := R.bound x + R.bound y + 1

theorem R.dom2_left (x y : R) : R.Le (R.abs x) (R.ofQ (mq (R.dom2 x y))) :=
  R.le_mq_up (R.abs_le_bound x) (by unfold R.dom2; omega)

theorem R.dom2_right (x y : R) : R.Le (R.abs y) (R.ofQ (mq (R.dom2 x y))) :=
  R.le_mq_up (R.abs_le_bound y) (by unfold R.dom2; omega)

/-! ## `exp` inequalities -/

/-- **`exp` is monotone.** -/
theorem R.exp_mono {x y : R} (hxy : R.Le x y) : R.Le (R.exp x) (R.exp y) := by
  have m := R.mean_value_cmp (F := fun _ => R.ofQ 0) (F' := fun _ => R.ofQ 0) (G := R.exp)
    (G' := R.exp) (R.HasDerivOnR.const _ (R.dom2 x y) (fun _ => 0)) (R.exp_hasDerivR _)
    (fun _ => R.eqv_refl _) (fun h => R.exp_respects h)
    (fun t _ _ => R.le_trans R.abs_zero_le_zero (R.exp_nonneg t)) (by unfold R.dom2; omega)
    (R.dom2_left x y) (R.dom2_right x y) hxy
  exact R.le_of_sub_nonneg (R.le_trans (R.abs_nonneg _) m)

/-- `log` reflects `≤`: `exp a ≤ exp b` gives `a ≤ b`. -/
theorem R.le_of_exp_le {a b : R} (h : R.Le (R.exp a) (R.exp b)) : R.Le a b :=
  R.le_of_not_lt fun l => R.not_lt_of_le h l.exp

theorem R.one_le_exp {t : R} (ht : R.Le (R.ofQ 0) t) : R.Le (R.ofQ 1) (R.exp t) :=
  R.le_of_eqv_of_le (R.eqv_symm R.exp_zero) (R.exp_mono ht)

/-- **`1 + t ≤ exp t`** for `t ≥ 0`. -/
theorem R.one_add_le_exp {t : R} (ht : R.Le (R.ofQ 0) t) : R.Le (R.ofQ 1 + t) (R.exp t) := by
  have m := R.mean_value_cmp (F := fun u => u) (F' := fun _ => R.ofQ 1) (G := R.exp)
    (G' := R.exp) (x := R.ofQ 0) (y := t) (R.HasDerivOnR.id (R.dom2 (R.ofQ 0) t) (fun _ => 0))
    (R.exp_hasDerivR _)
    (fun h => h) (fun h => R.exp_respects h)
    (fun s _ hs => R.le_trans (R.abs_ofQ_le (by unfold Q.Le; decide)) (R.one_le_exp hs))
    (by unfold R.dom2; omega) (R.dom2_left _ t) (R.dom2_right _ t) ht
  have m2 := R.le_trans (R.le_abs_self' _) m
  generalize R.exp t = E at m2 ⊢
  have m3 := R.le_of_le_of_eqv m2 (R.add_respects (R.eqv_refl E) (R.neg_respects R.exp_zero))
  exact R.le_of_eqv_of_le (RE.eqv [t] (e1 := .add (.const 1) (.var 0))
    (e2 := .add (.const 1) (.add (.var 0) (.neg (.const 0)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) m3) (RE.eqv [E]
      (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0) fun v => by
        qring))

/-- **`1 − s ≤ exp (−s)`** for `s ≥ 0`. -/
theorem R.one_sub_le_exp_neg {s : R} (hs : R.Le (R.ofQ 0) s) :
    R.Le (R.ofQ 1 + -s) (R.exp (-s)) := by
  have m := R.mean_value_cmp (F := fun u => R.exp (-u)) (F' := fun u => -R.exp (-u))
    (G := fun u => u) (G' := fun _ => R.ofQ 1) (x := R.ofQ 0) (y := s)
    (R.HasDerivOnR.comp_neg (R.exp_hasDerivR (R.dom2 (R.ofQ 0) s)) (fun h => R.exp_respects h))
    (R.HasDerivOnR.id _ (fun _ => 0)) (fun h => R.exp_respects (R.neg_respects h)) (fun h => h)
    (fun u _ hu => R.le_of_eqv_of_le (R.eqv_trans (R.abs_neg_eqv _)
      (R.abs_of_nonneg (R.exp_nonneg _))) (R.le_of_le_of_eqv (R.exp_mono (R.le_of_le_of_eqv
        (R.neg_le_neg hu) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; decide))) R.exp_zero))
    (by unfold R.dom2; omega) (R.dom2_left _ s) (R.dom2_right _ s) hs
  -- `m : |exp (−s) − exp (−0)| ≤ s − 0`
  dsimp only at m
  have e0 : R.Eqv (R.exp (-R.ofQ 0)) (R.ofQ 1) := R.eqv_trans (R.exp_respects (RE.eqv []
    (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide)) R.exp_zero
  generalize R.exp (-s) = E at m ⊢
  generalize R.exp (-R.ofQ 0) = E0 at m e0
  have m2 : R.Le (-(E + -E0)) (s + -R.ofQ 0) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv (E + -E0)) m)
  have m3 := R.le_of_eqv_of_le (R.eqv_symm (R.neg_respects (R.add_respects (R.eqv_refl E)
    (R.neg_respects e0)))) m2
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg m3) ?_)
  exact RE.eqv [E, s] (e1 := .add (.add (.var 1) (.neg (.const 0)))
    (.neg (.neg (.add (.var 0) (.neg (.const 1))))))
    (e2 := .add (.var 0) (.neg (.add (.const 1) (.neg (.var 1))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring

/-! ## `log (n+1)` -/

theorem one_le_mq_succ (n : Nat) : Q.Le (invSucc 0) (mq (n + 1)) := by
  unfold Q.Le; simp only [invSucc, mq, ofInt]; push_cast; omega

theorem one_le_mq_succ' (n : Nat) : Q.Le 1 (mq (n + 1)) := by
  unfold Q.Le; simp only [mq, ofInt, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega

def R.natPB (n : Nat) : R.PosBound (R.ofQ (mq (n + 1))) :=
  R.posBound_of_ge 0 (R.ofQ_le (one_le_mq_succ n))

/-- `log (n+1)`. -/
def R.lnat (n : Nat) : R := R.log (R.ofQ (mq (n + 1))) (R.natPB n)

theorem R.exp_lnat (n : Nat) : R.Eqv (R.exp (R.lnat n)) (R.ofQ (mq (n + 1))) := R.exp_log _ _

theorem R.lnat_le {n m : Nat} (h : n ≤ m) : R.Le (R.lnat n) (R.lnat m) :=
  R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_lnat n) (R.le_of_le_of_eqv
    (R.ofQ_le (ofInt_le (by omega))) (R.eqv_symm (R.exp_lnat m))))

theorem R.lnat_nonneg (n : Nat) : R.Le (R.ofQ 0) (R.lnat n) :=
  R.le_of_exp_le (R.le_of_eqv_of_le R.exp_zero (R.le_of_le_of_eqv
    (R.ofQ_le (one_le_mq_succ' n)) (R.eqv_symm (R.exp_lnat n))))

/-- `log 1 = 0`. -/
theorem R.lnat_zero : R.Eqv (R.lnat 0) (R.ofQ 0) :=
  R.eqv_of_exp_eqv (R.eqv_trans (R.exp_lnat 0) (R.eqv_trans (R.ofQ_eqv (by
    unfold Q.Eqv; simp only [mq, ofInt, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; decide)) (R.eqv_symm R.exp_zero)))

/-- `exp (−log (n+1)) = 1/(n+1)`. -/
theorem R.exp_neg_lnat (n : Nat) : R.Eqv (R.exp (-R.lnat n)) (R.ofQ (invSucc n)) := by
  have h := R.exp_mul_exp_neg (R.lnat n)
  have hE := R.exp_lnat n
  generalize R.exp (R.lnat n) = E at h hE
  generalize R.exp (-R.lnat n) = X at h ⊢
  exact R.eqv_trans (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.mul (.const (mq (n + 1))) (.var 0)) (.const (invSucc n))) fun v => by
      simp only [RE.ev]; generalize v 0 = u
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast
      iring)
    (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_symm hE) (R.eqv_refl X)) (R.eqv_refl _))
      (R.eqv_trans (R.mul_respects h (R.eqv_refl _)) (RE.eqv []
        (e1 := .mul (.const 1) (.const (invSucc n))) (e2 := .const (invSucc n)) fun v => by
          simp only [RE.ev]; exact one_mul' _)))

/-- **The gap**: `log (n+2) − log (n+1) ≥ 1/(n+2)`. -/
theorem R.lnat_gap (n : Nat) :
    R.Le (R.ofQ (invSucc (n + 1))) (R.lnat (n + 1) + -R.lnat n) := by
  have hL0 := R.sub_nonneg (R.lnat_le (Nat.le_succ n))
  have h1 := R.one_sub_le_exp_neg hL0
  have he : R.Eqv (R.exp (-(R.lnat (n + 1) + -R.lnat n)) * R.ofQ (mq (n + 1 + 1)))
      (R.ofQ (mq (n + 1))) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_lnat (n + 1))))
      (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv
        [R.lnat (n + 1), R.lnat n] (e1 := .add (.neg (.add (.var 0) (.neg (.var 1)))) (.var 0))
        (e2 := .var 1) fun v => by qring)) (R.exp_lnat n)))
  generalize R.exp (-(R.lnat (n + 1) + -R.lnat n)) = X at h1 he
  generalize R.lnat (n + 1) + -R.lnat n = L at h1 hL0 ⊢
  have h2 : R.Le ((R.ofQ 1 + -L) * R.ofQ (mq (n + 1 + 1))) (R.ofQ (mq (n + 1))) :=
    R.le_of_le_of_eqv (R.mul_le_mul_nonneg h1 (R.ofQ_le (ofInt_nonneg _))) he
  refine R.lower_of_mul_ge (R.le_of_eqv_of_le (RE.eqv [L] (e1 := .const 1)
    (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.const (mq (n + 1 + 1))))
      (.add (.mul (.var 0) (.const (mq (n + 1 + 1)))) (.neg (.const (mq (n + 1)))))) fun v => by
        simp only [RE.ev]; generalize v 0 = u
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
          Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
        first | iring | (push_cast; iring))
    (R.le_of_le_of_eqv (R.add_le_add h2 (R.le_refl _)) (RE.eqv [L]
      (e1 := .add (.const (mq (n + 1)))
        (.add (.mul (.var 0) (.const (mq (n + 1 + 1)))) (.neg (.const (mq (n + 1))))))
      (e2 := .mul (.var 0) (.const (mq (n + 1 + 1)))) fun v => by qring)))

/-! ## Real powers and the telescoping bound -/

/-- `(n+1)^{−σ} = exp (−σ log (n+1))`. -/
def R.rpowNeg (σ : R) (n : Nat) : R := R.exp (-(σ * R.lnat n))

theorem R.mul_le_mul_left' {c a b : R} (hc : R.Le (R.ofQ 0) c) (h : R.Le a b) :
    R.Le (c * a) (c * b) :=
  R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_nonneg h hc) (R.mul_comm _ _))

/-- **Anti-monotone in `σ`**: `σ' ≤ σ` gives `(n+1)^{−σ} ≤ (n+1)^{−σ'}`. -/
theorem R.rpow_anti {σ σ' : R} (h : R.Le σ' σ) (n : Nat) :
    R.Le (R.rpowNeg σ n) (R.rpowNeg σ' n) :=
  R.exp_mono (R.neg_le_neg (R.mul_le_mul_nonneg h (R.lnat_nonneg n)))

theorem R.rpow_nonneg (σ : R) (n : Nat) : R.Le (R.ofQ 0) (R.rpowNeg σ n) := R.exp_nonneg _

/-- **The telescoping bound**: `δ (n+2)^{−1−δ} ≤ (n+1)^{−δ} − (n+2)^{−δ}` for `δ ≥ 0`. -/
theorem R.rpow_telescope {δ : R} (hδ : R.Le (R.ofQ 0) δ) (n : Nat) :
    R.Le (δ * R.rpowNeg (R.ofQ 1 + δ) (n + 1)) (R.rpowNeg δ n + -R.rpowNeg δ (n + 1)) := by
  have hgap := R.lnat_gap n
  have hL0 := R.sub_nonneg (R.lnat_le (Nat.le_succ n))
  have hE0 := R.exp_nonneg (-(δ * R.lnat (n + 1)))
  have eL : R.Eqv (R.rpowNeg (R.ofQ 1 + δ) (n + 1))
      (R.exp (-(δ * R.lnat (n + 1))) * R.ofQ (invSucc (n + 1))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [δ, R.lnat (n + 1)]
      (e1 := .neg (.mul (.add (.const 1) (.var 0)) (.var 1)))
      (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.var 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; iring))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat (n + 1))))
  have eR : R.Eqv (R.rpowNeg δ n)
      (R.exp (-(δ * R.lnat (n + 1))) * R.exp (δ * (R.lnat (n + 1) + -R.lnat n))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [δ, R.lnat (n + 1), R.lnat n]
      (e1 := .neg (.mul (.var 0) (.var 2)))
      (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))))
      fun v => by qring)) (R.exp_add _ _)
  have g1 := R.one_add_le_exp (R.mul_nonneg hδ hL0)
  change R.Le (δ * R.rpowNeg (R.ofQ 1 + δ) (n + 1))
    (R.rpowNeg δ n + -R.exp (-(δ * R.lnat (n + 1))))
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl δ) eL) (R.le_of_le_of_eqv ?_
    (R.eqv_symm (R.add_respects eR (R.eqv_refl _))))
  generalize R.exp (-(δ * R.lnat (n + 1))) = E at hE0 ⊢
  generalize R.exp (δ * (R.lnat (n + 1) + -R.lnat n)) = W at g1 ⊢
  generalize R.lnat (n + 1) + -R.lnat n = L at hgap hL0 g1 ⊢
  have g2 : R.Le (δ * R.ofQ (invSucc (n + 1))) (δ * L) := R.mul_le_mul_left' hδ hgap
  have g3 := R.mul_le_mul_left' hE0 g2
  have g4 := R.mul_le_mul_left' hE0 g1
  refine R.le_of_eqv_of_le (RE.eqv [δ, E] (e1 := .mul (.var 0) (.mul (.var 1)
    (.const (invSucc (n + 1))))) (e2 := .mul (.var 1) (.mul (.var 0) (.const (invSucc (n + 1)))))
    fun v => by qring) (R.le_trans g3 (R.le_of_eqv_of_le (RE.eqv [δ, E, L]
      (e1 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      (e2 := .add (.mul (.var 1) (.add (.const 1) (.mul (.var 0) (.var 2)))) (.neg (.var 1)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; iring) (R.add_le_add g4 (R.le_refl _))))

/-! ## `|cos|, |sin| ≤ 1` -/

theorem R.le_one_of_sq_le {X : R} (h0 : R.Le (R.ofQ 0) X) (h : R.Le (X * X) (R.ofQ 1)) :
    R.Le X (R.ofQ 1) :=
  R.le_of_le_imp fun h1 => R.le_trans (R.le_of_eqv_of_le (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.const 1) (.var 0)) fun v => by
      simp only [RE.ev]; exact Q.eqv_symm (one_mul' _)) (R.mul_le_mul_nonneg h1 h0)) h

theorem R.cos_sq_le (y : R) : R.Le (R.cos y * R.cos y) (R.ofQ 1) :=
  R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqv [R.cos y] (e1 := .mul (.var 0) (.var 0))
    (e2 := .add (.const 0) (.mul (.var 0) (.var 0))) fun v => by
      simp only [RE.ev]; exact Q.eqv_symm (Q.zero_add_eqv _))
    (R.add_le_add (R.mul_self_nonneg (R.sin y)) (R.le_refl _))) (R.pyth y)

theorem R.sin_sq_le (y : R) : R.Le (R.sin y * R.sin y) (R.ofQ 1) :=
  R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqv [R.sin y] (e1 := .mul (.var 0) (.var 0))
    (e2 := .add (.mul (.var 0) (.var 0)) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
    (R.add_le_add (R.le_refl _) (R.mul_self_nonneg (R.cos y)))) (R.pyth y)

theorem R.abs_cos_le_one (y : R) : R.Le (R.abs (R.cos y)) (R.ofQ 1) :=
  R.le_one_of_sq_le (R.abs_nonneg _) (R.le_of_eqv_of_le (Cx.abs_sq_eqv _) (R.cos_sq_le y))

theorem R.abs_sin_le_one (y : R) : R.Le (R.abs (R.sin y)) (R.ofQ 1) :=
  R.le_one_of_sq_le (R.abs_nonneg _) (R.le_of_eqv_of_le (Cx.abs_sq_eqv _) (R.sin_sq_le y))

/-- `|e c| ≤ e` for `e ≥ 0`, `|c| ≤ 1`. -/
theorem R.abs_mul_le_self {e c : R} (he : R.Le (R.ofQ 0) e) (hc : R.Le (R.abs c) (R.ofQ 1)) :
    R.Le (R.abs (e * c)) e :=
  R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg he)
    (R.eqv_refl _))) (R.le_of_le_of_eqv (R.mul_le_mul_left' he hc) (RE.eqv [e]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
        simp only [RE.ev]; exact qmul_one _))

namespace Cx

/-! ## `n^{−s}` -/

/-- **`(n+1)^{−s} = exp (−s log (n+1))`.** -/
def npow (s : Cx) (n : Nat) : Cx := exp (-(s * ofR (R.lnat n)))

theorem npow_respects {s s' : Cx} (h : Eqv s s') (n : Nat) : Eqv (npow s n) (npow s' n) :=
  exp_respects (neg_respects (mul_respects h (eqv_refl _)))

theorem neg_zero_eqv : Eqv (-ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide,
    RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide⟩

/-- **`1^{−s} = 1`.** -/
theorem npow_zero (s : Cx) : Eqv (npow s 0) (ofR (R.ofQ 1)) :=
  eqv_trans (exp_respects (eqv_trans (neg_respects (eqv_trans (mul_respects (eqv_refl s)
    (show Eqv (ofR (R.lnat 0)) (ofR (R.ofQ 0)) from ⟨R.lnat_zero, R.eqv_refl _⟩))
      (mul_zero_eqv s))) neg_zero_eqv)) exp_zero

/-- **`‖(n+1)^{−s}‖ ≤ 2 (n+1)^{−Re s}`.** -/
theorem norm_npow_le (s : Cx) (n : Nat) :
    R.Le (norm (npow s n)) (R.ofQ (mq 2) * R.rpowNeg s.re n) := by
  have ea : R.Eqv (-(s * ofR (R.lnat n))).re (-(s.re * R.lnat n)) :=
    RE.eqv [s.re, s.im, R.lnat n] (e1 := .neg (.add (.mul (.var 0) (.var 2))
      (.neg (.mul (.var 1) (.const 0))))) (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring
  have he := R.exp_respects ea
  change R.Le (R.abs (R.exp (-(s * ofR (R.lnat n))).re * R.cos (-(s * ofR (R.lnat n))).im) +
    R.abs (R.exp (-(s * ofR (R.lnat n))).re * R.sin (-(s * ofR (R.lnat n))).im)) _
  have h0 := R.exp_nonneg (-(s * ofR (R.lnat n))).re
  generalize (-(s * ofR (R.lnat n))).im = b
  generalize R.exp (-(s * ofR (R.lnat n))).re = E at he h0 ⊢
  refine R.le_trans (R.add_le_add (R.abs_mul_le_self h0 (R.abs_cos_le_one b))
    (R.abs_mul_le_self h0 (R.abs_sin_le_one b))) ?_
  unfold R.rpowNeg
  generalize R.exp (-(s.re * R.lnat n)) = P at he ⊢
  exact R.le_of_eqv (R.eqv_trans (R.add_respects he he) (RE.eqv [P]
    (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = u
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]
      first | iring | (push_cast; iring)))

end Cx

end TDLean.Constructive
