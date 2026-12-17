/-
  TDLean.Constructive.CxGronwall -- **W431: a discrete Grönwall inequality**.

  For `F` with a derivative `G` on a set (one modulus `ω`) and `|G| ≤ B|F|` there, along a path of steps `h` with
  `|h| ≤ 1/(ω(k)+1)` and `|h|B ≤ 1/2`:
  * `Cx.gron_one`: `|F(z+h)| ≥ |F(z)|(1 − |h|B) − |h|/(k+1)`;
  * **`Cx.gronwall`**: `|F(zₙ)| ≥ a·e^{−2n|h|B} − n|h|/(k+1)` from `|F(z₀)| ≥ a` — `F` stays apart from `0` along any
    path of bounded length, by an amount independent of the step.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRootProd
import TDLean.Constructive.CxIdentity2
import TDLean.Constructive.CxPerronC
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem gron_alg (A X Y Z : Cx) (h : Eqv X (Y + -A + -Z)) : Eqv A ((Y + -X) + -Z) :=
  eqv_trans (show Eqv A ((Y + -(Y + -A + -Z)) + -Z) from ⟨RE.eqv [A.re, Y.re, Z.re] (e1 := .var 0)
      (e2 := .add (.add (.var 1) (.neg (.add (.add (.var 1) (.neg (.var 0))) (.neg (.var 2))))) (.neg (.var 2)))
      fun v => by qr2,
    RE.eqv [A.im, Y.im, Z.im] (e1 := .var 0)
      (e2 := .add (.add (.var 1) (.neg (.add (.add (.var 1) (.neg (.var 0))) (.neg (.var 2))))) (.neg (.var 2)))
      fun v => by qr2⟩) (add_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm h))) (eqv_refl _))

/-- **One step**: `|F(z+h)| ≥ |F(z)|(1 − |h|B) − |h|/(k+1)`. -/
theorem gron_one {D : Cx → Prop} {F G : (z : Cx) → D z → Cx} {ω : Nat → Nat} (hd : HasDerivOnD D F G ω)
    {B : R} (hB : ∀ z hz, R.Le (norm (G z hz)) (B * norm (F z hz))) (k : Nat) {z h : Cx} (hz : D z)
    (hzh : D (z + h)) (hh : R.Le (norm h) (R.ofQ (invSucc (ω k)))) :
    R.Le (norm (F z hz) * (R.ofQ 1 + -(norm h * B)) + -(norm h * R.ofQ (invSucc k))) (norm (F (z + h) hzh)) := by
  have d := hd k z h hz hzh hh
  have e := gron_alg (F z hz) (F (z + h) hzh + -F z hz + -(G z hz * h)) (F (z + h) hzh) (G z hz * h) (eqv_refl _)
  have t : R.Le (norm (F z hz)) (norm (F (z + h) hzh) + R.ofQ (invSucc k) * norm h + B * norm (F z hz) * norm h) := by
    refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (norm_neg _) d)))
      (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (hB z hz) (norm_nonneg _))))))
  generalize norm (F z hz) = A at t ⊢
  generalize norm (F (z + h) hzh) = C at t ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [A, norm h, B, R.ofQ (invSucc k)]
    (e1 := .add (.mul (.var 0) (.add (.const 1) (.neg (.mul (.var 1) (.var 2))))) (.neg (.mul (.var 1) (.var 3))))
    (e2 := .add (.add (.var 0) (.neg (.mul (.var 3) (.var 1)))) (.neg (.mul (.mul (.var 2) (.var 0)) (.var 1))))
    fun v => by qr2)) (R.le_trans (R.add_le_add (R.add_le_add t (R.le_refl _)) (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [C, R.ofQ (invSucc k) * norm h, B * A * norm h]
    (e1 := .add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.var 1))) (.neg (.var 2))) (e2 := .var 0)
    fun v => by qr2

/-- **Discrete Grönwall.** -/
theorem gronwall {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F G : (z : Cx) → D z → Cx}
    {ω : Nat → Nat} (hd : HasDerivOnD D F G ω)
    (hFe : ∀ a b (ha : D a) (hb : D b), Eqv a b → Eqv (F a ha) (F b hb))
    {B : R} (hB0 : R.Le (R.ofQ 0) B) (hB : ∀ z hz, R.Le (norm (G z hz)) (B * norm (F z hz)))
    (pth : Nat → Cx) {Nm : Nat} (hp : ∀ i, i ≤ Nm → D (pth i)) (h : Cx)
    (hst : ∀ i, i < Nm → Eqv (pth i + h) (pth (i + 1))) (k : Nat)
    (hh : R.Le (norm h) (R.ofQ (invSucc (ω k)))) (hhB : R.Le (norm h * B) (R.ofQ (invSucc 1)))
    {a : R} (ha0 : R.Le (R.ofQ 0) a) (ha : R.Le a (norm (F (pth 0) (hp 0 (Nat.zero_le _))))) :
    ∀ n (hn : n ≤ Nm), R.Le (a * R.exp (-(R.ofQ 2 * (R.ofQ (mq n) * (norm h * B)))) + -(R.ofQ (mq n) * (norm h * R.ofQ (invSucc k))))
      (norm (F (pth n) (hp n hn)))
  | 0, _ => by
    refine R.le_trans (R.le_of_eqv ?_) ha
    have e : R.Eqv (R.exp (-(R.ofQ 2 * (R.ofQ (mq 0) * (norm h * B))))) (R.ofQ 1) :=
      R.eqv_trans (R.exp_respects (RE.eqv [norm h * B] (e1 := .neg (.mul (.const 2) (.mul (.const (mq 0)) (.var 0))))
        (e2 := .const 0) fun v => by qr2)) R.exp_zero
    exact R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) e) (RE.eqv [norm h * R.ofQ (invSucc k)]
      (e1 := .neg (.mul (.const (mq 0)) (.var 0))) (e2 := .const 0) fun v => by qr2))
      (RE.eqv [a] (e1 := .add (.mul (.var 0) (.const 1)) (.const 0)) (e2 := .var 0) fun v => by qr2)
  | n + 1, hn => by
    have ih := gronwall hDe hd hFe hB0 hB pth hp h hst k hh hhB ha0 ha n (by omega)
    have hzh : D (pth n + h) := hDe (eqv_symm (hst n (by omega))) (hp (n + 1) hn)
    have st := gron_one hd hB k (hp n (by omega)) hzh hh
    have eF := hFe _ _ hzh (hp (n + 1) hn) (hst n (by omega))
    have hu0 : R.Le (R.ofQ 0) (norm h * B) := R.mul_nonneg (norm_nonneg _) hB0
    have hq0 : R.Le (R.ofQ 0) (R.ofQ 1 + -(norm h * B)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 1) (.neg (.const 1))) fun _ => by qr2))
        (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans hhB (R.ofQ_le (invSucc_le_one 1)))))
    -- `e^{−2y} ≤ 1 − y` for `y ≤ 1/2`
    have hexp : R.Le (R.exp (-(R.ofQ 2 * (norm h * B)))) (R.ofQ 1 + -(norm h * B)) :=
      one_sub_ge_exp (c := 2) (θ := invSucc 1) (by decide) hhB (invSucc_le_one 1) (by decide) hu0 (R.le_refl _)
    have hE := R.exp_nonneg (-(R.ofQ 2 * (R.ofQ (mq n) * (norm h * B))))
    have hEE : R.Eqv (R.exp (-(R.ofQ 2 * (R.ofQ (mq n) * (norm h * B)))) * R.exp (-(R.ofQ 2 * (norm h * B))))
        (R.exp (-(R.ofQ 2 * (R.ofQ (mq (n + 1)) * (norm h * B))))) :=
      R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [norm h * B]
        (e1 := .add (.neg (.mul (.const 2) (.mul (.const (mq n)) (.var 0)))) (.neg (.mul (.const 2) (.var 0))))
        (e2 := .neg (.mul (.const 2) (.mul (.const (mq (n + 1))) (.var 0)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
          push_cast; iring))
    generalize R.exp (-(R.ofQ 2 * (R.ofQ (mq n) * (norm h * B)))) = En at ih hE hEE
    generalize R.exp (-(R.ofQ 2 * (norm h * B))) = E1 at hexp hEE
    generalize norm h * B = u at hu0 hq0 hexp hEE st
    have hX := R.mul_le_mul_nonneg ih hq0
    refine R.le_trans ?_ (R.le_of_eqv_of_le (R.eqv_refl _) (R.le_trans (R.add_le_add hX (R.le_refl _))
      (R.le_trans st (R.le_of_eqv (norm_respects eF)))))
    have hnh := R.mul_nonneg (R.ofQ_le (ofInt_nonneg n)) (R.mul_nonneg (norm_nonneg h) (R.ofQ_le (invSucc_nonneg k)))
    -- `(aE − Q)(1 − u) − h e ≥ a E E₁ − Q − h e`
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hEE))
      (R.eqv_refl _)) (RE.eqv [a * (En * E1), norm h * R.ofQ (invSucc k)]
        (e1 := .add (.var 0) (.neg (.mul (.const (mq (n + 1))) (.var 1))))
        (e2 := .add (.add (.var 0) (.neg (.mul (.const (mq n)) (.var 1)))) (.neg (.var 1))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
          push_cast; iring))) ?_
    have hm : R.Le (a * (En * E1)) ((a * En) * (R.ofQ 1 + -u)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [a, En, E1] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qr2))
        (R.mul_le_mul_left' (R.mul_nonneg ha0 hE) hexp)
    have hq1 : R.Le (-(R.ofQ (mq n) * (norm h * R.ofQ (invSucc k))))
        (-(R.ofQ (mq n) * (norm h * R.ofQ (invSucc k))) * (R.ofQ 1 + -u)) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq n) * (norm h * R.ofQ (invSucc k)), u]
        (e1 := .neg (.var 0)) (e2 := .add (.mul (.neg (.var 0)) (.add (.const 1) (.neg (.var 1))))
          (.neg (.mul (.var 0) (.var 1)))) fun v => by qr2)) ?_
      refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg hnh hu0))) (R.le_of_eqv ?_)
      exact RE.eqv [R.ofQ (mq n) * (norm h * R.ofQ (invSucc k)), u]
        (e1 := .add (.mul (.neg (.var 0)) (.add (.const 1) (.neg (.var 1)))) (.neg (.const 0)))
        (e2 := .mul (.neg (.var 0)) (.add (.const 1) (.neg (.var 1)))) fun v => by qr2
    refine R.le_trans (R.add_le_add (R.add_le_add hm hq1) (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [a * En, R.ofQ (mq n) * (norm h * R.ofQ (invSucc k)), u, norm h * R.ofQ (invSucc k)]
      (e1 := .add (.add (.mul (.var 0) (.add (.const 1) (.neg (.var 2))))
        (.mul (.neg (.var 1)) (.add (.const 1) (.neg (.var 2))))) (.neg (.var 3)))
      (e2 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.const 1) (.neg (.var 2)))) (.neg (.var 3)))
      fun v => by qr2

end Cx

end TDLean.Constructive
