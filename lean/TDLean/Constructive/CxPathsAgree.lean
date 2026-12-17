/-
  TDLean.Constructive.CxPathsAgree -- the two routes to `−ζ'/ζ` agree: `G = L` on `Re s > 1`.

  * **`ζ` cancels on `Re s > 1`** (`Cx.zeta_cancel`): if `X ζ = 0` and `‖X‖ ≤ B` then `X = 0`,
    since `X = X (1 − E_P ζ) + E_P (X ζ)` gives `‖X‖ ≤ B ‖E_P ζ − 1‖ → 0` by the Euler product
    with a rate. No lower bound for `|ζ|` is needed.
  * **`G = L`** (`Cx.G_eq_L`): path A's `G = Σ_p log p p^{−s}/(1 − p^{−s})` (Euler product) and
    path B's `L = Σ Λ(n) n^{−s}` (Dirichlet convolution) both satisfy `· ζ = −ζ'`.
    Hence also `Φ + R = L` (`Cx.Phi_R_eq_L`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLambdaSeries
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem cancel_alg (X E Z : Cx) :
    Eqv X (X * (ofR (R.ofQ 1) + -(E * Z)) + E * (X * Z)) :=
  ⟨RE.eqv [X.re, X.im, E.re, E.im, Z.re, Z.im]
    (e1 := (.var 0))
    (e2 := (.add (.add (.mul (.var 0) (.add (.const 1) (.neg (.add (.mul (.var 2) (.var 4)) (.neg
      (.mul (.var 3) (.var 5))))))) (.neg (.mul (.var 1) (.add (.const 0) (.neg (.add (.mul (.var
      2) (.var 5)) (.mul (.var 3) (.var 4)))))))) (.add (.mul (.var 2) (.add (.mul (.var 0) (.var
      4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5))
      (.mul (.var 1) (.var 4))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [X.re, X.im, E.re, E.im, Z.re, Z.im]
    (e1 := (.var 1))
    (e2 := (.add (.add (.mul (.var 0) (.add (.const 0) (.neg (.add (.mul (.var 2) (.var 5)) (.mul
      (.var 3) (.var 4)))))) (.mul (.var 1) (.add (.const 1) (.neg (.add (.mul (.var 2) (.var 4))
      (.neg (.mul (.var 3) (.var 5)))))))) (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5))
      (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var
      1) (.var 5))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem submul_alg (A B Z : Cx) : Eqv ((A + -B) * Z) (A * Z + -(B * Z)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, Z.re, Z.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg
      (.var 3))) (.var 5)))))
    (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul
      (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, Z.re, Z.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var
      3))) (.var 4))))
    (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var
      2) (.var 5)) (.mul (.var 3) (.var 4))))))
    fun v => by qring⟩

/-- **`ζ` cancels on `Re s > 1`**: `X ζ = 0` and `‖X‖ ≤ B` give `X = 0`. -/
theorem zeta_cancel {j : Nat} {s : Cx} (hs : ZHalf j s) {X : Cx} {B : Nat}
    (hX : R.Le (norm X) (R.ofQ (mq B))) (h : Eqv (X * zeta j s hs) (ofR (R.ofQ 0))) :
    Eqv X (ofR (R.ofQ 0)) := by
  refine eqv_zero_of_norm (R.le_of_le_add_small (c := B) fun k => ?_)
  have e := R.le_trans (euler_product hs (dμ 2 j k)) (derr (Nat.le_refl _))
  have e' := R.le_of_eqv_of_le (norm_sub_comm _ _) e
  have h0 : R.Le (norm (eulerP s (dμ 2 j k + 1) * (X * zeta j s hs))) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (mul_respects (eqv_refl _) h) (mul_zero_eqv _)))
  generalize eulerP s (dμ 2 j k + 1) = E at e' h0
  generalize zeta j s hs = Z at e' h0
  refine R.le_of_eqv_of_le (norm_respects (cancel_alg X E Z)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le_of hX) (R.mul_le_mul_ofQ (ofInt_nonneg _)
      e')) h0) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq B)) (.const (invSucc k))) (.const 0))
    (e2 := .add (.const 0) (.const (ofInt ((B : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

theorem norm_sub_le_mq {A B : Cx} {a b : Nat} (hA : R.Le (norm A) (R.ofQ (mq a)))
    (hB : R.Le (norm B) (R.ofQ (mq b))) : R.Le (norm (A + -B)) (R.ofQ (mq (a + b))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hA (R.le_of_eqv_of_le (norm_neg _) hB))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a + b)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, Int.natCast_mul]
        first | iring | (push_cast; iring))))

/-- **The two paths agree**: `G(s) = L(s)` on `Re s ≥ 1 + 1/(j+1)`. -/
theorem G_eq_L {j : Nat} {s : Cx} (hs : ZHalf j s) : Eqv (Gs j s hs) (Lam j s hs) := by
  have hX := norm_sub_le_mq (dlim_norm_le (tG_bound hs)) (dlim_norm_le (lamT_bound hs))
  have h : Eqv ((Gs j s hs + -Lam j s hs) * zeta j s hs) (ofR (R.ofQ 0)) :=
    eqv_trans (submul_alg _ _ _) (eqv_trans (add_respects (G_zeta hs) (neg_respects (Lam_zeta hs)))
      (sub_self_zero _))
  exact eqv_of_norm_sub (R.le_of_eqv (norm_zero_eqv (zeta_cancel hs hX h)))

/-- **`Φ + R = L`**: path A's split of `G`, read in path B's series. -/
theorem Phi_R_eq_L {j : Nat} {s : Cx} (hs : ZHalf j s) :
    Eqv (Phi j s hs + Rs j s hs) (Lam j s hs) :=
  eqv_trans (eqv_symm (G_split hs)) (G_eq_L hs)

end Cx

end TDLean.Constructive
