/-
  TDLean.Constructive.CxTailTerm -- **one step of `∫₁ᴺ (θ(u) − u) u^{−s−1} du`**.

  For `n = m + 1 ≥ 3` and `u = n + τ`, `τ ∈ [0, 1]`, `θ` is constant (`= θ(n)`), and
  `∫₀¹ (θ(n) − u) u^{−s−1} dτ = −θ(n) ((n+1)^{−s} − n^{−s})/s + ((n+1)^{1−s} − n^{1−s})/(s−1)`
  (`Cx.tint_ftc`, by the fundamental theorem of calculus with the primitive
  `−θ(n) u^{−s}/s + u^{1−s}/(s−1)`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRealPow
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem tA1_alg (T I S U : Cx) : Eqv ((-(T * I)) * (-(S * U))) (T * U * (S * I)) :=
  ⟨RE.eqv [T.re, T.im, I.re, I.im, S.re, S.im, U.re, U.im]
    (e1 := (.add (.mul (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.neg (.mul (.neg
      (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.neg (.add (.mul (.var 4) (.var
      7)) (.mul (.var 5) (.var 6))))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul
      (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3))))) (.neg (.mul (.add (.mul (.var 0) (.var
      7)) (.mul (.var 1) (.var 6))) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))))))
    fun v => by qring,
  RE.eqv [T.re, T.im, I.re, I.im, S.re, S.im, U.re, U.im]
    (e1 := (.add (.mul (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))) (.mul (.neg (.add (.mul
      (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg
      (.mul (.var 5) (.var 7))))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul
      (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))) (.mul (.add (.mul (.var 0) (.var 7)) (.mul
      (.var 1) (.var 6))) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))))))
    fun v => by qring⟩

theorem tA2_alg (I S U : Cx) : Eqv (I * (-(S * U))) (-U * (S * I)) :=
  ⟨RE.eqv [I.re, I.im, S.re, S.im, U.re, U.im]
    (e1 := (.add (.mul (.var 0) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var
      5)))))) (.neg (.mul (.var 1) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var
      4))))))))
    (e2 := (.add (.mul (.neg (.var 4)) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var
      1))))) (.neg (.mul (.neg (.var 5)) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var
      0)))))))
    fun v => by qring,
  RE.eqv [I.re, I.im, S.re, S.im, U.re, U.im]
    (e1 := (.add (.mul (.var 0) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))
      (.mul (.var 1) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))))
    (e2 := (.add (.mul (.neg (.var 4)) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))
      (.mul (.neg (.var 5)) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))))))
    fun v => by qring⟩

theorem tA3_alg (T X U : Cx) : Eqv ((T + -X) * U) (T * U + -(X * U)) :=
  ⟨RE.eqv [T.re, T.im, X.re, X.im, U.re, U.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg
      (.var 3))) (.var 5)))))
    (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul
      (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    fun v => by qring,
  RE.eqv [T.re, T.im, X.re, X.im, U.re, U.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var
      3))) (.var 4))))
    (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var
      2) (.var 5)) (.mul (.var 3) (.var 4))))))
    fun v => by qring⟩

theorem tA4_alg (c1 c2 X1 Y1 X0 Y0 : Cx) :
    Eqv ((c1 * X1 + c2 * Y1) + -(c1 * X0 + c2 * Y0)) (c1 * (X1 + -X0) + c2 * (Y1 + -Y0)) :=
  ⟨RE.eqv [c1.re, c1.im, c2.re, c2.im, X1.re, X1.im, Y1.re, Y1.im, X0.re, X0.im, Y0.re, Y0.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul
      (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.add (.add (.mul (.var 0) (.var
      8)) (.neg (.mul (.var 1) (.var 9)))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3)
      (.var 11))))))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.var 4) (.neg (.var 8)))) (.neg (.mul (.var 1) (.add
      (.var 5) (.neg (.var 9)))))) (.add (.mul (.var 2) (.add (.var 6) (.neg (.var 10)))) (.neg
      (.mul (.var 3) (.add (.var 7) (.neg (.var 11))))))))
    fun v => by qring,
  RE.eqv [c1.re, c1.im, c2.re, c2.im, X1.re, X1.im, Y1.re, Y1.im, X0.re, X0.im, Y0.re, Y0.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var
      2) (.var 7)) (.mul (.var 3) (.var 6)))) (.neg (.add (.add (.mul (.var 0) (.var 9)) (.mul
      (.var 1) (.var 8))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.var 5) (.neg (.var 9)))) (.mul (.var 1) (.add (.var
      4) (.neg (.var 8))))) (.add (.mul (.var 2) (.add (.var 7) (.neg (.var 11)))) (.mul (.var 3)
      (.add (.var 6) (.neg (.var 10)))))))
    fun v => by qring⟩

/-- `θ(n)`, `n = m + 1`, as a complex number. -/
abbrev thn (m : Nat) : Cx := ofR (R.theta (m + 1))

/-- The integrand `(θ(n) − u) u^{−s−1}`, `u = n + τ`. -/
def tint (s : Cx) (m : Nat) (τ : R) : Cx :=
  (thn m + -ofR (uarg m τ)) * upow (s + ofR (R.ofQ 1)) m τ

/-- The primitive `−θ(n) u^{−s}/s + u^{1−s}/(s−1)`. -/
def tprim (s : Cx) (m : Nat) (a : Apart0 s) (b : Apart0 (s + -ofR (R.ofQ 1))) (τ : R) : Cx :=
  -(thn m * inv s a) * upow s m τ + inv (s + -ofR (R.ofQ 1)) b * upow (s + -ofR (R.ofQ 1)) m τ

/-- **The closed form** `−θ(n)((n+1)^{−s} − n^{−s})/s + ((n+1)^{1−s} − n^{1−s})/(s−1)`. -/
def tcl (s : Cx) (m : Nat) (a : Apart0 s) (b : Apart0 (s + -ofR (R.ofQ 1))) : Cx :=
  -(thn m * inv s a) * (npow s (m + 1) + -npow s m) +
    inv (s + -ofR (R.ofQ 1)) b * (npow (s + -ofR (R.ofQ 1)) (m + 1) + -npow (s + -ofR (R.ofQ 1)) m)

theorem sm1p1 (s : Cx) : Eqv (s + -ofR (R.ofQ 1) + ofR (R.ofQ 1)) s :=
  ⟨RE.eqv [s.re] (e1 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) (e2 := .var 0)
    fun v => by qring,
   RE.eqv [s.im] (e1 := .add (.add (.var 0) (.neg (.const 0))) (.const 0)) (e2 := .var 0)
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩

theorem tder_eq (s : Cx) {m : Nat} (hm : 2 ≤ m) (a : Apart0 s) (b : Apart0 (s + -ofR (R.ofQ 1)))
    (τ : R) :
    Eqv (-(thn m * inv s a) * (upow s m τ * gam' s m τ) + inv (s + -ofR (R.ofQ 1)) b *
        (upow (s + -ofR (R.ofQ 1)) m τ * gam' (s + -ofR (R.ofQ 1)) m τ)) (tint s m τ) := by
  have L1 : Eqv (-(thn m * inv s a) * (upow s m τ * gam' s m τ))
      (thn m * upow (s + ofR (R.ofQ 1)) m τ) :=
    eqv_trans (mul_respects (eqv_refl _) (upow_deriv_eq s hm τ)) (eqv_trans (tA1_alg _ _ _ _)
      (eqv_trans (mul_respects (eqv_refl _) (mul_inv s a)) (mul_one_eqv _)))
  have L2 : Eqv (inv (s + -ofR (R.ofQ 1)) b * (upow (s + -ofR (R.ofQ 1)) m τ *
      gam' (s + -ofR (R.ofQ 1)) m τ)) (-upow s m τ) :=
    eqv_trans (mul_respects (eqv_refl _) (upow_deriv_eq _ hm τ)) (eqv_trans (tA2_alg _ _ _)
      (eqv_trans (mul_respects (eqv_refl _) (mul_inv _ b)) (eqv_trans (mul_one_eqv _)
        (neg_respects (upow_wrespects (sm1p1 s) m τ)))))
  refine eqv_trans (add_respects L1 L2) ?_
  unfold tint
  exact eqv_symm (eqv_trans (tA3_alg _ _ _) (add_respects (eqv_refl _)
    (neg_respects (upow_mul_u s hm τ))))

/-- **The step integral in closed form.** -/
theorem tint_ftc (s : Cx) {m : Nat} (hm : 2 ≤ m) (a : Apart0 s)
    (b : Apart0 (s + -ofR (R.ofQ 1))) {ω : Nat → Nat} (hu : UCI (tint s m) 1 ω) :
    Eqv (intI (tint s m) hu q_abs0 q_abs1) (tcl s m a b) := by
  obtain ⟨ω1, h1⟩ := upow_hasDerivR s hm
  obtain ⟨ω2, h2⟩ := upow_hasDerivR (s + -ofR (R.ofQ 1)) hm
  have hD : HasDerivR (tprim s m a b) (tint s m) _ :=
    hasDerivR_congr (hasDerivR_add (hasDerivR_cmul (-(thn m * inv s a)) h1)
      (hasDerivR_cmul (inv (s + -ofR (R.ofQ 1)) b) h2)) (tder_eq s hm a b)
  have hGe : ∀ x y, R.Eqv x y → Eqv (tprim s m a b x) (tprim s m a b y) := fun x y h =>
    add_respects (mul_respects (eqv_refl _) (upow_respects s m h))
      (mul_respects (eqv_refl _) (upow_respects _ m h))
  have f := intI_ftc hu hD hGe (Nat.le_refl 1) q_abs0 q_abs1
  refine eqv_trans f ?_
  unfold tprim tcl
  refine eqv_trans (tA4_alg _ _ _ _ _ _) ?_
  exact add_respects (mul_respects (eqv_refl _) (add_respects (upow_one s hm)
    (neg_respects (upow_zero s hm)))) (mul_respects (eqv_refl _) (add_respects (upow_one _ hm)
      (neg_respects (upow_zero _ hm))))

end Cx

end TDLean.Constructive
