/-
  TDLean.Constructive.CxLogDeriv -- `−ζ'/ζ` through the Euler product (path A), and
  `Φ(s) = Σ_p log p · p^{−s}`.

  * **`1 − p^{−s}` is apart from `0`** on `Re s ≥ 1`, with rate `1/2`, since
    `Re (1 − p^{−s}) ≥ 1 − p^{−Re s} ≥ 1/2` (`Cx.apartOne`); its inverse `Cx.ui` is data,
    with `‖(1 − p^{−s})^{−1}‖ ≤ 4`.
  * **`G(s) = Σ_p log p · p^{−s} (1 − p^{−s})^{−1}`** (`Cx.Gs`), and the finite identity
    `E_P · Σ_{p ≤ P} log p p^{−s}/(1 − p^{−s}) = H_P` (`Cx.euler_G`), so the log-Euler identity
    of `CxLogSieve` reads `E_P (−ζ' − G_P ζ) → 0`.
  * **`G · ζ = −ζ'`** on `Re s > 1` (`Cx.G_zeta`): cancelling `E_P` costs only `E_P ζ → 1`
    (`Cx.euler_product`) and the bounds `‖ζ‖, ‖ζ'‖, ‖G_P‖ ≤ const` (`Cx.dsum_norm_le`,
    `Cx.dlim_norm_le`).
  * **`Φ(s) = Σ_p log p · p^{−s}`** (`Cx.Phi`) and **`R(s) = Σ_p log p · p^{−2s}/(1 − p^{−s})`**
    (`Cx.Rs`), with `G = Φ + R` termwise (`Cx.G_split`), hence
    **`(Φ + R) · ζ = −ζ'`** (`Cx.Phi_R_zeta`), the form Newman's argument uses.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogSieve
import TDLean.Constructive.CxZeta341
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Identities -/

theorem addback_alg (w s : Cx) : Eqv w ((w + -s) + s) :=
  ⟨RE.eqv [w.re, w.im, s.re, s.im]
    (e1 := (.var 0))
    (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.var 2)))
    fun v => by qring,
  RE.eqv [w.re, w.im, s.re, s.im]
    (e1 := (.var 1))
    (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.var 3)))
    fun v => by qring⟩

theorem limadd_alg (sL tL uL S T U : Cx) :
    Eqv (sL + -(tL + uL)) (((-(S + -sL) + (T + -tL)) + (U + -uL)) + (S + -(T + U))) :=
  ⟨RE.eqv [sL.re, sL.im, tL.re, tL.im, uL.re, uL.im, S.re, S.im, T.re, T.im, U.re, U.im]
    (e1 := (.add (.var 0) (.neg (.add (.var 2) (.var 4)))))
    (e2 := (.add (.add (.add (.neg (.add (.var 6) (.neg (.var 0)))) (.add (.var 8) (.neg (.var
      2)))) (.add (.var 10) (.neg (.var 4)))) (.add (.var 6) (.neg (.add (.var 8) (.var 10))))))
    fun v => by qring,
  RE.eqv [sL.re, sL.im, tL.re, tL.im, uL.re, uL.im, S.re, S.im, T.re, T.im, U.re, U.im]
    (e1 := (.add (.var 1) (.neg (.add (.var 3) (.var 5)))))
    (e2 := (.add (.add (.add (.neg (.add (.var 7) (.neg (.var 1)))) (.add (.var 9) (.neg (.var
      3)))) (.add (.var 11) (.neg (.var 5)))) (.add (.var 7) (.neg (.add (.var 9) (.var 11))))))
    fun v => by qring⟩

theorem split_alg (X c u : Cx) :
    Eqv (X * u) ((X + (X * c) * u) + X * ((ofR (R.ofQ 1) + -c) * u + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [X.re, X.im, c.re, c.im, u.re, u.im]
    (e1 := (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))
    (e2 := (.add (.add (.var 0) (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1)
      (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (.var 5))))) (.add (.mul (.var 0) (.add (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var
      4)) (.neg (.mul (.add (.const 0) (.neg (.var 3))) (.var 5)))) (.neg (.const 1)))) (.neg
      (.mul (.var 1) (.add (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 5)) (.mul (.add
      (.const 0) (.neg (.var 3))) (.var 4))) (.neg (.const 0))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [X.re, X.im, c.re, c.im, u.re, u.im]
    (e1 := (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))
    (e2 := (.add (.add (.var 1) (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1)
      (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var
      4)))) (.add (.mul (.var 0) (.add (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 5))
      (.mul (.add (.const 0) (.neg (.var 3))) (.var 4))) (.neg (.const 0)))) (.mul (.var 1) (.add
      (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.const 0) (.neg
      (.var 3))) (.var 5)))) (.neg (.const 1)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem egt_alg (E c G d u : Cx) :
    Eqv ((E * (ofR (R.ofQ 1) + -c)) * (G + d * u))
      ((E * G) * (ofR (R.ofQ 1) + -c) + (d * E) * ((ofR (R.ofQ 1) + -c) * u)) :=
  ⟨RE.eqv [E.re, E.im, c.re, c.im, G.re, G.im, d.re, d.im, u.re, u.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.const 1) (.neg (.var 2)))) (.neg (.mul (.var
      1) (.add (.const 0) (.neg (.var 3)))))) (.add (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg
      (.mul (.var 7) (.var 9)))))) (.neg (.mul (.add (.mul (.var 0) (.add (.const 0) (.neg (.var
      3)))) (.mul (.var 1) (.add (.const 1) (.neg (.var 2))))) (.add (.var 5) (.add (.mul (.var 6)
      (.var 9)) (.mul (.var 7) (.var 8))))))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add
      (.const 1) (.neg (.var 2)))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var
      4))) (.add (.const 0) (.neg (.var 3)))))) (.add (.mul (.add (.mul (.var 6) (.var 0)) (.neg
      (.mul (.var 7) (.var 1)))) (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 8)) (.neg
      (.mul (.add (.const 0) (.neg (.var 3))) (.var 9))))) (.neg (.mul (.add (.mul (.var 6) (.var
      1)) (.mul (.var 7) (.var 0))) (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 9)) (.mul
      (.add (.const 0) (.neg (.var 3))) (.var 8))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [E.re, E.im, c.re, c.im, G.re, G.im, d.re, d.im, u.re, u.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.const 1) (.neg (.var 2)))) (.neg (.mul (.var
      1) (.add (.const 0) (.neg (.var 3)))))) (.add (.var 5) (.add (.mul (.var 6) (.var 9)) (.mul
      (.var 7) (.var 8))))) (.mul (.add (.mul (.var 0) (.add (.const 0) (.neg (.var 3)))) (.mul
      (.var 1) (.add (.const 1) (.neg (.var 2))))) (.add (.var 4) (.add (.mul (.var 6) (.var 8))
      (.neg (.mul (.var 7) (.var 9))))))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add
      (.const 0) (.neg (.var 3)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))
      (.add (.const 1) (.neg (.var 2))))) (.add (.mul (.add (.mul (.var 6) (.var 0)) (.neg (.mul
      (.var 7) (.var 1)))) (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 9)) (.mul (.add
      (.const 0) (.neg (.var 3))) (.var 8)))) (.mul (.add (.mul (.var 6) (.var 1)) (.mul (.var 7)
      (.var 0))) (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 8)) (.neg (.mul (.add (.const
      0) (.neg (.var 3))) (.var 9))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem lim_alg (G Z D Gf E : Cx) :
    Eqv (G * Z + -(-D))
      ((-(Z * (E * -D + -((E * Gf) * Z))) + (-D + -(Gf * Z)) * (E * Z + -ofR (R.ofQ 1))) +
        -(Z * (Gf + -G))) :=
  ⟨RE.eqv [G.re, G.im, Z.re, Z.im, D.re, D.im, Gf.re, Gf.im, E.re, E.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.neg (.var
      4)))))
    (e2 := (.add (.add (.neg (.add (.mul (.var 2) (.add (.add (.mul (.var 8) (.neg (.var 4)))
      (.neg (.mul (.var 9) (.neg (.var 5))))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 6))
      (.neg (.mul (.var 9) (.var 7)))) (.var 2)) (.neg (.mul (.add (.mul (.var 8) (.var 7)) (.mul
      (.var 9) (.var 6))) (.var 3))))))) (.neg (.mul (.var 3) (.add (.add (.mul (.var 8) (.neg
      (.var 5))) (.mul (.var 9) (.neg (.var 4)))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 6))
      (.neg (.mul (.var 9) (.var 7)))) (.var 3)) (.mul (.add (.mul (.var 8) (.var 7)) (.mul (.var
      9) (.var 6))) (.var 2))))))))) (.add (.mul (.add (.neg (.var 4)) (.neg (.add (.mul (.var 6)
      (.var 2)) (.neg (.mul (.var 7) (.var 3)))))) (.add (.add (.mul (.var 8) (.var 2)) (.neg
      (.mul (.var 9) (.var 3)))) (.neg (.const 1)))) (.neg (.mul (.add (.neg (.var 5)) (.neg (.add
      (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2))))) (.add (.add (.mul (.var 8) (.var 3))
      (.mul (.var 9) (.var 2))) (.neg (.const 0))))))) (.neg (.add (.mul (.var 2) (.add (.var 6)
      (.neg (.var 0)))) (.neg (.mul (.var 3) (.add (.var 7) (.neg (.var 1)))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [G.re, G.im, Z.re, Z.im, D.re, D.im, Gf.re, Gf.im, E.re, E.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.neg (.var 5)))))
    (e2 := (.add (.add (.neg (.add (.mul (.var 2) (.add (.add (.mul (.var 8) (.neg (.var 5)))
      (.mul (.var 9) (.neg (.var 4)))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 6)) (.neg
      (.mul (.var 9) (.var 7)))) (.var 3)) (.mul (.add (.mul (.var 8) (.var 7)) (.mul (.var 9)
      (.var 6))) (.var 2)))))) (.mul (.var 3) (.add (.add (.mul (.var 8) (.neg (.var 4))) (.neg
      (.mul (.var 9) (.neg (.var 5))))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 6)) (.neg
      (.mul (.var 9) (.var 7)))) (.var 2)) (.neg (.mul (.add (.mul (.var 8) (.var 7)) (.mul (.var
      9) (.var 6))) (.var 3))))))))) (.add (.mul (.add (.neg (.var 4)) (.neg (.add (.mul (.var 6)
      (.var 2)) (.neg (.mul (.var 7) (.var 3)))))) (.add (.add (.mul (.var 8) (.var 3)) (.mul
      (.var 9) (.var 2))) (.neg (.const 0)))) (.mul (.add (.neg (.var 5)) (.neg (.add (.mul (.var
      6) (.var 3)) (.mul (.var 7) (.var 2))))) (.add (.add (.mul (.var 8) (.var 2)) (.neg (.mul
      (.var 9) (.var 3)))) (.neg (.const 1)))))) (.neg (.add (.mul (.var 2) (.add (.var 7) (.neg
      (.var 1)))) (.mul (.var 3) (.add (.var 6) (.neg (.var 0))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-! ## Limits of sums, and bounds on Dirichlet sums -/

theorem CauchySeq.lim_add (s t u : CauchySeq) (h : ∀ i, Eqv (s.zs i) (t.zs i + u.zs i)) :
    Eqv s.lim (t.lim + u.lim) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 6) fun k => ?_)
  have e1 := s.lim_spec k (s.μ k + t.μ k + u.μ k) (by omega)
  have e2 := t.lim_spec k (s.μ k + t.μ k + u.μ k) (by omega)
  have e3 := u.lim_spec k (s.μ k + t.μ k + u.μ k) (by omega)
  have h0 := R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (h (s.μ k + t.μ k + u.μ k))
    (eqv_refl _)) (sub_self_zero _)))
  generalize s.zs (s.μ k + t.μ k + u.μ k) = S at e1 h0
  generalize t.zs (s.μ k + t.μ k + u.μ k) = T at e2 h0
  generalize u.zs (s.μ k + t.μ k + u.μ k) = U at e3 h0
  generalize s.lim = sL at e1 ⊢
  generalize t.lim = tL at e2 ⊢
  generalize u.lim = uL at e3 ⊢
  refine R.le_of_eqv_of_le (norm_respects (limadd_alg sL tL uL S T U)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) e1) e2)) e3))
      h0) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.add (.const (invSucc k + invSucc k))
    (.const (invSucc k + invSucc k))) (.const (invSucc k + invSucc k))) (.const 0))
    (e2 := .add (.const 0) (.const (ofInt ((6 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- `‖Σ_{n ≤ N} f n‖ ≤ K + K(j+1)` for terms bounded by `K (n+1)^{−1−1/(j+1)}`. -/
theorem dsum_norm_le {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (N : Nat) :
    R.Le (norm (dsum f N)) (R.ofQ (mq (K + K * (j + 1)))) := by
  have d := R.le_trans (dclose hf (Nat.zero_le N)) (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (rpow_le_one _ (R.ofQ_le (invSucc_nonneg j)) 0))
  have h1j : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc j)) :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)
      (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.ofQ_le (invSucc_nonneg j)))
  have f0 : R.Le (norm (dsum f 0)) (R.ofQ (mq K) * R.ofQ 1) :=
    R.le_trans (hf 0) (R.mul_le_mul_ofQ (ofInt_nonneg _) (rpow_le_one _ h1j 0))
  generalize dsum f N = SN at d ⊢
  generalize dsum f 0 = S0 at d f0
  refine R.le_of_eqv_of_le (norm_respects (addback_alg SN S0)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add d f0) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (K * (j + 1)))) (.const 1))
    (.mul (.const (mq K)) (.const 1))) (e2 := .const (mq (K + K * (j + 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      first | iring | (push_cast; iring)

/-- `‖Σ f‖ ≤ K + K(j+1) + 2` for the limit. -/
theorem dlim_norm_le {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) :
    R.Le (norm (dSeq f K j hf).lim) (R.ofQ (mq (K + K * (j + 1) + 2))) := by
  have e := (dSeq f K j hf).lim_spec 0 (dμ K j 0) (Nat.le_refl _)
  have hS := dsum_norm_le hf (dμ K j 0)
  change R.Le (norm (dsum f (dμ K j 0) + -(dSeq f K j hf).lim)) _ at e
  generalize dsum f (dμ K j 0) = S at e hS
  generalize (dSeq f K j hf).lim = W at e ⊢
  refine R.le_of_eqv_of_le (norm_respects (sub_back S W)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add hS (R.le_of_eqv_of_le (norm_neg _) e)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (mq (K + K * (j + 1)))) (.const (invSucc 0 + invSucc 0)))
    (e2 := .const (mq (K + K * (j + 1) + 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)

theorem zetaD_norm_le {j : Nat} {s : Cx} (hs : ZHalf j s) :
    R.Le (norm (zetaD j s hs))
      (R.ofQ (mq (2 * (8 * j + 8) + 2 * (8 * j + 8) * (2 * j + 1 + 1) + 2))) :=
  dlim_norm_le (gterm_bound hs)

/-! ## `1 − p^{−s}` is apart from `0` -/

theorem one_le_re {j : Nat} {s : Cx} (hs : ZHalf j s) : R.Le (R.ofQ 1) s.re :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)
    (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg j)))) hs

/-- `|Re (n+1)^{−s}| ≤ (n+1)^{−Re s}`. -/
theorem npow_re_abs (s : Cx) (n : Nat) : R.Le (R.abs (npow s n).re) (R.rpowNeg s.re n) := by
  have ea : R.Eqv (-(s * ofR (R.lnat n))).re (-(s.re * R.lnat n)) :=
    RE.eqv [s.re, s.im, R.lnat n] (e1 := .neg (.add (.mul (.var 0) (.var 2))
      (.neg (.mul (.var 1) (.const 0))))) (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring
  have he := R.exp_respects ea
  change R.Le (R.abs (R.exp (-(s * ofR (R.lnat n))).re * R.cos (-(s * ofR (R.lnat n))).im)) _
  have h0 := R.exp_nonneg (-(s * ofR (R.lnat n))).re
  generalize (-(s * ofR (R.lnat n))).im = b
  generalize R.exp (-(s * ofR (R.lnat n))).re = E at he h0 ⊢
  unfold R.rpowNeg
  exact R.le_trans (R.abs_mul_le_self h0 (R.abs_cos_le_one b)) (R.le_of_eqv he)

/-- **`1 − (n+1)^{−s}` is apart from `0`** for `n ≥ 1`, `Re s ≥ 1`: `‖1 − (n+1)^{−s}‖ ≥ 1/2`. -/
def apartOne {s : Cx} (hσ : R.Le (R.ofQ 1) s.re) {n : Nat} (hn : 1 ≤ n) :
    Apart0 (ofR (R.ofQ 1) + -npow s n) where
  k := 1
  bound := by
    have h1 := R.le_trans (R.le_abs_self' (npow s n).re) (R.le_trans (npow_re_abs s n)
      (rpow_le_half hσ hn))
    refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_re_le (ofR (R.ofQ 1) + -npow s n)))
    change R.Le (R.ofQ (invSucc 1)) (R.ofQ 1 + -(npow s n).re)
    generalize (npow s n).re = x at h1 ⊢
    exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 1))
      (e2 := .add (.const 1) (.neg (.const (rad 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide) (R.add_le_add (R.le_refl _) (R.neg_le_neg h1))

/-- **`(1 − (n+1)^{−s})^{−1}`**, as data. -/
def ui {s : Cx} (hσ : R.Le (R.ofQ 1) s.re) (n : Nat) (hn : 1 ≤ n) : Cx :=
  inv (ofR (R.ofQ 1) + -npow s n) (apartOne hσ hn)

theorem ui_spec {s : Cx} (hσ : R.Le (R.ofQ 1) s.re) (n : Nat) (hn : 1 ≤ n) :
    Eqv ((ofR (R.ofQ 1) + -npow s n) * ui hσ n hn) (ofR (R.ofQ 1)) :=
  mul_inv _ _

theorem ui_norm {s : Cx} (hσ : R.Le (R.ofQ 1) s.re) (n : Nat) (hn : 1 ≤ n) :
    R.Le (norm (ui hσ n hn)) (R.ofQ (mq 4)) :=
  norm_inv_le _ _

/-! ## The series `G = Σ_p log p p^{−s}/(1 − p^{−s})` and `R = Σ_p log p p^{−2s}/(1 − p^{−s})` -/

/-- The term `[p = m+1 prime] log p · p^{−s} (1 − p^{−s})^{−1}`. -/
def tG (s : Cx) (hσ : R.Le (R.ofQ 1) s.re) : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | m + 1 => cond (isPrimeB (m + 1 + 1))
      ((ofR (R.lnat (m + 1)) * npow s (m + 1)) * ui hσ (m + 1) (Nat.succ_pos m)) (ofR (R.ofQ 0))

/-- The term `[p = m+1 prime] log p · p^{−2s} (1 − p^{−s})^{−1}`. -/
def rT (s : Cx) (hσ : R.Le (R.ofQ 1) s.re) : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | m + 1 => cond (isPrimeB (m + 1 + 1))
      (((ofR (R.lnat (m + 1)) * npow s (m + 1)) * npow s (m + 1)) * ui hσ (m + 1) (Nat.succ_pos m))
      (ofR (R.ofQ 0))

theorem tG_true {s : Cx} (hσ : R.Le (R.ofQ 1) s.re) {m : Nat} (h : isPrimeB (m + 1 + 1) = true) :
    tG s hσ (m + 1) = (ofR (R.lnat (m + 1)) * npow s (m + 1)) * ui hσ (m + 1) (Nat.succ_pos m) := by
  change cond (isPrimeB (m + 1 + 1)) _ _ = _; rw [h]; rfl

theorem tG_false {s : Cx} (hσ : R.Le (R.ofQ 1) s.re) {m : Nat} (h : isPrimeB (m + 1 + 1) = false) :
    tG s hσ (m + 1) = ofR (R.ofQ 0) := by
  change cond (isPrimeB (m + 1 + 1)) _ _ = _; rw [h]; rfl

theorem rT_true {s : Cx} (hσ : R.Le (R.ofQ 1) s.re) {m : Nat} (h : isPrimeB (m + 1 + 1) = true) :
    rT s hσ (m + 1) =
      ((ofR (R.lnat (m + 1)) * npow s (m + 1)) * npow s (m + 1)) *
        ui hσ (m + 1) (Nat.succ_pos m) := by
  change cond (isPrimeB (m + 1 + 1)) _ _ = _; rw [h]; rfl

theorem rT_false {s : Cx} (hσ : R.Le (R.ofQ 1) s.re) {m : Nat} (h : isPrimeB (m + 1 + 1) = false) :
    rT s hσ (m + 1) = ofR (R.ofQ 0) := by
  change cond (isPrimeB (m + 1 + 1)) _ _ = _; rw [h]; rfl

theorem norm_zero_le_any (x : R) (hx : R.Le (R.ofQ 0) x) : R.Le (norm (ofR (R.ofQ 0))) x :=
  R.le_trans norm_zero_le' hx

theorem gterm_norm_eqv (s : Cx) (n : Nat) :
    R.Eqv (norm (ofR (R.lnat n) * npow s n)) (norm (gterm s n)) :=
  R.eqv_symm (norm_neg _)

theorem tG_le {s : Cx} (hσ : R.Le (R.ofQ 1) s.re) (n : Nat) :
    R.Le (norm (tG s hσ n)) (norm (gterm s n) * R.ofQ (mq 4)) := by
  have hz := R.mul_nonneg (norm_nonneg (gterm s n)) (R.ofQ_le (ofInt_nonneg 4))
  cases n with
  | zero => exact norm_zero_le_any _ hz
  | succ m =>
    cases h : isPrimeB (m + 1 + 1) with
    | false => rw [tG_false hσ h]; exact norm_zero_le_any _ hz
    | true =>
      rw [tG_true hσ h]
      exact R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _)
        (ui_norm hσ _ _)) (R.mul_le_mul_nonneg (R.le_of_eqv (gterm_norm_eqv s _))
          (R.ofQ_le (ofInt_nonneg 4))))

theorem rT_le {j : Nat} {s : Cx} (hs : ZHalf j s) (n : Nat) :
    R.Le (norm (rT s (one_le_re hs) n)) ((norm (gterm s n) * R.ofQ (mq 2)) * R.ofQ (mq 4)) := by
  have hz := R.mul_nonneg (R.mul_nonneg (norm_nonneg (gterm s n)) (R.ofQ_le (ofInt_nonneg 2)))
    (R.ofQ_le (ofInt_nonneg 4))
  cases n with
  | zero => exact norm_zero_le_any _ hz
  | succ m =>
    cases h : isPrimeB (m + 1 + 1) with
    | false => rw [rT_false _ h]; exact norm_zero_le_any _ hz
    | true =>
      rw [rT_true _ h]
      exact R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _)
        (ui_norm _ _ _)) (R.mul_le_mul_nonneg (R.le_trans (norm_mul_le _ _) (R.le_trans
          (R.mul_le_mul_left' (norm_nonneg _) (norm_npow_le_two hs _)) (R.mul_le_mul_nonneg
            (R.le_of_eqv (gterm_norm_eqv s _)) (R.ofQ_le (ofInt_nonneg 2)))))
          (R.ofQ_le (ofInt_nonneg 4))))

theorem tG_bound {j : Nat} {s : Cx} (hs : ZHalf j s) :
    DBound (tG s (one_le_re hs)) (4 * (2 * (8 * j + 8))) (2 * j + 1) := fun n =>
  R.le_trans (tG_le _ n) (R.le_trans (R.mul_le_mul_nonneg (gterm_bound hs n)
    (R.ofQ_le (ofInt_nonneg 4))) (R.le_of_eqv (RE.eqv
      [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n]
      (e1 := .mul (.mul (.const (mq (2 * (8 * j + 8)))) (.var 0)) (.const (mq 4)))
      (e2 := .mul (.const (mq (4 * (2 * (8 * j + 8))))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
          ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))))

theorem rT_bound {j : Nat} {s : Cx} (hs : ZHalf j s) :
    DBound (rT s (one_le_re hs)) (8 * (2 * (8 * j + 8))) (2 * j + 1) := fun n =>
  R.le_trans (rT_le hs n) (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg
    (gterm_bound hs n) (R.ofQ_le (ofInt_nonneg 2))) (R.ofQ_le (ofInt_nonneg 4)))
    (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * j + 1))) n]
      (e1 := .mul (.mul (.mul (.const (mq (2 * (8 * j + 8)))) (.var 0)) (.const (mq 2)))
        (.const (mq 4)))
      (e2 := .mul (.const (mq (8 * (2 * (8 * j + 8))))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
          ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))))

/-- **`G(s) = Σ_p log p · p^{−s}/(1 − p^{−s})`** on `Re s ≥ 1 + 1/(j+1)`. -/
def Gs (j : Nat) (s : Cx) (hs : ZHalf j s) : Cx :=
  (dSeq (tG s (one_le_re hs)) (4 * (2 * (8 * j + 8))) (2 * j + 1) (tG_bound hs)).lim

/-- **`Φ(s) = Σ_p log p · p^{−s}`** on `Re s ≥ 1 + 1/(j+1)`. -/
def Phi (j : Nat) (s : Cx) (hs : ZHalf j s) : Cx := Ls isPrimeB j s hs

/-- **`R(s) = Σ_p log p · p^{−2s}/(1 − p^{−s})`** on `Re s ≥ 1 + 1/(j+1)`. -/
def Rs (j : Nat) (s : Cx) (hs : ZHalf j s) : Cx :=
  (dSeq (rT s (one_le_re hs)) (8 * (2 * (8 * j + 8))) (2 * j + 1) (rT_bound hs)).lim

/-! ## `G = Φ + R` -/

theorem tG_split {s : Cx} (hσ : R.Le (R.ofQ 1) s.re) (n : Nat) :
    Eqv (tG s hσ n) (wl isPrimeB s n + rT s hσ n) := by
  cases n with
  | zero =>
    rw [wl_false (show isPrimeB (0 + 1) = false by decide)]; exact eqv_symm (zero_add' _)
  | succ m =>
    cases h : isPrimeB (m + 1 + 1) with
    | false =>
      rw [tG_false hσ h, wl_false h, rT_false hσ h]; exact eqv_symm (zero_add' _)
    | true =>
      rw [tG_true hσ h, wl_true h, rT_true hσ h]
      exact eqv_trans (split_alg _ _ _) (eqv_trans (add_respects (eqv_refl _) (eqv_trans
        (mul_respects (eqv_refl _) (eqv_trans (add_respects (ui_spec hσ _ _) (eqv_refl _))
          (sub_self_zero _))) (mul_zero_eqv _))) (eqv_symm (add_zero' _)))

theorem dsum_split {s : Cx} (hσ : R.Le (R.ofQ 1) s.re) : ∀ N,
    Eqv (dsum (tG s hσ) N) (dsum (wl isPrimeB s) N + dsum (rT s hσ) N)
  | 0 => tG_split hσ 0
  | N + 1 => eqv_trans (add_respects (dsum_split hσ N) (tG_split hσ (N + 1))) (r4_alg _ _ _ _)

/-- **`G = Φ + R`.** -/
theorem G_split {j : Nat} {s : Cx} (hs : ZHalf j s) : Eqv (Gs j s hs) (Phi j s hs + Rs j s hs) :=
  CauchySeq.lim_add _ _ _ (dsum_split (one_le_re hs))

/-! ## `E_P · G_P = H_P` -/

/-- **The finite log-Euler identity**: `E_P · Σ_{p ≤ P} log p p^{−s}/(1 − p^{−s}) = H_P`. -/
theorem euler_G {s : Cx} (hσ : R.Le (R.ofQ 1) s.re) : ∀ P,
    Eqv (eulerP s P * esum (tG s hσ) P) (eulerH s P)
  | 0 => mul_zero_eqv _
  | 1 => by
    change Eqv (cond (isPrimeB (0 + 1)) (eulerP s 0 * (ofR (R.ofQ 1) + -npow s 0)) (eulerP s 0) *
      (esum (tG s hσ) 0 + tG s hσ 0)) (cond (isPrimeB (0 + 1))
        (eulerH s 0 * (ofR (R.ofQ 1) + -npow s 0) + (ofR (R.lnat 0) * npow s 0) * eulerP s 0)
        (eulerH s 0))
    rw [show isPrimeB (0 + 1) = false by decide]
    exact eqv_trans (mul_respects (eqv_refl _) (eqv_symm (add_zero' _))) (euler_G hσ 0)
  | m + 2 => by
    change Eqv (cond (isPrimeB (m + 1 + 1)) (eulerP s (m + 1) * (ofR (R.ofQ 1) + -npow s (m + 1)))
      (eulerP s (m + 1)) * (esum (tG s hσ) (m + 1) + tG s hσ (m + 1))) (cond (isPrimeB (m + 1 + 1))
        (eulerH s (m + 1) * (ofR (R.ofQ 1) + -npow s (m + 1)) +
          (ofR (R.lnat (m + 1)) * npow s (m + 1)) * eulerP s (m + 1)) (eulerH s (m + 1)))
    cases h : isPrimeB (m + 1 + 1) with
    | false =>
      rw [tG_false hσ h]
      exact eqv_trans (mul_respects (eqv_refl _) (eqv_symm (add_zero' _))) (euler_G hσ (m + 1))
    | true =>
      rw [tG_true hσ h]
      exact eqv_trans (egt_alg _ _ _ _ _) (add_respects (mul_respects (euler_G hσ (m + 1))
        (eqv_refl _)) (eqv_trans (mul_respects (eqv_refl _) (ui_spec hσ _ _)) (mul_one_eqv _)))

/-! ## `G · ζ = −ζ'` -/

theorem gz_bound {G Z D Gf E H : Cx} {k Bz Bd BG : Nat} {r1 r2 : R}
    (hEG : Eqv (E * Gf) H)
    (e1 : R.Le (norm (E * -D + -(H * Z))) r1) (hr1 : R.Le r1 (R.ofQ (invSucc k)))
    (e2 : R.Le (norm (E * Z + -ofR (R.ofQ 1))) r2) (hr2 : R.Le r2 (R.ofQ (invSucc k)))
    (e3 : R.Le (norm (Gf + -G)) (R.ofQ (invSucc k + invSucc k)))
    (hZ : R.Le (norm Z) (R.ofQ (mq Bz))) (hD : R.Le (norm D) (R.ofQ (mq Bd)))
    (hGf : R.Le (norm Gf) (R.ofQ (mq BG))) :
    R.Le (norm (G * Z + -(-D)))
      (R.ofQ 0 + R.ofQ (ofInt ((Bz + (Bd + BG * Bz) + 2 * Bz : Nat) : Int) * invSucc k)) := by
  have e1' : R.Le (norm (E * -D + -((E * Gf) * Z))) (R.ofQ (invSucc k)) :=
    R.le_trans (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects
      (mul_respects hEG (eqv_refl _))))) e1) hr1
  have hX : R.Le (norm (-D + -(Gf * Z))) (R.ofQ (mq (Bd + BG * Bz))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) hD)
      (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le_of hGf) (R.mul_le_mul_ofQ
        (ofInt_nonneg _) hZ)))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (mq Bd)) (.mul (.const (mq BG)) (.const (mq Bz))))
          (e2 := .const (mq (Bd + BG * Bz))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq,
              ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))))
  refine R.le_of_eqv_of_le (norm_respects (lim_alg G Z D Gf E)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le_of hZ) (R.mul_le_mul_ofQ
        (ofInt_nonneg _) e1')))
      (R.le_trans (norm_mul_le_of hX) (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans e2 hr2)))))
      (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le_of hZ) (R.mul_le_mul_ofQ
        (ofInt_nonneg _) e3)))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.mul (.const (mq Bz)) (.const (invSucc k)))
    (.mul (.const (mq (Bd + BG * Bz))) (.const (invSucc k))))
    (.mul (.const (mq Bz)) (.const (invSucc k + invSucc k))))
    (e2 := .add (.const 0) (.const (ofInt ((Bz + (Bd + BG * Bz) + 2 * Bz : Nat) : Int) *
      invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- **`G(s) · ζ(s) = −ζ'(s)`** on `Re s ≥ 1 + 1/(j+1)`: `G = −ζ'/ζ` without dividing. -/
theorem G_zeta {j : Nat} {s : Cx} (hs : ZHalf j s) :
    Eqv (Gs j s hs * zeta j s hs) (-zetaD j s hs) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := (2 * (j + 1) + 3) +
    ((2 * (8 * j + 8) + 2 * (8 * j + 8) * (2 * j + 1 + 1) + 2) +
      (4 * (2 * (8 * j + 8)) + 4 * (2 * (8 * j + 8)) * (2 * j + 1 + 1)) * (2 * (j + 1) + 3)) +
    2 * (2 * (j + 1) + 3)) fun k => ?_)
  obtain ⟨M, h1, h2, h3⟩ : ∃ M, dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ M ∧ dμ 2 j k ≤ M ∧
      dμ (4 * (2 * (8 * j + 8))) (2 * j + 1) k ≤ M :=
    ⟨dμ (2 * (8 * j + 8)) (2 * j + 1) k + dμ 2 j k + dμ (4 * (2 * (8 * j + 8))) (2 * j + 1) k,
      by omega, by omega, by omega⟩
  have e3 := (dSeq (tG s (one_le_re hs)) (4 * (2 * (8 * j + 8))) (2 * j + 1) (tG_bound hs)).lim_spec
    k M h3
  have hEG : Eqv (eulerP s (M + 1) * dsum (tG s (one_le_re hs)) M) (eulerH s (M + 1)) :=
    eqv_trans (mul_respects (eqv_refl _) (dsum_esum _ _)) (euler_G _ (M + 1))
  exact gz_bound hEG (log_euler hs M) (derr h1) (euler_product hs M) (derr h2) e3
    (zeta_norm_le hs) (zetaD_norm_le hs) (dsum_norm_le (tG_bound hs) M)

/-- **`(Φ + R) · ζ = −ζ'`** on `Re s > 1`, with `Φ = Σ_p log p p^{−s}` and
  `R = Σ_p log p p^{−2s}/(1 − p^{−s})`. -/
theorem Phi_R_zeta {j : Nat} {s : Cx} (hs : ZHalf j s) :
    Eqv ((Phi j s hs + Rs j s hs) * zeta j s hs) (-zetaD j s hs) :=
  eqv_trans (mul_respects (eqv_symm (G_split hs)) (eqv_refl _)) (G_zeta hs)

end Cx

end TDLean.Constructive
