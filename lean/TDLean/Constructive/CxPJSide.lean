/-
  TDLean.Constructive.CxPJSide -- **W727: the Poisson–Jensen side bound, root bookkeeping done**
  (sharp Turing sides, part 10).

  `Cx.pj_int` leaves the constants `Λ` (samples) and `P` (segment) to be chosen from a lower bound
  `e^{2P₀} ≤ |p(0)|²` at the centre. Every near root `a` is given a weight `λ_a` with `|a|² e^{2λ_a} ≤ R₁²`:
  * inner roots (`|a| ≤ r₀R₁`): a uniform `λ = ℓ₀ ≈ log(1/r₀)`;
  * outer roots: **`λ_a = ½(1 − |a|²/R₁²)`**, admissible because `x e^{1−x} ≤ 1` (`Cx.outer_lam`); with this choice the
    outer roots' cost `(2β/3)G(1 − |a|²/R₁²)` from `Cx.outer_int` is paid exactly when `(2β/3)G ≤ ½ N D`, uniformly.
  Then `Λ = P₀ + |inner|ℓ₀ + ½ Σ_{outer}(1 − |a|²/R₁²)` and `P = P₀ + |inner|(ℓ₀ − L_R)` (`e^{2L_R} ≥ R₁²`) are
  admissible (`Cx.pj_Lam`, `Cx.pj_P`), the samples contribute `−N D (Ū − Λ + η_S)` for a uniform upper bound
  `|p| ≤ e^{Ū}` on the circle (`Cx.poisson_const`, using `Σ_j Re H_j = 0`), and:
  * **`Cx.pj_side`**: **`∫_{−β}^{β} f ≥ W P₀ − N D (Ū + η_S) − ℓ(η_i + η)`**, `W = ℓ + N D`, `ℓ = 2β`, provided the inner
    root inequality `E_in + W ℓ₀ ≥ ℓ(L_R + q)` and the outer one `(2β/3) G ≤ ½ N D` hold.
  So `∫ log|p|` along the side is bounded below by the value at the centre and an upper bound on the circle, with
  every root of the model paid for.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPJInt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The samples with a uniform upper bound -/

theorem esum_ofR_re_mul (h : Nat → R) (D X : R) : ∀ n,
    R.Eqv (esum (fun j => ofR ((h j + -D) * X)) n).re (((esum (fun j => ofR (h j)) n).re + -(R.ofQ (mq n) * D)) * X)
  | 0 => RE.eqv [D, X] (e1 := .const 0) (e2 := .mul (.add (.const 0) (.neg (.mul (.const (mq 0)) (.var 0)))) (.var 1))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  | n + 1 => by
    have ih := esum_ofR_re_mul h D X n
    show R.Eqv ((esum (fun j => ofR ((h j + -D) * X)) n).re + ((h n + -D) * X))
      ((((esum (fun j => ofR (h j)) n).re + h n) + -(R.ofQ (mq (n + 1)) * D)) * X)
    refine R.eqv_trans (R.add_respects ih (R.eqv_refl _)) ?_
    exact RE.eqv [(esum (fun j => ofR (h j)) n).re, h n, D, X]
      (e1 := .add (.mul (.add (.var 0) (.neg (.mul (.const (mq n)) (.var 2)))) (.var 3)) (.mul (.add (.var 1) (.neg (.var 2))) (.var 3)))
      (e2 := .mul (.add (.add (.var 0) (.var 1)) (.neg (.mul (.const (mq (n + 1))) (.var 2)))) (.var 3)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt]
        push_cast; iring

/-- **A uniform bound on the circle**: `Σ_j (Re H_j − D) X = −2^m D X`. -/
theorem poisson_const (K m : Nat) (hK : K < 2 ^ m) (c : Nat → Cx) (D X : R) :
    R.Eqv (esum (fun j => ofR (((swKc K m j c).re + -D) * X)) (2 ^ m)).re (-(R.ofQ (mq (2 ^ m)) * D * X)) := by
  refine R.eqv_trans (esum_ofR_re_mul _ D X _) (R.eqv_trans (R.mul_respects (R.add_respects (swKc_re_sum K m hK c)
    (R.eqv_refl _)) (R.eqv_refl _)) ?_)
  exact RE.eqv [D, X] (e1 := .mul (.add (.const 0) (.neg (.mul (.const (mq (2 ^ m))) (.var 0)))) (.var 1))
    (e2 := .neg (.mul (.mul (.const (mq (2 ^ m))) (.var 0)) (.var 1))) fun v => by qringc

/-! ## The weights of the near roots -/

/-- **`x e^{1−x} ≤ 1`**: `|a|² e^{1 − |a|²/R₁²} ≤ R₁²` for `|a| ≤ R₁`. -/
theorem outer_lam {a : Cx} {R1 iR : Q} (hiR : Q.Eqv (R1 * R1 * iR) 1) (hρ : R.Le (normSq a * R.ofQ iR) (R.ofQ 1)) :
    R.Le (normSq a * R.exp (R.ofQ 1 + -(normSq a * R.ofQ iR))) (R.ofQ (R1 * R1)) := by
  have hs : R.Le (R.ofQ 0) (R.ofQ 1 + -(normSq a * R.ofQ iR)) := R.sub_nonneg hρ
  have h1 := R.one_sub_le_exp_neg hs
  -- `x ≤ e^{x − 1}`, times `e^{1 − x}`
  have hE := R.exp_nonneg (R.ofQ 1 + -(normSq a * R.ofQ iR))
  have h2 := R.mul_le_mul_nonneg h1 hE
  have e1 : R.Eqv (R.exp (-(R.ofQ 1 + -(normSq a * R.ofQ iR))) * R.exp (R.ofQ 1 + -(normSq a * R.ofQ iR))) (R.ofQ 1) :=
    R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg _)
  have h3 : R.Le ((normSq a * R.ofQ iR) * R.exp (R.ofQ 1 + -(normSq a * R.ofQ iR))) (R.ofQ 1) :=
    R.le_of_eqv_of_le (R.mul_respects (RE.eqv [normSq a * R.ofQ iR] (e1 := .var 0)
      (e2 := .add (.const 1) (.neg (.add (.const 1) (.neg (.var 0))))) fun v => by qringc) (R.eqv_refl _))
      (R.le_of_le_of_eqv h2 e1)
  have h4 := R.mul_le_mul_left' (R.ofQ_le (Q.mul_self_nonneg R1)) h3
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv h4 (RE.eqv [] (e1 := .mul (.const (R1 * R1)) (.const 1))
    (e2 := .const (R1 * R1)) fun v => by qringc))
  have eR : R.Eqv (R.ofQ (R1 * R1) * R.ofQ iR) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv hiR)
  refine R.eqv_symm (R.eqv_trans (RE.eqv [normSq a, R.exp (R.ofQ 1 + -(normSq a * R.ofQ iR))]
    (e1 := .mul (.const (R1 * R1)) (.mul (.mul (.var 0) (.const iR)) (.var 1)))
    (e2 := .mul (.mul (.const (R1 * R1)) (.const iR)) (.mul (.var 0) (.var 1))) fun v => by qringc) ?_)
  exact R.eqv_trans (R.mul_respects eR (R.eqv_refl _)) (RE.eqv [normSq a * R.exp (R.ofQ 1 + -(normSq a * R.ofQ iR))]
    (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)

theorem ns_zero_sub (a : Cx) : R.Eqv (normSq (ofR (R.ofQ 0) + -a)) (normSq a) :=
  RE.eqv [a.re, a.im] (e1 := .add (.mul (.add (.const 0) (.neg (.var 0))) (.add (.const 0) (.neg (.var 0))))
    (.mul (.add (.const 0) (.neg (.var 1))) (.add (.const 0) (.neg (.var 1)))))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qringc

/-- **The outer roots at the centre**: `|Π_L(−a)|² e^{Σ(1 − |a|²/R₁²)} ≤ (R₁²)^{|L|}`. -/
theorem outer0 {R1 iR : Q} (hiR : Q.Eqv (R1 * R1 * iR) 1) : ∀ L : List Cx,
    (∀ a, a ∈ L → R.Le (normSq a * R.ofQ iR) (R.ofQ 1)) →
    R.Le (normSq (prodLin L (ofR (R.ofQ 0))) * R.exp (sumRho iR L)) (R.pw (R.ofQ (R1 * R1)) L.length)
  | [], _ => R.le_of_eqv (R.eqv_trans (R.mul_respects normSq_one R.exp_zero) (RE.eqv [] (e1 := .mul (.const 1) (.const 1))
      (e2 := .const 1) fun _ => by simp only [RE.ev]; decide))
  | a :: L, h => by
    have ih := outer0 hiR L fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha := outer_lam hiR (h a List.mem_cons_self)
    show R.Le (normSq ((ofR (R.ofQ 0) + -a) * prodLin L (ofR (R.ofQ 0))) *
      R.exp ((R.ofQ 1 + -(normSq a * R.ofQ iR)) + sumRho iR L)) (R.pw (R.ofQ (R1 * R1)) L.length * R.ofQ (R1 * R1))
    refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_trans (normSq_mul _ _) (R.mul_respects (ns_zero_sub a) (R.eqv_refl _)))
      (R.exp_add _ _)) ?_
    refine R.le_of_eqv_of_le (RE.eqv [normSq a, normSq (prodLin L (ofR (R.ofQ 0))), R.exp (R.ofQ 1 + -(normSq a * R.ofQ iR)),
        R.exp (sumRho iR L)] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 2))) fun v => by qringc)
      (rmul_le2 ih ha (R.pw_nonneg (R.ofQ_le (Q.mul_self_nonneg R1)) _) (R.mul_nonneg (normSq_nn _) (R.exp_nonneg _)))

/-- **The inner roots at the centre**: `|Π_L(−a)|² (e^{2ℓ₀})^{|L|} ≤ (R₁²)^{|L|}` for `|a|² e^{2ℓ₀} ≤ R₁²`. -/
theorem inner0 {R1 : Q} {l0 : R} : ∀ L : List Cx,
    (∀ a, a ∈ L → R.Le (normSq a * R.exp (l0 + l0)) (R.ofQ (R1 * R1))) →
    R.Le (normSq (prodLin L (ofR (R.ofQ 0))) * R.pw (R.exp (l0 + l0)) L.length) (R.pw (R.ofQ (R1 * R1)) L.length)
  | [], _ => R.le_of_eqv (R.eqv_trans (R.mul_respects normSq_one (R.eqv_refl _)) (RE.eqv [] (e1 := .mul (.const 1) (.const 1))
      (e2 := .const 1) fun _ => by simp only [RE.ev]; decide))
  | a :: L, h => by
    have ih := inner0 L fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha := h a List.mem_cons_self
    show R.Le (normSq ((ofR (R.ofQ 0) + -a) * prodLin L (ofR (R.ofQ 0))) * (R.pw (R.exp (l0 + l0)) L.length * R.exp (l0 + l0)))
      (R.pw (R.ofQ (R1 * R1)) L.length * R.ofQ (R1 * R1))
    refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_trans (normSq_mul _ _) (R.mul_respects (ns_zero_sub a) (R.eqv_refl _)))
      (R.eqv_refl _)) ?_
    refine R.le_of_eqv_of_le (RE.eqv [normSq a, normSq (prodLin L (ofR (R.ofQ 0))), R.pw (R.exp (l0 + l0)) L.length,
        R.exp (l0 + l0)] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) fun v => by qringc)
      (rmul_le2 ih ha (R.pw_nonneg (R.ofQ_le (Q.mul_self_nonneg R1)) _) (R.mul_nonneg (normSq_nn _) (R.exp_nonneg _)))

theorem sumRho_nonneg {iR : Q} : ∀ L : List Cx, (∀ a, a ∈ L → R.Le (normSq a * R.ofQ iR) (R.ofQ 1)) →
    R.Le (R.ofQ 0) (sumRho iR L)
  | [], _ => R.le_refl _
  | a :: L, h => R.add_nn (R.sub_nonneg (h a List.mem_cons_self)) (sumRho_nonneg L fun b hb => h b (List.mem_cons_of_mem a hb))

/-! ## The constants `Λ` and `P` -/

set_option maxHeartbeats 1000000 in
/-- **`Λ = P₀ + |inner| ℓ₀ + ½ Σ_{outer}(1 − |a|²/R₁²)`** is admissible for `Cx.bl_poisson`. -/
theorem pj_Lam {p Li Lo Lf : List Cx} (hp0 : Eqv (peval p (ofR (R.ofQ 0)))
      (prodLin Li (ofR (R.ofQ 0)) * prodLin (Lo ++ Lf) (ofR (R.ofQ 0))))
    {R1 iR : Q} (hiR : Q.Eqv (R1 * R1 * iR) 1) {P0 l0 : R} (hP0 : R.Le (R.exp (P0 + P0)) (normSq (peval p (ofR (R.ofQ 0)))))
    (hin : ∀ a, a ∈ Li → R.Le (normSq a * R.exp (l0 + l0)) (R.ofQ (R1 * R1)))
    (hρo : ∀ a, a ∈ Lo → R.Le (normSq a * R.ofQ iR) (R.ofQ 1)) :
    R.Le (R.exp ((P0 + R.ofQ (mq Li.length) * l0 + R.ofQ (invSucc 1) * sumRho iR Lo) +
        (P0 + R.ofQ (mq Li.length) * l0 + R.ofQ (invSucc 1) * sumRho iR Lo)))
      (R.pw (R.ofQ (R1 * R1)) (Li ++ Lo).length * normSq (prodLin Lf (ofR (R.ofQ 0)))) := by
  have hI := inner0 Li hin
  have hO := outer0 hiR Lo hρo
  have eN : R.Eqv (normSq (peval p (ofR (R.ofQ 0)))) (normSq (prodLin Li (ofR (R.ofQ 0))) *
      (normSq (prodLin Lo (ofR (R.ofQ 0))) * normSq (prodLin Lf (ofR (R.ofQ 0))))) :=
    R.eqv_trans (normSq_respects (eqv_trans hp0 (mul_respects (eqv_refl _) (prodLin_append _ _ _))))
      (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_mul _ _)))
  have eE : R.Eqv (R.exp ((P0 + R.ofQ (mq Li.length) * l0 + R.ofQ (invSucc 1) * sumRho iR Lo) +
        (P0 + R.ofQ (mq Li.length) * l0 + R.ofQ (invSucc 1) * sumRho iR Lo)))
      (R.exp (P0 + P0) * R.pw (R.exp (l0 + l0)) Li.length * R.exp (sumRho iR Lo)) := by
    refine R.eqv_trans (R.exp_respects (RE.eqv [P0, l0, sumRho iR Lo]
      (e1 := .add (.add (.add (.var 0) (.mul (.const (mq Li.length)) (.var 1))) (.mul (.const (invSucc 1)) (.var 2)))
        (.add (.add (.var 0) (.mul (.const (mq Li.length)) (.var 1))) (.mul (.const (invSucc 1)) (.var 2))))
      (e2 := .add (.add (.add (.var 0) (.var 0)) (.mul (.const (mq Li.length)) (.add (.var 1) (.var 1)))) (.var 2)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc, mq, ofInt,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)) ?_
    exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm (R.pw_exp _ _)))) (R.eqv_refl _))
  refine R.le_of_eqv_of_le eE ?_
  have hpw := R.pw_nonneg (R.exp_nonneg (l0 + l0)) Li.length
  have s1 := R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hP0 hpw) (R.exp_nonneg (sumRho iR Lo))
  refine R.le_trans s1 (R.le_of_eqv_of_le (R.mul_respects (R.mul_respects eN (R.eqv_refl _)) (R.eqv_refl _)) ?_)
  refine R.le_of_eqv_of_le (RE.eqv [normSq (prodLin Li (ofR (R.ofQ 0))), normSq (prodLin Lo (ofR (R.ofQ 0))),
      normSq (prodLin Lf (ofR (R.ofQ 0))), R.pw (R.exp (l0 + l0)) Li.length, R.exp (sumRho iR Lo)]
    (e1 := .mul (.mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3)) (.var 4))
    (e2 := .mul (.mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.var 2)) fun v => by qringc) ?_
  have hR0 := R.pw_nonneg (R.ofQ_le (Q.mul_self_nonneg R1))
  refine R.le_trans (R.mul_le_mul_nonneg (rmul_le2 hI hO (hR0 _) (R.mul_nonneg (normSq_nn _) (R.exp_nonneg _)))
    (normSq_nn _)) (R.le_of_eqv ?_)
  rw [List.length_append]
  exact R.mul_respects (R.eqv_symm (R.pw_add _ _ _)) (R.eqv_refl _)

set_option maxHeartbeats 1000000 in
/-- **`P = P₀ + |inner|(ℓ₀ − L_R)`** is admissible for the segment (`e^{2L_R} ≥ R₁²`). -/
theorem pj_P {p Li Lo Lf : List Cx} (hp0 : Eqv (peval p (ofR (R.ofQ 0)))
      (prodLin Li (ofR (R.ofQ 0)) * prodLin (Lo ++ Lf) (ofR (R.ofQ 0))))
    {R1 : Q} {P0 l0 LR : R} (hP0 : R.Le (R.exp (P0 + P0)) (normSq (peval p (ofR (R.ofQ 0)))))
    (hin : ∀ a, a ∈ Li → R.Le (normSq a * R.exp (l0 + l0)) (R.ofQ (R1 * R1)))
    (hLR : R.Le (R.ofQ (R1 * R1)) (R.exp (LR + LR))) :
    R.Le (R.exp ((P0 + R.ofQ (mq Li.length) * (l0 + -LR)) + (P0 + R.ofQ (mq Li.length) * (l0 + -LR))))
      (normSq (prodLin (Lo ++ Lf) (ofR (R.ofQ 0)))) := by
  have hI := inner0 Li hin
  have eE : R.Eqv (R.exp ((P0 + R.ofQ (mq Li.length) * (l0 + -LR)) + (P0 + R.ofQ (mq Li.length) * (l0 + -LR))))
      (R.exp (P0 + P0) * R.pw (R.exp (l0 + l0)) Li.length * R.pw (R.exp (-(LR + LR))) Li.length) := by
    refine R.eqv_trans (R.exp_respects (RE.eqv [P0, l0, LR]
      (e1 := .add (.add (.var 0) (.mul (.const (mq Li.length)) (.add (.var 1) (.neg (.var 2)))))
        (.add (.var 0) (.mul (.const (mq Li.length)) (.add (.var 1) (.neg (.var 2))))))
      (e2 := .add (.add (.add (.var 0) (.var 0)) (.mul (.const (mq Li.length)) (.add (.var 1) (.var 1))))
        (.mul (.const (mq Li.length)) (.neg (.add (.var 2) (.var 2))))) fun v => by qringc)) ?_
    exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm (R.pw_exp _ _)))) (R.eqv_symm (R.pw_exp _ _)))
  refine R.le_of_eqv_of_le eE ?_
  have eN : R.Eqv (normSq (peval p (ofR (R.ofQ 0)))) (normSq (prodLin Li (ofR (R.ofQ 0))) *
      normSq (prodLin (Lo ++ Lf) (ofR (R.ofQ 0)))) := R.eqv_trans (normSq_respects hp0) (normSq_mul _ _)
  have hpw := R.pw_nonneg (R.exp_nonneg (l0 + l0)) Li.length
  have hpn := R.pw_nonneg (R.exp_nonneg (-(LR + LR))) Li.length
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg (R.le_of_le_of_eqv hP0 eN) hpw) hpn) ?_
  refine R.le_of_eqv_of_le (RE.eqv [normSq (prodLin Li (ofR (R.ofQ 0))), normSq (prodLin (Lo ++ Lf) (ofR (R.ofQ 0))),
      R.pw (R.exp (l0 + l0)) Li.length, R.pw (R.exp (-(LR + LR))) Li.length]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
    (e2 := .mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.var 1)) fun v => by qringc) ?_
  have hR := R.le_trans hI (R.pw_mono (R.ofQ_le (Q.mul_self_nonneg R1)) hLR _)
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hR hpn) (normSq_nn _)) (R.le_of_eqv ?_)
  refine R.eqv_trans (R.mul_respects (R.eqv_trans (R.eqv_symm (R.pw_mul _ _ _)) (R.eqv_trans (R.pw_respects
    (R.exp_mul_exp_neg _) _) (R.pw_one _))) (R.eqv_refl _)) ?_
  exact RE.eqv [normSq (prodLin (Lo ++ Lf) (ofR (R.ofQ 0)))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc

/-! ## The side bound -/

set_option maxHeartbeats 8000000 in
/-- **The Poisson–Jensen side bound**: `∫_{−β}^{β} f ≥ W P₀ − N D (Ū + η_S) − ℓ(η_i + η)`, `ℓ = 2β`, `W = ℓ + N D`,
  `N = 2^m`, for `e^{2P₀} ≤ |p(0)|²`, `|p| ≤ e^{Ū}` at the samples, inner roots with `|a|² e^{2ℓ₀} ≤ R₁²` and outer
  roots inside the circle, when `E_in + W ℓ₀ ≥ ℓ(L_R + q)` and `(2β/3) G ≤ ½ N D`. -/
theorem pj_side {p Li Lo Lf : List Cx} (hp : ∀ x, Eqv (peval p x) (prodLin Li x * prodLin (Lo ++ Lf) x))
    {k : Nat} (hX : ∀ a, a ∈ Lo ++ Lf → R.Le (R.ofQ (invSucc k)) (normSq a))
    {R1 iR qi : Q} (hR1 : 0 < R1.num) (hiR : Q.Eqv (R1 * R1 * iR) 1) (hqi : Q.Eqv (R1 * qi) 1) (hiR0 : Q.Le 0 iR)
    {J m : Nat} (hK : 2 * (2 * J) < 2 ^ m)
    {eS : Q} (heS : Q.Le eS 1)
    (hΦS : ∀ j, j < 2 ^ m → R.Le (norm (phiL (2 * J) (blI iR (Li ++ Lo) ++
      invL k Lf (fun a ha => hX a (List.mem_append_right _ ha))) (ofR (R.ofQ R1) * pow (ωm m) j) + -ofR (R.ofQ 1))) (R.ofQ eS))
    {ηS Ub : R} (hηS : R.Le (R.ofQ 1) (R.ofQ ((1 + -eS) * (1 + -eS)) * R.exp (ηS + ηS)))
    (hU : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1) * pow (ωm m) j))) (R.exp (Ub + Ub)))
    {D : R} {β : Q} (hD : ∀ j, j < 2 ^ m → R.Le (swKc (2 * J) m j (segc qi (-β) β)).re D)
    (hβ : Q.Le 0 β) {M : Nat} (ha : Q.Le (Q.abs (-β)) (mq M)) (hb : Q.Le (Q.abs β) (mq M))
    {e ei q : Q} (he : Q.Le e 1) (hei : Q.Le ei 1) (hq : 0 < q.num)
    (hΦ : ∀ t : Q, Q.Le (-β) t → Q.Le t β →
      R.Le (norm (phiL (2 * J) (invL k (Lo ++ Lf) hX) (ofR (R.ofQ t)) + -ofR (R.ofQ 1))) (R.ofQ e))
    (hΦi : ∀ t : Q, Q.Le (-β) t → Q.Le t β →
      R.Le (norm (phiL (2 * J) (blI iR Li) (ofR (R.ofQ t)) + -ofR (R.ofQ 1))) (R.ofQ ei))
    (hqb : ∀ t : Q, Q.Le (-β) t → Q.Le t β → ∀ b, b ∈ blI iR Li →
      R.Le (normSq (ofR (R.ofQ t) * b)) (R.ofQ q * R.ofQ q))
    {η ηi : R} (hη : R.Le (R.ofQ 1) (R.ofQ ((1 + -e) * (1 + -e)) * R.exp (η + η)))
    (hηi : R.Le (R.ofQ 1) (R.ofQ ((1 + -ei) * (1 + -ei)) * R.exp (ηi + ηi)))
    -- the centre
    {P0 l0 LR : R} (hP0 : R.Le (R.exp (P0 + P0)) (normSq (peval p (ofR (R.ofQ 0)))))
    (hin : ∀ a, a ∈ Li → R.Le (normSq a * R.exp (l0 + l0)) (R.ofQ (R1 * R1)))
    (hLR : R.Le (R.ofQ (R1 * R1)) (R.exp (LR + LR)))
    -- the inner roots
    {c N Kn : Nat} {ρ ρ' lam t0 : Q} {Ll : R} (hc : Q.Le (invSucc c) ρ') (hρ'1 : Q.Le ρ' 1) (hρ0 : Q.Le 0 ρ)
    (hl0 : Q.Le 0 lam) (hl : Q.Le (invSucc N + ρ') (lam * ρ)) (hLl : R.Le (R.ofQ ((1 + lam) * (1 + lam))) (R.exp (Ll + Ll)))
    (hsep : ∀ t : Q, Q.Le (-β) t → Q.Le t β → ∀ a, a ∈ Li → R.Le (R.ofQ ρ * R.ofQ ρ) (normSq (ofR (R.ofQ t) + -a)))
    (hqM : ∀ a, a ∈ Li → Q.Le (Q.abs (a.re.seq N)) (mq M)) (ht0 : Q.Le (invSucc c) t0) (hKn : 1 ≤ Kn)
    (hLn : Q.Le (β + -(-β) + 1) (mq Kn))
    -- the outer roots
    {s y G : Q} (hs : 0 < s.num) (hso : ∀ a, a ∈ Lo → R.Le (R.ofQ 1) (R.ofQ (s * s) * normSq a))
    (hρo : ∀ a, a ∈ Lo → R.Le (normSq a * R.ofQ iR) (R.ofQ 1)) (hy : Q.Eqv (s * s * (β * β)) y) (hy0 : Q.Le 0 y)
    (hG0 : Q.Le 0 G) (hyG : Q.Le y (G * (1 + -y)))
    -- the root inequalities
    (hinr : R.Le (R.ofQ 0) (R.ofQ (β + -(-β) + (ρ' + ρ')) * R.logC c (R.ofQ t0) + -R.ofQ (t0 + t0) +
        -(Ll * (R.ofQ β + -R.ofQ (-β))) + ((R.ofQ β + -R.ofQ (-β)) + R.ofQ (mq (2 ^ m)) * D) * l0 +
        -((R.ofQ β + -R.ofQ (-β)) * (LR + R.ofQ q))))
    (hout : R.Le (R.ofQ ((β + β) * invSucc 2 * G)) (R.ofQ (invSucc 1) * (R.ofQ (mq (2 ^ m)) * D)))
    -- the integrand
    {f : R → R} {ωf : Nat → Nat} (hf : R.UCOn f M ωf)
    (hdom : ∀ t : Q, Q.Le (-β) t → Q.Le t β → ∀ Z : R,
      R.Le (R.exp (Z + Z)) (normSq (peval p (ofR (R.ofQ t)))) → R.Le Z (f (R.ofQ t))) :
    R.Le (((R.ofQ β + -R.ofQ (-β)) + R.ofQ (mq (2 ^ m)) * D) * P0 + -(R.ofQ (mq (2 ^ m)) * D * (Ub + ηS)) +
        -((R.ofQ β + -R.ofQ (-β)) * (ηi + η)))
      (R.integral hf ha hb) := by
  have hp0 := hp (ofR (R.ofQ 0))
  have hΛ := pj_Lam hp0 hiR hP0 hin hρo
  have hP := pj_P hp0 hP0 hin hLR
  have hI := pj_int (U := fun _ => Ub) hp hX hR1 hiR hqi hiR0 hK heS hΦS hηS hΛ hU hD hβ ha hb he hei hq hΦ hΦi hqb hP hη hηi
    hc hρ'1 hρ0 hl0 hl hLl hsep hqM ht0 hKn hLn hs hso hρo hy hy0 hG0 hyG hf hdom
  refine R.le_trans ?_ hI
  have hPc := poisson_const (2 * J) m (by omega) (segc qi (-β) β) D
    (Ub + -(P0 + R.ofQ (mq Li.length) * l0 + R.ofQ (invSucc 1) * sumRho iR Lo) + ηS)
  refine R.le_of_le_of_eqv ?_ (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm hPc))
    (R.eqv_refl _)) (R.eqv_refl _))
  have hsr := sumRho_nonneg Lo hρo
  generalize sumRho iR Lo = sr at hsr ⊢
  generalize R.ofQ (β + -(-β) + (ρ' + ρ')) * R.logC c (R.ofQ t0) + -R.ofQ (t0 + t0) +
    -(Ll * (R.ofQ β + -R.ofQ (-β))) = Ein at hinr ⊢
  have n1 := R.mul_le_mul_left' (c := R.ofQ (mq Li.length)) (R.ofQ_le (ofInt_nonneg _)) hinr
  have n2 := R.mul_nonneg hsr (R.sub_nonneg hout)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl (((R.ofQ β + -R.ofQ (-β)) + R.ofQ (mq (2 ^ m)) * D) * P0 +
    -(R.ofQ (mq (2 ^ m)) * D * (Ub + ηS)) + -((R.ofQ β + -R.ofQ (-β)) * (ηi + η)))) n1) n2) (R.le_of_eqv ?_))
  · exact RE.eqv [((R.ofQ β + -R.ofQ (-β)) + R.ofQ (mq (2 ^ m)) * D) * P0 +
        -(R.ofQ (mq (2 ^ m)) * D * (Ub + ηS)) + -((R.ofQ β + -R.ofQ (-β)) * (ηi + η))] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.mul (.const (mq Li.length)) (.const 0))) (.const 0)) fun v => by qringc
  · exact RE.eqv [P0, D, Ub, ηS, ηi, η, Ein, l0, LR, sr]
      (e1 := .add (.add (.add (.add (.mul (.add (.add (.const β) (.neg (.const (-β)))) (.mul (.const (mq (2 ^ m))) (.var 1))) (.var 0))
        (.neg (.mul (.mul (.const (mq (2 ^ m))) (.var 1)) (.add (.var 2) (.var 3)))))
        (.neg (.mul (.add (.const β) (.neg (.const (-β)))) (.add (.var 4) (.var 5)))))
        (.mul (.const (mq Li.length)) (.add (.add (.var 6) (.mul (.add (.add (.const β) (.neg (.const (-β))))
          (.mul (.const (mq (2 ^ m))) (.var 1))) (.var 7))) (.neg (.mul (.add (.const β) (.neg (.const (-β)))) (.add (.var 8) (.const q)))))))
        (.mul (.var 9) (.add (.mul (.const (invSucc 1)) (.mul (.const (mq (2 ^ m))) (.var 1))) (.neg (.const ((β + β) * invSucc 2 * G))))))
      (e2 := .add (.add (.add (.mul (.const (mq Li.length)) (.var 6))
        (.neg (.mul (.mul (.const (mq (2 ^ m))) (.var 1)) (.add (.add (.var 2) (.neg (.add (.add (.var 0)
          (.mul (.const (mq Li.length)) (.var 7))) (.mul (.const (invSucc 1)) (.var 9))))) (.var 3)))))
        (.neg (.mul (.const ((β + β) * invSucc 2 * G)) (.var 9))))
        (.mul (.add (.add (.add (.var 0) (.mul (.const (mq Li.length)) (.add (.var 7) (.neg (.var 8)))))
          (.neg (.add (.mul (.const (mq Li.length)) (.const q)) (.var 4)))) (.neg (.var 5)))
          (.add (.const β) (.neg (.const (-β)))))) fun v => by qringc

end Cx

end TDLean.Constructive
