/-
  TDLean.Constructive.CxLandauBC -- **W332: EF10a, Landau's lemma for root-free products: the derivative**.

  For `h(u) = Π_{b ∈ B} (1 − ub)` the Borel–Carathéodory polynomial `g = Σ_b S_K(ub)` (`Cx.gLs`) has coefficients
  `‖a_l R₀^l‖ ≤ C` (`Cx.bc_coef`, `C = 4(λ₀+2)` when `‖h‖ ≤ e^{λ₀}` on the samples). Its derivative
  `g′(u) = Σ_b b·S_K′(ub)` (`Cx.gLD`) has the coefficients `(k+1)a_{k+1}` (`Cx.gLD_poly`), so at `‖x‖ ≤ θR₀`,
  `θ + 1/(n+1) ≤ 1`:
  * **`R₀·‖g′(x)‖ ≤ C·(n+1)²`** (`Cx.gLD_bd`), from `Σ_{k<K} (k+1)θ^k ≤ (n+1)²` (`Cx.dsR_le`, via
    `(1−θ)Σ(k+1)θ^k + Kθ^K = Σθ^k` and `(1−θ)Σθ^k + θ^K = 1`).
  Since `b·S_K′(xb) = −b/(1 − xb) + b(xb)^K/(1 − xb)`, this is Landau's bound `|h′/h| = O(λ₀/R₀)` for the
  logarithmic derivative of a product over far roots, with no logarithm and no integral.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFSharpPsi

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Real sums -/

/-- `Σ_{k<K} x^k`. -/
def g0R (x : R) : Nat → R
  | 0 => R.ofQ 0
  | K + 1 => g0R x K + R.pw x K

/-- `Σ_{k<K} (k+1) x^k`. -/
def dsR (x : R) : Nat → R
  | 0 => R.ofQ 0
  | K + 1 => dsR x K + R.ofQ (mq (K + 1)) * R.pw x K

theorem g0R_id (x : R) : ∀ K, R.Eqv ((R.ofQ 1 + -x) * g0R x K + R.pw x K) (R.ofQ 1)
  | 0 => RE.eqv [x] (e1 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.const 0)) (.const 1)) (e2 := .const 1)
      fun v => by qrpr
  | K + 1 => by
    have ih := g0R_id x K
    show R.Eqv ((R.ofQ 1 + -x) * (g0R x K + R.pw x K) + R.pw x K * x) (R.ofQ 1)
    refine R.eqv_trans (RE.eqv [x, g0R x K, R.pw x K]
      (e1 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.add (.var 1) (.var 2))) (.mul (.var 2) (.var 0)))
      (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1)) (.var 2)) fun v => by qrpr) ih

theorem dsR_id (x : R) : ∀ K, R.Eqv ((R.ofQ 1 + -x) * dsR x K + R.ofQ (mq K) * R.pw x K) (g0R x K)
  | 0 => RE.eqv [x] (e1 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.const 0)) (.mul (.const (mq 0)) (.const 1)))
      (e2 := .const 0) fun v => by qrpr
  | K + 1 => by
    have ih := dsR_id x K
    show R.Eqv ((R.ofQ 1 + -x) * (dsR x K + R.ofQ (mq (K + 1)) * R.pw x K) + R.ofQ (mq (K + 1)) * (R.pw x K * x))
      (g0R x K + R.pw x K)
    refine R.eqv_trans (RE.eqv [x, dsR x K, R.pw x K]
      (e1 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.add (.var 1) (.mul (.const (mq (K + 1))) (.var 2))))
        (.mul (.const (mq (K + 1))) (.mul (.var 2) (.var 0))))
      (e2 := .add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1)) (.mul (.const (mq K)) (.var 2))) (.var 2))
      fun v => by qrpr) (R.add_respects ih (R.eqv_refl _))

theorem g0R_nonneg {x : R} (hx : R.Le (R.ofQ 0) x) : ∀ K, R.Le (R.ofQ 0) (g0R x K)
  | 0 => R.le_refl _
  | K + 1 => R.add_nn (g0R_nonneg hx K) (R.pw_nonneg hx K)

theorem dsR_nonneg {x : R} (hx : R.Le (R.ofQ 0) x) : ∀ K, R.Le (R.ofQ 0) (dsR x K)
  | 0 => R.le_refl _
  | K + 1 => R.add_nn (dsR_nonneg hx K) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.pw_nonneg hx K))

/-- From `(1/(n+1))·D ≤ 1 − x` times `D`: `D ≤ (n+1)·Y` when `(1 − x)·D ≤ Y`. -/
theorem scale_up {x D Y : R} {n : Nat} (hD : R.Le (R.ofQ 0) D) (h1 : R.Le (x + R.ofQ (invSucc n)) (R.ofQ 1))
    (h : R.Le ((R.ofQ 1 + -x) * D) Y) : R.Le D (R.ofQ (mq (n + 1)) * Y) := by
  have hi : R.Le (R.ofQ (invSucc n)) (R.ofQ 1 + -x) :=
    R.le_of_eqv_of_le (RE.eqv [x] (e1 := .const (invSucc n)) (e2 := .add (.add (.var 0) (.const (invSucc n)))
      (.neg (.var 0))) fun v => by qrpr) (R.add_le_add h1 (R.le_refl _))
  refine R.le_of_eqv_of_le (RE.eqv [D] (e1 := .var 0)
    (e2 := .mul (.const (mq (n + 1))) (.mul (.const (invSucc n)) (.var 0))) fun v => by qrpr)
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.mul_le_mul_nonneg hi hD) h))

theorem g0R_le {x : R} {n : Nat} (hx : R.Le (R.ofQ 0) x) (h1 : R.Le (x + R.ofQ (invSucc n)) (R.ofQ 1)) (K : Nat) :
    R.Le (g0R x K) (R.ofQ (mq (n + 1))) := by
  have h := scale_up (g0R_nonneg hx K) h1 (Y := R.ofQ 1) (R.le_of_eqv_of_le (R.eqv_symm (g0R_id x K) |> fun e =>
    R.eqv_refl _) (R.le_trans (R.le_of_eqv (RE.eqv [(R.ofQ 1 + -x) * g0R x K] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrpr)) (R.le_trans (R.add_le_add (R.le_refl _) (R.pw_nonneg hx K))
        (R.le_of_eqv (g0R_id x K)))))
  exact R.le_of_le_of_eqv h (RE.eqv [] (e1 := .mul (.const (mq (n + 1))) (.const 1)) (e2 := .const (mq (n + 1)))
    fun v => by qrpr)

/-- **`Σ_{k<K} (k+1)θ^k ≤ (n+1)²`** for `θ + 1/(n+1) ≤ 1`. -/
theorem dsR_le {x : R} {n : Nat} (hx : R.Le (R.ofQ 0) x) (h1 : R.Le (x + R.ofQ (invSucc n)) (R.ofQ 1)) (K : Nat) :
    R.Le (dsR x K) (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) := by
  have hk : R.Le (R.ofQ 0) (R.ofQ (mq K) * R.pw x K) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.pw_nonneg hx K)
  have h : R.Le ((R.ofQ 1 + -x) * dsR x K) (R.ofQ (mq (n + 1))) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [(R.ofQ 1 + -x) * dsR x K] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrpr)) (R.le_trans (R.add_le_add (R.le_refl _) hk)
        (R.le_of_eqv (dsR_id x K)))) (g0R_le hx h1 K)
  exact scale_up (dsR_nonneg hx K) h1 h

/-! ## The derivative of the Borel–Carathéodory polynomial -/

/-- **`g′(u) = Σ_b b·S_K′(ub)`**. -/
def gLD (K : Nat) : List Cx → Cx → Cx
  | [], _ => ofR (R.ofQ 0)
  | b :: B, u => b * lSd K (u * b) + gLD K B u

theorem lcd_alg (a c : R) (P : Cx) : Eqv (ofR a * -(ofR c * P)) (-(ofR (a * c) * P)) :=
  ⟨RE.eqv [a, c, P.re, P.im]
      (e1 := .add (.mul (.var 0) (.neg (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))
        (.neg (.mul (.const 0) (.neg (.add (.mul (.var 1) (.var 3)) (.mul (.const 0) (.var 2)))))))
      (e2 := .neg (.add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) fun v => by qrpr,
    RE.eqv [a, c, P.re, P.im]
      (e1 := .add (.mul (.var 0) (.neg (.add (.mul (.var 1) (.var 3)) (.mul (.const 0) (.var 2)))))
        (.mul (.const 0) (.neg (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))))
      (e2 := .neg (.add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.const 0) (.var 2)))) fun v => by qrpr⟩

/-- `(k+1)·c_{k+1} = −b^{k+1}` for the coefficients of `S_K(ub)`. -/
theorem lcd_eq (b : Cx) (k : Nat) : Eqv (ofR (R.ofQ (mq (k + 1))) * lc b (k + 1)) (-pow b (k + 1)) := by
  show Eqv (ofR (R.ofQ (mq (k + 1))) * -(ofR (R.ofQ (invSucc k)) * pow b (k + 1))) _
  have e1 : Eqv (ofR (R.ofQ (mq (k + 1)) * R.ofQ (invSucc k))) (ofR (R.ofQ 1)) :=
    ⟨RE.eqv [] (e1 := .mul (.const (mq (k + 1))) (.const (invSucc k))) (e2 := .const 1) fun v => by
      simp only [RE.ev]; exact me_one k, R.eqv_refl _⟩
  exact eqv_trans (lcd_alg _ _ _) (neg_respects (eqv_trans (mul_respects e1 (eqv_refl _)) (bl_1m _)))

theorem bterm_alg (b U Bk : Cx) : Eqv (b * -(U * Bk)) (-(Bk * b) * U) :=
  ⟨RE.eqv [b.re, b.im, U.re, U.im, Bk.re, Bk.im]
      (e1 := .add (.mul (.var 0) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
        (.neg (.mul (.var 1) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      (e2 := .add (.mul (.neg (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))) (.var 2))
        (.neg (.mul (.neg (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.var 3)))) fun v => by qrpr,
    RE.eqv [b.re, b.im, U.re, U.im, Bk.re, Bk.im]
      (e1 := .add (.mul (.var 0) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))
        (.mul (.var 1) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := .add (.mul (.neg (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))) (.var 3))
        (.mul (.neg (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.var 2))) fun v => by qrpr⟩

theorem bLd_poly (u b : Cx) : ∀ K, Eqv (b * lSd K (u * b))
    (esum (fun k => ofR (R.ofQ (mq (k + 1))) * lc b (k + 1) * pow u k) K)
  | 0 => mul_zero_eqv b
  | K + 1 => by
    show Eqv (b * (lSd K (u * b) + -pow (u * b) K)) (esum _ K + ofR (R.ofQ (mq (K + 1))) * lc b (K + 1) * pow u K)
    refine eqv_trans (mul_add _ _ _) (add_respects (bLd_poly u b K) ?_)
    refine eqv_trans (mul_respects (eqv_refl b) (neg_respects (pow_mul u b K))) (eqv_trans (bterm_alg _ _ _) ?_)
    exact mul_respects (eqv_symm (lcd_eq b K)) (eqv_refl _)

/-- The coefficients of `g′`. -/
abbrev aBd (B : List Cx) (k : Nat) : Cx := ofR (R.ofQ (mq (k + 1))) * aB B (k + 1)

theorem aBd_cons (b : Cx) (B : List Cx) (k : Nat) :
    Eqv (ofR (R.ofQ (mq (k + 1))) * lc b (k + 1) * pow b 0 + aBd B k) (aBd (b :: B) k) := by
  show Eqv _ (ofR (R.ofQ (mq (k + 1))) * (lc b (k + 1) + aB B (k + 1)))
  exact eqv_trans (add_respects (eqv_trans (bc_m1 _) (eqv_refl _)) (eqv_refl _)) (eqv_symm (mul_add _ _ _))

theorem gLD_poly (K : Nat) (u : Cx) : ∀ B, Eqv (gLD K B u) (esum (fun k => aBd B k * pow u k) K)
  | [] => eqv_symm (esum_zero_of (fun k _ => eqv_trans (mul_respects (mul_zero_eqv _) (eqv_refl _)) (zero_mul_eqv _)))
  | b :: B => by
    refine eqv_trans (add_respects (bLd_poly u b K) (gLD_poly K u B)) (eqv_trans (eqv_symm (esum_add2 _ _ _))
      (esum_respects' (fun k _ => ?_)))
    show Eqv (ofR (R.ofQ (mq (k + 1))) * lc b (k + 1) * pow u k + aBd B k * pow u k)
      (ofR (R.ofQ (mq (k + 1))) * (lc b (k + 1) + aB B (k + 1)) * pow u k)
    exact eqv_trans (bl_dist _ _ _) (mul_respects (eqv_symm (mul_add _ _ _)) (eqv_refl _))

/-- **Landau's bound for the derivative**: `R₀·‖g′(x)‖ ≤ C·(n+1)²`. -/
theorem gLD_bd {K : Nat} {B : List Cx} {x : Cx} {θ R0 C : R} {n : Nat} (hθ : R.Le (R.ofQ 0) θ)
    (hR0 : R.Le (R.ofQ 0) R0) (hC : R.Le (R.ofQ 0) C) (hx : R.Le (norm x) (θ * R0))
    (h1 : R.Le (θ + R.ofQ (invSucc n)) (R.ofQ 1))
    (hcoef : ∀ l, 1 ≤ l → l ≤ K → R.Le (norm (aB B l * pow (ofR R0) l)) C) :
    R.Le (R0 * norm (gLD K B x)) (C * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) := by
  have key : ∀ K', K' ≤ K → R.Le (R0 * norm (esum (fun k => aBd B k * pow x k) K')) (C * dsR θ K') := by
    intro K'
    induction K' with
    | zero => intro _; exact R.le_of_eqv_of_le (R.eqv_trans (R.mul_respects (R.eqv_refl _)
        (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _)))) (RE.eqv [R0] (e1 := .mul (.var 0) (.const 0))
          (e2 := .const 0) fun v => by qrpr)) (R.le_of_eqv (RE.eqv [C] (e1 := .const 0)
          (e2 := .mul (.var 0) (.const 0)) fun v => by qrpr))
    | succ K' ih =>
      intro hK'
      have hl := hcoef (K' + 1) (by omega) hK'
      have ht : R.Le (R0 * norm (aBd B K' * pow x K')) (C * (R.ofQ (mq (K' + 1)) * R.pw θ K')) := by
        have n1 : R.Le (norm (aBd B K' * pow x K'))
            (R.ofQ (mq (K' + 1)) * (norm (aB B (K' + 1)) * R.pw (θ * R0) K')) :=
          R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_trans (norm_ofR_mulE _ _)
            (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _))) (R.eqv_refl _)))
            (R.le_of_le_of_eqv (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
              (R.le_trans (norm_pow_le_pw _ _) (R.pw_mono (norm_nonneg _) hx _))) (RE.eqv
                [R.ofQ (mq (K' + 1)), norm (aB B (K' + 1)), R.pw (θ * R0) K']
                (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
                fun v => by qrpr)))
        have e : R.Eqv (R0 * (R.ofQ (mq (K' + 1)) * (norm (aB B (K' + 1)) * R.pw (θ * R0) K')))
            (R.ofQ (mq (K' + 1)) * R.pw θ K' * (norm (aB B (K' + 1)) * R.pw R0 (K' + 1))) := by
          refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
            (R.mul_respects (R.eqv_refl _) (R.pw_mul _ _ _)))) ?_
          show R.Eqv _ (R.ofQ (mq (K' + 1)) * R.pw θ K' * (norm (aB B (K' + 1)) * (R.pw R0 K' * R0)))
          exact RE.eqv [R0, R.ofQ (mq (K' + 1)), norm (aB B (K' + 1)), R.pw θ K', R.pw R0 K']
            (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 4)))))
            (e2 := .mul (.mul (.var 1) (.var 3)) (.mul (.var 2) (.mul (.var 4) (.var 0)))) fun v => by qrpr
        refine R.le_trans (R.mul_le_mul_left' hR0 n1) (R.le_of_eqv_of_le e ?_)
        refine R.le_of_le_of_eqv (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.pw_nonneg hθ _))
          (R.le_of_eqv_of_le (R.eqv_symm (norm_mul_pow_ofR _ hR0 _)) hl)) ?_
        exact RE.eqv [C, R.ofQ (mq (K' + 1)), R.pw θ K'] (e1 := .mul (.mul (.var 1) (.var 2)) (.var 0))
          (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrpr
      refine R.le_trans (R.mul_le_mul_left' hR0 (norm_add_le _ _)) (R.le_of_eqv_of_le (RE.eqv [R0,
        norm (esum (fun k => aBd B k * pow x k) K'), norm (aBd B K' * pow x K')]
        (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
        fun v => by qrpr) (R.le_of_le_of_eqv (R.add_le_add (ih (by omega)) ht) ?_))
      exact RE.eqv [C, dsR θ K', R.ofQ (mq (K' + 1)) * R.pw θ K'] (e1 := .add (.mul (.var 0) (.var 1))
        (.mul (.var 0) (.var 2))) (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by qrpr
  exact R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (norm_respects (gLD_poly K x B)))
    (R.le_trans (key K (Nat.le_refl _)) (R.mul_le_mul_left' hC (dsR_le hθ h1 K)))

/-- **Landau's lemma for a root-free product**, under the hypotheses of `Cx.borel_low`:
`R₀·‖g′(x)‖ ≤ 4(λ₀+2)(n+1)²`. -/
theorem borel_logd {B : List Cx} {K m n mq_ : Nat} {q θ R0 : Q} {lam0 : R} {x : Cx}
    (hq0 : Q.Le 0 q) (hq : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) B.length + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hR0 : Q.Le 0 R0) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc n)) (R.ofQ 1))
    (hub : ∀ j, j < 2 ^ m → ∀ b, b ∈ B → R.Le (norm ((ofR (R.ofQ R0) * pow (ωm m) j) * b)) (R.ofQ q))
    (hl0 : R.Le (R.ofQ 0) lam0)
    (hs : ∀ j, j < 2 ^ m → R.Le (norm (prodL B (ofR (R.ofQ R0) * pow (ωm m) j))) (R.exp lam0))
    (hx : R.Le (norm x) (R.ofQ θ * R.ofQ R0)) :
    R.Le (R.ofQ R0 * norm (gLD K B x))
      ((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) := by
  have hf : ∀ j, j < 2 ^ m → R.Le (bcG (aB B) K m (R.ofQ R0) j).re (lam0 + R.ofQ 2) := fun j hj =>
    R.le_of_eqv_of_le (R.eqv_symm (gLs_poly K _ B).1) (re_gL_le (phiL_half hq0 hq hε (hub j hj)) (hs j hj))
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 4) * (lam0 + R.ofQ 2)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.add_nn hl0 (R.ofQ_le (by unfold Q.Le; decide)))
  exact gLD_bd (R.ofQ_le hθ0) (R.ofQ_le hR0) hC hx hθ (fun l h1 h2 => bc_coef (aB_zero B) h1 h2 hK hf)

end Cx

end TDLean.Constructive
