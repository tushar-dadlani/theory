/-
  TDLean.PureReal.CThreeFourOne308 -- **H381: The hidden positivity, with no axioms at all** (the parts of `TDLean.Constructive.ThreeFourOne` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWaveW481.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRExprDeriv308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

/-! ## `cos (kθ)` and its recurrence -/

/-- `cos (kθ)`. -/
def R.cosk (θ : R) (k : Nat) : R := R.cos (R.ofQ (qn k) * θ)

theorem cthree_re1 (v0 : Q) :
    Q.Eqv ((qn 0) * (v0)) (0) := by pring

theorem R.cosk_zero (θ : R) : R.Eqv (R.cosk θ 0) (R.ofQ 1) :=
  R.eqv_trans (R.cos_respects (RE.eqv [θ] (e1 := .mul (.const (qn 0)) (.var 0)) (e2 := .const 0)
    fun v => cthree_re1 (v 0))) R.cos_zero

theorem cthree_re2 (v0 : Q) :
    Q.Eqv ((qn 1) * (v0)) (v0) := by pring

theorem R.cosk_one (θ : R) : R.Eqv (R.cosk θ 1) (R.cos θ) :=
  R.cos_respects (RE.eqv [θ] (e1 := .mul (.const (qn 1)) (.var 0)) (e2 := .var 0) fun v => cthree_re2 (v 0))

/-- **`cos((k+2)θ) + cos(kθ) = 2 cos θ cos((k+1)θ)`.** -/
theorem cthree_re3 (v0 : Q) (k : Nat) :
    Q.Eqv ((qn (k + 2)) * (v0)) (((qn (k + 1)) * (v0)) + (v0)) := by pring

theorem cthree_re4 (v0 : Q) (k : Nat) :
    Q.Eqv ((qn k) * (v0)) (((qn (k + 1)) * (v0)) + (-(v0))) := by pring

theorem R.cosk_rec (θ : R) (k : Nat) :
    R.Eqv (R.cosk θ (k + 2) + R.cosk θ k) (R.ofQ 2 * R.cos θ * R.cosk θ (k + 1)) := by
  have e1 : R.Eqv (R.cosk θ (k + 2)) (R.cos (R.ofQ (qn (k + 1)) * θ + θ)) :=
    R.cos_respects (RE.eqv [θ] (e1 := .mul (.const (qn (k + 2))) (.var 0))
      (e2 := .add (.mul (.const (qn (k + 1))) (.var 0)) (.var 0)) fun v => cthree_re3 (v 0) k)
  have e2 : R.Eqv (R.cosk θ k) (R.cos (R.ofQ (qn (k + 1)) * θ + -θ)) :=
    R.cos_respects (RE.eqv [θ] (e1 := .mul (.const (qn k)) (.var 0))
      (e2 := .add (.mul (.const (qn (k + 1))) (.var 0)) (.neg (.var 0))) fun v => cthree_re4 (v 0) k)
  have a1 := R.cos_add (R.ofQ (qn (k + 1)) * θ) θ
  have a2 := R.eqv_trans (R.cos_add (R.ofQ (qn (k + 1)) * θ) (-θ)) (R.add_respects
    (R.mul_respects (R.eqv_refl _) (R.cos_neg θ)) (R.neg_respects (R.mul_respects (R.eqv_refl _)
      (R.sin_neg θ))))
  unfold R.cosk at e1 e2 ⊢
  refine R.eqv_trans (R.add_respects (R.eqv_trans e1 a1) (R.eqv_trans e2 a2)) ?_
  exact RE.eqvQ [R.cos (R.ofQ (qn (k + 1)) * θ), R.cos θ, R.sin (R.ofQ (qn (k + 1)) * θ), R.sin θ]
    (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
      (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.neg (.var 3))))))
    (e2 := .mul (.mul (.const 2) (.var 1)) (.var 0)) (by decide +kernel)

/-! ## Finite geometric identities -/

/-- From `X + Y = Z`, `X = Z − Y`. -/
theorem R.eq_sub_of_add {X Y Z : R} (h : R.Eqv (X + Y) Z) : R.Eqv X (Z + -Y) :=
  R.eqv_trans (RE.eqvQ [X, Y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
    (by decide +kernel)) (R.add_respects h (R.eqv_refl _))

/-- **`N Σ_{k ≤ K} rᵏ C_{k+1} = (a − r) − r^{K+1} (C_{K+2} − r C_{K+1})`**, for any sequence with
  `C₀ = 1`, `C₁ = a`, `C_{k+2} + C_k = 2a C_{k+1}`, `N = 1 − 2ar + r²`. -/
theorem R.geo_cos_sum {a r : R} {C : Nat → R} (h0 : R.Eqv (C 0) (R.ofQ 1)) (h1 : R.Eqv (C 1) a)
    (hrec : ∀ k, R.Eqv (C (k + 2) + C k) (R.ofQ 2 * a * C (k + 1))) : ∀ K,
    R.Eqv ((R.ofQ 1 + -(R.ofQ 2 * a * r) + r * r) * R.rsum (fun k => R.pw r k * C (k + 1)) K)
      ((a + -r) + -(R.pw r (K + 1) * (C (K + 2) + -(r * C (K + 1)))))
  | 0 => by
    have c2 := R.eq_sub_of_add (hrec 0)
    change R.Eqv (_ * (R.ofQ 1 * C 1)) ((a + -r) + -((R.ofQ 1 * r) * (C 2 + -(r * C 1))))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) h1)) ?_
    refine R.eqv_symm (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects
      (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_trans c2 (R.add_respects
        (R.mul_respects (R.eqv_refl _) h1) (R.neg_respects h0))) (R.neg_respects
          (R.mul_respects (R.eqv_refl _) h1)))))) ?_)
    exact RE.eqvQ [a, r] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.mul (.const 1)
      (.var 1)) (.add (.add (.mul (.mul (.const 2) (.var 0)) (.var 0)) (.neg (.const 1)))
        (.neg (.mul (.var 1) (.var 0)))))))
      (e2 := .mul (.add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 0)) (.var 1))))
        (.mul (.var 1) (.var 1))) (.mul (.const 1) (.var 0))) (by decide +kernel)
  | K + 1 => by
    have ih := R.geo_cos_sum (r := r) h0 h1 hrec K
    have c3 := R.eq_sub_of_add (hrec (K + 1))
    change R.Eqv (_ * (R.rsum (fun k => R.pw r k * C (k + 1)) K + R.pw r (K + 1) * C (K + 2)))
      ((a + -r) + -((R.pw r (K + 1) * r) * (C (K + 3) + -(r * C (K + 2)))))
    refine R.eqv_trans (RE.eqvQ [R.ofQ 1 + -(R.ofQ 2 * a * r) + r * r,
      R.rsum (fun k => R.pw r k * C (k + 1)) K, R.pw r (K + 1) * C (K + 2)]
      (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (by decide +kernel)) ?_
    refine R.eqv_trans (R.add_respects ih (R.eqv_refl _)) (R.eqv_symm (R.eqv_trans
      (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _)
        (R.add_respects c3 (R.eqv_refl _))))) ?_))
    exact RE.eqvQ [a, r, R.pw r (K + 1), C (K + 1), C (K + 2)]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.mul (.var 2) (.var 1))
        (.add (.add (.mul (.mul (.const 2) (.var 0)) (.var 4)) (.neg (.var 3)))
          (.neg (.mul (.var 1) (.var 4)))))))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2)
        (.add (.var 4) (.neg (.mul (.var 1) (.var 3)))))))
        (.mul (.add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 0)) (.var 1))))
          (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 4)))) (by decide +kernel)

/-- `(1 − r) Σ_{k ≤ K} rᵏ = 1 − r^{K+1}`. -/
theorem R.geo_sum_real (r : R) : ∀ K,
    R.Eqv ((R.ofQ 1 + -r) * R.rsum (R.pw r) K) (R.ofQ 1 + -R.pw r (K + 1))
  | 0 => RE.eqvQ [r] (e1 := .mul (.add (.const 1) (.neg (.var 0))) (.const 1))
      (e2 := .add (.const 1) (.neg (.mul (.const 1) (.var 0)))) (by decide +kernel)
  | K + 1 => by
    have ih := R.geo_sum_real r K
    change R.Eqv ((R.ofQ 1 + -r) * (R.rsum (R.pw r) K + R.pw r (K + 1)))
      (R.ofQ 1 + -(R.pw r (K + 1) * r))
    refine R.eqv_trans (RE.eqvQ [r, R.rsum (R.pw r) K, R.pw r (K + 1)]
      (e1 := .mul (.add (.const 1) (.neg (.var 0))) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.var 1))
        (.mul (.add (.const 1) (.neg (.var 0))) (.var 2))) (by decide +kernel)) ?_
    refine R.eqv_trans (R.add_respects ih (R.eqv_refl _)) ?_
    exact RE.eqvQ [r, R.pw r (K + 1)] (e1 := .add (.add (.const 1) (.neg (.var 1)))
      (.mul (.add (.const 1) (.neg (.var 0))) (.var 1)))
      (e2 := .add (.const 1) (.neg (.mul (.var 1) (.var 0)))) (by decide +kernel)

/-! ## Positivity of the terms -/

theorem R.rsum_nonneg {f : Nat → R} (h : ∀ k, R.Le (R.ofQ 0) (f k)) : ∀ K,
    R.Le (R.ofQ 0) (R.rsum f K)
  | 0 => h 0
  | K + 1 => R.add_nonneg' (R.rsum_nonneg h K) (h _)

/-- `cos 2x = 2 cos² x − 1`. -/
theorem R.cos_two_cos (x : R) :
    R.Eqv (R.cos (x + x)) (R.ofQ 2 * (R.cos x * R.cos x) + -R.ofQ 1) := by
  refine R.eqv_trans (R.cos_add x x) (R.eqv_trans (RE.eqvQ [R.sin x, R.cos x]
    (e1 := .add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 0) (.var 0))))
    (e2 := .add (.mul (.const 2) (.mul (.var 1) (.var 1)))
      (.neg (.add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))))) (by decide +kernel)) ?_)
  exact R.add_respects (R.eqv_refl _) (R.neg_respects (R.cos_sq_add_sin_sq x))

/-- `3 + 4 cos x + cos 2x = 2 (1 + cos x)² ≥ 0`. -/
theorem cthree_re5 (v0 : Q) (k : Nat) :
    Q.Eqv ((qn k) * ((v0) + (v0))) (((qn k) * (v0)) + ((qn k) * (v0))) := by pring

theorem R.three_four_one_term (θ : R) (k : Nat) :
    R.Le (R.ofQ 0) (R.ofQ 3 + R.ofQ 4 * R.cosk θ k + R.cosk (θ + θ) k) := by
  have e : R.Eqv (R.cosk (θ + θ) k) (R.ofQ 2 * (R.cosk θ k * R.cosk θ k) + -R.ofQ 1) :=
    R.eqv_trans (R.cos_respects (RE.eqv [θ] (e1 := .mul (.const (qn k)) (.add (.var 0) (.var 0)))
      (e2 := .add (.mul (.const (qn k)) (.var 0)) (.mul (.const (qn k)) (.var 0))) fun v => cthree_re5 (v 0) k)) (R.cos_two_cos (R.ofQ (qn k) * θ))
  refine R.le_of_le_of_eqv (R.ofQ_mul_nonneg (show Q.Le 0 2 by unfold Q.Le; decide)
    (R.mul_self_nonneg (R.ofQ 1 + R.cosk θ k))) (R.eqv_symm (R.eqv_trans (R.add_respects
      (R.eqv_refl _) e) ?_))
  exact RE.eqvQ [R.cosk θ k] (e1 := .add (.add (.const 3) (.mul (.const 4) (.var 0)))
    (.add (.mul (.const 2) (.mul (.var 0) (.var 0))) (.neg (.const 1))))
    (e2 := .mul (.const 2) (.mul (.add (.const 1) (.var 0)) (.add (.const 1) (.var 0))))
    (by decide +kernel)

theorem R.rsum_lin3 (f g h : Nat → R) : ∀ K,
    R.Eqv (R.rsum (fun k => R.ofQ 3 * f k + R.ofQ 4 * g k + h k) K)
      (R.ofQ 3 * R.rsum f K + R.ofQ 4 * R.rsum g K + R.rsum h K)
  | 0 => R.eqv_refl _
  | K + 1 => R.eqv_trans (R.add_respects (R.rsum_lin3 f g h K) (R.eqv_refl _))
      (RE.eqvQ [R.rsum f K, R.rsum g K, R.rsum h K, f (K + 1), g (K + 1), h (K + 1)]
        (e1 := .add (.add (.add (.mul (.const 3) (.var 0)) (.mul (.const 4) (.var 1))) (.var 2))
          (.add (.add (.mul (.const 3) (.var 3)) (.mul (.const 4) (.var 4))) (.var 5)))
        (e2 := .add (.add (.mul (.const 3) (.add (.var 0) (.var 3)))
          (.mul (.const 4) (.add (.var 1) (.var 4)))) (.add (.var 2) (.var 5))) (by decide +kernel))

theorem R.pw_nonneg' {r : R} (hr : R.Le (R.ofQ 0) r) (k : Nat) : R.Le (R.ofQ 0) (R.pw r k) :=
  R.pw_nonneg hr k

theorem R.pw_le_qpw {r : R} {q : Q} (hr0 : R.Le (R.ofQ 0) r) (hr : R.Le r (R.ofQ q))
    (hq : Q.Le 0 q) : ∀ k, R.Le (R.pw r k) (R.ofQ (qpw q k))
  | 0 => R.le_refl _
  | k + 1 => R.le_trans (R.mul_le_mul_right_r (R.pw_le_qpw hr0 hr hq k) hr0) (R.le_trans
      (R.mul_le_mul_left (R.ofQ_le (C.qpw_nonneg' hq k)) hr) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (qpw q k)) (.const q)) (e2 := .const (qpw q (k + 1)))
        fun vv => by show Q.Eqv ((qpw q k) * (q)) (qpw q (k + 1)); pring)))

/-! ## The hidden positivity `P(r) ≥ 0` -/

/-- `N = 1 − 2ar + r²`. -/
def R.Nq (a r : R) : R := R.ofQ 1 + -(R.ofQ 2 * a * r) + r * r

/-- `P(r) = 3N₁N₂ + 4(1−r)N₂(a−r) + (1−r)N₁(b−r)`. -/
def R.Pbr (a b r : R) : R :=
  R.ofQ 3 * (R.Nq a r * R.Nq b r) + R.ofQ 4 * ((R.ofQ 1 + -r) * R.Nq b r * (a + -r)) +
    (R.ofQ 1 + -r) * R.Nq a r * (b + -r)

theorem R.Nq_nonneg {a r : R} (ha : R.Le (a * a) (R.ofQ 1)) : R.Le (R.ofQ 0) (R.Nq a r) :=
  R.le_of_le_of_eqv (R.add_nonneg' (R.mul_self_nonneg (r + -a)) (R.sub_nonneg ha)) (RE.eqvQ [a, r]
    (e1 := .add (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.neg (.var 0))))
      (.add (.const 1) (.neg (.mul (.var 0) (.var 0)))))
    (e2 := .add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 0)) (.var 1))))
      (.mul (.var 1) (.var 1))) (by decide +kernel))

/-- The error term `3N₁N₂ + 4(1−r)N₂E₁ + (1−r)N₁E₂`, as an expression in
  `r, a, b, C_{K+1}, C_{K+2}, D_{K+1}, D_{K+2}`. -/
def errE : RE :=
  let N1 : RE := .add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 1)) (.var 0))))
    (.mul (.var 0) (.var 0))
  let N2 : RE := .add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 2)) (.var 0))))
    (.mul (.var 0) (.var 0))
  let om : RE := .add (.const 1) (.neg (.var 0))
  .add (.add (.mul (.const 3) (.mul N1 N2)) (.mul (.const 4) (.mul (.mul om N2)
    (.add (.var 4) (.neg (.mul (.var 0) (.var 3)))))))
    (.mul (.mul om N1) (.add (.var 6) (.neg (.mul (.var 0) (.var 5)))))

theorem one_eqv_mq1 : Q.Eqv 1 (qn 1) := by pring

theorem R.abs_le_mq1_of {x : R} (h : R.Le (R.abs x) (R.ofQ 1)) : R.Le (R.abs x) (R.ofQ (qn 1)) :=
  R.le_of_le_of_eqv h (R.ofQ_eqv one_eqv_mq1)

theorem env7_le {x0 x1 x2 x3 x4 x5 x6 : R} (h0 : R.Le (R.abs x0) (R.ofQ (qn 1)))
    (h1 : R.Le (R.abs x1) (R.ofQ (qn 1))) (h2 : R.Le (R.abs x2) (R.ofQ (qn 1)))
    (h3 : R.Le (R.abs x3) (R.ofQ (qn 1))) (h4 : R.Le (R.abs x4) (R.ofQ (qn 1)))
    (h5 : R.Le (R.abs x5) (R.ofQ (qn 1))) (h6 : R.Le (R.abs x6) (R.ofQ (qn 1))) :
    ∀ i, R.Le (R.abs (RE.env [x0, x1, x2, x3, x4, x5, x6] i)) (R.ofQ (qn 1))
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5 | 6 => h6
  | _ + 7 => R.abs_zero_le 1

theorem R.cosk_abs_le (θ : R) (k : Nat) : R.Le (R.abs (R.cosk θ k)) (R.ofQ (qn 1)) :=
  R.abs_le_mq1_of (R.abs_cos_le_one _)

theorem R.rsum_congr {f g : Nat → R} (h : ∀ k, R.Eqv (f k) (g k)) : ∀ K,
    R.Eqv (R.rsum f K) (R.rsum g K)
  | 0 => h 0
  | K + 1 => R.add_respects (R.rsum_congr h K) (h _)

theorem R.abs_le_one_of_nonneg {x : R} (h0 : R.Le (R.ofQ 0) x) (h1 : R.Le x (R.ofQ 1)) :
    R.Le (R.abs x) (R.ofQ (qn 1)) :=
  R.abs_le_mq1_of (R.le_of_eqv_of_le (R.abs_of_nonneg' h0) h1)

/-- `x + y ≥ 0` when `|x| ≤ y`. -/
theorem R.add_nonneg_of_abs_le {x y : R} (h : R.Le (R.abs x) y) : R.Le (R.ofQ 0) (x + y) :=
  R.le_of_eqv_of_le (R.eqv_symm (R.add_neg_self' x)) (R.add_le_add (R.le_refl x) (R.le_trans
    (R.le_trans (R.le_abs_self' (-x)) (R.le_of_eqv (R.abs_neg_eqv x))) h)) |> fun h' =>
  R.le_trans h' (R.le_refl _)

theorem R.pbr_expand (r a b G SC SD : R) :
    R.Eqv ((R.ofQ 1 + -r) * R.Nq a r * R.Nq b r * (R.ofQ 3 * G + R.ofQ 4 * SC + SD))
      (R.ofQ 3 * (R.Nq a r * R.Nq b r) * ((R.ofQ 1 + -r) * G) +
        R.ofQ 4 * ((R.ofQ 1 + -r) * R.Nq b r) * (R.Nq a r * SC) +
        (R.ofQ 1 + -r) * R.Nq a r * (R.Nq b r * SD)) :=
  RE.eqvQ [r, a, b, G, SC, SD]
    (e1 := .mul (.mul (.mul (.add (.const 1) (.neg (.var 0))) (.add (.add (.const 1) (.neg (.mul
      (.mul (.const 2) (.var 1)) (.var 0)))) (.mul (.var 0) (.var 0)))) (.add (.add (.const 1)
        (.neg (.mul (.mul (.const 2) (.var 2)) (.var 0)))) (.mul (.var 0) (.var 0))))
      (.add (.add (.mul (.const 3) (.var 3)) (.mul (.const 4) (.var 4))) (.var 5)))
    (e2 := .add (.add (.mul (.mul (.const 3) (.mul (.add (.add (.const 1) (.neg (.mul (.mul
      (.const 2) (.var 1)) (.var 0)))) (.mul (.var 0) (.var 0))) (.add (.add (.const 1) (.neg
        (.mul (.mul (.const 2) (.var 2)) (.var 0)))) (.mul (.var 0) (.var 0))))) (.mul (.add
          (.const 1) (.neg (.var 0))) (.var 3)))
      (.mul (.mul (.const 4) (.mul (.add (.const 1) (.neg (.var 0))) (.add (.add (.const 1)
        (.neg (.mul (.mul (.const 2) (.var 2)) (.var 0)))) (.mul (.var 0) (.var 0))))) (.mul
          (.add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 1)) (.var 0)))) (.mul
            (.var 0) (.var 0))) (.var 4))))
      (.mul (.mul (.add (.const 1) (.neg (.var 0))) (.add (.add (.const 1) (.neg (.mul (.mul
        (.const 2) (.var 1)) (.var 0)))) (.mul (.var 0) (.var 0)))) (.mul (.add (.add (.const 1)
          (.neg (.mul (.mul (.const 2) (.var 2)) (.var 0)))) (.mul (.var 0) (.var 0)))
            (.var 5)))) (by decide +kernel)

theorem R.pbr_err (r a b C1 C2 D1 D2 p : R) :
    R.Eqv (R.ofQ 3 * (R.Nq a r * R.Nq b r) * (R.ofQ 1 + -p) +
        R.ofQ 4 * ((R.ofQ 1 + -r) * R.Nq b r) * ((a + -r) + -(p * (C2 + -(r * C1)))) +
        (R.ofQ 1 + -r) * R.Nq a r * ((b + -r) + -(p * (D2 + -(r * D1)))))
      (R.Pbr a b r + -(p * errE.toR (RE.env [r, a, b, C1, C2, D1, D2, p]))) :=
  RE.eqvQ [r, a, b, C1, C2, D1, D2, p]
    (e1 := .add (.add (.mul (.mul (.const 3) (.mul (.add (.add (.const 1) (.neg (.mul (.mul
      (.const 2) (.var 1)) (.var 0)))) (.mul (.var 0) (.var 0))) (.add (.add (.const 1) (.neg
        (.mul (.mul (.const 2) (.var 2)) (.var 0)))) (.mul (.var 0) (.var 0))))) (.add
          (.const 1) (.neg (.var 7))))
      (.mul (.mul (.const 4) (.mul (.add (.const 1) (.neg (.var 0))) (.add (.add (.const 1)
        (.neg (.mul (.mul (.const 2) (.var 2)) (.var 0)))) (.mul (.var 0) (.var 0))))) (.add
          (.add (.var 1) (.neg (.var 0)))
        (.neg (.mul (.var 7) (.add (.var 4) (.neg (.mul (.var 0) (.var 3)))))))))
      (.mul (.mul (.add (.const 1) (.neg (.var 0))) (.add (.add (.const 1) (.neg (.mul (.mul
        (.const 2) (.var 1)) (.var 0)))) (.mul (.var 0) (.var 0)))) (.add (.add (.var 2) (.neg
          (.var 0)))
        (.neg (.mul (.var 7) (.add (.var 6) (.neg (.mul (.var 0) (.var 5)))))))))
    (e2 := .add (.add (.add (.mul (.const 3) (.mul (.add (.add (.const 1) (.neg (.mul (.mul
      (.const 2) (.var 1)) (.var 0)))) (.mul (.var 0) (.var 0))) (.add (.add (.const 1) (.neg
        (.mul (.mul (.const 2) (.var 2)) (.var 0)))) (.mul (.var 0) (.var 0)))))
      (.mul (.const 4) (.mul (.mul (.add (.const 1) (.neg (.var 0))) (.add (.add (.const 1)
        (.neg (.mul (.mul (.const 2) (.var 2)) (.var 0)))) (.mul (.var 0) (.var 0)))) (.add
          (.var 1) (.neg (.var 0))))))
      (.mul (.mul (.add (.const 1) (.neg (.var 0))) (.add (.add (.const 1) (.neg (.mul (.mul
        (.const 2) (.var 1)) (.var 0)))) (.mul (.var 0) (.var 0)))) (.add (.var 2) (.neg
          (.var 0)))))
      (.neg (.mul (.var 7) errE))) (by decide +kernel)

/-- The core of `P ≥ 0`, on plain real variables. -/
theorem R.pbr_core {r a b G SC SD C1 C2 D1 D2 p Err : R} {B n : Nat}
    (hr1 : R.Le r (R.ofQ 1)) (hN1 : R.Le (R.ofQ 0) (R.Nq a r)) (hN2 : R.Le (R.ofQ 0) (R.Nq b r))
    (hT : R.Le (R.ofQ 0) (R.ofQ 3 * G + R.ofQ 4 * SC + SD))
    (hG : R.Eqv ((R.ofQ 1 + -r) * G) (R.ofQ 1 + -p))
    (hC : R.Eqv (R.Nq a r * SC) ((a + -r) + -(p * (C2 + -(r * C1)))))
    (hD : R.Eqv (R.Nq b r * SD) ((b + -r) + -(p * (D2 + -(r * D1)))))
    (hErr : R.Eqv (errE.toR (RE.env [r, a, b, C1, C2, D1, D2, p])) Err)
    (hp0 : R.Le (R.ofQ 0) p) (hp : R.Le p (R.ofQ (invSucc n)))
    (hEb : R.Le (R.abs Err) (R.ofQ (qn B))) :
    R.Le (R.ofQ 0) (R.Pbr a b r + R.ofQ (qn B * invSucc n)) := by
  have s3 := R.eqv_trans (R.eqv_trans (R.pbr_expand r a b G SC SD) (R.add_respects
    (R.add_respects (R.mul_respects (R.eqv_refl _) hG) (R.mul_respects (R.eqv_refl _) hC))
    (R.mul_respects (R.eqv_refl _) hD))) (R.eqv_trans (R.pbr_err r a b C1 C2 D1 D2 p)
      (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) hErr))))
  have hX := R.mul_nonneg (R.mul_nonneg (R.mul_nonneg (R.sub_nonneg hr1) hN1) hN2) hT
  have hpE : R.Le (R.abs (p * Err)) (R.ofQ (qn B * invSucc n)) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' hp0)
      (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_right_r hp (R.abs_nonneg _)) (R.le_trans
        (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg n)) hEb) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (invSucc n)) (.const (qn B)))
          (e2 := .const (qn B * invSucc n)) fun vv => by show Q.Eqv ((invSucc n) * (qn B)) (qn B * invSucc n); pring))))
  refine R.le_of_le_of_eqv (R.add_nonneg' hX (R.add_nonneg_of_abs_le hpE)) ?_
  refine R.eqv_trans (R.add_respects s3 (R.eqv_refl _)) ?_
  exact RE.eqvQ [R.Pbr a b r, p * Err, R.ofQ (qn B * invSucc n)]
    (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.var 2)))
    (e2 := .add (.var 0) (.var 2)) (by decide +kernel)

/-- **The hidden positivity**: `P(r) ≥ 0` for `0 ≤ r ≤ 1/2`, `a = cos θ`, `b = cos 2θ`. -/
theorem R.pbr_nonneg (θ : R) {r : R} (hr0 : R.Le (R.ofQ 0) r) (hr : R.Le r (R.ofQ (rad 1))) :
    R.Le (R.ofQ 0) (R.Pbr (R.cos θ) (R.cos (θ + θ)) r) := by
  have hr1 : R.Le r (R.ofQ 1) := R.le_trans hr (R.ofQ_le (rad_le_one 1))
  refine R.le_of_le_add_small (c := RE.pbd 1 1 errE) fun n => ?_
  have hT : R.Le (R.ofQ 0) (R.ofQ 3 * R.rsum (R.pw r) (2 * n + 1) +
      R.ofQ 4 * R.rsum (fun k => R.pw r k * R.cosk θ (k + 1)) (2 * n + 1) +
      R.rsum (fun k => R.pw r k * R.cosk (θ + θ) (k + 1)) (2 * n + 1)) :=
    R.le_of_le_of_eqv (R.rsum_nonneg (fun k => R.mul_nonneg (R.pw_nonneg hr0 k)
      (R.three_four_one_term θ (k + 1))) (2 * n + 1)) (R.eqv_trans (R.rsum_congr (fun k =>
        RE.eqvQ [R.pw r k, R.cosk θ (k + 1), R.cosk (θ + θ) (k + 1)]
          (e1 := .mul (.var 0) (.add (.add (.const 3) (.mul (.const 4) (.var 1))) (.var 2)))
          (e2 := .add (.add (.mul (.const 3) (.var 0)) (.mul (.const 4) (.mul (.var 0) (.var 1))))
            (.mul (.var 0) (.var 2))) (by decide +kernel)) _) (R.rsum_lin3 _ _ _ _))
  have hp : R.Le (R.pw r (2 * n + 1 + 1)) (R.ofQ (invSucc n)) :=
    R.le_trans (R.pw_le_qpw hr0 hr (rad_nonneg 1) _) (R.ofQ_le (qpw_small 1 n _ (Nat.le_refl _)))
  have hp0 := R.pw_nonneg hr0 (2 * n + 1 + 1)
  have hEb := RE.pbd_spec (K := 1) (C := 1) (R.abs_le_one_of_nonneg hr0 hr1)
    (env7_le (R.abs_le_mq1_of (R.abs_cos_le_one θ)) (R.abs_le_mq1_of (R.abs_cos_le_one (θ + θ)))
      (R.cosk_abs_le θ (2 * n + 1 + 1)) (R.cosk_abs_le θ (2 * n + 1 + 2))
      (R.cosk_abs_le (θ + θ) (2 * n + 1 + 1)) (R.cosk_abs_le (θ + θ) (2 * n + 1 + 2))
      (R.abs_le_one_of_nonneg hp0 (R.le_trans hp (R.ofQ_le (Q.invSucc_le_one n))))) errE
  rw [RE.toR_envU] at hEb
  exact R.pbr_core hr1 (R.Nq_nonneg (R.cos_sq_le θ)) (R.Nq_nonneg (R.cos_sq_le (θ + θ))) hT
    (R.geo_sum_real r (2 * n + 1))
    (R.geo_cos_sum (r := r) (R.cosk_zero θ) (R.cosk_one θ) (R.cosk_rec θ) (2 * n + 1))
    (R.geo_cos_sum (r := r) (R.cosk_zero (θ + θ)) (R.cosk_one (θ + θ)) (R.cosk_rec (θ + θ))
      (2 * n + 1)) (R.eqv_refl _) hp0 hp hEb


/-! ## Monotonicity: `f(r) = (1−r)⁶ N₁⁴ N₂ ≤ 1` -/

namespace RE

/-- `eⁿ`. -/
def pw (e : RE) : Nat → RE
  | 0 => const 1
  | n + 1 => mul (pw e n) e

theorem pw_absFree {e : RE} (h : AbsFree e) : ∀ n, AbsFree (pw e n)
  | 0 => trivial
  | n + 1 => ⟨pw_absFree h n, h⟩

theorem toR_pw (xs : Nat → R) (e : RE) : ∀ n, (pw e n).toR xs = R.pw (e.toR xs) n
  | 0 => rfl
  | n + 1 => congrArg (· * e.toR xs) (toR_pw xs e n)

/-- `(eⁿ⁺¹)' = (n+1) eⁿ e'`. -/
theorem cthree_re6 (v0 v1 : Q) :
    Q.Eqv (((0) * (v1)) + ((1) * (v0))) (((qn 1) * (1)) * (v0)) := by pring

theorem dv_pw_toR (xs : Nat → R) (e : RE) : ∀ n,
    R.Eqv ((dv (pw e (n + 1))).toR xs) (R.ofQ (qn (n + 1)) * R.pw (e.toR xs) n * (dv e).toR xs)
  | 0 => RE.eqv [(dv e).toR xs, e.toR xs]
      (e1 := .add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))
      (e2 := .mul (.mul (.const (qn 1)) (.const 1)) (.var 0)) fun v => cthree_re6 (v 0) (v 1)
  | n + 1 => by
    have ih := dv_pw_toR xs e n
    change R.Eqv ((dv (pw e (n + 1))).toR xs * e.toR xs + (pw e (n + 1)).toR xs * (dv e).toR xs) _
    rw [toR_pw]
    refine R.eqv_trans (R.add_respects (R.mul_respects ih (R.eqv_refl _)) (R.eqv_refl _)) ?_
    change R.Eqv _ (R.ofQ (qn (n + 1 + 1)) * (R.pw (e.toR xs) n * e.toR xs) * (dv e).toR xs)
    exact RE.eqv [R.pw (e.toR xs) n, e.toR xs, (dv e).toR xs]
      (e1 := .add (.mul (.mul (.mul (.const (qn (n + 1))) (.var 0)) (.var 2)) (.var 1))
        (.mul (.mul (.var 0) (.var 1)) (.var 2)))
      (e2 := .mul (.mul (.const (qn (n + 1 + 1))) (.mul (.var 0) (.var 1))) (.var 2)) fun v => by show Q.Eqv (((((qn (n + 1)) * (v 0)) * (v 2)) * (v 1)) + (((v 0) * (v 1)) * (v 2))) (((qn (n + 1 + 1)) * ((v 0) * (v 1))) * (v 2)); generalize v 0 = v0; generalize v 1 = v1; generalize v 2 = v2; pring

/-- `e(u)` respects equality of `u`. -/
theorem toR_respects {u u' : R} (h : R.Eqv u u') (xs : Nat → R) :
    ∀ e : RE, R.Eqv (e.toR (envU u xs)) (e.toR (envU u' xs))
  | var 0 => h
  | var (_ + 1) => R.eqv_refl _
  | const _ => R.eqv_refl _
  | add a b => R.add_respects (toR_respects h xs a) (toR_respects h xs b)
  | neg a => R.neg_respects (toR_respects h xs a)
  | mul a b => R.mul_respects (toR_respects h xs a) (toR_respects h xs b)
  | abs a => R.abs_respects (toR_respects h xs a)

end RE

theorem R.pw_one : ∀ n, R.Eqv (R.pw (R.ofQ 1) n) (R.ofQ 1)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.mul_respects (R.pw_one n) (R.eqv_refl _)) (RE.eqvQ []
      (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) (by decide +kernel))

/-- The factors in `u = 2r`: `1 − u/2`, `1 − au + u²/4`, `1 − bu + u²/4`. -/
def fA : RE := .add (.const 1) (.neg (.mul (.const (invSucc 1)) (.var 0)))
def fN1 : RE := .add (.add (.const 1) (.neg (.mul (.var 1) (.var 0))))
  (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 0)))
def fN2 : RE := .add (.add (.const 1) (.neg (.mul (.var 2) (.var 0))))
  (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 0)))

/-- `f(u/2) = (1 − u/2)⁶ (1 − au + u²/4)⁴ (1 − bu + u²/4)`. -/
def fE : RE := .mul (.mul (RE.pw fA 6) (RE.pw fN1 4)) fN2

theorem fA_af : RE.AbsFree fA := ⟨trivial, trivial, trivial⟩
theorem fN1_af : RE.AbsFree fN1 := ⟨⟨trivial, trivial, trivial⟩, trivial, trivial, trivial⟩
theorem fN2_af : RE.AbsFree fN2 := ⟨⟨trivial, trivial, trivial⟩, trivial, trivial, trivial⟩

theorem fE_absFree : RE.AbsFree fE :=
  ⟨⟨RE.pw_absFree fA_af 6, RE.pw_absFree fN1_af 4⟩, fN2_af⟩

/-- `f'(u) = (1−u/2)⁵ N₁³ (6 X' N₁ N₂ + 4 X N₁' N₂ + X N₁ N₂')`, by the product rule. -/
theorem cthree_re7 (v0 v1 v2 v3 v4 v5 v6 v7 : Q) :
    Q.Eqv (((((((qn 6) * (v0)) * (v5)) * ((v1) * (v3))) + (((v0) * (v2)) * (((qn 4) * (v1)) * (v6)))) * (v4)) + ((((v0) * (v2)) * ((v1) * (v3))) * (v7))) (((v0) * (v1)) * ((((((6) * (v5)) * (v3)) * (v4)) + ((((4) * (v2)) * (v6)) * (v4))) + (((v2) * (v3)) * (v7)))) := by pring

theorem fE_dv_factor (xs : Nat → R) (u : R) :
    R.Eqv ((RE.dv fE).toR (RE.envU u xs))
      (R.pw (fA.toR (RE.envU u xs)) 5 * R.pw (fN1.toR (RE.envU u xs)) 3 *
        (R.ofQ 6 * (RE.dv fA).toR (RE.envU u xs) * fN1.toR (RE.envU u xs) * fN2.toR (RE.envU u xs) +
          R.ofQ 4 * fA.toR (RE.envU u xs) * (RE.dv fN1).toR (RE.envU u xs) *
            fN2.toR (RE.envU u xs) +
          fA.toR (RE.envU u xs) * fN1.toR (RE.envU u xs) * (RE.dv fN2).toR (RE.envU u xs))) := by
  have h6 := RE.dv_pw_toR (RE.envU u xs) fA 5
  have h4 := RE.dv_pw_toR (RE.envU u xs) fN1 3
  change R.Eqv (((RE.dv (RE.pw fA 6)).toR (RE.envU u xs) * (RE.pw fN1 4).toR (RE.envU u xs) +
    (RE.pw fA 6).toR (RE.envU u xs) * (RE.dv (RE.pw fN1 4)).toR (RE.envU u xs)) *
      fN2.toR (RE.envU u xs) + ((RE.pw fA 6).toR (RE.envU u xs)
        * (RE.pw fN1 4).toR (RE.envU u xs)) *
        (RE.dv fN2).toR (RE.envU u xs)) _
  rw [RE.toR_pw, RE.toR_pw]
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.add_respects (R.mul_respects h6
    (R.eqv_refl _)) (R.mul_respects (R.eqv_refl _) h4)) (R.eqv_refl _)) (R.eqv_refl _)) ?_
  generalize fA.toR (RE.envU u xs) = X
  generalize fN1.toR (RE.envU u xs) = Y
  generalize fN2.toR (RE.envU u xs) = Z
  generalize (RE.dv fA).toR (RE.envU u xs) = X'
  generalize (RE.dv fN1).toR (RE.envU u xs) = Y'
  generalize (RE.dv fN2).toR (RE.envU u xs) = Z'
  change R.Eqv ((R.ofQ (qn 6) * R.pw X 5 * X' * (R.pw Y 3 * Y) + (R.pw X 5 * X) *
    (R.ofQ (qn 4) * R.pw Y 3 * Y')) * Z + ((R.pw X 5 * X) * (R.pw Y 3 * Y)) * Z') _
  exact RE.eqv [R.pw X 5, R.pw Y 3, X, Y, Z, X', Y', Z']
    (e1 := .add (.mul (.add (.mul (.mul (.mul (.const (qn 6)) (.var 0)) (.var 5))
      (.mul (.var 1) (.var 3))) (.mul (.mul (.var 0) (.var 2)) (.mul (.mul (.const (qn 4)) (.var 1))
        (.var 6)))) (.var 4)) (.mul (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
          (.var 7)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.add (.add (.mul (.mul (.mul (.const 6) (.var 5))
      (.var 3))
      (.var 4)) (.mul (.mul (.mul (.const 4) (.var 2)) (.var 6)) (.var 4)))
      (.mul (.mul (.var 2) (.var 3)) (.var 7)))) fun v => cthree_re7 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)

/-- The bracket of `f'` is `−P(u/2)`. -/
theorem fE_bracket (a b u : R) :
    R.Eqv (R.ofQ 6 * (RE.dv fA).toR (RE.envU u (RE.env [a, b]))
      * fN1.toR (RE.envU u (RE.env [a, b])) *
        fN2.toR (RE.envU u (RE.env [a, b])) +
      R.ofQ 4 * fA.toR (RE.envU u (RE.env [a, b])) * (RE.dv fN1).toR (RE.envU u (RE.env [a, b])) *
        fN2.toR (RE.envU u (RE.env [a, b])) +
      fA.toR (RE.envU u (RE.env [a, b])) * fN1.toR (RE.envU u (RE.env [a, b])) *
        (RE.dv fN2).toR (RE.envU u (RE.env [a, b])))
      (-R.Pbr a b (R.ofQ (invSucc 1) * u)) := by
  simp only [fA, fN1, fN2, RE.dv, RE.toR, RE.envU]
  unfold R.Pbr R.Nq
  exact RE.eqvQ [u, a, b]
    (e1 := .add (.add (.mul (.mul (.mul (.const 6) (.add (.const 0) (.neg (.add (.mul (.const 0)
      (.var 0)) (.mul (.const (invSucc 1)) (.const 1)))))) (.add (.add (.const 1) (.neg (.mul
        (.var 1) (.var 0)))) (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 0)))))
      (.add (.add (.const 1) (.neg (.mul (.var 2) (.var 0)))) (.mul (.const (invSucc 3))
        (.mul (.var 0) (.var 0)))))
      (.mul (.mul (.mul (.const 4) (.add (.const 1) (.neg (.mul (.const (invSucc 1)) (.var 0)))))
        (.add (.add (.const 0) (.neg (.add (.mul (.const 0) (.var 0)) (.mul (.var 1) (.const 1)))))
          (.add (.mul (.const 0) (.mul (.var 0) (.var 0))) (.mul (.const (invSucc 3))
            (.add (.mul (.const 1) (.var 0)) (.mul (.var 0) (.const 1)))))))
        (.add (.add (.const 1) (.neg (.mul (.var 2) (.var 0)))) (.mul (.const (invSucc 3))
          (.mul (.var 0) (.var 0))))))
      (.mul (.mul (.add (.const 1) (.neg (.mul (.const (invSucc 1)) (.var 0))))
        (.add (.add (.const 1) (.neg (.mul (.var 1) (.var 0)))) (.mul (.const (invSucc 3))
          (.mul (.var 0) (.var 0)))))
        (.add (.add (.const 0) (.neg (.add (.mul (.const 0) (.var 0)) (.mul (.var 2) (.const 1)))))
          (.add (.mul (.const 0) (.mul (.var 0) (.var 0))) (.mul (.const (invSucc 3))
            (.add (.mul (.const 1) (.var 0)) (.mul (.var 0) (.const 1))))))))
    (e2 := .neg (.add (.add (.mul (.const 3) (.mul
      (.add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 1)) (.mul (.const (invSucc 1))
        (.var 0))))) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1))
          (.var 0))))
      (.add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 2)) (.mul (.const (invSucc 1))
        (.var 0))))) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1))
          (.var 0))))))
      (.mul (.const 4) (.mul (.mul (.add (.const 1) (.neg (.mul (.const (invSucc 1)) (.var 0))))
        (.add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 2)) (.mul (.const (invSucc 1))
          (.var 0))))) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1))
            (.var 0))))) (.add (.var 1) (.neg (.mul (.const (invSucc 1)) (.var 0)))))))
      (.mul (.mul (.add (.const 1) (.neg (.mul (.const (invSucc 1)) (.var 0))))
        (.add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 1)) (.mul (.const (invSucc 1))
          (.var 0))))) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1))
            (.var 0))))) (.add (.var 2) (.neg (.mul (.const (invSucc 1)) (.var 0))))))) (by decide +kernel)


theorem fE_dv_eq (a b u : R) :
    R.Eqv ((RE.dv fE).toR (RE.envU u (RE.env [a, b])))
      (-(R.pw (fA.toR (RE.envU u (RE.env [a, b]))) 5
        * R.pw (fN1.toR (RE.envU u (RE.env [a, b]))) 3 *
        R.Pbr a b (R.ofQ (invSucc 1) * u))) :=
  R.eqv_trans (fE_dv_factor _ u) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (fE_bracket a b u))
    (RE.eqvQ [R.pw (fA.toR (RE.envU u (RE.env [a, b]))) 5
      * R.pw (fN1.toR (RE.envU u (RE.env [a, b]))) 3,
      R.Pbr a b (R.ofQ (invSucc 1) * u)] (e1 := .mul (.var 0) (.neg (.var 1)))
      (e2 := .neg (.mul (.var 0) (.var 1))) (by decide +kernel)))

theorem half_le_half {t : R} (h1 : R.Le t (R.ofQ 1)) :
    R.Le (R.ofQ (invSucc 1) * t) (R.ofQ (invSucc 1)) :=
  R.le_trans (R.mul_le_mul_ofQ (Q.invSucc_nonneg 1) h1) (R.le_of_eqv (RE.eqvQ []
    (e1 := .mul (.const (invSucc 1)) (.const 1)) (e2 := .const (invSucc 1)) (by decide +kernel)))

theorem invSucc1_eqv_rad1 : Q.Eqv (invSucc 1) (rad 1) := by
  unfold Q.Eqv; simp only [invSucc, rad]; decide

/-- **`f' ≤ 0` on `[0, 1]`**: `f'(t) = −(1−t/2)⁵ N₁³ P(t/2)`. -/
theorem fE_dv_nonpos (θ : R) {t : R} (h0 : R.Le (R.ofQ 0) t) (h1 : R.Le t (R.ofQ 1)) :
    R.Le ((RE.dv fE).toR (RE.envU t (RE.env [R.cos θ, R.cos (θ + θ)]))) (R.ofQ 0) := by
  have ht0 := R.ofQ_mul_nonneg (Q.invSucc_nonneg 1) h0
  have hX : R.Le (R.ofQ 0) (fA.toR (RE.envU t (RE.env [R.cos θ, R.cos (θ + θ)]))) :=
    R.sub_nonneg (R.le_trans (half_le_half h1) (R.ofQ_le (Q.invSucc_le_one 1)))
  have hY : R.Le (R.ofQ 0) (fN1.toR (RE.envU t (RE.env [R.cos θ, R.cos (θ + θ)]))) :=
    R.le_of_le_of_eqv (R.Nq_nonneg (r := R.ofQ (invSucc 1) * t) (R.cos_sq_le θ)) (RE.eqv
      [t, R.cos θ] (e1 := .add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 1))
        (.mul (.const (invSucc 1)) (.var 0))))) (.mul (.mul (.const (invSucc 1)) (.var 0))
          (.mul (.const (invSucc 1)) (.var 0))))
      (e2 := .add (.add (.const 1) (.neg (.mul (.var 1) (.var 0))))
        (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 0)))) fun v => by pring)
  have hP := R.pbr_nonneg θ ht0 (R.le_of_le_of_eqv (half_le_half h1) (R.ofQ_eqv invSucc1_eqv_rad1))
  refine R.le_of_eqv_of_le (fE_dv_eq _ _ t) (R.le_of_le_of_eqv (R.neg_le_neg (R.mul_nonneg
    (R.mul_nonneg (R.pw_nonneg hX 5) (R.pw_nonneg hY 3)) hP)) (RE.eqvQ [] (e1 := .neg (.const 0))
      (e2 := .const 0) (by decide +kernel)))

theorem env2_le {x0 x1 : R} (h0 : R.Le (R.abs x0) (R.ofQ (qn 1)))
    (h1 : R.Le (R.abs x1) (R.ofQ (qn 1))) : ∀ i, R.Le (R.abs (RE.env [x0, x1] i)) (R.ofQ (qn 1))
  | 0 => h0 | 1 => h1
  | _ + 2 => R.abs_zero_le 1

/-- `0 ≤ x + x` gives `0 ≤ x`. -/
theorem R.nonneg_of_double {x : R} (h : R.Le (R.ofQ 0) (x + x)) : R.Le (R.ofQ 0) x :=
  R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqvQ [] (e1 := .const 0)
    (e2 := .mul (.const (invSucc 1)) (.const 0)) (by decide +kernel)) (R.mul_le_mul_ofQ (Q.invSucc_nonneg 1) h))
    (RE.eqvQ [x] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0)
      (by decide +kernel))

/-- **The per-prime 3–4–1 inequality**: `(1−r)⁶ N₁⁴ N₂ ≤ 1` for `0 ≤ r ≤ 1/2`,
  `N₁ = 1 − 2r cos θ + r²`, `N₂ = 1 − 2r cos 2θ + r²`. -/
theorem cthree_re8  :
    Q.Eqv ((2) * (rad 1)) (1) := by pring

theorem R.three_four_one_prime (θ : R) {r : R} (hr0 : R.Le (R.ofQ 0) r)
    (hr : R.Le r (R.ofQ (rad 1))) :
    R.Le (R.pw (R.ofQ 1 + -r) 6 * R.pw (R.Nq (R.cos θ) r) 4 * R.Nq (R.cos (θ + θ)) r)
      (R.ofQ 1) := by
  have hx := env2_le (R.abs_le_mq1_of (R.abs_cos_le_one θ))
    (R.abs_le_mq1_of (R.abs_cos_le_one (θ + θ)))
  have hD := RE.hasDeriv 1 1 _ hx fE fE_absFree
  have hy0 : R.Le (R.ofQ 0) (R.ofQ 2 * r) := R.ofQ_mul_nonneg (by unfold Q.Le; decide) hr0
  have hy1 : R.Le (R.ofQ 2 * r) (R.ofQ 1) := R.le_trans (R.mul_le_mul_ofQ (by unfold Q.Le; decide)
    hr) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 2) (.const (rad 1))) (e2 := .const 1)
      fun v => cthree_re8 ))
  have m := R.mean_value_cmp (F := fun u => fE.toR (RE.envU u (RE.env [R.cos θ, R.cos (θ + θ)])))
    (F' := fun u => (RE.dv fE).toR (RE.envU u (RE.env [R.cos θ, R.cos (θ + θ)])))
    (G := fun u => -fE.toR (RE.envU u (RE.env [R.cos θ, R.cos (θ + θ)])))
    (G' := fun u => -(RE.dv fE).toR (RE.envU u (RE.env [R.cos θ, R.cos (θ + θ)])))
    (x := R.ofQ 0) (y := R.ofQ 2 * r) hD (R.HasDerivOnR.neg hD)
    (fun h => RE.toR_respects h _ fE) (fun h => R.neg_respects (RE.toR_respects h _ fE))
    (fun t ht h0 => by
      have h1 : R.Le t (R.ofQ 1) := R.le_of_le_of_eqv (R.le_trans (R.le_abs_self' t) ht)
        (R.ofQ_eqv (Q.eqv_symm' one_eqv_mq1))
      have hn := fE_dv_nonpos θ h0 h1
      exact R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (R.abs_neg_eqv _)) (R.abs_of_nonneg'
        (R.le_of_eqv_of_le (RE.eqvQ [] (e1 := .const 0) (e2 := .neg (.const 0)) (by decide +kernel)) (R.neg_le_neg hn)))) (R.le_refl _))
    (Nat.le_refl 1) (R.abs_zero_le 1) (R.abs_le_one_of_nonneg hy0 hy1) hy0
  dsimp only at m
  -- `F(2r) ≤ F(0) = 1`
  have hF0 : R.Eqv (fE.toR (RE.envU (R.ofQ 0) (RE.env [R.cos θ, R.cos (θ + θ)]))) (R.ofQ 1) := by
    change R.Eqv ((RE.pw fA 6).toR _ * (RE.pw fN1 4).toR _ * fN2.toR _) _
    rw [RE.toR_pw, RE.toR_pw]
    have eA : R.Eqv (fA.toR (RE.envU (R.ofQ 0) (RE.env [R.cos θ, R.cos (θ + θ)]))) (R.ofQ 1) :=
      RE.eqvQ [] (e1 := .add (.const 1) (.neg (.mul (.const (invSucc 1)) (.const 0))))
        (e2 := .const 1) (by decide +kernel)
    have eN : ∀ c : R, R.Eqv ((RE.add (RE.add (RE.const 1) (RE.neg (RE.mul (RE.var 1) (RE.var 0))))
        (RE.mul (RE.const (invSucc 3)) (RE.mul (RE.var 0) (RE.var 0)))).toR
          (RE.envU (R.ofQ 0) (RE.env [c, R.cos (θ + θ)]))) (R.ofQ 1) := fun c =>
      RE.eqvQ [c] (e1 := .add (.add (.const 1) (.neg (.mul (.var 0) (.const 0))))
        (.mul (.const (invSucc 3)) (.mul (.const 0) (.const 0)))) (e2 := .const 1) (by decide +kernel)
    have eN2 : R.Eqv (fN2.toR (RE.envU (R.ofQ 0) (RE.env [R.cos θ, R.cos (θ + θ)]))) (R.ofQ 1) :=
      RE.eqvQ [R.cos (θ + θ)] (e1 := .add (.add (.const 1) (.neg (.mul (.var 0) (.const 0))))
        (.mul (.const (invSucc 3)) (.mul (.const 0) (.const 0)))) (e2 := .const 1) (by decide +kernel)
    refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_trans (R.pw_respects eA 6)
      (R.pw_one 6)) (R.eqv_trans (R.pw_respects (eN (R.cos θ)) 4) (R.pw_one 4))) eN2) ?_
    exact RE.eqvQ [] (e1 := .mul (.mul (.const 1) (.const 1)) (.const 1)) (e2 := .const 1)
      (by decide +kernel)
  have hFy : R.Eqv (fE.toR (RE.envU (R.ofQ 2 * r) (RE.env [R.cos θ, R.cos (θ + θ)])))
      (R.pw (R.ofQ 1 + -r) 6 * R.pw (R.Nq (R.cos θ) r) 4 * R.Nq (R.cos (θ + θ)) r) := by
    change R.Eqv ((RE.pw fA 6).toR _ * (RE.pw fN1 4).toR _ * fN2.toR _) _
    rw [RE.toR_pw, RE.toR_pw]
    have eA : R.Eqv (fA.toR (RE.envU (R.ofQ 2 * r) (RE.env [R.cos θ, R.cos (θ + θ)])))
        (R.ofQ 1 + -r) :=
      RE.eqvQ [r] (e1 := .add (.const 1) (.neg (.mul (.const (invSucc 1)) (.mul (.const 2)
        (.var 0))))) (e2 := .add (.const 1) (.neg (.var 0))) (by decide +kernel)
    have eN : ∀ c d : R, R.Eqv ((RE.add (RE.add (RE.const 1) (RE.neg (RE.mul (RE.var 1)
        (RE.var 0)))) (RE.mul (RE.const (invSucc 3)) (RE.mul (RE.var 0) (RE.var 0)))).toR
          (RE.envU (R.ofQ 2 * r) (RE.env [c, d]))) (R.Nq c r) := fun c d =>
      RE.eqvQ [r, c] (e1 := .add (.add (.const 1) (.neg (.mul (.var 1) (.mul (.const 2) (.var 0)))))
        (.mul (.const (invSucc 3)) (.mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0)))))
        (e2 := .add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 1)) (.var 0))))
          (.mul (.var 0) (.var 0))) (by decide +kernel)
    have eN2 : R.Eqv (fN2.toR (RE.envU (R.ofQ 2 * r) (RE.env [R.cos θ, R.cos (θ + θ)])))
        (R.Nq (R.cos (θ + θ)) r) :=
      RE.eqvQ [r, R.cos (θ + θ)] (e1 := .add (.add (.const 1) (.neg (.mul (.var 1) (.mul
        (.const 2) (.var 0))))) (.mul (.const (invSucc 3)) (.mul (.mul (.const 2) (.var 0))
          (.mul (.const 2) (.var 0)))))
        (e2 := .add (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 1)) (.var 0))))
          (.mul (.var 0) (.var 0))) (by decide +kernel)
    exact R.mul_respects (R.mul_respects (R.pw_respects eA 6)
      (R.pw_respects (eN (R.cos θ) (R.cos (θ + θ))) 4)) eN2
  generalize fE.toR (RE.envU (R.ofQ 2 * r) (RE.env [R.cos θ, R.cos (θ + θ)])) = Fy at m hFy
  generalize fE.toR (RE.envU (R.ofQ 0) (RE.env [R.cos θ, R.cos (θ + θ)])) = F0 at m hF0
  refine R.le_of_eqv_of_le (R.eqv_symm hFy) (R.le_of_le_of_eqv (R.le_of_sub_nonneg
    (R.nonneg_of_double ?_)) hF0)
  refine R.le_trans (R.sub_nonneg (R.le_trans (R.le_abs_self' _) m)) (R.le_of_eqv ?_)
  exact RE.eqvQ [Fy, F0] (e1 := .add (.add (.neg (.var 0)) (.neg (.neg (.var 1))))
    (.neg (.add (.var 0) (.neg (.var 1)))))
    (e2 := .add (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.neg (.var 0)))) (by decide +kernel)

end TDLean.PureReal


