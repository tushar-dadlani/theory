/-
  TDLean.Constructive.CxHardyPar -- **G7n (Hardy): the concrete parameters**.

  With `η = 1/(K+1)`, `p ≈ π/2` to within `η/8`, `h = 1/(8(n+1)(K+1)+1)` and `2α = p − 5η/4`: every `2βⱼ = 2α + 2jh`,
  `|j| ≤ n+1`, lies in `[p − 3η/2, p − η]` (`Cx.hfam_par`); the strip `y₀ = p − 3η/8`, `y₁ = p − η`, `ρ = η/8` and the cosine
  bound `cos ≥ η/8` on `[−y₀, y₀]` (`Cx.strip_par`); and `ξ = 1/(2E₁(K+1)²+1)` with the Gaussian exponent `cXi = K+1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyNum
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `h = 1/(8(n+1)(K+1)+1)`. -/
abbrev hH (n K : Nat) : Q := invSucc (8 * (n + 1) * (K + 1))

/-- `α = (p − 5/(4(K+1)))/2`. -/
abbrev hα (p : Q) (K : Nat) : Q := (p + -(mq 5 * invSucc 3 * invSucc K)) * invSucc 1

theorem two_bJ (p : Q) (n K : Nat) (j : Int) :
    Q.Eqv (bJ (hα p K) (hH n K) j + bJ (hα p K) (hH n K) j)
      (p + (-(mq 5 * invSucc 3 * invSucc K) + (ofInt j * hH n K + ofInt j * hH n K))) := by
  unfold Q.Eqv bJ hα hH mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

/-- `|2jh| ≤ 1/(4(K+1))` for `|j| ≤ n+1`. -/
theorem jh_bound (n K : Nat) {j : Int} (h1 : -((n + 1 : Nat) : Int) ≤ j - 0) (h2 : j - 0 ≤ ((n + 1 : Nat) : Int)) :
    Q.Le (Q.abs (ofInt j * hH n K + ofInt j * hH n K)) (invSucc 3 * invSucc K) := by
  have hj1 : j ≤ (n : Int) + 1 := by push_cast at h2; omega
  have hj2 : -((n : Int) + 1) ≤ j := by push_cast at h1; omega
  have k1 : j * (8 * ((K : Int) + 1)) ≤ ((n : Int) + 1) * (8 * ((K : Int) + 1)) :=
    Int.mul_le_mul_of_nonneg_right hj1 (by omega)
  have k2 : -(((n : Int) + 1) * (8 * ((K : Int) + 1))) ≤ j * (8 * ((K : Int) + 1)) := by
    have := Int.mul_le_mul_of_nonneg_right hj2 (show (0 : Int) ≤ 8 * ((K : Int) + 1) by omega)
    rw [Int.neg_mul] at this; exact this
  have hD : (0 : Int) ≤ 8 * ((n : Int) + 1) * ((K : Int) + 1) + 1 :=
    Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega)) (by decide)
  apply Q.abs_le_of_bounds
  · unfold Q.Le hH ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
    have m1 := Int.mul_le_mul_of_nonneg_left k1 hD
    calc (j * 1 * (1 * (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1)) + j * 1 * (1 * (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1)))
          * (4 * ((K : Int) + 1))
        = (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1) * (j * (8 * ((K : Int) + 1))) := by iring
      _ ≤ (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1) * (((n : Int) + 1) * (8 * ((K : Int) + 1))) := m1
      _ ≤ _ := by
        have e : 1 * (1 * (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1) * (1 * (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1))) =
            (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1) * (((n : Int) + 1) * (8 * ((K : Int) + 1))) +
              (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1) := by iring
        rw [e]; exact Int.le_add_of_nonneg_right hD
  · unfold Q.Le hH ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast
    have m2 := Int.mul_le_mul_of_nonneg_left k2 hD
    calc -1 * (1 * (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1) * (1 * (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1)))
        ≤ -1 * (1 * (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1) * (1 * (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1))) +
            (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1) := Int.le_add_of_nonneg_right hD
      _ = (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1) * (-(((n : Int) + 1) * (8 * ((K : Int) + 1)))) := by iring
      _ ≤ (8 * ((n : Int) + 1) * ((K : Int) + 1) + 1) * (j * (8 * ((K : Int) + 1))) := m2
      _ = _ := by iring

theorem lin1 {x y e : R} (h : R.Le (x + -y) e) : R.Le (x + -e) y :=
  R.le_trans (R.le_of_eqv (RE.eqv [x, y, e] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun v => by qring))
    (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [y, e] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
      (e2 := .var 0) fun v => by qring)))

theorem lin2 {x y e : R} (h : R.Le (-(x + -y)) e) : R.Le y (x + e) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qring))
    (R.add_le_add (R.le_refl _) h)

theorem p_bounds {K : Nat} {p : Q} (hp : R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ (invSucc (8 * K + 7)))) :
    Q.Le 1 p ∧ Q.Le p 2 := by
  have e7 : Q.Le (invSucc (8 * K + 7)) (invSucc 7) := invSucc_anti (by omega)
  have up : R.Le (R.piHalf + -R.ofQ p) (R.ofQ (invSucc (8 * K + 7))) := R.le_trans (R.le_abs_self' _) hp
  have dn : R.Le (-(R.piHalf + -R.ofQ p)) (R.ofQ (invSucc (8 * K + 7))) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) hp
  constructor
  · refine R.ofQ_le_reflect (R.le_trans (R.ofQ_le (show Q.Le 1 (qpiL + -invSucc 7) by decide)) (R.le_trans (R.le_of_eqv (qofQ_sub _ _))
      (R.le_trans (R.add_le_add Cx.piHalf_ge_cert (R.neg_le_neg (R.ofQ_le e7))) (lin1 up))))
  · exact R.ofQ_le_reflect (R.le_trans (lin2 dn) (R.le_trans (R.add_le_add Cx.piHalf_le_cert (R.ofQ_le e7))
      (R.le_trans (R.le_of_eqv (R.eqv_symm (qofQ_add _ _))) (R.ofQ_le (by decide)))))

/-- **The family sits just below `π/2`**: `2βⱼ ∈ [p − 3η/2, p − η]`, `η = 1/(K+1)`, and `0 < βⱼ ≤ 1`. -/
theorem hfam_par {p : Q} (hp1 : Q.Le 1 p) (hp2 : Q.Le p 2) {n K : Nat} (hK : 79 ≤ K) (j : Int)
    (h1 : -((n + 1 : Nat) : Int) ≤ j - 0) (h2 : j - 0 ≤ ((n + 1 : Nat) : Int)) :
    Q.Le (Q.abs (bJ (hα p K) (hH n K) j)) (mq 1) ∧ Q.Lt 0 (bJ (hα p K) (hH n K) j + bJ (hα p K) (hH n K) j) ∧
      Q.Le (bJ (hα p K) (hH n K) j + bJ (hα p K) (hH n K) j) (p + -invSucc K) ∧
      Q.Le (bJ (hα p K) (hH n K) j + bJ (hα p K) (hH n K) j) (mq 2) ∧
      Q.Le (bJ (hα p K) (hH n K) j + bJ (hα p K) (hH n K) j + invSucc K) p ∧
      Q.Le p (bJ (hα p K) (hH n K) j + bJ (hα p K) (hH n K) j + mq 3 * invSucc 1 * invSucc K) := by
  let t : Q := ofInt j * hH n K + ofInt j * hH n K
  have jb := jh_bound n K h1 h2
  have thi : R.Le (R.ofQ t) (R.ofQ (invSucc 3) * R.ofQ (invSucc K)) :=
    R.le_trans (R.ofQ_le (Q.le_trans (le_abs_self t) jb)) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))
  have tlo : R.Le (-(R.ofQ (invSucc 3) * R.ofQ (invSucc K))) (R.ofQ t) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.neg_respects (ofQ_mulE _ _)) (ofQ_neg_eqv _))) (R.ofQ_le (Q.neg_le_of_abs_le jb))
  have hE0 : R.Le (R.ofQ 0) (R.ofQ (invSucc K)) := R.ofQ_le (invSucc_nonneg K)
  have hE80 : R.Le (R.ofQ (invSucc K)) (R.ofQ (invSucc 79)) := R.ofQ_le (invSucc_anti hK)
  -- `2β = p + d`
  let B2 : Q := bJ (hα p K) (hH n K) j + bJ (hα p K) (hH n K) j
  have eB2 : R.Eqv (R.ofQ B2) (R.ofQ p + (-(R.ofQ (mq 5) * R.ofQ (invSucc 3) * R.ofQ (invSucc K)) + R.ofQ t)) :=
    R.eqv_trans (R.ofQ_eqv (two_bJ p n K j)) (RE.eqv [] (e1 := .const (p + (-(mq 5 * invSucc 3 * invSucc K) + t)))
      (e2 := .add (.const p) (.add (.neg (.mul (.mul (.const (mq 5)) (.const (invSucc 3))) (.const (invSucc K)))) (.const t)))
      fun _ => Q.eqv_refl _)
  -- (e): `2β + η ≤ p`
  have fe : R.Le (R.ofQ (B2 + invSucc K)) (R.ofQ p) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (qofQ_add _ _) (R.add_respects eB2 (R.eqv_refl _)))) ?_
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ p)) (R.add_le_add thi
      (R.le_refl (-(R.ofQ (invSucc 3) * R.ofQ (invSucc K)))))) (R.le_of_eqv ?_))
    · exact RE.eqv [R.ofQ p, R.ofQ (invSucc K), R.ofQ t]
        (e1 := .add (.add (.var 0) (.add (.neg (.mul (.mul (.const (mq 5)) (.const (invSucc 3))) (.var 1))) (.var 2))) (.var 1))
        (e2 := .add (.var 0) (.add (.var 2) (.neg (.mul (.const (invSucc 3)) (.var 1))))) fun v => by simp only [RE.ev]; qeq
    · exact RE.eqv [R.ofQ p, R.ofQ (invSucc K)]
        (e1 := .add (.var 0) (.add (.mul (.const (invSucc 3)) (.var 1)) (.neg (.mul (.const (invSucc 3)) (.var 1)))))
        (e2 := .var 0) fun v => by simp only [RE.ev]; qeq
  -- (f): `p ≤ 2β + 3η/2`
  have ff : R.Le (R.ofQ p) (R.ofQ (B2 + mq 3 * invSucc 1 * invSucc K)) := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans (qofQ_add _ _) (R.add_respects eB2 (RE.eqv []
      (e1 := .const (mq 3 * invSucc 1 * invSucc K)) (e2 := .mul (.mul (.const (mq 3)) (.const (invSucc 1))) (.const (invSucc K)))
      fun _ => Q.eqv_refl _)))))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ p)) (R.add_le_add tlo
      (R.le_refl (R.ofQ (invSucc 3) * R.ofQ (invSucc K))))) (R.le_of_eqv ?_))
    · exact RE.eqv [R.ofQ p, R.ofQ (invSucc K)] (e1 := .var 0)
        (e2 := .add (.var 0) (.add (.neg (.mul (.const (invSucc 3)) (.var 1))) (.mul (.const (invSucc 3)) (.var 1))))
        fun v => by simp only [RE.ev]; qeq
    · exact RE.eqv [R.ofQ p, R.ofQ (invSucc K), R.ofQ t]
        (e1 := .add (.var 0) (.add (.var 2) (.mul (.const (invSucc 3)) (.var 1))))
        (e2 := .add (.add (.var 0) (.add (.neg (.mul (.mul (.const (mq 5)) (.const (invSucc 3))) (.var 1))) (.var 2)))
          (.mul (.mul (.const (mq 3)) (.const (invSucc 1))) (.var 1))) fun v => by simp only [RE.ev]; qeq
  have fe' := R.ofQ_le_reflect fe
  have ff' := R.ofQ_le_reflect ff
  -- (c): `2β ≤ p − η`
  have fc : Q.Le B2 (p + -invSucc K) := R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ B2, R.ofQ (invSucc K)]
    (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qring)) (R.le_trans (R.add_le_add
      (R.le_trans (R.le_of_eqv (R.eqv_symm (qofQ_add _ _))) fe) (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (qofQ_sub _ _)))))
  have fd : Q.Le B2 (mq 2) := Q.le_trans fc (Q.le_trans (q_sub_le (invSucc_nonneg K))
    (Q.le_trans hp2 (by decide)))
  -- (b): `½ ≤ 2β`
  have half : Q.Le (invSucc 1) B2 := by
    refine R.ofQ_le_reflect (R.le_trans ?_ (R.le_trans (R.add_le_add (R.ofQ_le ff') (R.neg_le_neg (R.ofQ_le
      (show Q.Le (mq 3 * invSucc 1 * invSucc K) (mq 3 * invSucc 1 * invSucc 79) from Q.mul_le_mul_left'
        (by decide) (invSucc_anti hK))))) (R.le_of_eqv ?_)))
    · refine R.le_trans (R.ofQ_le (show Q.Le (invSucc 1) (1 + -(mq 3 * invSucc 1 * invSucc 79)) by decide))
        (R.le_trans (R.le_of_eqv (qofQ_sub _ _)) (R.add_le_add (R.ofQ_le hp1) (R.le_refl _)))
    · exact R.eqv_trans (R.add_respects (qofQ_add _ _) (R.eqv_refl _)) (RE.eqv [R.ofQ B2, R.ofQ (mq 3 * invSucc 1 * invSucc K)]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qring)
  have fb : Q.Lt 0 B2 := Q.lt_of_lt_of_le (by decide) half
  -- (a): `|β| ≤ 1`
  have bnn : Q.Le 0 (bJ (hα p K) (hH n K) j) := R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (bJ (hα p K) (hH n K) j)]
    (e1 := .const 0) (e2 := .mul (.const (invSucc 1)) (.add (.const 0) (.const 0))) fun v => by simp only [RE.ev]; decide))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const 0))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide)) (R.le_trans (R.ofQ_le (Q.le_of_lt fb)) (R.le_of_eqv (qofQ_add _ _)))))
      (R.le_of_eqv (RE.eqv [R.ofQ (bJ (hα p K) (hH n K) j)] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0)))
        (e2 := .var 0) fun v => by simp only [RE.ev]; qeq))))
  have ble : Q.Le (bJ (hα p K) (hH n K) j) 1 := R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (bJ (hα p K) (hH n K) j)]
    (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) fun v => by simp only [RE.ev]; qeq))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans (R.le_of_eqv (R.eqv_symm (qofQ_add _ _)))
      (R.ofQ_le fd))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (mq 2))) (e2 := .const 1) fun v => by
        simp only [RE.ev]; decide))))
  exact ⟨Q.le_trans (Q.abs_le_of_bounds ble (Q.le_trans (by decide) bnn)) (by decide), fb, fc, fd, fe', ff'⟩

theorem inv8K (K : Nat) : Q.Eqv (invSucc (8 * K + 7)) (invSucc 7 * invSucc K) := by
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem inv4K (K : Nat) : Q.Eqv (invSucc (4 * K + 3)) (invSucc 3 * invSucc K) := by
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- **The strip**: `y₁ + 4ρ ≤ y₀`, `cos ≥ 1/(8K+8)` on `[−y₀, y₀]`, `0 ≤ y₀ ≤ 2`, `0 ≤ y₁`. -/
theorem strip_par {K : Nat} {p : Q} (hp : R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ (invSucc (8 * K + 7)))) :
    Q.Le ((p + -invSucc K) + mq 4 * rho (8 * K + 7)) ((p + -invSucc (8 * K + 7)) + -invSucc (4 * K + 3)) ∧
      (∀ y : R, R.Le (R.ofQ (-((p + -invSucc (8 * K + 7)) + -invSucc (4 * K + 3)))) y →
        R.Le y (R.ofQ ((p + -invSucc (8 * K + 7)) + -invSucc (4 * K + 3))) → R.Le (R.ofQ (invSucc (8 * K + 7))) (R.cos y)) ∧
      Q.Le 0 ((p + -invSucc (8 * K + 7)) + -invSucc (4 * K + 3)) ∧ Q.Le ((p + -invSucc (8 * K + 7)) + -invSucc (4 * K + 3)) 2 ∧
      Q.Le 0 (p + -invSucc K) := by
  obtain ⟨hp1, hp2⟩ := p_bounds hp
  have dn : R.Le (-(R.piHalf + -R.ofQ p)) (R.ofQ (invSucc (8 * K + 7))) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) hp
  have hE0 : R.Le (R.ofQ 0) (R.ofQ (invSucc K)) := R.ofQ_le (invSucc_nonneg K)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine R.ofQ_le_reflect (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ p)) (R.neg_le_neg
      (R.mul_le_mul_nonneg (R.ofQ_le (show Q.Le (mq 3 * invSucc 7) (invSucc 1) by decide)) hE0))) (R.le_of_eqv ?_)))
    · refine R.eqv_trans (R.ofQ_eqv (Q.add_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _) (inv8K K)))) ?_
      exact RE.eqv [R.ofQ p, R.ofQ (invSucc K)] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.mul (.const (mq 4))
          (.mul (.const (invSucc 7)) (.var 1))))
        (e2 := .add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1)))) fun v => by simp only [RE.ev]; qeq
    · refine R.eqv_trans ?_ (R.ofQ_eqv (Q.eqv_symm (Q.add_respects (Q.add_respects (Q.eqv_refl _) (Q.neg_respects (inv8K K)))
        (Q.neg_respects (inv4K K)))))
      exact RE.eqv [R.ofQ p, R.ofQ (invSucc K)] (e1 := .add (.var 0) (.neg (.mul (.mul (.const (mq 3)) (.const (invSucc 7))) (.var 1))))
        (e2 := .add (.add (.var 0) (.neg (.mul (.const (invSucc 7)) (.var 1)))) (.neg (.mul (.const (invSucc 3)) (.var 1))))
        fun v => by simp only [RE.ev]; qeq
  · intro y a b
    have pl : R.Le (R.ofQ (p + -invSucc (8 * K + 7))) R.piHalf :=
      R.le_trans (R.le_of_eqv (qofQ_sub _ _)) (R.le_trans (R.add_le_add (lin2 dn) (R.le_refl _)) (R.le_of_eqv
        (RE.eqv [R.piHalf, R.ofQ (invSucc (8 * K + 7))] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0)
          fun v => by qring)))
    have c := R.cos_lowP pl (invSucc_nonneg _) (show Q.Le (invSucc (4 * K + 3)) qhalf by
      unfold Q.Le invSucc qhalf; simp only []; push_cast; omega) a b
    exact R.le_trans (R.ofQ_le (Q.le_of_eqv (show Q.Eqv (invSucc (8 * K + 7)) (invSucc (4 * K + 3) * qhalf) by
      unfold Q.Eqv invSucc qhalf; simp only [mul_num, mul_den]; push_cast; iring))) c
  · have e8 : Q.Le (invSucc (8 * K + 7)) (invSucc 7) := invSucc_anti (by omega)
    have e4 : Q.Le (invSucc (4 * K + 3)) (invSucc 3) := invSucc_anti (by omega)
    refine R.ofQ_le_reflect (R.le_trans (R.ofQ_le (show Q.Le 0 ((1 + -invSucc 7) + -invSucc 3) by decide))
      (R.le_trans (R.le_of_eqv (R.eqv_trans (qofQ_sub _ _) (R.add_respects (qofQ_sub _ _) (R.eqv_refl _))))
        (R.le_trans (R.add_le_add (R.add_le_add (R.ofQ_le hp1) (R.neg_le_neg (R.ofQ_le e8))) (R.neg_le_neg (R.ofQ_le e4)))
          (R.le_of_eqv (R.eqv_symm (R.eqv_trans (qofQ_sub _ _) (R.add_respects (qofQ_sub _ _) (R.eqv_refl _))))))))
  · exact Q.le_trans (q_sub_le (invSucc_nonneg _)) (Q.le_trans (q_sub_le (invSucc_nonneg _)) hp2)
  · exact Q.le_trans (show Q.Le 0 (1 + -invSucc K) by
      unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
      (R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (qofQ_sub _ _)) (R.le_trans (R.add_le_add (R.ofQ_le hp1) (R.le_refl _))
        (R.le_of_eqv (R.eqv_symm (qofQ_sub _ _))))))

theorem xi_key (K e : Nat) (he : 1 ≤ e) : Q.Le (mq e * invSucc (2 * e * (K + 1) ^ 2)) (invSucc 1 * (invSucc K * invSucc K)) ∧
    Q.Lt (invSucc (2 * e * (K + 1) ^ 2)) (mq 1) := by
  have hp : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos K)
  have m : 1 ≤ e * (K + 1) ^ 2 := Nat.le_trans he (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos K)))
  constructor
  · unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
    have e1 : (e : Int) * 1 * (2 * (((K : Int) + 1) * ((K : Int) + 1))) = 2 * (e : Int) * ((K : Int) + 1) ^ 2 := by iring
    rw [e1]; omega
  · unfold Q.Lt mq ofInt invSucc; simp only []; push_cast
    have m' := Int.ofNat_le.mpr m; push_cast at m'
    have e3 : 2 * (e : Int) * ((K : Int) + 1) ^ 2 = 2 * ((e : Int) * ((K : Int) + 1) ^ 2) := by iring
    rw [e3]; omega

theorem xi_pos (X : Nat) : Q.Lt 0 (invSucc X) := by
  unfold Q.Lt invSucc; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega

/-- **`ξ = 1/(2E₁(K+1)² + 1)`**: `E₁ξ ≤ ½η²`, `0 < ξ < 1`. -/
theorem xi_par (K : Nat) : Q.Le (mq E1 * invSucc (hXi K)) (invSucc 1 * (invSucc K * invSucc K)) ∧
    Q.Lt 0 (invSucc (hXi K)) ∧ Q.Lt (invSucc (hXi K)) (mq 1) :=
  ⟨(xi_key K E1 (Nat.succ_pos _)).1, xi_pos _, (xi_key K E1 (Nat.succ_pos _)).2⟩

theorem cXi_key (E X K : Nat) (h : E + 1 = 16 * (X + 1) ^ 2 * (K + 1)) : Q.Eqv (cXi E (invSucc X)) (mq (K + 1)) := by
  have h' := congrArg (fun n : Nat => (n : Int)) h; simp only [] at h'; push_cast at h'
  unfold cXi Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  rw [h']; iring

theorem cXi_par (K : Nat) : Q.Eqv (cXi (hEp K - 1) (invSucc (hXi K))) (mq (K + 1)) :=
  cXi_key _ _ _ (by have := hEp_pos K; unfold hEp at this ⊢; omega)

end Cx

end TDLean.Constructive
