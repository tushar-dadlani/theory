import TDLean.Millennium.BSDRVZB2

/-!
# Route T, M1 (J3), part 3: the whole-line class integral at the self-dual scale, choice-free

At the scale of `T1aTarget`, `ℓ = log Q + ½ (log 3 − log 32)`, the shift is `κ = log(2√3 Q)` (**`jκ_T`**,
`e^κ = 2√3 Q`), so `e^κ jV = e^κ (1/2Q)(V⁺ + V⁻) = √3 (V⁺ + V⁻)`:

* **`jl_class_T`**: for `a < Q`, `0 < b < Q`,
  `JlinePE sc (clsT Q a b) _ (clsLeft sc (scDual sc Q (ell_le_2Q hℓ)) hQ a b _) = √3 (V⁺ + V⁻)`,
  the left-hand side being exactly the one in the hypothesis `hJ` of `t1aAgg_of_linesT`
  (`V^± = rsVal (jP Q) jα0 (jφ_bd Q a b ±)`).

So `hJ` for the non-real classes reduces to `π (V⁺ + V⁻) = Re 𝓔(z_{ab})` (`jl_hJ_of`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

theorem jl_l3 : R.Eqv (R.lnat 3) (R.lnat 1 + R.lnat 1) := R.eqv_symm (lnat_add 1 1)

theorem jl_l31 : R.Eqv (R.lnat 31) (R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1) := by
  have h7 : R.Eqv (R.lnat 7) (R.lnat 1 + R.lnat 1 + R.lnat 1) :=
    R.eqv_trans (R.eqv_symm (lnat_add 3 1)) (R.add_respects jl_l3 (R.eqv_refl _))
  have h15 : R.Eqv (R.lnat 15) (R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1) :=
    R.eqv_trans (R.eqv_symm (lnat_add 7 1)) (R.add_respects h7 (R.eqv_refl _))
  exact R.eqv_trans (R.eqv_symm (lnat_add 15 1)) (R.add_respects h15 (R.eqv_refl _))

/-- **The shift at the self-dual scale**: `κ = log Q + ½ log 3 + log 2`. -/
theorem jκ_T {sc : ScaleE} {Q : ℕ} (hℓ : R.Eqv sc.ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * (R.lnat 2 + -R.lnat 31))) :
    R.Eqv (jκ sc) (R.lnat (Q - 1) + (R.ofQ (invSucc 1) * R.lnat 2 + R.lnat 1)) := by
  have e1 : R.Eqv (jκ sc) ((R.lnat (Q - 1) + R.ofQ (invSucc 1) * (R.lnat 2 +
      -(R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1))) + (R.lnat 1 + R.lnat 1) + jκd) :=
    R.add_respects (R.add_respects (R.eqv_trans hℓ (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.add_respects (R.eqv_refl _) (R.neg_respects jl_l31))))) jl_l3) (R.eqv_refl _)
  refine R.eqv_trans e1 ?_
  exact RE.eqv [R.lnat (Q - 1), R.lnat 1, R.lnat 2]
    (e1 := .add (.add (.add (.var 0) (.mul (.const (invSucc 1)) (.add (.var 2)
      (.neg (.add (.add (.add (.add (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 1)))))) (.add (.var 1) (.var 1)))
      (.add (.mul (.const (mq 5 * invSucc 1)) (.var 1)) (.neg (.var 1))))
    (e2 := .add (.var 0) (.add (.mul (.const (invSucc 1)) (.var 2)) (.var 1))) fun v => by qrv

theorem jl_q1 {n : ℕ} (hn : 0 < n) : Q.Eqv (mq (n - 1 + 1) * mq 2 * invSucc (n * 2 * 1 - 1)) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : m + 1 - 1 + 1 = m + 1 := by omega
  have h2 : (m + 1) * 2 * 1 - 1 = 2 * m + 1 := by omega
  rw [h1, h2]
  unfold Q.Eqv mq ofInt invSucc
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast
  ring

/-- **`e^κ / (2Q) = √3`** at the self-dual scale. -/
theorem jκ_exp {sc : ScaleE} {Q : ℕ} (hQ : 0 < Q)
    (hℓ : R.Eqv sc.ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * (R.lnat 2 + -R.lnat 31))) :
    R.Eqv (R.exp (jκ sc) * R.ofQ (invSucc (jP Q))) s3 := by
  have e1 : R.Eqv (R.exp (jκ sc)) (R.ofQ (mq (Q - 1 + 1)) * (sq3 * R.ofQ (mq (1 + 1)))) :=
    R.eqv_trans (R.exp_respects (jκ_T hℓ)) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_lnat _)
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_lnat 1)))))
  refine R.eqv_trans (R.mul_respects e1 (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [sq3] (e1 := .mul (.mul (.const (mq (Q - 1 + 1))) (.mul (.var 0) (.const (mq (1 + 1)))))
      (.const (invSucc (jP Q)))) (e2 := .mul (.var 0) (.const (mq (Q - 1 + 1) * mq 2 * invSucc (Q * 2 * 1 - 1))))
      fun v => by qrv) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (jl_q1 hQ))) ?_
  exact R.eqv_trans (RE.eqv [sq3] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrv) (R.eqv_symm s3_sq3)

theorem jl_alg_T (e c s : R) (W : Cx) (h : R.Eqv (e * c) s) : Eqv (ofR e * (ofR c * W)) (ofR s * W) :=
  eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' h)) (eqv_refl _))

/-- **The whole-line class integral at the self-dual scale** (non-real classes): `∫_ℝ eᵘ Ψ_{c_g}(u) du = √3 (V⁺ + V⁻)`,
with the left package of `t1aAgg_of_linesT`. -/
theorem jl_class_T (sc : ScaleE) {Q : ℕ} (hQ : 0 < Q)
    (hℓ : R.Eqv sc.ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * (R.lnat 2 + -R.lnat 31))) {a b : ℕ}
    (ha : a < Q) (hb0 : 0 < b) (hbQ : b < Q) :
    Eqv (JlinePE sc (clsT Q a b) (clsT_bd hQ a b) (clsLeft sc (scDual sc Q (ell_le_2Q hℓ)) hQ a b (R.eqv_refl _)))
      (ofR s3 * (rsVal (jP Q) jα0 (jφ_bd Q a b true) + rsVal (jP Q) jα0 (jφ_bd Q a b false))) :=
  eqv_trans (jl_class sc hQ ha hb0 hbQ _) (jl_alg_T _ _ _ _ (jκ_exp hQ hℓ))

/-- **`hJ` for a non-real class** from `π (V⁺ + V⁻) = Re E`. -/
theorem jl_hJ_of (sc : ScaleE) {Q : ℕ} (hQ : 0 < Q)
    (hℓ : R.Eqv sc.ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * (R.lnat 2 + -R.lnat 31))) {a b : ℕ}
    (ha : a < Q) (hb0 : 0 < b) (hbQ : b < Q) (E : Cx)
    (hV : Eqv (piC * (rsVal (jP Q) jα0 (jφ_bd Q a b true) + rsVal (jP Q) jα0 (jφ_bd Q a b false))) (ofR E.re)) :
    Eqv (piC * JlinePE sc (clsT Q a b) (clsT_bd hQ a b) (clsLeft sc (scDual sc Q (ell_le_2Q hℓ)) hQ a b (R.eqv_refl _)))
      (ofR s3 * ofR E.re) := by
  refine eqv_trans (mul_respects (eqv_refl _) (jl_class_T sc hQ hℓ ha hb0 hbQ)) ?_
  refine eqv_trans (CE.eqv [piC, ofR s3, rsVal (jP Q) jα0 (jφ_bd Q a b true) + rsVal (jP Q) jα0 (jφ_bd Q a b false)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun _ => by cering) (fun _ => by cering)) ?_
  exact mul_respects (eqv_refl _) hV

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_l3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_l3

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_l31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_l31

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jκ_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jκ_T

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_q1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_q1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jκ_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jκ_exp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_alg_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_alg_T

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_class_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_class_T

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jl_hJ_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jl_hJ_of
