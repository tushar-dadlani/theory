/-
  TDLean.Constructive.CxBlPoisson -- **the Poisson bound for the Blaschke-normalised model** (W720, sharp Turing sides,
  part 3).

  For `p = Π_near(u − a) · Π_far(u − b)` and the normalised product `h(u) = Π_near(1 − uā/R₁²) · Π_far(1 − u/b)`
  (`Cx.prodL (Cx.blI iR L ++ Cx.invL k L' _)`, as in `Cx.poly_low4B`), sampled on the Blaschke circle itself:
  * **on `|u| = R₁`, `(R₁²)^{|L|} |C₀|² |h(u)|² ≤ |p(u)|²`**, `C₀ = Π_far(−b)` (`Cx.bl_circle_le`; in fact equality);
  * with `h = Φ e^{g}`, `g = Σ S_K` the truncated logarithm (`Cx.phiL_eq`) and `‖Φ − 1‖ ≤ e`:
    **`Re g(u) ≤ U − Λ + η`** whenever `e^{2Λ}|h(u)|² ≤ e^{2U}` and `(1 − e)² e^{2η} ≥ 1` (`Cx.re_g_sample`);
  * hence, by `Cx.seg_poisson`, **`Σ_j (Re H_j[c] − D)(U_j − Λ + η) ≤ ∫_α^β Re g`** from `|p(R₁ω^j)| ≤ e^{U_j}` and
    `e^{2Λ} ≤ (R₁²)^{|L|}|C₀|²` (`Cx.bl_poisson`). Unlike Borel–Carathéodory (`Cx.borel_low`), nothing is lost on the far
    roots: they enter only through the samples and the constant `C₀`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSegPoisson
import TDLean.Constructive.CxBlaschkeLow
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ns_ge_re2 (z : Cx) : R.Le (z.re * z.re) (normSq z) :=
  R.le_of_eqv_of_le (RE.eqv [z.re * z.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc)
    (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))

theorem rpw_mul2 (x : R) : ∀ n, R.Eqv (R.pw (x * x) n) (R.pw x n * R.pw x n)
  | 0 => RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by simp only [RE.ev]; decide
  | n + 1 => R.eqv_trans (R.mul_respects (rpw_mul2 x n) (R.eqv_refl _)) (RE.eqv [R.pw x n, x]
      (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) fun v => by qringc)

/-- **On the Blaschke circle**: `(R₁²)^{|L|} |C₀|² |h(u)|² ≤ |p(u)|²`. -/
theorem bl_circle_le {p L L' : List Cx} (hp : ∀ x, Eqv (peval p x) (prodLin L x * prodLin L' x))
    {R1 iR : Q} (hR1 : 0 < R1.num) (hiR : Q.Eqv (R1 * R1 * iR) 1) {k : Nat}
    (hk' : ∀ a, a ∈ L' → R.Le (R.ofQ (invSucc k)) (normSq a)) {u : Cx} (hu : R.Eqv (normSq u) (R.ofQ (R1 * R1))) :
    R.Le (R.pw (R.ofQ (R1 * R1)) L.length * (normSq (prodLin L' (ofR (R.ofQ 0))) *
      normSq (prodL (blI iR L ++ invL k L' hk') u))) (normSq (peval p u)) := by
  have hP : R.Eqv (R.pw (R.ofQ (R1 * R1)) L.length) (R.ofQ (TDLean.Constructive.qpw (R1 * R1) L.length)) :=
    pw_ofQc _ _
  have hPp : 0 < (TDLean.Constructive.qpw (R1 * R1) L.length).num := qpw_posN (qmul_pos hR1 hR1) _
  have c1 := blP_circle hu L
  have c2 := blP_prodL hiR u L
  -- `(R₁²)^n |Π_L(u − a)|² = (R₁²)^n (R₁²)^n |Π(1 − uā/R₁²)|²`
  have hL : R.Le (R.pw (R.ofQ (R1 * R1)) L.length * normSq (prodL (blI iR L) u)) (normSq (prodLin L u)) := by
    refine cancel_qmul hPp ?_
    refine R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_symm hP) (R.eqv_refl _)) (R.eqv_trans ?_
      (R.eqv_trans (R.eqv_symm c2) (R.eqv_trans c1 (R.mul_respects hP (R.eqv_refl _))))))
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm (rpw_mul2 (R.ofQ (R1 * R1)) L.length)) (R.eqv_refl _))
    exact RE.eqv [R.pw (R.ofQ (R1 * R1)) L.length, normSq (prodL (blI iR L) u)]
      (e1 := .mul (.var 0) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) fun v => by qringc
  have hF := ns_far_split hk' u
  have hpn : R.Eqv (normSq (peval p u)) (normSq (prodLin L u) * normSq (prodLin L' u)) :=
    R.eqv_trans (normSq_respects (hp u)) (normSq_mul _ _)
  have hB : R.Eqv (normSq (prodL (blI iR L ++ invL k L' hk') u))
      (normSq (prodL (blI iR L) u) * normSq (prodL (invL k L' hk') u)) :=
    R.eqv_trans (normSq_respects (prodL_append u _ _)) (normSq_mul _ _)
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) hB))
    (R.le_of_le_of_eqv ?_ (R.eqv_symm hpn))
  refine R.le_of_eqv_of_le (RE.eqv [R.pw (R.ofQ (R1 * R1)) L.length, normSq (prodLin L' (ofR (R.ofQ 0))),
      normSq (prodL (blI iR L) u), normSq (prodL (invL k L' hk') u)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) fun v => by qringc)
    (R.le_of_le_of_eqv (R.mul_le_mul_nonneg hL (R.mul_nonneg (normSq_nn _) (normSq_nn _))) (R.mul_respects
      (R.eqv_refl _) (R.eqv_symm hF)))

/-- **At a sample**: `Re g(u) ≤ U − Λ + η` from `e^{2Λ}|h(u)|² ≤ e^{2U}`, `h e^{−g} = Φ`, `‖Φ − 1‖ ≤ e ≤ 1` and
  `(1 − e)² e^{2η} ≥ 1`. -/
theorem re_g_sample {K : Nat} {B : List Cx} {u : Cx} {e : Q} (he : Q.Le e 1)
    (hΦ : R.Le (norm (phiL K B u + -ofR (R.ofQ 1))) (R.ofQ e)) {η U Λ : R}
    (hη : R.Le (R.ofQ 1) (R.ofQ ((1 + -e) * (1 + -e)) * R.exp (η + η)))
    (hBh : R.Le (R.exp (Λ + Λ) * normSq (prodL B u)) (R.exp (U + U))) :
    R.Le (gLs K B u).re (U + -Λ + η) := by
  -- `|h|² = |Φ|² e^{2 Re g}`
  have hE : Eqv (exp (-(gLs K B u)) * exp (gLs K B u)) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects (bl_negneg _)) exp_zero)
  have h1 : Eqv (prodL B u) (phiL K B u * exp (gLs K B u)) :=
    eqv_trans (ru_m1 _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hE)) (eqv_trans (bl_inv _ _ _)
      (mul_respects (phiL_eq K B u) (eqv_refl _))))
  have h2 : R.Eqv (normSq (prodL B u)) (normSq (phiL K B u) * R.exp ((gLs K B u).re + (gLs K B u).re)) :=
    R.eqv_trans (normSq_respects h1) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_exp _)))
  -- `|Φ|² ≥ (Re Φ)² ≥ (1 − e)²`
  have hre : R.Le (R.ofQ (1 + -e)) (phiL K B u).re := by
    have a1 := R.le_trans (R.le_trans (R.neg_le_abs _) (abs_re_le _)) hΦ
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (1 + -e)) (e2 := .add (.const 1) (.neg (.const e)))
      fun v => Q.eqv_refl _)
      (R.le_of_le_of_eqv (R.add_le_add (R.le_refl (R.ofQ 1)) (R.neg_le_neg a1)) ?_)
    exact RE.eqv [(phiL K B u).re] (e1 := .add (.const 1) (.neg (.neg (.add (.var 0) (.neg (.const 1))))))
      (e2 := .var 0) fun v => by qringc
  have he0 : Q.Le 0 (1 + -e) := Q.sub_nonneg' he
  have hΦ2 : R.Le (R.ofQ ((1 + -e) * (1 + -e))) (normSq (phiL K B u)) :=
    R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (rmul_le2 hre hre (R.le_trans (R.ofQ_le he0) hre)
      (R.ofQ_le he0)) (ns_ge_re2 _))
  -- `e^{2Λ + 2Re g} ≤ e^{2U + 2η}`
  have hX := R.exp_nonneg ((gLs K B u).re + (gLs K B u).re)
  have hL0 := R.exp_nonneg (Λ + Λ)
  have s1 : R.Le (R.exp (Λ + Λ) * (R.ofQ ((1 + -e) * (1 + -e)) * R.exp ((gLs K B u).re + (gLs K B u).re)))
      (R.exp (U + U)) :=
    R.le_trans (R.mul_le_mul_left' hL0 (R.mul_le_mul_nonneg hΦ2 hX)) (R.le_of_eqv_of_le
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm h2)) hBh)
  have s2 : R.Le (R.exp (Λ + Λ) * R.exp ((gLs K B u).re + (gLs K B u).re)) (R.exp (U + U) * R.exp (η + η)) := by
    refine R.le_trans ?_ (R.mul_le_mul_nonneg s1 (R.exp_nonneg _))
    have hpos := R.mul_nonneg hL0 hX
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (Λ + Λ) * R.exp ((gLs K B u).re + (gLs K B u).re)]
      (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc)) (R.le_trans (R.mul_le_mul_left' hpos hη)
      (R.le_of_eqv ?_))
    exact RE.eqv [R.exp (Λ + Λ), R.exp ((gLs K B u).re + (gLs K B u).re), R.exp (η + η)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.const ((1 + -e) * (1 + -e))) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.mul (.const ((1 + -e) * (1 + -e))) (.var 1))) (.var 2)) fun v => by qringc
  have s3 := R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_add _ _) (R.le_of_le_of_eqv s2 (R.eqv_symm (R.exp_add _ _))))
  -- `2Λ + 2 Re g ≤ 2U + 2η`
  have s4 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.add_le_add s3 (R.le_refl (-(Λ + Λ))))
  refine R.le_of_eqv_of_le (RE.eqv [(gLs K B u).re, Λ] (e1 := .var 0)
    (e2 := .mul (.const (invSucc 1)) (.add (.add (.add (.var 1) (.var 1)) (.add (.var 0) (.var 0)))
      (.neg (.add (.var 1) (.var 1))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)
    (R.le_of_le_of_eqv s4 (RE.eqv [U, η, Λ] (e1 := .mul (.const (invSucc 1)) (.add (.add (.add (.var 0) (.var 0))
      (.add (.var 1) (.var 1))) (.neg (.add (.var 2) (.var 2)))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))

/-- **The Poisson bound for the Blaschke-normalised model**: from `|p(R₁ω^j)|² ≤ e^{2U_j}` and
  `e^{2Λ} ≤ (R₁²)^{|L|}|C₀|²`, `Σ_j (Re H_j[c] − D)(U_j − Λ + η) ≤ ∫_α^β Re g`, `g` the truncated logarithm of `h`. -/
theorem bl_poisson {p L L' : List Cx} (hp : ∀ x, Eqv (peval p x) (prodLin L x * prodLin L' x))
    {R1 iR qi : Q} (hR1 : 0 < R1.num) (hiR : Q.Eqv (R1 * R1 * iR) 1) (hqi : Q.Eqv (R1 * qi) 1) {k : Nat}
    (hk' : ∀ a, a ∈ L' → R.Le (R.ofQ (invSucc k)) (normSq a)) {K m : Nat} (hK : 2 * K < 2 ^ m) {e : Q} (he : Q.Le e 1)
    (hΦ : ∀ j, j < 2 ^ m → R.Le (norm (phiL K (blI iR L ++ invL k L' hk') (ofR (R.ofQ R1) * pow (ωm m) j) +
      -ofR (R.ofQ 1))) (R.ofQ e))
    {η Λ : R} (hη : R.Le (R.ofQ 1) (R.ofQ ((1 + -e) * (1 + -e)) * R.exp (η + η)))
    (hΛ : R.Le (R.exp (Λ + Λ)) (R.pw (R.ofQ (R1 * R1)) L.length * normSq (prodLin L' (ofR (R.ofQ 0)))))
    {U : Nat → R} (hU : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1) * pow (ωm m) j))) (R.exp (U j + U j)))
    {α β : Q} (hab : Q.Le α β) {h : R → R} {M : Nat} {ω : Nat → Nat} (hh : R.UCOn h M ω)
    (ha : Q.Le (Q.abs α) (mq M)) (hb : Q.Le (Q.abs β) (mq M))
    (hag : ∀ t : Q, Q.Le α t → Q.Le t β →
      R.Eqv (h (R.ofQ t)) (gLs K (blI iR L ++ invL k L' hk') (ofR (R.ofQ t))).re)
    {D : R} (hD : ∀ j, j < 2 ^ m → R.Le (swKc K m j (segc qi α β)).re D) :
    R.Le (esum (fun j => ofR (((swKc K m j (segc qi α β)).re + -D) * (U j + -Λ + η))) (2 ^ m)).re
      (R.integral hh ha hb) := by
  refine seg_poisson (a := aB (blI iR L ++ invL k L' hk')) (aB_zero _) hK hqi hab hh ha hb
    (fun t h1 h2 => R.eqv_trans (hag t h1 h2) (gLs_poly K _ _).1) (fun j hj => ?_) hD
  have hu : R.Eqv (normSq (ofR (R.ofQ R1) * pow (ωm m) j)) (R.ofQ (R1 * R1)) := R.eqv_trans (ns_ωpt m _ j) (ofQ_sqR _)
  have hBh : R.Le (R.exp (Λ + Λ) * normSq (prodL (blI iR L ++ invL k L' hk') (ofR (R.ofQ R1) * pow (ωm m) j)))
      (R.exp (U j + U j)) := by
    refine R.le_trans (R.le_of_le_of_eqv (R.mul_le_mul_nonneg hΛ (normSq_nn _)) ?_)
      (R.le_trans (bl_circle_le hp hR1 hiR hk' hu) (hU j hj))
    exact RE.eqv [R.pw (R.ofQ (R1 * R1)) L.length, normSq (prodLin L' (ofR (R.ofQ 0))),
        normSq (prodL (blI iR L ++ invL k L' hk') (ofR (R.ofQ R1) * pow (ωm m) j))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qringc
  exact R.le_of_eqv_of_le (R.eqv_symm (gLs_poly K _ _).1) (re_g_sample he (hΦ j hj) hη hBh)

end Cx

end TDLean.Constructive
