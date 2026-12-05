/-
  TDLean.Constructive.CxEllX -- **C3-5, part 1: the theta squares and the strong duplication law**
  (docs/c3_scoping.md §0, §3, §5 row 5), choice-free and division-free.

  Notation (`CxEllTheta`): `θ_k = θ_k(· | q)`, `q = e^{−π}`, `θ̃_k = θ_k(· | q²)`; `α = θ̃₃(0)`, `β = θ̃₂(0)`,
  `A_y = θ̃₃(2y)`, `B_y = θ̃₂(2y)` (`Cx.elA`, `Cx.elB`, `Cx.ela`, `Cx.elb`).
  * `θ̃₃(x + π) = θ̃₃(x)`, `θ̃₂(x + π) = −θ̃₂(x)` (`Cx.ellTq3_hRR`, `Cx.ellTq2_hRR`);
  * **the four squares** `θ₁(y)² = A_yβ − B_yα`, `θ₃(y)² = A_yα + B_yβ` (`CxEllProd`), and
    `θ₂(y)² = A_yβ + B_yα`, `θ₄(y)² = A_yα − B_yβ` (`Cx.elx_sq2`, `Cx.elx_sq4`);
  * the duplication products `θ₃(2x)θ₃(0) = A_x² + B_x²`, `θ₂(2x)θ₂(0) = 2A_xB_x` (`Cx.elx_d3`, `Cx.elx_d2'`);
  * the constants `θ₃(0)² = α² + β²`, `θ₂(0)² = 2αβ`, `θ₄(0)² = α² − β²`;
  * the generic **`θ₁` duplication, squared** (`Cx.elx_G`):
    `θ₂(0)²θ₃(0)²θ₄(0)²·θ₁(2x)² = 4θ₁(x)²θ₂(x)²θ₃(x)²θ₄(x)²`;
  * with `ε = 1` (`Cx.ell_eps`, `θ₂(0) = θ₄(0)`, i.e. `α² − β² = 2αβ`):
    **`Cx.elx_SQ`** `θ₃⁴ − θ₁⁴ = 2θ₂²θ₄²` and **`Cx.elx_c34`** `θ₃(0)⁴ = 2θ₂(0)²θ₄(0)²`;
  * **the strong duplication law** with `K = θ₃(0)⁶`:
    **`Cx.elx_dupN`** `K·θ₃(2x)² = (θ₃(x)⁴ + θ₁(x)⁴)²`,
    **`Cx.elx_dupD`** `K·θ₁(2x)² = 4θ₃(x)²θ₁(x)²(θ₃(x)⁴ − θ₁(x)⁴)`.
  With `X = (θ₃/θ₁)²(π·)` this is DUP `X(2z)·4X(X²−1) = (X²+1)²` with both sides multiplied out, and with
  **the same factor `K` on numerator and denominator**, so the doubling recursion needs no cancellation
  (`CxEllDup`). No division and no apartness is used; DUP needs only `ε = 1`, not CM.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllSpecial

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## Ring identities (generated, `CE.eqv`) -/

theorem elx_r1 (T b : Cx) :
    Eqv ((T * b) * b) ((b * b) * T) :=
  CE.eqv [T, b]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 1))
    (e2 := .mul (.mul (.var 1) (.var 1)) (.var 0))
    (fun v => by cering) (fun v => by cering)

theorem elx_r2 (T b : Cx) :
    Eqv ((T * (b * cI)) * (b * cI)) ((b * b) * ((-(ofR (R.ofQ 1))) * T)) :=
  CE.eqv [T, b]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) .ci)) (.mul (.var 1) .ci))
    (e2 := .mul (.mul (.var 1) (.var 1)) (.mul (.neg (.const 1)) (.var 0)))
    (fun v => by cering) (fun v => by cering)

theorem elx_m1 (T : Cx) :
    Eqv ((-(ofR (R.ofQ 1))) * T) (-T) :=
  CE.eqv [T]
    (e1 := .mul (.neg (.const 1)) (.var 0))
    (e2 := .neg (.var 0))
    (fun v => by cering) (fun v => by cering)

theorem elx_s2 (A B a b : Cx) :
    Eqv ((A * b) + (-((-B) * a))) ((A * b) + (B * a)) :=
  CE.eqv [A, B, a, b]
    (e1 := .add (.mul (.var 0) (.var 3)) (.neg (.mul (.neg (.var 1)) (.var 2))))
    (e2 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem elx_s4 (A B a b : Cx) :
    Eqv ((A * a) + ((-B) * b)) ((A * a) + (-(B * b))) :=
  CE.eqv [A, B, a, b]
    (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3)))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
    (fun v => by cering) (fun v => by cering)

theorem elx_d2 (A B : Cx) :
    Eqv ((A * B) + (-((-B) * A))) ((A * B) + (B * A)) :=
  CE.eqv [A, B]
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.neg (.var 1)) (.var 0))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))
    (fun v => by cering) (fun v => by cering)

theorem elx_S5a (a b A B : Cx) :
    Eqv (((a * a) + (-(b * b))) * ((A * b) + (-(B * a)))) ((((a * b) + (b * a)) * ((A * a) + (B * b))) + (-(((a * a) + (b * b)) * ((A * b) + (B * a))))) :=
  CE.eqv [a, b, A, B]
    (e1 := .mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) (.add (.mul (.var 2) (.var 1)) (.neg (.mul (.var 3) (.var 0)))))
    (e2 := .add (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.add (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1)))) (.neg (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))))
    (fun v => by cering) (fun v => by cering)

theorem elx_G1 (T2 T3 P Q : Cx) :
    Eqv (((T2 * T2) * (T3 * T3)) * (((T2 * T2) * (P * P)) + (-((T3 * T3) * (Q * Q))))) ((((T2 * T2) * (T2 * T2)) * ((P * T3) * (P * T3))) + (-(((T3 * T3) * (T3 * T3)) * ((Q * T2) * (Q * T2))))) :=
  CE.eqv [T2, T3, P, Q]
    (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2))) (.neg (.mul (.mul (.var 1) (.var 1)) (.mul (.var 3) (.var 3))))))
    (e2 := .add (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.var 2) (.var 1)) (.mul (.var 2) (.var 1)))) (.neg (.mul (.mul (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1))) (.mul (.mul (.var 3) (.var 0)) (.mul (.var 3) (.var 0))))))
    (fun v => by cering) (fun v => by cering)

theorem elx_G2 (a b A B : Cx) :
    Eqv (((((a * b) + (b * a)) * ((a * b) + (b * a))) * (((A * A) + (B * B)) * ((A * A) + (B * B)))) + (-((((a * a) + (b * b)) * ((a * a) + (b * b))) * (((A * B) + (B * A)) * ((A * B) + (B * A)))))) ((ofZ 4) * ((((A * b) + (-(B * a))) * ((A * b) + (B * a))) * (((A * a) + (B * b)) * ((A * a) + (-(B * b)))))) :=
  CE.eqv [a, b, A, B]
    (e1 := .add (.mul (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (.mul (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))) (.neg (.mul (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (.mul (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))))))
    (e2 := .mul (.const (ofInt 4)) (.mul (.mul (.add (.mul (.var 2) (.var 1)) (.neg (.mul (.var 3) (.var 0)))) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))) (.mul (.add (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1))) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))))))
    (fun v => by cering) (fun v => by cering)

theorem elx_SQa (a b A B : Cx) :
    Eqv ((((A * a) + (B * b)) * ((A * a) + (B * b))) + (-(((A * b) + (-(B * a))) * ((A * b) + (-(B * a)))))) (((ofR (R.ofQ 2)) * (((A * b) + (B * a)) * ((A * a) + (-(B * b))))) + ((((a * a) + (-(b * b))) + (-((a * b) + (b * a)))) * (((A * A) + (-(B * B))) + (-((A * B) + (A * B)))))) :=
  CE.eqv [a, b, A, B]
    (e1 := .add (.mul (.add (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1))) (.add (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1)))) (.neg (.mul (.add (.mul (.var 2) (.var 1)) (.neg (.mul (.var 3) (.var 0)))) (.add (.mul (.var 2) (.var 1)) (.neg (.mul (.var 3) (.var 0)))))))
    (e2 := .add (.mul (.const 2) (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))))) (.mul (.add (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) (.neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))))) (.add (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))) (.neg (.add (.mul (.var 2) (.var 3)) (.mul (.var 2) (.var 3)))))))
    (fun v => by cering) (fun v => by cering)

theorem elx_c34a (a b : Cx) :
    Eqv (((a * a) + (b * b)) * ((a * a) + (b * b))) (((ofR (R.ofQ 2)) * (((a * b) + (b * a)) * ((a * a) + (-(b * b))))) + ((((a * a) + (-(b * b))) + (-((a * b) + (b * a)))) * (((a * a) + (-(b * b))) + (-((a * b) + (b * a)))))) :=
  CE.eqv [a, b]
    (e1 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
    (e2 := .add (.mul (.const 2) (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))))) (.mul (.add (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) (.neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))))) (.add (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) (.neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))))))
    (fun v => by cering) (fun v => by cering)

theorem elx_z (P Q : Cx) :
    Eqv (P + ((ofR (R.ofQ 0)) * Q)) P :=
  CE.eqv [P, Q]
    (e1 := .add (.var 0) (.mul (.const 0) (.var 1)))
    (e2 := .var 0)
    (fun v => by cering) (fun v => by cering)

theorem elx_sub0 (P : Cx) :
    Eqv (P + (-P)) (ofR (R.ofQ 0)) :=
  CE.eqv [P]
    (e1 := .add (.var 0) (.neg (.var 0)))
    (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)

theorem elx_N1 (T P : Cx) :
    Eqv ((((T * T) * (T * T)) * (T * T)) * (P * P)) (((T * T) * (P * T)) * ((T * T) * (P * T))) :=
  CE.eqv [T, P]
    (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 0))) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 0))))
    (fun v => by cering) (fun v => by cering)

theorem elx_N2 (a b A B : Cx) :
    Eqv (((a * a) + (b * b)) * ((A * A) + (B * B))) ((((A * a) + (B * b)) * ((A * a) + (B * b))) + (((A * b) + (-(B * a))) * ((A * b) + (-(B * a))))) :=
  CE.eqv [a, b, A, B]
    (e1 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
    (e2 := .add (.mul (.add (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1))) (.add (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1)))) (.mul (.add (.mul (.var 2) (.var 1)) (.neg (.mul (.var 3) (.var 0)))) (.add (.mul (.var 2) (.var 1)) (.neg (.mul (.var 3) (.var 0))))))
    (fun v => by cering) (fun v => by cering)

theorem elx_D1 (T Y : Cx) :
    Eqv ((((T * T) * (T * T)) * (T * T)) * (Y * Y)) (((T * T) * (T * T)) * ((T * T) * (Y * Y))) :=
  CE.eqv [T, Y]
    (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
    (fun v => by cering) (fun v => by cering)

theorem elx_D2 (T2 T3 T4 Y : Cx) :
    Eqv (((ofR (R.ofQ 2)) * ((T2 * T2) * (T4 * T4))) * ((T3 * T3) * Y)) ((ofR (R.ofQ 2)) * (((T2 * T2) * (T3 * T3)) * ((T4 * T4) * Y))) :=
  CE.eqv [T2, T3, T4, Y]
    (e1 := .mul (.mul (.const 2) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2)))) (.mul (.mul (.var 1) (.var 1)) (.var 3)))
    (e2 := .mul (.const 2) (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.mul (.var 2) (.var 2)) (.var 3))))
    (fun v => by cering) (fun v => by cering)

theorem elx_D3 (s1 s2 s3 s4 : Cx) :
    Eqv ((ofR (R.ofQ 2)) * ((ofZ 4) * ((s1 * s2) * (s3 * s4)))) (((ofZ 4) * (s3 * s1)) * ((ofR (R.ofQ 2)) * (s2 * s4))) :=
  CE.eqv [s1, s2, s3, s4]
    (e1 := .mul (.const 2) (.mul (.const (ofInt 4)) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))))
    (e2 := .mul (.mul (.const (ofInt 4)) (.mul (.var 2) (.var 0))) (.mul (.const 2) (.mul (.var 1) (.var 3))))
    (fun v => by cering) (fun v => by cering)

theorem elx_pp (y h : Cx) :
    Eqv ((y + h) + (y + h)) (((y + y) + h) + h) :=
  CE.eqv [y, h]
    (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
    (e2 := .add (.add (.add (.var 0) (.var 0)) (.var 1)) (.var 1))
    (fun v => by cering) (fun v => by cering)

theorem elx_x0 (y : Cx) :
    Eqv ((y + y) + (ofR (R.ofQ 0))) (y + y) :=
  CE.eqv [y]
    (e1 := .add (.add (.var 0) (.var 0)) (.const 0))
    (e2 := .add (.var 0) (.var 0))
    (fun v => by cering) (fun v => by cering)

theorem elx_xm0 (y : Cx) :
    Eqv ((y + y) + (-(ofR (R.ofQ 0)))) (y + y) :=
  CE.eqv [y]
    (e1 := .add (.add (.var 0) (.var 0)) (.neg (.const 0)))
    (e2 := .add (.var 0) (.var 0))
    (fun v => by cering) (fun v => by cering)

theorem elx_ab (y h : Cx) :
    Eqv (((y + y) + h) + ((ofR (R.ofQ 0)) + h)) (((y + y) + h) + h) :=
  CE.eqv [y, h]
    (e1 := .add (.add (.add (.var 0) (.var 0)) (.var 1)) (.add (.const 0) (.var 1)))
    (e2 := .add (.add (.add (.var 0) (.var 0)) (.var 1)) (.var 1))
    (fun v => by cering) (fun v => by cering)

theorem elx_amb (y h : Cx) :
    Eqv (((y + y) + h) + (-((ofR (R.ofQ 0)) + h))) (y + y) :=
  CE.eqv [y, h]
    (e1 := .add (.add (.add (.var 0) (.var 0)) (.var 1)) (.neg (.add (.const 0) (.var 1))))
    (e2 := .add (.var 0) (.var 0))
    (fun v => by cering) (fun v => by cering)


local notation "c0" => ofR (R.ofQ 0)

/-! ## The nome-`q²` thetas under `x ↦ x + π` -/

/-- **`θ̃₃(x + π) = θ̃₃(x)`** (with `π = π/2 + π/2`). -/
theorem ellTq3_hRR (x : Cx) : Eqv (ellTq3 ((x + ellHR) + ellHR)) (ellTq3 x) :=
  bzs_congr _ _ fun n => eqv_trans (ellTm_add 2 _ _ _) (eqv_trans (mul_respects (ellTm_add 2 _ _ _) (ellPh_hR_even n))
    (eqv_trans (mul_respects (mul_respects (eqv_refl _) (ellPh_hR_even n)) (eqv_refl _))
      (eqv_trans (elx_r1 _ _) (eqv_trans (mul_respects (ell_bb n) (eqv_refl _)) (one_mul_eqv _)))))

/-- **`θ̃₂(x + π) = −θ̃₂(x)`**. -/
theorem ellTq2_hRR (x : Cx) : Eqv (ellTq2 ((x + ellHR) + ellHR)) (-ellTq2 x) := by
  have e := ell_map_id (zd_ell2 ell_w2 (norm_le_cxM ((x + ellHR) + ellHR))) (zd_ell2 ell_w2 (norm_le_cxM x))
    (-(ofR (R.ofQ 1))) fun n => eqv_trans (ellTm_add 2 _ _ _)
      (eqv_trans (mul_respects (ellTm_add 2 _ _ _) (ellPh_hR_odd n))
      (eqv_trans (mul_respects (mul_respects (eqv_refl _) (ellPh_hR_odd n)) (eqv_refl _))
        (eqv_trans (elx_r2 _ _) (eqv_trans (mul_respects (ell_bb n) (eqv_refl _)) (one_mul_eqv _)))))
  exact eqv_trans e (elx_m1 _)

/-! ## The four squares -/

/-- `α = θ̃₃(0)`. -/
abbrev ela : Cx := ellTq3 c0
/-- `β = θ̃₂(0)`. -/
abbrev elb : Cx := ellTq2 c0
/-- `A_y = θ̃₃(2y)`. -/
abbrev elA (y : Cx) : Cx := ellTq3 (y + y)
/-- `B_y = θ̃₂(2y)`. -/
abbrev elB (y : Cx) : Cx := ellTq2 (y + y)

/-- **`θ₂(y)² = A_yβ + B_yα`.** -/
theorem elx_sq2 (y : Cx) : Eqv (ellTh2 y * ellTh2 y) (elA y * elb + elB y * ela) := by
  have h0 : Eqv (ellTh2 y * ellTh2 y) (ellTh1 (y + ellHR) * ellTh1 (y + ellHR)) :=
    eqv_symm (mul_respects (ellTh1_hR y) (ellTh1_hR y))
  have hc := elx_pp y ellHR
  refine eqv_trans h0 (eqv_trans (ell_sq1 _) ?_)
  refine eqv_trans (add_respects (mul_respects (eqv_trans (ellTq3_congr hc) (ellTq3_hRR _)) (eqv_refl _))
    (neg_respects (mul_respects (eqv_trans (ellTq2_congr hc) (ellTq2_hRR _)) (eqv_refl _)))) ?_
  exact elx_s2 _ _ _ _

/-- **`θ₄(y)² = A_yα − B_yβ`.** -/
theorem elx_sq4 (y : Cx) : Eqv (ellTh4 y * ellTh4 y) (elA y * ela + -(elB y * elb)) := by
  have h0 : Eqv (ellTh4 y * ellTh4 y) (ellTh3 (y + ellHR) * ellTh3 (y + ellHR)) :=
    eqv_symm (mul_respects (ellTh3_hR y) (ellTh3_hR y))
  have hc := elx_pp y ellHR
  refine eqv_trans h0 (eqv_trans (ell_sq3 _) ?_)
  refine eqv_trans (add_respects (mul_respects (eqv_trans (ellTq3_congr hc) (ellTq3_hRR _)) (eqv_refl _))
    (mul_respects (eqv_trans (ellTq2_congr hc) (ellTq2_hRR _)) (eqv_refl _))) ?_
  exact elx_s4 _ _ _ _

/-- **`θ₃(2x)θ₃(0) = A_x² + B_x²`** (P3 at `(2x, 0)`). -/
theorem elx_d3 (x : Cx) : Eqv (ellTh3 (x + x) * ellTh3 c0) (elA x * elA x + elB x * elB x) :=
  eqv_trans (ell_P3 _ _) (add_respects (mul_respects (ellTq3_congr (elx_x0 x)) (ellTq3_congr (elx_xm0 x)))
    (mul_respects (ellTq2_congr (elx_x0 x)) (ellTq2_congr (elx_xm0 x))))

/-- **`θ₂(2x)θ₂(0) = 2A_xB_x`** (P1 at `(2x + π/2, π/2)`). -/
theorem elx_d2' (x : Cx) : Eqv (ellTh2 (x + x) * ellTh2 c0) (elA x * elB x + elB x * elA x) := by
  have h0 : Eqv (ellTh2 (x + x) * ellTh2 c0) (ellTh1 ((x + x) + ellHR) * ellTh1 (c0 + ellHR)) :=
    eqv_symm (mul_respects (ellTh1_hR _) (ellTh1_hR _))
  refine eqv_trans h0 (eqv_trans (ell_P1 _ _) ?_)
  refine eqv_trans (add_respects (mul_respects (eqv_trans (ellTq3_congr (elx_ab x ellHR)) (ellTq3_hRR _))
      (ellTq2_congr (elx_amb x ellHR)))
    (neg_respects (mul_respects (eqv_trans (ellTq2_congr (elx_ab x ellHR)) (ellTq2_hRR _))
      (ellTq3_congr (elx_amb x ellHR))))) ?_
  exact elx_d2 _ _

/-! ## Theta constants -/

theorem elx_00 : Eqv (c0 + c0) c0 := zero_add' _
theorem elx_A0 : Eqv (elA c0) ela := ellTq3_congr elx_00
theorem elx_B0 : Eqv (elB c0) elb := ellTq2_congr elx_00

/-- `θ₃(0)² = α² + β²`. -/
theorem elx_c3 : Eqv (ellTh3 c0 * ellTh3 c0) (ela * ela + elb * elb) :=
  eqv_trans (ell_sq3 _) (add_respects (mul_respects elx_A0 (eqv_refl _)) (mul_respects elx_B0 (eqv_refl _)))

/-- `θ₂(0)² = 2αβ`. -/
theorem elx_c2 : Eqv (ellTh2 c0 * ellTh2 c0) (ela * elb + elb * ela) :=
  eqv_trans (elx_sq2 _) (add_respects (mul_respects elx_A0 (eqv_refl _)) (mul_respects elx_B0 (eqv_refl _)))

/-- `θ₄(0)² = α² − β²`. -/
theorem elx_c4 : Eqv (ellTh4 c0 * ellTh4 c0) (ela * ela + -(elb * elb)) :=
  eqv_trans (elx_sq4 _) (add_respects (mul_respects elx_A0 (eqv_refl _))
    (neg_respects (mul_respects elx_B0 (eqv_refl _))))

/-! ## Squared `θ₁` duplication (generic nome identity) -/

/-- `θ₄(0)²θ₁(y)² = θ₂(0)²θ₃(y)² − θ₃(0)²θ₂(y)²`. -/
theorem elx_S5 (y : Cx) : Eqv (ellTh4 c0 * ellTh4 c0 * (ellTh1 y * ellTh1 y))
    (ellTh2 c0 * ellTh2 c0 * (ellTh3 y * ellTh3 y) + -(ellTh3 c0 * ellTh3 c0 * (ellTh2 y * ellTh2 y))) :=
  eqv_trans (mul_respects elx_c4 (ell_sq1 y)) (eqv_trans (elx_S5a _ _ _ _) (eqv_symm (add_respects
    (mul_respects elx_c2 (ell_sq3 y)) (neg_respects (mul_respects elx_c3 (elx_sq2 y))))))

/-- **`θ₂(0)²θ₃(0)²θ₄(0)²·θ₁(2x)² = 4θ₁(x)²θ₂(x)²θ₃(x)²θ₄(x)²`.** -/
theorem elx_G (x : Cx) :
    Eqv ((ellTh2 c0 * ellTh2 c0) * (ellTh3 c0 * ellTh3 c0) * ((ellTh4 c0 * ellTh4 c0) * (ellTh1 (x + x) * ellTh1 (x + x))))
      (ofZ 4 * (((ellTh1 x * ellTh1 x) * (ellTh2 x * ellTh2 x)) * ((ellTh3 x * ellTh3 x) * (ellTh4 x * ellTh4 x)))) := by
  refine eqv_trans (mul_respects (eqv_refl _) (elx_S5 (x + x))) (eqv_trans (elx_G1 _ _ _ _) ?_)
  refine eqv_trans (add_respects (mul_respects (mul_respects elx_c2 elx_c2) (mul_respects (elx_d3 x) (elx_d3 x)))
    (neg_respects (mul_respects (mul_respects elx_c3 elx_c3) (mul_respects (elx_d2' x) (elx_d2' x))))) ?_
  refine eqv_trans (elx_G2 _ _ _ _) ?_
  exact eqv_symm (mul_respects (eqv_refl _) (mul_respects (mul_respects (ell_sq1 x) (elx_sq2 x))
    (mul_respects (ell_sq3 x) (elx_sq4 x))))

/-! ## `ε = 1` -/

/-- `ε = 1` in the form `α² − β² = 2αβ` (from `θ₂(0) = θ₄(0)`). -/
theorem elx_eps : Eqv (ela * ela + -(elb * elb)) (ela * elb + elb * ela) :=
  eqv_trans (eqv_symm elx_c4) (eqv_trans (mul_respects (eqv_symm ell_eps) (eqv_symm ell_eps)) elx_c2)

theorem elx_eps0 : Eqv ((ela * ela + -(elb * elb)) + -(ela * elb + elb * ela)) c0 :=
  eqv_trans (add_respects elx_eps (eqv_refl _)) (elx_sub0 _)

/-- **`θ₃(x)⁴ − θ₁(x)⁴ = 2θ₂(x)²θ₄(x)²`** (uses `ε = 1`). -/
theorem elx_SQ (x : Cx) :
    Eqv ((ellTh3 x * ellTh3 x) * (ellTh3 x * ellTh3 x) + -((ellTh1 x * ellTh1 x) * (ellTh1 x * ellTh1 x)))
      (ofR (R.ofQ 2) * ((ellTh2 x * ellTh2 x) * (ellTh4 x * ellTh4 x))) := by
  refine eqv_trans (add_respects (mul_respects (ell_sq3 x) (ell_sq3 x))
    (neg_respects (mul_respects (ell_sq1 x) (ell_sq1 x)))) ?_
  refine eqv_trans (elx_SQa _ _ _ _) ?_
  refine eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects elx_eps0 (eqv_refl _)) (zero_mul_eqv _))) ?_
  refine eqv_trans (eqv_symm (add_zero' _)) ?_
  exact eqv_symm (mul_respects (eqv_refl _) (mul_respects (elx_sq2 x) (elx_sq4 x)))

/-- **`θ₃(0)⁴ = 2θ₂(0)²θ₄(0)²`** (uses `ε = 1`). -/
theorem elx_c34 : Eqv ((ellTh3 c0 * ellTh3 c0) * (ellTh3 c0 * ellTh3 c0))
    (ofR (R.ofQ 2) * ((ellTh2 c0 * ellTh2 c0) * (ellTh4 c0 * ellTh4 c0))) := by
  refine eqv_trans (mul_respects elx_c3 elx_c3) (eqv_trans (elx_c34a _ _) ?_)
  refine eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects elx_eps0 (eqv_refl _)) (zero_mul_eqv _))) ?_
  refine eqv_trans (eqv_symm (add_zero' _)) ?_
  exact eqv_symm (mul_respects (eqv_refl _) (mul_respects elx_c2 elx_c4))

/-! ## The strong duplication law -/

/-- `K = θ₃(0)⁶`. -/
abbrev elK : Cx := ((ellTh3 c0 * ellTh3 c0) * (ellTh3 c0 * ellTh3 c0)) * (ellTh3 c0 * ellTh3 c0)

/-- `θ₃(0)³θ₃(2x) = θ₃(x)⁴ + θ₁(x)⁴`. -/
theorem elx_N0 (x : Cx) : Eqv ((ellTh3 c0 * ellTh3 c0) * (ellTh3 (x + x) * ellTh3 c0))
    ((ellTh3 x * ellTh3 x) * (ellTh3 x * ellTh3 x) + (ellTh1 x * ellTh1 x) * (ellTh1 x * ellTh1 x)) :=
  eqv_trans (mul_respects elx_c3 (elx_d3 x)) (eqv_trans (elx_N2 _ _ _ _) (eqv_symm (add_respects
    (mul_respects (ell_sq3 x) (ell_sq3 x)) (mul_respects (ell_sq1 x) (ell_sq1 x)))))

/-- **DUP, numerator**: `θ₃(0)⁶·θ₃(2x)² = (θ₃(x)⁴ + θ₁(x)⁴)²`. -/
theorem elx_dupN (x : Cx) : Eqv (elK * (ellTh3 (x + x) * ellTh3 (x + x)))
    (((ellTh3 x * ellTh3 x) * (ellTh3 x * ellTh3 x) + (ellTh1 x * ellTh1 x) * (ellTh1 x * ellTh1 x)) *
     ((ellTh3 x * ellTh3 x) * (ellTh3 x * ellTh3 x) + (ellTh1 x * ellTh1 x) * (ellTh1 x * ellTh1 x))) :=
  eqv_trans (elx_N1 _ _) (mul_respects (elx_N0 x) (elx_N0 x))

/-- **DUP, denominator**: `θ₃(0)⁶·θ₁(2x)² = 4θ₃(x)²θ₁(x)²(θ₃(x)⁴ − θ₁(x)⁴)` (uses `ε = 1`). -/
theorem elx_dupD (x : Cx) : Eqv (elK * (ellTh1 (x + x) * ellTh1 (x + x)))
    (ofZ 4 * ((ellTh3 x * ellTh3 x) * (ellTh1 x * ellTh1 x)) *
      ((ellTh3 x * ellTh3 x) * (ellTh3 x * ellTh3 x) + -((ellTh1 x * ellTh1 x) * (ellTh1 x * ellTh1 x)))) := by
  refine eqv_trans (elx_D1 _ _) (eqv_trans (mul_respects elx_c34 (eqv_refl _)) (eqv_trans (elx_D2 _ _ _ _) ?_))
  refine eqv_trans (mul_respects (eqv_refl _) (elx_G x)) (eqv_trans (elx_D3 _ _ _ _) ?_)
  exact mul_respects (eqv_refl _) (eqv_symm (elx_SQ x))

end Cx

end TDLean.Constructive
