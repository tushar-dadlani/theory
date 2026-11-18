/-
  TDLean.Constructive.CxSpecHat -- **W927: the spectral weights `S₀`, `S₁` are `|f̂|²` and `cos z·|f̂|²`**
  (move 10, family certificates; what the Gram entries of W921/W926 are).

  With `u = e^{iz}`, `v = e^{−iz}` (`uv = 1`), `f` the unit hat and `h = f̂² = tfH` (W817, `tfS_closed`:
  `z² f̂(z) = 2 − u − v`):
  * **`Cx.spH_S0_tfH`**: `z⁴·H₀(z) = z⁴·h(z)` (both `= 6 − 4(u + v) + (u² + v²)`), i.e. `S₀` is the hat weight;
  * **`Cx.spH_S1_cos`**: `z⁴·H₁(z) = cos z·z⁴·H₀(z)` (`cos z = (u + v)/2`), i.e. `S₁` is the symmetrised cross weight
    of `hat` and `hat(· − 1)` (`ĝ₀₁ = e^{−iz}h`, even part `cos z·h`);
  * **`Cx.admF_closed`**: `z⁴·(admF c₀ c₁).H(z) = ((c₀² + c₁²) + 2c₀c₁ cos z)·z⁴·h(z)`; on the real line
    `(c₀² + c₁²) + 2c₀c₁ cos γ = |c₀ + c₁e^{−iγ}|²`, so `admF c₀ c₁` is the (symmetrised) weight `|F̂|²` of
    `F = c₀·hat + c₁·hat(· − 1)` (equalities of `z⁴·H`; `z⁴` is invertible away from `z = 0`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilGram2M

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Exponentials -/

theorem shx_1 (z : Cx) : Eqv (exp (spFr (mq 1) * z)) (exp (cI * z)) :=
  exp_respects (CE.eqv [z] (e1 := .mul (.mul .ci (.const (mq 1))) (.var 0)) (e2 := .mul .ci (.var 0))
    (fun v => by cering) (fun v => by cering))

theorem shx_m1 (z : Cx) : Eqv (exp (-spFr (mq 1) * z)) (exp (-cI * z)) :=
  exp_respects (CE.eqv [z] (e1 := .mul (.neg (.mul .ci (.const (mq 1)))) (.var 0)) (e2 := .mul (.neg .ci) (.var 0))
    (fun v => by cering) (fun v => by cering))

theorem shx_2 (z : Cx) : Eqv (exp (spFr (mq 2) * z)) (exp (cI * z) * exp (cI * z)) :=
  eqv_trans (exp_respects (CE.eqv [z] (e1 := .mul (.mul .ci (.const (mq 2))) (.var 0))
    (e2 := .add (.mul .ci (.var 0)) (.mul .ci (.var 0))) (fun v => by cering) (fun v => by cering))) (exp_add _ _)

theorem shx_m2 (z : Cx) : Eqv (exp (-spFr (mq 2) * z)) (exp (-cI * z) * exp (-cI * z)) :=
  eqv_trans (exp_respects (CE.eqv [z] (e1 := .mul (.neg (.mul .ci (.const (mq 2)))) (.var 0))
    (e2 := .add (.mul (.neg .ci) (.var 0)) (.mul (.neg .ci) (.var 0))) (fun v => by cering) (fun v => by cering)))
    (exp_add _ _)

theorem shx_3 (z : Cx) : Eqv (exp (spFr (mq 3) * z)) (exp (cI * z) * exp (cI * z) * exp (cI * z)) :=
  eqv_trans (exp_respects (CE.eqv [z] (e1 := .mul (.mul .ci (.const (mq 3))) (.var 0))
    (e2 := .add (.add (.mul .ci (.var 0)) (.mul .ci (.var 0))) (.mul .ci (.var 0))) (fun v => by cering)
    (fun v => by cering))) (eqv_trans (exp_add _ _) (mul_respects (exp_add _ _) (eqv_refl _)))

theorem shx_m3 (z : Cx) : Eqv (exp (-spFr (mq 3) * z)) (exp (-cI * z) * exp (-cI * z) * exp (-cI * z)) :=
  eqv_trans (exp_respects (CE.eqv [z] (e1 := .mul (.neg (.mul .ci (.const (mq 3)))) (.var 0))
    (e2 := .add (.add (.mul (.neg .ci) (.var 0)) (.mul (.neg .ci) (.var 0))) (.mul (.neg .ci) (.var 0)))
    (fun v => by cering) (fun v => by cering))) (eqv_trans (exp_add _ _) (mul_respects (exp_add _ _) (eqv_refl _)))

theorem shx_uv (z : Cx) : Eqv (exp (cI * z) * exp (-cI * z)) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_refl _) (exp_respects (CE.eqv [z] (e1 := .mul (.neg .ci) (.var 0))
    (e2 := .neg (.mul .ci (.var 0))) (fun v => by cering) (fun v => by cering)))) (exp_mul_exp_neg' _)

theorem spX_resp {l c : Q} {z A B : Cx} (hA : Eqv (exp (spFr l * z)) A) (hB : Eqv (exp (-spFr l * z)) B) :
    Eqv (spX l c z) (ofR (R.ofQ c) * (A + B)) :=
  mul_respects (eqv_refl _) (add_respects hA hB)

/-- Using `uv = 1`: `Y − (uv − 1)·X = Y`. -/
theorem uv_kill {u v : Cx} (X Y : Cx) (huv : Eqv (u * v) (ofR (R.ofQ 1))) : Eqv (Y + -((u * v + -ofR (R.ofQ 1)) * X)) Y :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (add_respects huv (eqv_refl _)) (eqv_refl _))))
    (CE.eqv [X, Y] (e1 := .add (.var 1) (.neg (.mul (.add (.const 1) (.neg (.const 1))) (.var 0)))) (e2 := .var 1)
      (fun v => by cering) (fun v => by cering))

/-! ## `S₀` is the hat weight -/

/-- `6 − 4(u + v) + (u² + v²)`. -/
abbrev hatP (u v : Cx) : Cx :=
  ofR (R.ofQ (mq 6)) + ofR (R.ofQ (-mq 4)) * (u + v) + (u * u + v * v)

theorem spH_S0_closed (z : Cx) : Eqv (z * z * z * z * spH S0.L z) (hatP (exp (cI * z)) (exp (-cI * z))) := by
  refine eqv_trans (spec_closed S0 z) ?_
  show Eqv ((spX (mq 1) (-mq 4) z + (spX (mq 2) (mq 1) z + ofR (R.ofQ 0))) +
    -((ofR (R.ofQ (-mq 4)) + (ofR (R.ofQ (mq 1)) + ofR (R.ofQ 0))) * ofR (R.ofQ (mq 2)))) _
  refine eqv_trans (add_respects (add_respects (spX_resp (shx_1 z) (shx_m1 z)) (add_respects
    (spX_resp (shx_2 z) (shx_m2 z)) (eqv_refl _))) (eqv_refl _)) ?_
  generalize exp (cI * z) = u
  generalize exp (-cI * z) = v
  exact CE.eqv [u, v]
    (e1 := .add (.add (.mul (.const (-mq 4)) (.add (.var 0) (.var 1))) (.add (.mul (.const (mq 1))
      (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (.const 0)))
      (.neg (.mul (.add (.const (-mq 4)) (.add (.const (mq 1)) (.const 0))) (.const (mq 2)))))
    (e2 := .add (.add (.const (mq 6)) (.mul (.const (-mq 4)) (.add (.var 0) (.var 1))))
      (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (fun v => by cering) (fun v => by cering)

theorem tfH_closed4 (z : Cx) : Eqv (z * z * z * z * tfH z) (hatP (exp (cI * z)) (exp (-cI * z))) := by
  have h2 : Eqv (z * z * tfS z) (ofR (R.ofQ 2) + -exp (cI * z) + -exp (-cI * z)) := by
    have c := tfS_closed z
    generalize z * z * tfS z = a at c ⊢
    generalize exp (cI * z) = u at c ⊢
    generalize exp (-cI * z) = v at c ⊢
    refine eqv_trans ?_ (add_respects (add_respects c (eqv_refl _)) (eqv_refl _))
    exact CE.eqv [a, u, v] (e1 := .var 0) (e2 := .add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.var 1)))
      (.neg (.var 2))) (fun v => by cering) (fun v => by cering)
  have e1 : Eqv (z * z * z * z * tfH z) ((z * z * tfS z) * (z * z * tfS z)) :=
    CE.eqv [z, tfS z] (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.mul (.var 1) (.var 1)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.mul (.var 0) (.var 0)) (.var 1)))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans e1 (eqv_trans (mul_respects h2 h2) ?_)
  have huv := shx_uv z
  generalize exp (cI * z) = u at huv ⊢
  generalize exp (-cI * z) = v at huv ⊢
  refine eqv_trans ?_ (uv_kill (ofR (R.ofQ (-mq 2))) _ huv)
  exact CE.eqv [u, v] (e1 := .mul (.add (.add (.const 2) (.neg (.var 0))) (.neg (.var 1)))
      (.add (.add (.const 2) (.neg (.var 0))) (.neg (.var 1))))
    (e2 := .add (.add (.add (.const (mq 6)) (.mul (.const (-mq 4)) (.add (.var 0) (.var 1))))
      (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
      (.neg (.mul (.add (.mul (.var 0) (.var 1)) (.neg (.const 1))) (.const (-mq 2))))) (fun v => by cering) (fun v => by cering)

/-- **`S₀` is the hat weight**: `z⁴·H₀(z) = z⁴·h(z)`. -/
theorem spH_S0_tfH (z : Cx) : Eqv (z * z * z * z * spH S0.L z) (z * z * z * z * tfH z) :=
  eqv_trans (spH_S0_closed z) (eqv_symm (tfH_closed4 z))

/-! ## `S₁` is `cos z·h` -/

/-- `cos z = (e^{iz} + e^{−iz})/2`. -/
abbrev cosW (z : Cx) : Cx := ofR (R.ofQ (invSucc 1)) * (exp (cI * z) + exp (-cI * z))

/-- **`S₁` is the symmetrised cross weight**: `z⁴·H₁(z) = cos z·z⁴·H₀(z)`. -/
theorem spH_S1_cos (z : Cx) : Eqv (z * z * z * z * spH S1.L z) (cosW z * (z * z * z * z * spH S0.L z)) := by
  refine eqv_trans (spec_closed S1 z) (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (spH_S0_closed z)) ?_))
  refine eqv_symm ?_
  show Eqv ((spX (mq 1) (qr 7 1) z + (spX (mq 2) (-mq 2) z + (spX (mq 3) (invSucc 1) z + ofR (R.ofQ 0)))) +
    -((ofR (R.ofQ (qr 7 1)) + (ofR (R.ofQ (-mq 2)) + (ofR (R.ofQ (invSucc 1)) + ofR (R.ofQ 0)))) * ofR (R.ofQ (mq 2)))) _
  refine eqv_trans (add_respects (add_respects (spX_resp (shx_1 z) (shx_m1 z)) (add_respects
    (spX_resp (shx_2 z) (shx_m2 z)) (add_respects (spX_resp (shx_3 z) (shx_m3 z)) (eqv_refl _)))) (eqv_refl _)) ?_
  have huv := shx_uv z
  show Eqv _ (ofR (R.ofQ (invSucc 1)) * (exp (cI * z) + exp (-cI * z)) * hatP (exp (cI * z)) (exp (-cI * z)))
  generalize exp (cI * z) = u at huv ⊢
  generalize exp (-cI * z) = v at huv ⊢
  refine eqv_trans ?_ (uv_kill (ofR (R.ofQ (invSucc 1)) * (u + v) + ofR (R.ofQ (-mq 4))) _ huv)
  exact CE.eqv [u, v]
    (e1 := .add (.add (.mul (.const (qr 7 1)) (.add (.var 0) (.var 1))) (.add (.mul (.const (-mq 2))
      (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (.add (.mul (.const (invSucc 1))
        (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.var 1)))) (.const 0))))
      (.neg (.mul (.add (.const (qr 7 1)) (.add (.const (-mq 2)) (.add (.const (invSucc 1)) (.const 0)))) (.const (mq 2)))))
    (e2 := .add (.mul (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1)))
        (.add (.add (.const (mq 6)) (.mul (.const (-mq 4)) (.add (.var 0) (.var 1))))
          (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))
      (.neg (.mul (.add (.mul (.var 0) (.var 1)) (.neg (.const 1)))
        (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))) (.const (-mq 4))))))
    (fun v => by cering) (fun v => by cering)

/-! ## The weight of `F ∗ F̃` -/

/-- **`z⁴·(admF c₀ c₁).H(z) = ((c₀² + c₁²) + 2c₀c₁ cos z)·z⁴·h(z)`.** -/
theorem admF_closed (c0 c1 : R) (z : Cx) :
    Eqv (z * z * z * z * (admF c0 c1).H z)
      ((ofR (c0 * c0 + c1 * c1) + ofR (R.ofQ 2 * (c0 * c1)) * cosW z) * (z * z * z * z * tfH z)) := by
  show Eqv (z * z * z * z * (ofR (c0 * c0 + c1 * c1) * spH S0.L z + ofR (R.ofQ 2 * (c0 * c1)) * spH S1.L z)) _
  have h1 := spH_S1_cos z
  have h0 := spH_S0_tfH z
  generalize ofR (c0 * c0 + c1 * c1) = a
  generalize ofR (R.ofQ 2 * (c0 * c1)) = b
  generalize cosW z = co at h1
  generalize z * z * z * z * tfH z = T at h0
  have e : Eqv (z * z * z * z * (a * spH S0.L z + b * spH S1.L z))
      (a * (z * z * z * z * spH S0.L z) + b * (z * z * z * z * spH S1.L z)) :=
    CE.eqv [z, a, b, spH S0.L z, spH S1.L z]
      (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.add (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 4))))
      (e2 := .add (.mul (.var 1) (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 3)))
        (.mul (.var 2) (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 4))))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans e (eqv_trans (add_respects (mul_respects (eqv_refl _) h0) (mul_respects (eqv_refl _)
    (eqv_trans h1 (mul_respects (eqv_refl _) h0)))) ?_)
  exact CE.eqv [a, b, co, T] (e1 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.add (.var 0) (.mul (.var 1) (.var 2))) (.var 3)) (fun v => by cering) (fun v => by cering)

end Cx

end TDLean.Constructive
