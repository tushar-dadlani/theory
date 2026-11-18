/-
  TDLean.Constructive.CxSpecHalf -- **W932: the half-translate weight `S_H` is `cos(z/2)·|f̂|²`, and the `k = 3`
  combined weight in closed form** (move 10, family certificates; what the Gram entries of W930 are).

  With `p = e^{iz/2}`, `q = e^{−iz/2}` (`pq = 1`, `e^{±iz} = p², q²`) and `h = f̂² = tfH`:
  * **`Cx.spH_SH_cos`**: `z⁴·H_H(z) = cos(z/2)·z⁴·H₀(z)` (`z⁴H_H = (p + q) − (3/2)(p³ + q³) + ½(p⁵ + q⁵)`,
    `z⁴H₀ = 6 − 4(p² + q²) + (p⁴ + q⁴)`; the difference is `(pq − 1)(2(p + q) − ½(p³ + q³))`), i.e. `S_H` is the
    symmetrised cross weight of `hat` and `hat(· − ½)` (`ĝ = e^{−iz/2}h`, even part `cos(z/2)·h`);
  * divided forms (W931 tools): **`Cx.spH_SH_div`** (`‖z‖ ≥ 1/(k+1)`), **`Cx.spH_SH_eq`**: `H_H(z) = cos(z/2)·h(z)`
    and `Cx.spH_SH_eq0`: `H_H(z) = cos(z/2)·H₀(z)` for every `z`;
  * **`Cx.admF3_eq`** / **`Cx.admF3_closed`**: the `k = 3` weight of W930,
    `(admF3 c₀ c₁ c₂).H(z) = ((c₀² + c₁² + c₂²) + 2(c₀c₁ + c₁c₂) cos(z/2) + 2c₀c₂ cos z)·h(z)` (everywhere, and
    multiplied by `z⁴`); on the real line the bracket is `|c₀ + c₁e^{−iγ/2} + c₂e^{−iγ}|²`, so `admF3 c` is the
    symmetrised weight `|F̂|²` of `F = c₀·hat + c₁·hat(· − ½) + c₂·hat(· − 1)`;
  * **`Cx.adW_admF3`**: the same in the `w` coordinate at every point (in particular at the zeros of `Xi`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecHatDiv
import TDLean.Constructive.CxWeilGram3

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Half-integer exponentials -/

/-- `cos(z/2)`. -/
abbrev cosH (z : Cx) : Cx := cosW (ofR (R.ofQ (invSucc 1)) * z)

theorem shh_3 (z : Cx) : Eqv (exp (spFr (qr 3 1) * z))
    (exp (spFr (invSucc 1) * z) * exp (spFr (invSucc 1) * z) * exp (spFr (invSucc 1) * z)) :=
  eqv_trans (exp_respects (CE.eqv [z] (e1 := .mul (.mul .ci (.const (qr 3 1))) (.var 0))
    (e2 := .add (.add (.mul (.mul .ci (.const (invSucc 1))) (.var 0)) (.mul (.mul .ci (.const (invSucc 1))) (.var 0)))
      (.mul (.mul .ci (.const (invSucc 1))) (.var 0))) (fun v => by cering) (fun v => by cering)))
    (eqv_trans (exp_add _ _) (mul_respects (exp_add _ _) (eqv_refl _)))

theorem shh_m3 (z : Cx) : Eqv (exp (-spFr (qr 3 1) * z))
    (exp (-spFr (invSucc 1) * z) * exp (-spFr (invSucc 1) * z) * exp (-spFr (invSucc 1) * z)) :=
  eqv_trans (exp_respects (CE.eqv [z] (e1 := .mul (.neg (.mul .ci (.const (qr 3 1)))) (.var 0))
    (e2 := .add (.add (.mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0))
      (.mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0))) (.mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0)))
      (fun v => by cering) (fun v => by cering)))
    (eqv_trans (exp_add _ _) (mul_respects (exp_add _ _) (eqv_refl _)))

theorem shh_5 (z : Cx) : Eqv (exp (spFr (qr 5 1) * z))
    (exp (spFr (invSucc 1) * z) * exp (spFr (invSucc 1) * z) * exp (spFr (invSucc 1) * z) *
      exp (spFr (invSucc 1) * z) * exp (spFr (invSucc 1) * z)) :=
  eqv_trans (exp_respects (CE.eqv [z] (e1 := .mul (.mul .ci (.const (qr 5 1))) (.var 0))
    (e2 := .add (.add (.add (.add (.mul (.mul .ci (.const (invSucc 1))) (.var 0))
      (.mul (.mul .ci (.const (invSucc 1))) (.var 0))) (.mul (.mul .ci (.const (invSucc 1))) (.var 0)))
      (.mul (.mul .ci (.const (invSucc 1))) (.var 0))) (.mul (.mul .ci (.const (invSucc 1))) (.var 0)))
      (fun v => by cering) (fun v => by cering)))
    (eqv_trans (exp_add _ _) (mul_respects (eqv_trans (exp_add _ _) (mul_respects (eqv_trans (exp_add _ _)
      (mul_respects (exp_add _ _) (eqv_refl _))) (eqv_refl _))) (eqv_refl _)))

theorem shh_m5 (z : Cx) : Eqv (exp (-spFr (qr 5 1) * z))
    (exp (-spFr (invSucc 1) * z) * exp (-spFr (invSucc 1) * z) * exp (-spFr (invSucc 1) * z) *
      exp (-spFr (invSucc 1) * z) * exp (-spFr (invSucc 1) * z)) :=
  eqv_trans (exp_respects (CE.eqv [z] (e1 := .mul (.neg (.mul .ci (.const (qr 5 1)))) (.var 0))
    (e2 := .add (.add (.add (.add (.mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0))
      (.mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0))) (.mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0)))
      (.mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0))) (.mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0)))
      (fun v => by cering) (fun v => by cering)))
    (eqv_trans (exp_add _ _) (mul_respects (eqv_trans (exp_add _ _) (mul_respects (eqv_trans (exp_add _ _)
      (mul_respects (exp_add _ _) (eqv_refl _))) (eqv_refl _))) (eqv_refl _)))

theorem shh_2 (z : Cx) : Eqv (exp (cI * z)) (exp (spFr (invSucc 1) * z) * exp (spFr (invSucc 1) * z)) :=
  eqv_trans (exp_respects (CE.eqv [z] (e1 := .mul .ci (.var 0))
    (e2 := .add (.mul (.mul .ci (.const (invSucc 1))) (.var 0)) (.mul (.mul .ci (.const (invSucc 1))) (.var 0)))
    (fun v => by cering) (fun v => by cering))) (exp_add _ _)

theorem shh_m2 (z : Cx) : Eqv (exp (-cI * z)) (exp (-spFr (invSucc 1) * z) * exp (-spFr (invSucc 1) * z)) :=
  eqv_trans (exp_respects (CE.eqv [z] (e1 := .mul (.neg .ci) (.var 0))
    (e2 := .add (.mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0)) (.mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0)))
    (fun v => by cering) (fun v => by cering))) (exp_add _ _)

theorem shh_uv (z : Cx) : Eqv (exp (spFr (invSucc 1) * z) * exp (-spFr (invSucc 1) * z)) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_refl _) (exp_respects (CE.eqv [z] (e1 := .mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0))
    (e2 := .neg (.mul (.mul .ci (.const (invSucc 1))) (.var 0))) (fun v => by cering) (fun v => by cering))))
    (exp_mul_exp_neg' _)

theorem cosH_pq (z : Cx) :
    Eqv (cosH z) (ofR (R.ofQ (invSucc 1)) * (exp (spFr (invSucc 1) * z) + exp (-spFr (invSucc 1) * z))) :=
  mul_respects (eqv_refl _) (add_respects
    (exp_respects (CE.eqv [z] (e1 := .mul .ci (.mul (.const (invSucc 1)) (.var 0)))
      (e2 := .mul (.mul .ci (.const (invSucc 1))) (.var 0)) (fun v => by cering) (fun v => by cering)))
    (exp_respects (CE.eqv [z] (e1 := .mul (.neg .ci) (.mul (.const (invSucc 1)) (.var 0)))
      (e2 := .mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0)) (fun v => by cering) (fun v => by cering))))

theorem hatP_resp {u u' v v' : Cx} (hu : Eqv u u') (hv : Eqv v v') : Eqv (hatP u v) (hatP u' v') :=
  add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects hu hv)))
    (add_respects (mul_respects hu hu) (mul_respects hv hv))

/-! ## `S_H` is `cos(z/2)·h` -/

/-- **`S_H` is the symmetrised half-translate weight**: `z⁴·H_H(z) = cos(z/2)·z⁴·H₀(z)`. -/
theorem spH_SH_cos (z : Cx) : Eqv (z * z * z * z * spH SH.L z) (cosH z * (z * z * z * z * spH S0.L z)) := by
  refine eqv_trans (spec_closed SH z) (eqv_symm (eqv_trans (mul_respects (cosH_pq z)
    (eqv_trans (spH_S0_closed z) (hatP_resp (shh_2 z) (shh_m2 z)))) ?_))
  refine eqv_symm ?_
  show Eqv ((spX (invSucc 1) (mq 1) z + (spX (qr 3 1) (-(qr 3 1)) z + (spX (qr 5 1) (invSucc 1) z + ofR (R.ofQ 0)))) +
    -((ofR (R.ofQ (mq 1)) + (ofR (R.ofQ (-(qr 3 1))) + (ofR (R.ofQ (invSucc 1)) + ofR (R.ofQ 0)))) * ofR (R.ofQ (mq 2)))) _
  refine eqv_trans (add_respects (add_respects (spX_resp (eqv_refl _) (eqv_refl _)) (add_respects
    (spX_resp (shh_3 z) (shh_m3 z)) (add_respects (spX_resp (shh_5 z) (shh_m5 z)) (eqv_refl _)))) (eqv_refl _)) ?_
  have huv := shh_uv z
  generalize exp (spFr (invSucc 1) * z) = p at huv ⊢
  generalize exp (-spFr (invSucc 1) * z) = q at huv ⊢
  refine eqv_trans ?_ (uv_kill (ofR (R.ofQ (invSucc 1)) * (p * p * p + q * q * q) + ofR (R.ofQ (-mq 2)) * (p + q)) _ huv)
  exact CE.eqv [p, q]
    (e1 := .add (.add (.mul (.const (mq 1)) (.add (.var 0) (.var 1))) (.add (.mul (.const (-(qr 3 1)))
      (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.var 1))))
      (.add (.mul (.const (invSucc 1))
        (.add (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0))
          (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 1)))) (.const 0))))
      (.neg (.mul (.add (.const (mq 1)) (.add (.const (-(qr 3 1))) (.add (.const (invSucc 1)) (.const 0)))) (.const (mq 2)))))
    (e2 := .add (.mul (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1)))
        (.add (.add (.const (mq 6)) (.mul (.const (-mq 4)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))
          (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1))))))
      (.neg (.mul (.add (.mul (.var 0) (.var 1)) (.neg (.const 1)))
        (.add (.mul (.const (invSucc 1)) (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.var 1))))
          (.mul (.const (-mq 2)) (.add (.var 0) (.var 1)))))))
    (fun v => by cering) (fun v => by cering)

/-! ## Divided forms -/

/-- `cos(z/2)` through the power series of `exp`. -/
abbrev cosHP (z : Cx) : Cx := ofR (R.ofQ (invSucc 1)) * (paE (spFr (invSucc 1)) z + paE (-spFr (invSucc 1)) z)

def cosHPEnt := Ent.mul (Ent.cst (ofR (R.ofQ (invSucc 1))) (spq_bd (invSucc 1)))
  (Ent.add (paEEnt (spFr (invSucc 1)) (spFr_bd _)) (paEEnt (-spFr (invSucc 1)) (R.le_trans (R.le_of_eqv (norm_neg _)) (spFr_bd _))))

theorem cosHP_eqv (z : Cx) : Eqv (cosHP z) (cosH z) :=
  eqv_symm (eqv_trans (cosH_pq z) (mul_respects (eqv_refl _) (add_respects (sh_paE _ _) (sh_paE _ _))))

def cosHHEnt := Ent.mul cosHPEnt tfHEnt

theorem spH_SH_cos4 (z : Cx) : Eqv (z * z * z * z * spH SH.L z) (z * z * z * z * (cosH z * tfH z)) :=
  eqv_trans (spH_SH_cos z) (eqv_trans (mul_respects (eqv_refl _) (spH_S0_tfH z)) (sh_z4_alg _ _ _))

/-- **`H_H = cos(z/2)·h` away from `0`.** -/
theorem spH_SH_div {z : Cx} {k : Nat} (hz : R.Le (R.ofQ (invSucc k)) (norm z)) :
    Eqv (spH SH.L z) (cosH z * tfH z) :=
  cancel_ap (sh_apart4 ⟨k, hz⟩) (spH_SH_cos4 z)

/-- **`H_H = cos(z/2)·h` everywhere.** -/
theorem spH_SH_eq (z : Cx) : Eqv (spH SH.L z) (cosH z * tfH z) :=
  eqv_trans (ent_div4 (G := fun w => cosHP w * tfH w) (spHEnt SH.L) cosHHEnt
    (fun w => eqv_trans (spH_SH_cos4 w) (mul_respects (eqv_refl _) (mul_respects (eqv_symm (cosHP_eqv w)) (eqv_refl _)))) z)
    (mul_respects (cosHP_eqv z) (eqv_refl _))

/-- **The half-translate identity, divided**: `H_H(z) = cos(z/2)·H₀(z)` everywhere. -/
theorem spH_SH_eq0 (z : Cx) : Eqv (spH SH.L z) (cosH z * spH S0.L z) :=
  eqv_trans (spH_SH_eq z) (mul_respects (eqv_refl _) (eqv_symm (spH_S0_eq z)))

/-! ## The `k = 3` weight -/

theorem shH3_alg (a b c ch cw T : Cx) :
    Eqv (ofR (R.ofQ 1) * (a * T + b * (ch * T)) + c * (cw * T)) ((a + b * ch + c * cw) * T) :=
  CE.eqv [a, b, c, ch, cw, T]
    (e1 := .add (.mul (.const 1) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.mul (.var 3) (.var 5)))))
      (.mul (.var 2) (.mul (.var 4) (.var 5))))
    (e2 := .mul (.add (.add (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 2) (.var 4))) (.var 5))
    (fun v => by cering) (fun v => by cering)

/-- **The weight of `F ∗ F̃`, `F = c₀·hat + c₁·hat(· − ½) + c₂·hat(· − 1)`, everywhere**:
  `(admF3 c).H(z) = ((c₀² + c₁² + c₂²) + 2(c₀c₁ + c₁c₂) cos(z/2) + 2c₀c₂ cos z)·h(z)`. -/
theorem admF3_eq (c0 c1 c2 : R) (z : Cx) :
    Eqv ((admF3 c0 c1 c2).H z)
      ((ofR (c0 * c0 + c1 * c1 + c2 * c2) + ofR (R.ofQ 2 * (c0 * c1 + c1 * c2)) * cosH z +
        ofR (R.ofQ 2 * (c0 * c2)) * cosW z) * tfH z) :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) (spH_S0_eq z))
      (mul_respects (eqv_refl _) (spH_SH_eq z)))) (mul_respects (eqv_refl _) (spH_S1_eq z)))
    (shH3_alg _ _ _ _ _ _)

/-- **`admF3_closed`**: `z⁴·(admF3 c).H(z) = ((c₀² + c₁² + c₂²) + 2(c₀c₁ + c₁c₂) cos(z/2) + 2c₀c₂ cos z)·z⁴·h(z)`. -/
theorem admF3_closed (c0 c1 c2 : R) (z : Cx) :
    Eqv (z * z * z * z * (admF3 c0 c1 c2).H z)
      ((ofR (c0 * c0 + c1 * c1 + c2 * c2) + ofR (R.ofQ 2 * (c0 * c1 + c1 * c2)) * cosH z +
        ofR (R.ofQ 2 * (c0 * c2)) * cosW z) * (z * z * z * z * tfH z)) :=
  eqv_trans (mul_respects (eqv_refl _) (admF3_eq c0 c1 c2 z)) (eqv_symm (sh_z4_alg _ _ _))

/-- **The `k = 3` weight in the `w` coordinate, at every point** (in particular at the zeros of `Xi`). -/
theorem adW_admF3 (c0 c1 c2 : R) (w : Cx) :
    Eqv (adW (admF3 c0 c1 c2) w)
      ((ofR (c0 * c0 + c1 * c1 + c2 * c2) + ofR (R.ofQ 2 * (c0 * c1 + c1 * c2)) * cosH (wC * w + wD) +
        ofR (R.ofQ 2 * (c0 * c2)) * cosW (wC * w + wD)) * tfW w) :=
  admF3_eq c0 c1 c2 (wC * w + wD)

end Cx

end TDLean.Constructive
