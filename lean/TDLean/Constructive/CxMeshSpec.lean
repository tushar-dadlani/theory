/-
  TDLean.Constructive.CxMeshSpec -- **W1125: the mesh entries `qM m`, `m ≥ 2`, as spectral weights**
  (move 16, hypothesis H1; mesh 1).

  For every `k` the weight `cos((k + 2) z)·ĝ(z)` (`ĝ = |f̂|²`, `z⁴ĝ = 6 − 4·2cos z + 2cos 2z`) has the integer
  frequencies `k, …, k + 4`:
  * **`Cx.meshL k`** `= [(k, ½), (k+1, −2), (k+2, 3), (k+3, −2), (k+4, ½)]` (so `c₀ = 0`), **`Cx.meshW k : Spec`**
    (`Σ c_j λ_j² = 0` for symbolic `k`);
  * **`Cx.mesh_cos4`**: `z⁴·H_k(z) = z⁴·cos((k+2) z)·ĝ(z)` (exponentials `e^{i(k+j)z} = e^{ikz}e^{iz}ʲ`, `uv = 1`);
  * **`Cx.spH_mesh_eq`**: `H_k(z) = cos((k+2) z)·ĝ(z)` for every `z` (`Cx.ent_div4`);
  * **`Cx.qM_mesh k : qM (k + 2) = Re gWArith (meshW k).adm`** (`Cx.gWArith_congr`).

  With `qM 0 = gZ0`, `qM 1 = gW1` (W1124) every entry of the Toeplitz sections is the arithmetic side of a spectral
  weight, so the generic evaluators (`Cx.geInf_in`, the prime terms `Cx.pT_in`) enclose it. Nothing here is progress
  on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMeshRH

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The frequency list -/

/-- **The frequencies of `cos((k+2) z)·ĝ(z)`.** -/
def meshL (k : Nat) : List (Q × Q) :=
  [(mq k, invSucc 1), (mq (k + 1), -mq 2), (mq (k + 2), mq 3), (mq (k + 3), -mq 2), (mq (k + 4), invSucc 1)]

theorem mesh_ofR_add (k j : Nat) : Eqv (ofR (R.ofQ (mq (k + j)))) (ofR (R.ofQ (mq k)) + ofR (R.ofQ (mq j))) :=
  ⟨RE.eqv [] (e1 := .const (mq (k + j))) (e2 := .add (.const (mq k)) (.const (mq j))) fun v => by qrc,
   RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide⟩

theorem mesh_m2_alg (K A1 A2 A3 A4 : Cx) (h1 : Eqv A1 (K + ofR (R.ofQ (mq 1)))) (h2 : Eqv A2 (K + ofR (R.ofQ (mq 2))))
    (h3 : Eqv A3 (K + ofR (R.ofQ (mq 3)))) (h4 : Eqv A4 (K + ofR (R.ofQ (mq 4)))) :
    Eqv (ofR (R.ofQ (invSucc 1)) * K * K + (ofR (R.ofQ (-mq 2)) * A1 * A1 + (ofR (R.ofQ (mq 3)) * A2 * A2 +
      (ofR (R.ofQ (-mq 2)) * A3 * A3 + (ofR (R.ofQ (invSucc 1)) * A4 * A4 + ofR (R.ofQ 0)))))) (ofR (R.ofQ 0)) := by
  refine eqv_trans (add_respects (eqv_refl _) (add_respects (mul_respects (mul_respects (eqv_refl _) h1) h1)
    (add_respects (mul_respects (mul_respects (eqv_refl _) h2) h2) (add_respects (mul_respects (mul_respects
      (eqv_refl _) h3) h3) (add_respects (mul_respects (mul_respects (eqv_refl _) h4) h4) (eqv_refl _)))))) ?_
  exact CE.eqv [K]
    (e1 := .add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 0))
      (.add (.mul (.mul (.const (-mq 2)) (.add (.var 0) (.const (mq 1)))) (.add (.var 0) (.const (mq 1))))
      (.add (.mul (.mul (.const (mq 3)) (.add (.var 0) (.const (mq 2)))) (.add (.var 0) (.const (mq 2))))
      (.add (.mul (.mul (.const (-mq 2)) (.add (.var 0) (.const (mq 3)))) (.add (.var 0) (.const (mq 3))))
      (.add (.mul (.mul (.const (invSucc 1)) (.add (.var 0) (.const (mq 4)))) (.add (.var 0) (.const (mq 4))))
        (.const 0))))))
    (e2 := .const 0) (fun v => by ceringR) (fun v => by ceringR)

/-- **The spectral weight of `cos((k+2) z)·ĝ(z)`.** -/
def meshW (k : Nat) : Spec where
  L := meshL k
  m2 := mesh_m2_alg _ _ _ _ _ (mesh_ofR_add k 1) (mesh_ofR_add k 2) (mesh_ofR_add k 3) (mesh_ofR_add k 4)

/-! ## Exponentials -/

theorem mfr_add (k j : Nat) (z : Cx) : Eqv (spFr (mq (k + j)) * z) (spFr (mq k) * z + spFr (mq j) * z) :=
  eqv_trans (mul_respects (mul_respects (eqv_refl cI) (mesh_ofR_add k j)) (eqv_refl z))
    (CE.eqv [z, ofR (R.ofQ (mq k)), ofR (R.ofQ (mq j))] (e1 := .mul (.mul .ci (.add (.var 1) (.var 2))) (.var 0))
      (e2 := .add (.mul (.mul .ci (.var 1)) (.var 0)) (.mul (.mul .ci (.var 2)) (.var 0)))
      (fun v => by ceringR) (fun v => by ceringR))

theorem mfr_addn (k j : Nat) (z : Cx) : Eqv (-spFr (mq (k + j)) * z) (-spFr (mq k) * z + -spFr (mq j) * z) :=
  eqv_trans (mul_respects (neg_respects (mul_respects (eqv_refl cI) (mesh_ofR_add k j))) (eqv_refl z))
    (CE.eqv [z, ofR (R.ofQ (mq k)), ofR (R.ofQ (mq j))] (e1 := .mul (.neg (.mul .ci (.add (.var 1) (.var 2)))) (.var 0))
      (e2 := .add (.mul (.neg (.mul .ci (.var 1))) (.var 0)) (.mul (.neg (.mul .ci (.var 2))) (.var 0)))
      (fun v => by ceringR) (fun v => by ceringR))

theorem mexp (k j : Nat) (z : Cx) :
    Eqv (exp (spFr (mq (k + j)) * z)) (exp (spFr (mq k) * z) * exp (spFr (mq j) * z)) :=
  eqv_trans (exp_respects (mfr_add k j z)) (exp_add _ _)

theorem mexpn (k j : Nat) (z : Cx) :
    Eqv (exp (-spFr (mq (k + j)) * z)) (exp (-spFr (mq k) * z) * exp (-spFr (mq j) * z)) :=
  eqv_trans (exp_respects (mfr_addn k j z)) (exp_add _ _)

theorem shx_4 (z : Cx) : Eqv (exp (spFr (mq 4) * z)) (exp (cI * z) * exp (cI * z) * (exp (cI * z) * exp (cI * z))) :=
  eqv_trans (mexp 2 2 z) (mul_respects (shx_2 z) (shx_2 z))

theorem shx_m4 (z : Cx) :
    Eqv (exp (-spFr (mq 4) * z)) (exp (-cI * z) * exp (-cI * z) * (exp (-cI * z) * exp (-cI * z))) :=
  eqv_trans (mexpn 2 2 z) (mul_respects (shx_m2 z) (shx_m2 z))

/-! ## `z⁴·H_k = z⁴·cos((k+2) z)·ĝ` -/

/-- The quotient of the `uv − 1` multiple. -/
abbrev meshK (X Y u v : Cx) : Cx :=
  ofR (R.ofQ (invSucc 1)) * (X * (u * v + ofR (R.ofQ 1) + ofR (R.ofQ (-mq 4)) * u)) +
    ofR (R.ofQ (invSucc 1)) * (Y * (u * v + ofR (R.ofQ 1) + ofR (R.ofQ (-mq 4)) * v))

theorem mesh_poly (X Y u v : Cx) (huv : Eqv (u * v) (ofR (R.ofQ 1))) :
    Eqv (ofR (R.ofQ (invSucc 1)) * (X + Y) + (ofR (R.ofQ (-mq 2)) * (X * u + Y * v) +
      (ofR (R.ofQ (mq 3)) * (X * (u * u) + Y * (v * v)) + (ofR (R.ofQ (-mq 2)) * (X * (u * u * u) + Y * (v * v * v)) +
      (ofR (R.ofQ (invSucc 1)) * (X * (u * u * (u * u)) + Y * (v * v * (v * v))) + ofR (R.ofQ 0))))) +
      -((ofR (R.ofQ (invSucc 1)) + (ofR (R.ofQ (-mq 2)) + (ofR (R.ofQ (mq 3)) + (ofR (R.ofQ (-mq 2)) +
        (ofR (R.ofQ (invSucc 1)) + ofR (R.ofQ 0)))))) * ofR (R.ofQ (mq 2))))
      (ofR (R.ofQ (invSucc 1)) * (X * (u * u) + Y * (v * v)) * hatP u v) := by
  refine eqv_trans ?_ (uv_kill (meshK X Y u v) _ huv)
  exact CE.eqv [X, Y, u, v]
    (e1 := .add (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1)))
      (.add (.mul (.const (-mq 2)) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
      (.add (.mul (.const (mq 3)) (.add (.mul (.var 0) (.mul (.var 2) (.var 2))) (.mul (.var 1) (.mul (.var 3) (.var 3)))))
      (.add (.mul (.const (-mq 2)) (.add (.mul (.var 0) (.mul (.mul (.var 2) (.var 2)) (.var 2)))
          (.mul (.var 1) (.mul (.mul (.var 3) (.var 3)) (.var 3)))))
      (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.mul (.mul (.var 2) (.var 2)) (.mul (.var 2) (.var 2))))
          (.mul (.var 1) (.mul (.mul (.var 3) (.var 3)) (.mul (.var 3) (.var 3))))))
        (.const 0))))))
      (.neg (.mul (.add (.const (invSucc 1)) (.add (.const (-mq 2)) (.add (.const (mq 3)) (.add (.const (-mq 2))
        (.add (.const (invSucc 1)) (.const 0)))))) (.const (mq 2)))))
    (e2 := .add (.mul (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.mul (.var 2) (.var 2)))
        (.mul (.var 1) (.mul (.var 3) (.var 3)))))
        (.add (.add (.const (mq 6)) (.mul (.const (-mq 4)) (.add (.var 2) (.var 3))))
          (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
      (.neg (.mul (.add (.mul (.var 2) (.var 3)) (.neg (.const 1)))
        (.add (.mul (.const (invSucc 1)) (.mul (.var 0) (.add (.add (.mul (.var 2) (.var 3)) (.const 1))
            (.mul (.const (-mq 4)) (.var 2)))))
          (.mul (.const (invSucc 1)) (.mul (.var 1) (.add (.add (.mul (.var 2) (.var 3)) (.const 1))
            (.mul (.const (-mq 4)) (.var 3)))))))))
    (fun v => by ceringR) (fun v => by ceringR)

theorem mesh_qsCos (k : Nat) (z : Cx) : Eqv (qsCos (R.ofQ (mq (k + 2))) z)
    (ofR (R.ofQ (invSucc 1)) * (exp (spFr (mq k) * z) * (exp (cI * z) * exp (cI * z)) +
      exp (-spFr (mq k) * z) * (exp (-cI * z) * exp (-cI * z)))) :=
  mul_respects (eqv_refl _) (add_respects
    (eqv_trans (eqv_symm (paE_eqv _ z)) (eqv_trans (mexp k 2 z) (mul_respects (eqv_refl _) (shx_2 z))))
    (eqv_trans (eqv_symm (paE_eqv _ z)) (eqv_trans (mexpn k 2 z) (mul_respects (eqv_refl _) (shx_m2 z)))))

/-- **`z⁴·H_k(z) = z⁴·cos((k+2) z)·ĝ(z)`.** -/
theorem mesh_cos4 (k : Nat) (z : Cx) :
    Eqv (z * z * z * z * spH (meshL k) z) (z * z * z * z * (qsCos (R.ofQ (mq (k + 2))) z * spH S0.L z)) := by
  refine eqv_trans ?_ (sh_z4_alg z _ _)
  refine eqv_trans ?_ (mul_respects (eqv_symm (mesh_qsCos k z)) (eqv_symm (spH_S0_closed z)))
  refine eqv_trans (spec_closed (meshW k) z) ?_
  show Eqv ((spX (mq k) (invSucc 1) z + (spX (mq (k + 1)) (-mq 2) z + (spX (mq (k + 2)) (mq 3) z +
    (spX (mq (k + 3)) (-mq 2) z + (spX (mq (k + 4)) (invSucc 1) z + ofR (R.ofQ 0)))))) +
    -((ofR (R.ofQ (invSucc 1)) + (ofR (R.ofQ (-mq 2)) + (ofR (R.ofQ (mq 3)) + (ofR (R.ofQ (-mq 2)) +
      (ofR (R.ofQ (invSucc 1)) + ofR (R.ofQ 0)))))) * ofR (R.ofQ (mq 2)))) _
  refine eqv_trans (add_respects (add_respects (spX_resp (eqv_refl _) (eqv_refl _)) (add_respects
    (spX_resp (eqv_trans (mexp k 1 z) (mul_respects (eqv_refl _) (shx_1 z)))
      (eqv_trans (mexpn k 1 z) (mul_respects (eqv_refl _) (shx_m1 z)))) (add_respects
    (spX_resp (eqv_trans (mexp k 2 z) (mul_respects (eqv_refl _) (shx_2 z)))
      (eqv_trans (mexpn k 2 z) (mul_respects (eqv_refl _) (shx_m2 z)))) (add_respects
    (spX_resp (eqv_trans (mexp k 3 z) (mul_respects (eqv_refl _) (shx_3 z)))
      (eqv_trans (mexpn k 3 z) (mul_respects (eqv_refl _) (shx_m3 z)))) (add_respects
    (spX_resp (eqv_trans (mexp k 4 z) (mul_respects (eqv_refl _) (shx_4 z)))
      (eqv_trans (mexpn k 4 z) (mul_respects (eqv_refl _) (shx_m4 z)))) (eqv_refl _)))))) (eqv_refl _)) ?_
  have huv := shx_uv z
  show Eqv _ (ofR (R.ofQ (invSucc 1)) * (exp (spFr (mq k) * z) * (exp (cI * z) * exp (cI * z)) +
      exp (-spFr (mq k) * z) * (exp (-cI * z) * exp (-cI * z))) * hatP (exp (cI * z)) (exp (-cI * z)))
  generalize exp (spFr (mq k) * z) = X
  generalize exp (-spFr (mq k) * z) = Y
  generalize exp (cI * z) = u at huv ⊢
  generalize exp (-cI * z) = v at huv ⊢
  exact mesh_poly X Y u v huv

/-- **`H_k = cos((k+2) z)·ĝ` everywhere.** -/
theorem spH_mesh_eq (k : Nat) (z : Cx) : Eqv (spH (meshL k) z) (qsCos (R.ofQ (mq (k + 2))) z * spH S0.L z) :=
  ent_div4 (G := (qAdm (R.ofQ (mq (k + 2)))).H) (spHEnt (meshL k)) (qAdm (R.ofQ (mq (k + 2)))).ent (mesh_cos4 k) z

/-- **`qM (k + 2)` is the arithmetic side of the spectral weight `meshW k`.** -/
theorem qM_mesh (k : Nat) : R.Eqv (qM (k + 2)) (gWArith (meshW k).adm).re :=
  (gWArith_congr (qAdm (R.ofQ (mq (k + 2)))) (meshW k).adm (fun z => eqv_symm (spH_mesh_eq k z))).1

end Cx

end TDLean.Constructive
