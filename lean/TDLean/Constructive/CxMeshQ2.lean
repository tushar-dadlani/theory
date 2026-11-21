/-
  TDLean.Constructive.CxMeshQ2 -- **W1127: the mesh entry `qM 2` enclosed**
  (move 16, hypothesis H1; mesh 1, the weight `cos(2z)·ĝ(z)`, frequencies 0…4).

  * `Cx.mQ2E`: the prime certificate (`n ≤ 55`; only prime powers carry data), **`Cx.mQ2_ok`** (one kernel check);
  * **`Cx.qM2_in`**: `qM 2 ∈ [mQ2L, mQ2U]` via `Cx.qM_mesh`, `Cx.gWArith_list` (archimedean part by
    `Cx.geInf_in`). Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMeshPrime

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx


/-! ## Dropping the zero frequency (`k = 0`) -/

/-- `meshL 0` without its zero frequency (`c₀` becomes `1`). -/
def mesh2W : Spec where
  L := [(mq 1, -mq 2), (mq 2, mq 3), (mq 3, -mq 2), (mq 4, invSucc 1)]
  m2 := CE.eqv [] (e1 := .add (.mul (.mul (.const (-mq 2)) (.const (mq 1))) (.const (mq 1)))
      (.add (.mul (.mul (.const (mq 3)) (.const (mq 2))) (.const (mq 2)))
      (.add (.mul (.mul (.const (-mq 2)) (.const (mq 3))) (.const (mq 3)))
      (.add (.mul (.mul (.const (invSucc 1)) (.const (mq 4))) (.const (mq 4))) (.const 0)))))
    (e2 := .const 0) (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)

theorem spP_zero_fr (c : Q) (z : Cx) : Eqv (spP (mq 0) c z) (ofR (R.ofQ 0)) := by
  show Eqv (spK (mq 0) c * _) _
  have h : Eqv (spK (mq 0) c) (ofR (R.ofQ 0)) :=
    CE.eqv [] (e1 := .mul (.const c) (.mul (.mul (.mul (.const (mq 0)) (.const (mq 0))) (.const (mq 0))) (.const (mq 0))))
      (e2 := .const 0) (fun v => by cering) (fun v => by cering)
  exact eqv_trans (mul_respects h (eqv_refl _)) (CE.eqv [rsS4 (spFr (mq 0) * z + ofR (R.ofQ 0)) +
    rsS4 (-spFr (mq 0) * z + ofR (R.ofQ 0))] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering))

theorem spH_mesh2 (z : Cx) : Eqv (spH (meshL 0) z) (spH mesh2W.L z) :=
  eqv_trans (add_respects (spP_zero_fr _ z) (eqv_refl _))
    (CE.eqv [spH mesh2W.L z] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))

theorem qM_mesh2 : R.Eqv (qM 2) (gWArith mesh2W.adm).re :=
  R.eqv_trans (qM_mesh 0) (gWArith_congr (meshW 0).adm mesh2W.adm spH_mesh2).1
def mQ2E : List PEnt := [
  .z,
  .z,
  .pp 53 (⟨3970291913552121, 1000000000000000, by decide⟩, ⟨3970291913552122, 1000000000000000, by decide⟩) (⟨3970291913552121, 1000000000000000, by decide⟩, ⟨3970291913552122, 1000000000000000, by decide⟩),
  .z,
  .z,
  .z,
  .pp 7 (⟨1945910149055313, 1000000000000000, by decide⟩, ⟨1945910149055314, 1000000000000000, by decide⟩) (⟨3891820298110626, 1000000000000000, by decide⟩, ⟨3891820298110627, 1000000000000000, by decide⟩),
  .z,
  .pp 47 (⟨3850147601710058, 1000000000000000, by decide⟩, ⟨3850147601710059, 1000000000000000, by decide⟩) (⟨3850147601710058, 1000000000000000, by decide⟩, ⟨3850147601710059, 1000000000000000, by decide⟩),
  .z,
  .z,
  .z,
  .pp 43 (⟨3761200115693562, 1000000000000000, by decide⟩, ⟨3761200115693563, 1000000000000000, by decide⟩) (⟨3761200115693562, 1000000000000000, by decide⟩, ⟨3761200115693563, 1000000000000000, by decide⟩),
  .z,
  .pp 41 (⟨3713572066704307, 1000000000000000, by decide⟩, ⟨3713572066704308, 1000000000000000, by decide⟩) (⟨3713572066704307, 1000000000000000, by decide⟩, ⟨3713572066704308, 1000000000000000, by decide⟩),
  .z,
  .z,
  .z,
  .pp 37 (⟨3610917912644224, 1000000000000000, by decide⟩, ⟨3610917912644225, 1000000000000000, by decide⟩) (⟨3610917912644224, 1000000000000000, by decide⟩, ⟨3610917912644225, 1000000000000000, by decide⟩),
  .z,
  .z,
  .z,
  .z,
  .pp 2 (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩) (⟨3465735902799726, 1000000000000000, by decide⟩, ⟨3465735902799727, 1000000000000000, by decide⟩),
  .pp 31 (⟨3433987204485146, 1000000000000000, by decide⟩, ⟨3433987204485147, 1000000000000000, by decide⟩) (⟨3433987204485146, 1000000000000000, by decide⟩, ⟨3433987204485147, 1000000000000000, by decide⟩),
  .z,
  .pp 29 (⟨3367295829986474, 1000000000000000, by decide⟩, ⟨3367295829986475, 1000000000000000, by decide⟩) (⟨3367295829986474, 1000000000000000, by decide⟩, ⟨3367295829986475, 1000000000000000, by decide⟩),
  .z,
  .pp 3 (⟨1098612288668109, 1000000000000000, by decide⟩, ⟨1098612288668110, 1000000000000000, by decide⟩) (⟨3295836866004329, 1000000000000000, by decide⟩, ⟨3295836866004330, 1000000000000000, by decide⟩),
  .z,
  .pp 5 (⟨1609437912434100, 1000000000000000, by decide⟩, ⟨1609437912434101, 1000000000000000, by decide⟩) (⟨3218875824868200, 1000000000000000, by decide⟩, ⟨3218875824868201, 1000000000000000, by decide⟩),
  .z,
  .pp 23 (⟨3135494215929149, 1000000000000000, by decide⟩, ⟨3135494215929150, 1000000000000000, by decide⟩) (⟨3135494215929149, 1000000000000000, by decide⟩, ⟨3135494215929150, 1000000000000000, by decide⟩),
  .z,
  .z,
  .z,
  .pp 19 (⟨2944438979166440, 1000000000000000, by decide⟩, ⟨2944438979166441, 1000000000000000, by decide⟩) (⟨2944438979166440, 1000000000000000, by decide⟩, ⟨2944438979166441, 1000000000000000, by decide⟩),
  .z,
  .pp 17 (⟨2833213344056216, 1000000000000000, by decide⟩, ⟨2833213344056217, 1000000000000000, by decide⟩) (⟨2833213344056216, 1000000000000000, by decide⟩, ⟨2833213344056217, 1000000000000000, by decide⟩),
  .pp 2 (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩) (⟨2772588722239781, 1000000000000000, by decide⟩, ⟨2772588722239782, 1000000000000000, by decide⟩),
  .z,
  .z,
  .pp 13 (⟨2564949357461536, 1000000000000000, by decide⟩, ⟨2564949357461537, 1000000000000000, by decide⟩) (⟨2564949357461536, 1000000000000000, by decide⟩, ⟨2564949357461537, 1000000000000000, by decide⟩),
  .z,
  .pp 11 (⟨2397895272798370, 1000000000000000, by decide⟩, ⟨2397895272798371, 1000000000000000, by decide⟩) (⟨2397895272798370, 1000000000000000, by decide⟩, ⟨2397895272798371, 1000000000000000, by decide⟩),
  .z,
  .pp 3 (⟨1098612288668109, 1000000000000000, by decide⟩, ⟨1098612288668110, 1000000000000000, by decide⟩) (⟨2197224577336219, 1000000000000000, by decide⟩, ⟨2197224577336220, 1000000000000000, by decide⟩),
  .pp 2 (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩) (⟨2079441541679835, 1000000000000000, by decide⟩, ⟨2079441541679836, 1000000000000000, by decide⟩),
  .pp 7 (⟨1945910149055313, 1000000000000000, by decide⟩, ⟨1945910149055314, 1000000000000000, by decide⟩) (⟨1945910149055313, 1000000000000000, by decide⟩, ⟨1945910149055314, 1000000000000000, by decide⟩),
  .z,
  .pp 5 (⟨1609437912434100, 1000000000000000, by decide⟩, ⟨1609437912434101, 1000000000000000, by decide⟩) (⟨1609437912434100, 1000000000000000, by decide⟩, ⟨1609437912434101, 1000000000000000, by decide⟩),
  .pp 2 (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩) (⟨1386294361119890, 1000000000000000, by decide⟩, ⟨1386294361119891, 1000000000000000, by decide⟩),
  .pp 3 (⟨1098612288668109, 1000000000000000, by decide⟩, ⟨1098612288668110, 1000000000000000, by decide⟩) (⟨1098612288668109, 1000000000000000, by decide⟩, ⟨1098612288668110, 1000000000000000, by decide⟩),
  .pp 2 (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩) (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩),
  .z]

theorem mQ2_ok : prOKr mesh2W mQ2E = true := by decide +kernel

theorem mQ2_pos : SpecPos mesh2W.L := gePos_of _ (by decide +kernel)
theorem mQ2_B : Q.Le (spAbsq mesh2W.L) (mq 100) := by decide +kernel
theorem mQ2_ge : geOK mesh2W.L = true := by decide +kernel
theorem mQ2_ch : geChOK mesh2W.L = true := by decide +kernel
theorem mQ2_kn : knotB mesh2W.L (mq 4) = true := by decide +kernel
theorem mQ2_exp : R.Le (R.exp (R.ofQ (mq 4))) (R.ofQ (mq 55)) :=
  R.le_trans (R.exp_ofQ_le (mq 4) (K := 40) (by decide)) (R.ofQ_le (by decide +kernel))

abbrev mQ2I : Q × Q := iva (geInfI mesh2W.L 0) (ivNegR (ivMulR (2, 2) (prIr mesh2W mQ2E)))

theorem mQ2_arith : InIv (gWArith mesh2W.adm).re mQ2I ∧ R.Eqv (gWArith mesh2W.adm).im (R.ofQ 0) :=
  gWArith_list mesh2W mQ2_pos mQ2_B 0 mQ2_ge mQ2_ch _ _ mQ2_ok mQ2_kn mQ2_exp

abbrev mQ2L : Q := ⟨-715027749688, 1000000000000000, by decide⟩
abbrev mQ2U : Q := ⟨-714987749688, 1000000000000000, by decide⟩

theorem mQ2_lo : Q.Le mQ2L mQ2I.1 := by decide +kernel
theorem mQ2_hi : Q.Le mQ2I.2 mQ2U := by decide +kernel

/-- **`qM 2 ∈ [mQ2L, mQ2U]`** (mpmath: `-0.0007150077496880647`). -/
theorem qM2_in : R.Le (R.ofQ mQ2L) (qM 2) ∧ R.Le (qM 2) (R.ofQ mQ2U) :=
  ⟨R.le_trans (R.ofQ_le mQ2_lo) (R.le_trans mQ2_arith.1.1 (R.le_of_eqv (R.eqv_symm qM_mesh2))),
   R.le_trans (R.le_of_eqv qM_mesh2) (R.le_trans mQ2_arith.1.2 (R.ofQ_le mQ2_hi))⟩

end Cx

end TDLean.Constructive

