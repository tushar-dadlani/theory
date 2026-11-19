/-
  TDLean.Constructive.CxWeilPlaceS9 -- **W1015: `W_∞ + W_2 + W_3` is not positive on `PWL(9/10)`** (move 13; the
  prime 5 is needed).

  * **`Cx.f90`** : `PWL (9/10)`, odd, nine hats of half-width `9/50`, `c = (−10, −2, 3, −2, 0, 2, −3, 2, 10)`;
  * **`Cx.semi23_neg_P910`**: `Re gwSemi(f90, [1, 2, 3]) ≤ −(3/20)·gwInt0(f90)` — the form with the archimedean part
    and the prime powers `2, 3, 4` (all powers of 2 and 3 below `e^{9/5} ≈ 6.05`) is negative at `f90` (value
    `−0.160·π‖f‖²`); **`Cx.semi23_not_pos_910`**. The window also contains `n = 5`; with it the form is positive
    numerically (move-13 plan: W_∞ + W_2 + W_3 fails from `a ≈ 0.815`). So the prime 5 is necessary for positivity on
    `PWL(9/10)`.

  Not progress on RH; RH stays open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilPlaceS

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

abbrev w90a : Q := ⟨9, 10, by decide⟩

/-- The knots of `f90` (slope jumps of `Σ c_i·hat_i`, hats of half-width 9/50 centred on the grid, c = [-10, -2, 3, -2, 0, 2, -3, 2, 10]). -/
def f90K : List (Q × Q) := [(⟨-9, 10, by decide⟩, ⟨-10, 1, by decide⟩), (⟨-18, 25, by decide⟩, ⟨18, 1, by decide⟩), (⟨-27, 50, by decide⟩, ⟨-3, 1, by decide⟩), (⟨-9, 25, by decide⟩, ⟨-10, 1, by decide⟩), (⟨-9, 50, by decide⟩, ⟨7, 1, by decide⟩), (⟨9, 50, by decide⟩, ⟨-7, 1, by decide⟩), (⟨9, 25, by decide⟩, ⟨10, 1, by decide⟩), (⟨27, 50, by decide⟩, ⟨3, 1, by decide⟩), (⟨18, 25, by decide⟩, ⟨-18, 1, by decide⟩), (⟨9, 10, by decide⟩, ⟨10, 1, by decide⟩)]

/-- **`f90` is in the class `PWL w90a`.** -/
def f90 : PWL w90a where
  K := f90K
  s0 := CE.eqv [] (e1 := .add (.const ⟨-10, 1, by decide⟩) (.add (.const ⟨18, 1, by decide⟩) (.add (.const ⟨-3, 1, by decide⟩) (.add (.const ⟨-10, 1, by decide⟩) (.add (.const ⟨7, 1, by decide⟩) (.add (.const ⟨-7, 1, by decide⟩) (.add (.const ⟨10, 1, by decide⟩) (.add (.const ⟨3, 1, by decide⟩) (.add (.const ⟨-18, 1, by decide⟩) (.add (.const ⟨10, 1, by decide⟩) (.const 0))))))))))) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)
  s1 := CE.eqv [] (e1 := .add (.mul (.const ⟨-10, 1, by decide⟩) (.const ⟨-9, 10, by decide⟩)) (.add (.mul (.const ⟨18, 1, by decide⟩) (.const ⟨-18, 25, by decide⟩)) (.add (.mul (.const ⟨-3, 1, by decide⟩) (.const ⟨-27, 50, by decide⟩)) (.add (.mul (.const ⟨-10, 1, by decide⟩) (.const ⟨-9, 25, by decide⟩)) (.add (.mul (.const ⟨7, 1, by decide⟩) (.const ⟨-9, 50, by decide⟩)) (.add (.mul (.const ⟨-7, 1, by decide⟩) (.const ⟨9, 50, by decide⟩)) (.add (.mul (.const ⟨10, 1, by decide⟩) (.const ⟨9, 25, by decide⟩)) (.add (.mul (.const ⟨3, 1, by decide⟩) (.const ⟨27, 50, by decide⟩)) (.add (.mul (.const ⟨-18, 1, by decide⟩) (.const ⟨18, 25, by decide⟩)) (.add (.mul (.const ⟨10, 1, by decide⟩) (.const ⟨9, 10, by decide⟩)) (.const 0))))))))))) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)
  sup := by
    intro p hp
    simp only [f90K, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem f90_pos : SpecPos f90.spec.L := gePos_of _ (by decide +kernel)

theorem f90_B : Q.Le (spAbsq f90.spec.L) (mq 4026) := by decide +kernel

theorem f90_chk : (geOK f90.spec.L && geChOK f90.spec.L) = true := by decide +kernel

theorem f90_sg1 : (mnegOK (lnI2 1) && slGsOK f90.spec.L (lnI2 1)) = true := by decide +kernel
theorem f90_sg2 : (mnegOK (lnI2 2) && slGsOK f90.spec.L (lnI2 2)) = true := by decide +kernel
theorem f90_sg3 : (mnegOK (lnI2 3) && slGsOK f90.spec.L (lnI2 3)) = true := by decide +kernel

/-- `W_∞ + W_2 + W_3` at `f90` in closed form. -/
theorem f90_semi : Eqv (gwSemi f90.spec.adm [1, 2, 3])
    (ofR ((gePolR f90.spec.L + geLogR f90.spec.L + wPsiG f90.spec.L (wGS f90_pos f90_B)) +
      -(R.ofQ 2 * (pT1r f90.spec 1 + (pT1r f90.spec 2 + (pT1r f90.spec 3 + R.ofQ 0)))))) :=
  rq_add (gwInf_gen f90.spec f90_pos f90_B) (iq_rneg (iq_rr (rq_refl _)
    (rq_add (gp_sgn f90.spec 1 (lnat_in ln1c) f90_sg1) (rq_add (gp_sgn f90.spec 2 (lnat_in ln2c) f90_sg2)
      (rq_add (gp_sgn f90.spec 3 (lnat_in ln3c) f90_sg3) (rq_refl _))))))

abbrev f90I : Q × Q :=
  iva (geInfI f90.spec.L 20) (ivNegR (ivMulR (2, 2) (iva (pT1I f90.spec (lnI2 1) (lnI2 1))
    (iva (pT1I f90.spec (lnI2 2) (lnI2 2)) (iva (pT1I f90.spec (lnI2 1) (lnI2 3)) (0, 0))))))

theorem f90_in : InIv ((gePolR f90.spec.L + geLogR f90.spec.L + wPsiG f90.spec.L (wGS f90_pos f90_B)) +
    -(R.ofQ 2 * (pT1r f90.spec 1 + (pT1r f90.spec 2 + (pT1r f90.spec 3 + R.ofQ 0))))) f90I := by
  have hc := f90_chk
  simp only [Bool.and_eq_true] at hc
  exact iva_spec (iva_spec (iva_spec (gePol_in _ hc.2) (geLog_in _)) (gePsi_in _ (wGS_in f90_pos f90_B hc.1 20)))
    (iv_in_negR (ivMulR_spec (const_in _)
      (iva_spec (pT_in f90.spec 1 (vm_in vm1 (lnat_in ln1c)) (lnat_in ln1c) iq1c f90_sg1)
      (iva_spec (pT_in f90.spec 2 (vm_in vm2 (lnat_in ln2c)) (lnat_in ln2c) iq2c f90_sg2)
      (iva_spec (pT_in f90.spec 3 (vm_in vm3 (lnat_in ln1c)) (lnat_in ln3c) iq3c f90_sg3) (const_in 0))))))

theorem f90_hi : Q.Le f90I.2 (-(⟨3, 20, by decide⟩ * (piU * gS0q f90.spec.L))) := by decide +kernel

theorem f90_g0 : Q.Le ⟨1, 4, by decide⟩ (piL * gS0q f90.spec.L) := by decide +kernel

/-- **`W_∞ + W_2 + W_3 ≤ −(3/20)·gwInt0` at `f90`**, and `gwInt0(f90) ≥ 1/4`. -/
theorem semi23_neg_P910 :
    R.Le (gwSemi f90.spec.adm [1, 2, 3]).re (-(R.ofQ ⟨3, 20, by decide⟩ * (gwInt0 f90.spec.adm).re)) ∧
    R.Le (R.ofQ ⟨1, 4, by decide⟩) (gwInt0 f90.spec.adm).re := by
  have hg : Q.Le 0 (gS0q f90.spec.L) := by decide +kernel
  exact ⟨ge_final f90.spec f90_pos f90_semi f90_in (by decide) hg f90_hi, ge_int0_lo f90.spec f90_pos f90_g0 hg⟩

/-- **`W_∞ + W_2 + W_3` is not positive on `PWL(9/10)`**: the prime 5 is needed for positivity there. -/
theorem semi23_not_pos_910 : ∃ f : PWL w90a, (∀ q, q ∈ f.spec.L → Q.Le 0 q.1) ∧
    R.Le (R.ofQ ⟨1, 4, by decide⟩) (gwInt0 f.spec.adm).re ∧
    R.Le (gwSemi f.spec.adm [1, 2, 3]).re (-(R.ofQ ⟨3, 20, by decide⟩ * (gwInt0 f.spec.adm).re)) :=
  ⟨f90, specPos_mem _ f90_pos, semi23_neg_P910.2, semi23_neg_P910.1⟩

end Cx

end TDLean.Constructive
