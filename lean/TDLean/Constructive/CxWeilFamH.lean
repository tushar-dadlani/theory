/-
  TDLean.Constructive.CxWeilFamH -- **W929: the arithmetic side of the half-translate weight `cos(z/2)·h(z)`, enclosed**
  (move 10, family certificates; the `k = 3` rung `t = 0, ½, 1`).

  For the spectral weight `S_H` (W928; the symmetrised Gram entry of `hat` and `hat(x − ½)`):
  * prime terms for `m ≤ 11` (`Cx.gpH_all`, `Cx.prH_in`; knots `½, 3/2, 5/2`), `= 0` for `m ≥ 12` (`Cx.gpH_big`, from
    `e^{5/2} ≤ 13`), **`Cx.gwLam_SH`**;
  * `Cx.poleH_in` (exponentials at `±1/4, ±3/4, ±5/4`; `c₀ = 0`), `Cx.logH_in` (`−log π·23π/48`), `Cx.psiH_in`;
  * **`Cx.gWArith_SH : gWArith SH.adm ≈ ofR WHr`** (real), **`Cx.WFamH_in`**: `Re gWArith SH.adm ∈ [wHL, wHU]`,
    `Im = 0`. mpmath (Lean units): `W(½) = 2.837288798777185·10⁻⁴`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecPsiH

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Cx

/-! ## The prime terms -/

theorem ptH0_in : InIv (pT1r SH 0) (0, 0) := pT_zero SH 0 vm0

theorem gpH0 : Eqv (gwPrimeT SH.adm 0) (ofR (pT1r SH 0)) := gpS_zero SH 0 vm0

theorem sgH1c : (mnegOK (lnI2 1) && slGsOK SH.L (lnI2 1)) = true := by decide +kernel

theorem ptH1_in : InIv (pT1r SH 1) (pT1I SH (lnI2 1) (lnI2 1)) :=
  pT_in SH 1 (vm_in vm1 (lnat_in ln1c)) (lnat_in ln1c) iq1c sgH1c

theorem gpH1 : Eqv (gwPrimeT SH.adm 1) (ofR (pT1r SH 1)) := gp_sgn SH 1 (lnat_in ln1c) sgH1c

theorem sgH2c : (mnegOK (lnI2 2) && slGsOK SH.L (lnI2 2)) = true := by decide +kernel

theorem ptH2_in : InIv (pT1r SH 2) (pT1I SH (lnI2 2) (lnI2 2)) :=
  pT_in SH 2 (vm_in vm2 (lnat_in ln2c)) (lnat_in ln2c) iq2c sgH2c

theorem gpH2 : Eqv (gwPrimeT SH.adm 2) (ofR (pT1r SH 2)) := gp_sgn SH 2 (lnat_in ln2c) sgH2c

theorem sgH3c : (mnegOK (lnI2 3) && slGsOK SH.L (lnI2 3)) = true := by decide +kernel

theorem ptH3_in : InIv (pT1r SH 3) (pT1I SH (lnI2 1) (lnI2 3)) :=
  pT_in SH 3 (vm_in vm3 (lnat_in ln1c)) (lnat_in ln3c) iq3c sgH3c

theorem gpH3 : Eqv (gwPrimeT SH.adm 3) (ofR (pT1r SH 3)) := gp_sgn SH 3 (lnat_in ln3c) sgH3c

theorem sgH4c : (mnegOK (lnI2 4) && slGsOK SH.L (lnI2 4)) = true := by decide +kernel

theorem ptH4_in : InIv (pT1r SH 4) (pT1I SH (lnI2 4) (lnI2 4)) :=
  pT_in SH 4 (vm_in vm4 (lnat_in ln4c)) (lnat_in ln4c) iq4c sgH4c

theorem gpH4 : Eqv (gwPrimeT SH.adm 4) (ofR (pT1r SH 4)) := gp_sgn SH 4 (lnat_in ln4c) sgH4c

theorem ptH5_in : InIv (pT1r SH 5) (0, 0) := pT_zero SH 5 vm5

theorem gpH5 : Eqv (gwPrimeT SH.adm 5) (ofR (pT1r SH 5)) := gpS_zero SH 5 vm5

theorem sgH6c : (mnegOK (lnI2 6) && slGsOK SH.L (lnI2 6)) = true := by decide +kernel

theorem ptH6_in : InIv (pT1r SH 6) (pT1I SH (lnI2 6) (lnI2 6)) :=
  pT_in SH 6 (vm_in vm6 (lnat_in ln6c)) (lnat_in ln6c) iq6c sgH6c

theorem gpH6 : Eqv (gwPrimeT SH.adm 6) (ofR (pT1r SH 6)) := gp_sgn SH 6 (lnat_in ln6c) sgH6c

theorem sgH7c : (mnegOK (lnI2 7) && slGsOK SH.L (lnI2 7)) = true := by decide +kernel

theorem ptH7_in : InIv (pT1r SH 7) (pT1I SH (lnI2 1) (lnI2 7)) :=
  pT_in SH 7 (vm_in vm7 (lnat_in ln1c)) (lnat_in ln7c) iq7c sgH7c

theorem gpH7 : Eqv (gwPrimeT SH.adm 7) (ofR (pT1r SH 7)) := gp_sgn SH 7 (lnat_in ln7c) sgH7c

theorem sgH8c : (mnegOK (lnI2 8) && slGsOK SH.L (lnI2 8)) = true := by decide +kernel

theorem ptH8_in : InIv (pT1r SH 8) (pT1I SH (lnI2 2) (lnI2 8)) :=
  pT_in SH 8 (vm_in vm8 (lnat_in ln2c)) (lnat_in ln8c) iq8c sgH8c

theorem gpH8 : Eqv (gwPrimeT SH.adm 8) (ofR (pT1r SH 8)) := gp_sgn SH 8 (lnat_in ln8c) sgH8c

theorem ptH9_in : InIv (pT1r SH 9) (0, 0) := pT_zero SH 9 vm9

theorem gpH9 : Eqv (gwPrimeT SH.adm 9) (ofR (pT1r SH 9)) := gpS_zero SH 9 vm9

theorem sgH10c : (mnegOK (lnI2 10) && slGsOK SH.L (lnI2 10)) = true := by decide +kernel

theorem ptH10_in : InIv (pT1r SH 10) (pT1I SH (lnI2 10) (lnI2 10)) :=
  pT_in SH 10 (vm_in vm10 (lnat_in ln10c)) (lnat_in ln10c) iq10c sgH10c

theorem gpH10 : Eqv (gwPrimeT SH.adm 10) (ofR (pT1r SH 10)) := gp_sgn SH 10 (lnat_in ln10c) sgH10c

theorem ptH11_in : InIv (pT1r SH 11) (0, 0) := pT_zero SH 11 vm11

theorem gpH11 : Eqv (gwPrimeT SH.adm 11) (ofR (pT1r SH 11)) := gpS_zero SH 11 vm11

abbrev prHI : Q × Q :=
  iva (iva (iva (iva (iva (iva (iva (iva (iva (iva (iva ((0, 0)) (pT1I SH (lnI2 1) (lnI2 1))) (pT1I SH (lnI2 2) (lnI2 2))) (pT1I SH (lnI2 1) (lnI2 3))) (pT1I SH (lnI2 4) (lnI2 4))) (0, 0)) (pT1I SH (lnI2 6) (lnI2 6))) (pT1I SH (lnI2 1) (lnI2 7))) (pT1I SH (lnI2 2) (lnI2 8))) (0, 0)) (pT1I SH (lnI2 10) (lnI2 10))) (0, 0)

theorem prH_in : InIv (psRw (pT1r SH) 11) prHI :=
  iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (ptH0_in) ptH1_in) ptH2_in) ptH3_in) ptH4_in) ptH5_in) ptH6_in) ptH7_in) ptH8_in) ptH9_in) ptH10_in) ptH11_in

theorem gpH_all : ∀ m, m ≤ 11 → Eqv (gwPrimeT SH.adm m) (ofR (pT1r SH m))
  | 0, _ => gpH0
  | 1, _ => gpH1
  | 2, _ => gpH2
  | 3, _ => gpH3
  | 4, _ => gpH4
  | 5, _ => gpH5
  | 6, _ => gpH6
  | 7, _ => gpH7
  | 8, _ => gpH8
  | 9, _ => gpH9
  | 10, _ => gpH10
  | 11, _ => gpH11
  | _ + 12, h => absurd h (by omega)

theorem lnat_geQ {d : Nat} {c : Q} (h : R.Le (R.exp (R.ofQ c)) (R.ofQ (mq (d + 1)))) : R.Le (R.ofQ c) (R.lnat d) :=
  R.le_of_exp_le (R.le_trans h (R.le_of_eqv (R.eqv_symm (R.exp_lnat d))))

theorem e52_le13 : R.Le (R.exp (R.ofQ (qr 5 1))) (R.ofQ (mq 13)) :=
  R.le_trans (R.exp_ofQ_le (qr 5 1) (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))

theorem gpH_big (m : Nat) (hm : 11 < m) : Eqv (gwPrimeT SH.adm m) (ofR (R.ofQ 0)) := by
  have h3 : R.Le (R.ofQ (qr 5 1)) (R.lnat m) :=
    R.le_trans (lnat_geQ (d := 12) e52_le13) (R.lnat_le (by omega))
  refine spPrimeT_zero SH m ⟨by decide, R.le_trans (R.ofQ_le (by decide)) h3, by decide,
    R.le_trans (R.ofQ_le (by decide)) h3, by decide, h3, trivial⟩

/-- **The prime part of `S_H`**: `gwLam SH.adm = Σ_{m ≤ 11} pT1r SH m`. -/
theorem gwLam_SH : Eqv (gwLam SH.adm) (ofR (psRw (pT1r SH) 11)) :=
  eqv_trans (gwLam_sum SH.adm gpH_big) (eqv_trans (dsum_cle1 11 gpH_all) (dsum_r _ 11))

/-! ## Exponentials at `±λ/2` -/

abbrev hlq (l : Q) : Q := l * invSucc 1

abbrev ePq (l : Q) : Q × Q := (pnExpLo (hlq l) (pnK (hlq l)), pnExpHi (hlq l) (pnK (hlq l)))
abbrev eMq (l : Q) : Q × Q := (pnLo (hlq l), pnHi (hlq l))

theorem ePq_in (l : Q) (h : pnExpOK (hlq l) (pnK (hlq l)) = true) : InIv (R.exp (R.ofQ (hlq l))) (ePq l) := pnEnc_spec h

theorem eMq_in (l : Q) (h : pnLoOK (hlq l) = true ∧ pnHiOK (hlq l) = true) : InIv (R.exp (R.ofQ (-(hlq l)))) (eMq l) := by
  have e : R.Eqv (R.exp (-R.ofQ (hlq l))) (R.exp (R.ofQ (-(hlq l)))) :=
    R.exp_respects (RE.eqv [] (e1 := .neg (.const (hlq l))) (e2 := .const (-(hlq l))) fun v => Q.eqv_refl _)
  exact ⟨R.le_trans (pnLo_spec h.1) (R.le_of_eqv e), R.le_trans (R.le_of_eqv (R.eqv_symm e)) (pnHi_spec h.2)⟩

theorem ePh1c : pnExpOK (hlq (invSucc 1)) (pnK (hlq (invSucc 1))) = true := by decide +kernel
theorem ePh3c : pnExpOK (hlq (qr 3 1)) (pnK (hlq (qr 3 1))) = true := by decide +kernel
theorem ePh5c : pnExpOK (hlq (qr 5 1)) (pnK (hlq (qr 5 1))) = true := by decide +kernel
theorem eMh1c : pnLoOK (hlq (invSucc 1)) = true ∧ pnHiOK (hlq (invSucc 1)) = true := ⟨by decide +kernel, by decide +kernel⟩
theorem eMh3c : pnLoOK (hlq (qr 3 1)) = true ∧ pnHiOK (hlq (qr 3 1)) = true := ⟨by decide +kernel, by decide +kernel⟩
theorem eMh5c : pnLoOK (hlq (qr 5 1)) = true ∧ pnHiOK (hlq (qr 5 1)) = true := ⟨by decide +kernel, by decide +kernel⟩

/-! ## The pole term -/

abbrev c0qH : Q := -(spM0q SH.L * mq 2)

abbrev chPIH : Q × Q :=
  iva (ivMulR (mq 1, mq 1) (iva (eMq (invSucc 1)) (ePq (invSucc 1)))) (iva (ivMulR (-(qr 3 1), -(qr 3 1))
    (iva (eMq (qr 3 1)) (ePq (qr 3 1)))) (iva (ivMulR (invSucc 1, invSucc 1) (iva (eMq (qr 5 1)) (ePq (qr 5 1)))) (0, 0)))
abbrev chMIH : Q × Q :=
  iva (ivMulR (mq 1, mq 1) (iva (ePq (invSucc 1)) (eMq (invSucc 1)))) (iva (ivMulR (-(qr 3 1), -(qr 3 1))
    (iva (ePq (qr 3 1)) (eMq (qr 3 1)))) (iva (ivMulR (invSucc 1, invSucc 1) (iva (ePq (qr 5 1)) (eMq (qr 5 1)))) (0, 0)))

theorem chPH_in : InIv (spChP SH.L) chPIH :=
  iva_spec (ivMulR_spec (const_in _) (iva_spec (eMq_in _ eMh1c) (ePq_in _ ePh1c))) (iva_spec (ivMulR_spec (const_in _)
    (iva_spec (eMq_in _ eMh3c) (ePq_in _ ePh3c))) (iva_spec (ivMulR_spec (const_in _) (iva_spec (eMq_in _ eMh5c)
      (ePq_in _ ePh5c))) (const_in 0)))

theorem chMH_in : InIv (spChM SH.L) chMIH :=
  iva_spec (ivMulR_spec (const_in _) (iva_spec (ePq_in _ ePh1c) (eMq_in _ eMh1c))) (iva_spec (ivMulR_spec (const_in _)
    (iva_spec (ePq_in _ ePh3c) (eMq_in _ eMh3c))) (iva_spec (ivMulR_spec (const_in _) (iva_spec (ePq_in _ ePh5c)
      (eMq_in _ eMh5c))) (const_in 0)))

abbrev polRH : R := R.pi * (R.ofQ (mq 16) * (spChP SH.L + R.ofQ c0qH) + R.ofQ (mq 16) * (spChM SH.L + R.ofQ c0qH))

abbrev polIH : Q × Q :=
  ivMulR (piL, piU) (iva (ivMulR (mq 16, mq 16) (iva chPIH (c0qH, c0qH))) (ivMulR (mq 16, mq 16) (iva chMIH (c0qH, c0qH))))

theorem poleH_in : InIv polRH polIH :=
  ivMulR_spec pi_in (iva_spec (ivMulR_spec (const_in _) (iva_spec chPH_in (const_in _)))
    (ivMulR_spec (const_in _) (iva_spec chMH_in (const_in _))))

/-! ## The `log π` term -/

abbrev logRH : R := -(R.lpi * (R.pi * R.ofQ (qr 23 47)))
abbrev logIH : Q × Q := ivNegR (ivMulR logPiI (ivMulR (piL, piU) (qr 23 47, qr 23 47)))

theorem logH_in : InIv logRH logIH := iv_in_negR (ivMulR_spec (logpi_in R.piPB) (ivMulR_spec pi_in (const_in _)))

theorem gwLogPi_SH : Eqv (gwLogPi SH.adm) (ofR logRH) :=
  eqv_trans (neg_respects (mul_respects (eqv_refl _) gwInt0_SH)) (iq_rneg (iq_rr (rq_refl _) (rq_refl _)))

/-! ## The digamma term -/

abbrev psiIH : Q × Q :=
  iva (iva (ivMulR (ivMulR (qr 23 47, qr 23 47) (piL, piU)) (iva digSI (ivNegR gamI)))
    (ivMulR (ivMulR (invSucc 7, invSucc 7) (piL, piU)) h1I))
    (ivMulR (ivMulR (invSucc 7, invSucc 7) (piL, piU)) (GHLq, GHUq))

theorem psiH_in : InIv wPsiRH psiIH :=
  iva_spec (iva_spec (ivMulR_spec (ivMulR_spec (const_in _) pi_in) (iva_spec digS_in (iv_in_negR eulerGamma_in)))
    (ivMulR_spec (ivMulR_spec (const_in _) pi_in) hurQ1_in))
    (ivMulR_spec (ivMulR_spec (const_in _) pi_in) wGH_in)

/-! ## The arithmetic side -/

/-- `Re gWArith SH.adm` in closed form. -/
abbrev WHr : R := polRH + logRH + wPsiRH + -(R.ofQ 2 * psRw (pT1r SH) 11)

/-- **`gWArith SH.adm` is real**: `≈ ofR WHr`. -/
theorem gWArith_SH : Eqv (gWArith SH.adm) (ofR WHr) :=
  rq_add (rq_add (rq_add (spPole SH) gwLogPi_SH) gwPsi_SH) (iq_rneg (iq_rr (rq_refl _) gwLam_SH))

abbrev WHI : Q × Q := iva (iva (iva polIH logIH) psiIH) (ivNegR (ivMulR (2, 2) prHI))

theorem WHr_in : InIv WHr WHI :=
  iva_spec (iva_spec (iva_spec poleH_in logH_in) psiH_in) (iv_in_negR (ivMulR_spec (const_in _) prH_in))

abbrev wHL : Q := ⟨283719000000, 1000000000000000, by decide⟩
abbrev wHU : Q := ⟨283739000000, 1000000000000000, by decide⟩

theorem WHI_lo : Q.Le wHL WHI.1 := by decide +kernel
theorem WHI_hi : Q.Le WHI.2 wHU := by decide +kernel

/-- **`Re gWArith SH.adm ∈ [wHL, wHU]`, `Im gWArith SH.adm ≈ 0`** (the Gram entry of `hat`, `hat(x − ½)`). -/
theorem WFamH_in : (R.Le (R.ofQ wHL) (gWArith SH.adm).re ∧ R.Le (gWArith SH.adm).re (R.ofQ wHU)) ∧
    R.Eqv (gWArith SH.adm).im (R.ofQ 0) :=
  ⟨⟨R.le_trans (R.ofQ_le WHI_lo) (R.le_trans WHr_in.1 (R.le_of_eqv (R.eqv_symm gWArith_SH.1))),
    R.le_trans (R.le_of_eqv gWArith_SH.1) (R.le_trans WHr_in.2 (R.ofQ_le WHI_hi))⟩, gWArith_SH.2⟩

end Cx

end TDLean.Constructive
