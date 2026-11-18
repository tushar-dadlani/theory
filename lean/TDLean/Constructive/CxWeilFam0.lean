/-
  TDLean.Constructive.CxWeilFam0 -- **W925: the arithmetic side of the hat weight in the generic framework, enclosed**
  (move 10, family certificates; route (b)).

  For the spectral weight `S₀` (W924; `z⁴H = 6 − 4(e^{iz} + e^{−iz}) + (e^{2iz} + e^{−2iz})`, the hat weight `h`):
  * prime terms `gwPrimeT S0.adm m` for `m ≤ 6` (`Cx.gpZ_all`, `Cx.pr0_in`), and `= 0` for `m ≥ 7` (`Cx.gpZ_big`:
    the knots `1, 2 ≤ log 8`, from `e² ≤ 8`), so **`Cx.gwLam_S0`**: `gwLam S0.adm = Σ_{m ≤ 6} pT1r S0 m`;
  * `Cx.pole0_in` (`π(H(i/2) + H(−i/2))`, exponentials at `±1/2, ±1`), `Cx.log0_in` (`−log π·2π/3`), `Cx.psi0_in`;
  * **`Cx.gWArith_S0 : gWArith S0.adm ≈ ofR W0r`** (real), **`Cx.WFam0_in`**: `Re gWArith S0.adm ∈ [wZL, wZU]`,
    `Im = 0`; the cross-check **`Cx.W0_cross`**: `|Re gWArith S0.adm − Re WArith| ≤ 10⁻¹⁰` (the W907 value of the
    same weight through the hat-specific chain). mpmath (Lean units): `W₀ = 1.061508665758165·10⁻³`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecPsi0

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Cx

/-! ## The prime terms -/

theorem ptZ0_in : InIv (pT1r S0 0) (0, 0) := pT_zero S0 0 vm0

theorem gpZ0 : Eqv (gwPrimeT S0.adm 0) (ofR (pT1r S0 0)) := gpS_zero S0 0 vm0

theorem sgZ1c : (mnegOK (lnI2 1) && slGsOK S0.L (lnI2 1)) = true := by decide +kernel

theorem ptZ1_in : InIv (pT1r S0 1) (pT1I S0 (lnI2 1) (lnI2 1)) :=
  pT_in S0 1 (vm_in vm1 (lnat_in ln1c)) (lnat_in ln1c) iq1c sgZ1c

theorem gpZ1 : Eqv (gwPrimeT S0.adm 1) (ofR (pT1r S0 1)) := gp_sgn S0 1 (lnat_in ln1c) sgZ1c

theorem sgZ2c : (mnegOK (lnI2 2) && slGsOK S0.L (lnI2 2)) = true := by decide +kernel

theorem ptZ2_in : InIv (pT1r S0 2) (pT1I S0 (lnI2 2) (lnI2 2)) :=
  pT_in S0 2 (vm_in vm2 (lnat_in ln2c)) (lnat_in ln2c) iq2c sgZ2c

theorem gpZ2 : Eqv (gwPrimeT S0.adm 2) (ofR (pT1r S0 2)) := gp_sgn S0 2 (lnat_in ln2c) sgZ2c

theorem sgZ3c : (mnegOK (lnI2 3) && slGsOK S0.L (lnI2 3)) = true := by decide +kernel

theorem ptZ3_in : InIv (pT1r S0 3) (pT1I S0 (lnI2 1) (lnI2 3)) :=
  pT_in S0 3 (vm_in vm3 (lnat_in ln1c)) (lnat_in ln3c) iq3c sgZ3c

theorem gpZ3 : Eqv (gwPrimeT S0.adm 3) (ofR (pT1r S0 3)) := gp_sgn S0 3 (lnat_in ln3c) sgZ3c

theorem sgZ4c : (mnegOK (lnI2 4) && slGsOK S0.L (lnI2 4)) = true := by decide +kernel

theorem ptZ4_in : InIv (pT1r S0 4) (pT1I S0 (lnI2 4) (lnI2 4)) :=
  pT_in S0 4 (vm_in vm4 (lnat_in ln4c)) (lnat_in ln4c) iq4c sgZ4c

theorem gpZ4 : Eqv (gwPrimeT S0.adm 4) (ofR (pT1r S0 4)) := gp_sgn S0 4 (lnat_in ln4c) sgZ4c

theorem ptZ5_in : InIv (pT1r S0 5) (0, 0) := pT_zero S0 5 vm5

theorem gpZ5 : Eqv (gwPrimeT S0.adm 5) (ofR (pT1r S0 5)) := gpS_zero S0 5 vm5

theorem sgZ6c : (mnegOK (lnI2 6) && slGsOK S0.L (lnI2 6)) = true := by decide +kernel

theorem ptZ6_in : InIv (pT1r S0 6) (pT1I S0 (lnI2 6) (lnI2 6)) :=
  pT_in S0 6 (vm_in vm6 (lnat_in ln6c)) (lnat_in ln6c) iq6c sgZ6c

theorem gpZ6 : Eqv (gwPrimeT S0.adm 6) (ofR (pT1r S0 6)) := gp_sgn S0 6 (lnat_in ln6c) sgZ6c

abbrev pr0I : Q × Q :=
  iva (iva (iva (iva (iva (iva ((0, 0)) (pT1I S0 (lnI2 1) (lnI2 1))) (pT1I S0 (lnI2 2) (lnI2 2))) (pT1I S0 (lnI2 1) (lnI2 3))) (pT1I S0 (lnI2 4) (lnI2 4))) (0, 0)) (pT1I S0 (lnI2 6) (lnI2 6))

theorem pr0_in : InIv (psRw (pT1r S0) 6) pr0I :=
  iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (ptZ0_in) ptZ1_in) ptZ2_in) ptZ3_in) ptZ4_in) ptZ5_in) ptZ6_in

theorem gpZ_all : ∀ m, m ≤ 6 → Eqv (gwPrimeT S0.adm m) (ofR (pT1r S0 m))
  | 0, _ => gpZ0
  | 1, _ => gpZ1
  | 2, _ => gpZ2
  | 3, _ => gpZ3
  | 4, _ => gpZ4
  | 5, _ => gpZ5
  | 6, _ => gpZ6
  | _ + 7, h => absurd h (by omega)

theorem gpZ_big (m : Nat) (hm : 6 < m) : Eqv (gwPrimeT S0.adm m) (ofR (R.ofQ 0)) := by
  have h2 : R.Le (R.ofQ (mq 2)) (R.lnat m) :=
    R.le_trans (lnat_ge_of (d := 7) e2_le8) (R.lnat_le (by omega))
  refine spPrimeT_zero S0 m ⟨by decide, R.le_trans (R.ofQ_le (by decide)) h2, by decide, h2, trivial⟩

/-- **The prime part of `S₀`**: `gwLam S0.adm = Σ_{m ≤ 6} pT1r S0 m`. -/
theorem gwLam_S0 : Eqv (gwLam S0.adm) (ofR (psRw (pT1r S0) 6)) :=
  eqv_trans (gwLam_sum S0.adm gpZ_big) (eqv_trans (dsum_cle1 6 gpZ_all) (dsum_r _ 6))

/-! ## The pole term -/

abbrev c0q0 : Q := -(spM0q S0.L * mq 2)

abbrev chPI0 : Q × Q :=
  iva (ivMulR (-mq 4, -mq 4) (iva (eMj 1) (ePj 1))) (iva (ivMulR (mq 1, mq 1) (iva (eMj 2) (ePj 2))) (0, 0))
abbrev chMI0 : Q × Q :=
  iva (ivMulR (-mq 4, -mq 4) (iva (ePj 1) (eMj 1))) (iva (ivMulR (mq 1, mq 1) (iva (ePj 2) (eMj 2))) (0, 0))

theorem chP0_in : InIv (spChP S0.L) chPI0 :=
  iva_spec (ivMulR_spec (const_in _) (iva_spec (eMj_in 1 eM1c) (ePj_in 1 eP1c))) (iva_spec (ivMulR_spec (const_in _)
    (iva_spec (eMj_in 2 eM2c) (ePj_in 2 eP2c))) (const_in 0))

theorem chM0_in : InIv (spChM S0.L) chMI0 :=
  iva_spec (ivMulR_spec (const_in _) (iva_spec (ePj_in 1 eP1c) (eMj_in 1 eM1c))) (iva_spec (ivMulR_spec (const_in _)
    (iva_spec (ePj_in 2 eP2c) (eMj_in 2 eM2c))) (const_in 0))

abbrev polR0 : R := R.pi * (R.ofQ (mq 16) * (spChP S0.L + R.ofQ c0q0) + R.ofQ (mq 16) * (spChM S0.L + R.ofQ c0q0))

abbrev polI0 : Q × Q :=
  ivMulR (piL, piU) (iva (ivMulR (mq 16, mq 16) (iva chPI0 (c0q0, c0q0))) (ivMulR (mq 16, mq 16) (iva chMI0 (c0q0, c0q0))))

theorem pole0_in : InIv polR0 polI0 :=
  ivMulR_spec pi_in (iva_spec (ivMulR_spec (const_in _) (iva_spec chP0_in (const_in _)))
    (ivMulR_spec (const_in _) (iva_spec chM0_in (const_in _))))

/-! ## The `log π` term -/

abbrev logR0 : R := -(R.lpi * (R.pi * R.ofQ (qr 2 2)))
abbrev logI0 : Q × Q := ivNegR (ivMulR logPiI (ivMulR (piL, piU) (qr 2 2, qr 2 2)))

theorem log0_in : InIv logR0 logI0 := iv_in_negR (ivMulR_spec (logpi_in R.piPB) (ivMulR_spec pi_in (const_in _)))

theorem gwLogPi_S0 : Eqv (gwLogPi S0.adm) (ofR logR0) :=
  eqv_trans (neg_respects (mul_respects (eqv_refl _) gwInt0_S0)) (iq_rneg (iq_rr (rq_refl _) (rq_refl _)))

/-! ## The digamma term -/

abbrev psiI0 : Q × Q :=
  iva (iva (iva (ivMulR (ivMulR (qr 2 2, qr 2 2) (piL, piU)) (iva digSI (ivNegR gamI)))
    (ivNegR (ivMulR (ivMulR (qr 3 7, qr 3 7) (piL, piU)) h2I))) (ivMulR (ivMulR (invSucc 1, invSucc 1) (piL, piU)) h1I))
    (ivMulR (ivMulR (invSucc 7, invSucc 7) (piL, piU)) (G0Lq, G0Uq))

theorem psi0_in : InIv wPsiR0 psiI0 :=
  iva_spec (iva_spec (iva_spec (ivMulR_spec (ivMulR_spec (const_in _) pi_in) (iva_spec digS_in (iv_in_negR eulerGamma_in)))
    (iv_in_negR (ivMulR_spec (ivMulR_spec (const_in _) pi_in) hurQ2_in))) (ivMulR_spec (ivMulR_spec (const_in _) pi_in) hurQ1_in))
    (ivMulR_spec (ivMulR_spec (const_in _) pi_in) wG0_in)

/-! ## The arithmetic side -/

/-- `Re gWArith S0.adm` in closed form. -/
abbrev W0r : R := polR0 + logR0 + wPsiR0 + -(R.ofQ 2 * psRw (pT1r S0) 6)

/-- **`gWArith S0.adm` is real**: `≈ ofR W0r`. -/
theorem gWArith_S0 : Eqv (gWArith S0.adm) (ofR W0r) :=
  rq_add (rq_add (rq_add (spPole S0) gwLogPi_S0) gwPsi_S0) (iq_rneg (iq_rr (rq_refl _) gwLam_S0))

abbrev W0I : Q × Q := iva (iva (iva polI0 logI0) psiI0) (ivNegR (ivMulR (2, 2) pr0I))

theorem W0r_in : InIv W0r W0I :=
  iva_spec (iva_spec (iva_spec pole0_in log0_in) psi0_in) (iv_in_negR (ivMulR_spec (const_in _) pr0_in))

abbrev wZL : Q := ⟨1061508630000, 1000000000000000, by decide⟩
abbrev wZU : Q := ⟨1061508700000, 1000000000000000, by decide⟩

theorem W0I_lo : Q.Le wZL W0I.1 := by decide +kernel
theorem W0I_hi : Q.Le W0I.2 wZU := by decide +kernel

/-- **`Re gWArith S0.adm ∈ [wZL, wZU]`, `Im gWArith S0.adm ≈ 0`** (the diagonal Gram entry, generic chain). -/
theorem WFam0_in : (R.Le (R.ofQ wZL) (gWArith S0.adm).re ∧ R.Le (gWArith S0.adm).re (R.ofQ wZU)) ∧
    R.Eqv (gWArith S0.adm).im (R.ofQ 0) :=
  ⟨⟨R.le_trans (R.ofQ_le W0I_lo) (R.le_trans W0r_in.1 (R.le_of_eqv (R.eqv_symm gWArith_S0.1))),
    R.le_trans (R.le_of_eqv gWArith_S0.1) (R.le_trans W0r_in.2 (R.ofQ_le W0I_hi))⟩, gWArith_S0.2⟩

/-! ## Cross-check against the hat-specific chain (W907) -/

abbrev crossQ : Q := ⟨1, 10000000000, by decide⟩

/-- **Cross-check**: `|Re gWArith S0.adm − Re WArith| ≤ 10⁻¹⁰` (the same weight through two independent chains). -/
theorem W0_cross : R.Le (R.abs ((gWArith S0.adm).re + -WArith.re)) (R.ofQ crossQ) := by
  have hA := WFam0_in.1
  have hW := WArith_in.1
  refine R.abs_le_of_both (R.le_trans (R.add_le_add hA.2 (R.neg_le_neg hW.1)) (R.le_trans (R.le_of_eqv
    (RE.eqv [] (e1 := .add (.const wZU) (.neg (.const wWL))) (e2 := .const (wZU + -wWL)) fun v => Q.eqv_refl _))
    (R.ofQ_le (by decide +kernel)))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [(gWArith S0.adm).re, WArith.re] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
    (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add hW.2 (R.neg_le_neg hA.1))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const wWU) (.neg (.const wZL))) (e2 := .const (wWU + -wZL))
      fun v => Q.eqv_refl _)) (R.ofQ_le (by decide +kernel))))

end Cx

end TDLean.Constructive
