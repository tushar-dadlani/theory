/-
  TDLean.Constructive.CxWeilFam1 -- **W920: the arithmetic side of the translate weight `cos(z)·h(z)`, enclosed**
  (move 10, family certificates).

  For the spectral weight `S₁` (W917; the symmetrised Gram entry of `hat` and `hat(x − 1)`):
  * `Cx.pole1_in` (the pole term `π(H(i/2) + H(−i/2))` from `Cx.spPole`, exponentials at `±1/2, ±1, ±3/2`),
    `Cx.log1_in` (`−log π·π/6`), `Cx.psi1_in` (`Cx.gwPsi_S1` with `ζ(3,¼)`, `ζ(4,¼)`, `S`, `γ`, `G₁`),
    `Cx.pr1_in` (W919);
  * **`Cx.gWArith_S1 : gWArith S1.adm ≈ ofR W1r`** (real), **`Cx.WFam1_in`**: `Re gWArith S1.adm ∈ [wFL, wFU]`,
    `Im = 0`. mpmath (Lean units): `W₁ = −2.50297648614294696·10⁻⁴`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecPrime1

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Cx

/-! ## Exponentials at `±j/2` -/

abbrev hj (j : Nat) : Q := mq j * invSucc 1

abbrev ePj (j : Nat) : Q × Q := (pnExpLo (hj j) (pnK (hj j)), pnExpHi (hj j) (pnK (hj j)))
abbrev eMj (j : Nat) : Q × Q := (pnLo (hj j), pnHi (hj j))

theorem ePj_in (j : Nat) (h : pnExpOK (hj j) (pnK (hj j)) = true) : InIv (R.exp (R.ofQ (hj j))) (ePj j) := pnEnc_spec h

theorem eMj_in (j : Nat) (h : pnLoOK (hj j) = true ∧ pnHiOK (hj j) = true) : InIv (R.exp (R.ofQ (-(hj j)))) (eMj j) := by
  have e : R.Eqv (R.exp (-R.ofQ (hj j))) (R.exp (R.ofQ (-(hj j)))) :=
    R.exp_respects (RE.eqv [] (e1 := .neg (.const (hj j))) (e2 := .const (-(hj j))) fun v => Q.eqv_refl _)
  exact ⟨R.le_trans (pnLo_spec h.1) (R.le_of_eqv e), R.le_trans (R.le_of_eqv (R.eqv_symm e)) (pnHi_spec h.2)⟩

theorem eP1c : pnExpOK (hj 1) (pnK (hj 1)) = true := by decide +kernel
theorem eP2c : pnExpOK (hj 2) (pnK (hj 2)) = true := by decide +kernel
theorem eP3c : pnExpOK (hj 3) (pnK (hj 3)) = true := by decide +kernel
theorem eM1c : pnLoOK (hj 1) = true ∧ pnHiOK (hj 1) = true := ⟨by decide +kernel, by decide +kernel⟩
theorem eM2c : pnLoOK (hj 2) = true ∧ pnHiOK (hj 2) = true := ⟨by decide +kernel, by decide +kernel⟩
theorem eM3c : pnLoOK (hj 3) = true ∧ pnHiOK (hj 3) = true := ⟨by decide +kernel, by decide +kernel⟩

/-! ## The pole term -/

abbrev c0q1 : Q := -(spM0q S1.L * mq 2)

abbrev chPI : Q × Q :=
  iva (ivMulR (qr 7 1, qr 7 1) (iva (eMj 1) (ePj 1))) (iva (ivMulR (-mq 2, -mq 2) (iva (eMj 2) (ePj 2)))
    (iva (ivMulR (invSucc 1, invSucc 1) (iva (eMj 3) (ePj 3))) (0, 0)))
abbrev chMI : Q × Q :=
  iva (ivMulR (qr 7 1, qr 7 1) (iva (ePj 1) (eMj 1))) (iva (ivMulR (-mq 2, -mq 2) (iva (ePj 2) (eMj 2)))
    (iva (ivMulR (invSucc 1, invSucc 1) (iva (ePj 3) (eMj 3))) (0, 0)))

theorem chP_in : InIv (spChP S1.L) chPI :=
  iva_spec (ivMulR_spec (const_in _) (iva_spec (eMj_in 1 eM1c) (ePj_in 1 eP1c))) (iva_spec (ivMulR_spec (const_in _)
    (iva_spec (eMj_in 2 eM2c) (ePj_in 2 eP2c))) (iva_spec (ivMulR_spec (const_in _) (iva_spec (eMj_in 3 eM3c) (ePj_in 3 eP3c)))
      (const_in 0)))

theorem chM_in : InIv (spChM S1.L) chMI :=
  iva_spec (ivMulR_spec (const_in _) (iva_spec (ePj_in 1 eP1c) (eMj_in 1 eM1c))) (iva_spec (ivMulR_spec (const_in _)
    (iva_spec (ePj_in 2 eP2c) (eMj_in 2 eM2c))) (iva_spec (ivMulR_spec (const_in _) (iva_spec (ePj_in 3 eP3c) (eMj_in 3 eM3c)))
      (const_in 0)))

abbrev polR1 : R := R.pi * (R.ofQ (mq 16) * (spChP S1.L + R.ofQ c0q1) + R.ofQ (mq 16) * (spChM S1.L + R.ofQ c0q1))

abbrev polI1 : Q × Q :=
  ivMulR (piL, piU) (iva (ivMulR (mq 16, mq 16) (iva chPI (c0q1, c0q1))) (ivMulR (mq 16, mq 16) (iva chMI (c0q1, c0q1))))

theorem pole1_in : InIv polR1 polI1 :=
  ivMulR_spec pi_in (iva_spec (ivMulR_spec (const_in _) (iva_spec chP_in (const_in _)))
    (ivMulR_spec (const_in _) (iva_spec chM_in (const_in _))))

/-! ## The `log π` term -/

abbrev logR1 : R := -(R.lpi * (R.pi * R.ofQ (invSucc 5)))
abbrev logI1 : Q × Q := ivNegR (ivMulR logPiI (ivMulR (piL, piU) (invSucc 5, invSucc 5)))

theorem log1_in : InIv logR1 logI1 := iv_in_negR (ivMulR_spec (logpi_in R.piPB) (ivMulR_spec pi_in (const_in _)))

theorem gwLogPi_S1 : Eqv (gwLogPi S1.adm) (ofR logR1) :=
  eqv_trans (neg_respects (mul_respects (eqv_refl _) gwInt0_S1)) (iq_rneg (iq_rr (rq_refl _) (rq_refl _)))

/-! ## The digamma term -/

abbrev digSI : Q × Q := (⟨-365023786847473262, 100000000000000000, by decide⟩, ⟨-365023786847473254, 100000000000000000, by decide⟩)
abbrev gamI : Q × Q := (⟨57721566490153259, 100000000000000000, by decide⟩, ⟨57721566490153291, 100000000000000000, by decide⟩)
abbrev h2I : Q × Q := (⟨25646369066819806599, 100000000000000000, by decide⟩, ⟨25646369066819806851, 100000000000000000, by decide⟩)
abbrev h1I : Q × Q := (⟨6466386996876846003, 100000000000000000, by decide⟩, ⟨6466386996876846020, 100000000000000000, by decide⟩)

abbrev psiI1 : Q × Q :=
  iva (iva (iva (ivMulR (ivMulR (invSucc 5, invSucc 5) (piL, piU)) (iva digSI (ivNegR gamI)))
    (ivMulR (ivMulR (invSucc 3, invSucc 3) (piL, piU)) h2I)) (ivNegR (ivMulR (ivMulR (invSucc 3, invSucc 3) (piL, piU)) h1I)))
    (ivMulR (ivMulR (invSucc 7, invSucc 7) (piL, piU)) (G1Lq, G1Uq))

theorem psi1_in : InIv wPsiR1 psiI1 :=
  iva_spec (iva_spec (iva_spec (ivMulR_spec (ivMulR_spec (const_in _) pi_in) (iva_spec digS_in (iv_in_negR eulerGamma_in)))
    (ivMulR_spec (ivMulR_spec (const_in _) pi_in) hurQ2_in)) (iv_in_negR (ivMulR_spec (ivMulR_spec (const_in _) pi_in) hurQ1_in)))
    (ivMulR_spec (ivMulR_spec (const_in _) pi_in) wG1_in)

/-! ## The arithmetic side -/

/-- `Re gWArith S1.adm` in closed form. -/
abbrev W1r : R := polR1 + logR1 + wPsiR1 + -(R.ofQ 2 * psRw (pT1r S1) 19)

/-- **`gWArith S1.adm` is real**: `≈ ofR W1r`. -/
theorem gWArith_S1 : Eqv (gWArith S1.adm) (ofR W1r) :=
  rq_add (rq_add (rq_add (spPole S1) gwLogPi_S1) gwPsi_S1) (iq_rneg (iq_rr (rq_refl _) gwLam_S1))

abbrev W1I : Q × Q := iva (iva (iva polI1 logI1) psiI1) (ivNegR (ivMulR (2, 2) pr1I))

theorem W1r_in : InIv W1r W1I :=
  iva_spec (iva_spec (iva_spec pole1_in log1_in) psi1_in) (iv_in_negR (ivMulR_spec (const_in _) pr1_in))

abbrev wFL : Q := ⟨-250297656030, 1000000000000000, by decide⟩
abbrev wFU : Q := ⟨-250297637385, 1000000000000000, by decide⟩

theorem W1I_lo : Q.Le wFL W1I.1 := by decide +kernel
theorem W1I_hi : Q.Le W1I.2 wFU := by decide +kernel

/-- **`Re gWArith S1.adm ∈ [wFL, wFU]`, `Im gWArith S1.adm ≈ 0`** (the Gram entry of `hat`, `hat(x − 1)`). -/
theorem WFam1_in : (R.Le (R.ofQ wFL) (gWArith S1.adm).re ∧ R.Le (gWArith S1.adm).re (R.ofQ wFU)) ∧
    R.Eqv (gWArith S1.adm).im (R.ofQ 0) :=
  ⟨⟨R.le_trans (R.ofQ_le W1I_lo) (R.le_trans W1r_in.1 (R.le_of_eqv (R.eqv_symm gWArith_S1.1))),
    R.le_trans (R.le_of_eqv gWArith_S1.1) (R.le_trans W1r_in.2 (R.ofQ_le W1I_hi))⟩, gWArith_S1.2⟩

end Cx

end TDLean.Constructive
