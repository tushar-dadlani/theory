/-
  TDLean.Constructive.CxBudEnt1 -- **W1241: the archimedean Toeplitz entries at mesh 1/4, lags 0–10, enclosed**
  (move 20, axis B).

  For each lag `l` in this range, **`Cx.buE<l>`**: `budq l = Re gwInf(cos(l z/4)·ĝ_{1/4})` lies in `[Lo/2⁵⁰, Hi/2⁵⁰]`
  (generic enclosure `Cx.geInf_in`, W1012, one Boolean check per entry; widths about `10⁻¹²`).

  Not progress on RH; RH stays open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBudTpl

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

/-- The common denominator `2⁵⁰` of the entry boxes. -/
abbrev buD : Nat := 1125899906842624
theorem buDp : 0 < buD := by decide

theorem buC0 : (geOK (budL 0) && geChOK (budL 0)) = true := by decide +kernel
theorem buL0 : Q.Le (bdq buD buDp 45746235684285) (geInfI (budL 0) 20).1 := by decide +kernel
theorem buH0 : Q.Le (geInfI (budL 0) 20).2 (bdq buD buDp 45746235684656) := by decide +kernel
/-- **`budq 0` enclosed.** -/
theorem buE0 : R.Le (R.ofQ (bdq buD buDp 45746235684285)) (budq 0) ∧ R.Le (budq 0) (R.ofQ (bdq buD buDp 45746235684656)) := by
  have hc := buC0
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 0) (budPos 0) (budAbs 0) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL0) h.1, R.le_trans h.2 (R.ofQ_le buH0)⟩

theorem buC1 : (geOK (budL 1) && geChOK (budL 1)) = true := by decide +kernel
theorem buL1 : Q.Le (bdq buD buDp (-39537065770040)) (geInfI (budL 1) 20).1 := by decide +kernel
theorem buH1 : Q.Le (geInfI (budL 1) 20).2 (bdq buD buDp (-39537065769728)) := by decide +kernel
/-- **`budq 1` enclosed.** -/
theorem buE1 : R.Le (R.ofQ (bdq buD buDp (-39537065770040))) (budq 1) ∧ R.Le (budq 1) (R.ofQ (bdq buD buDp (-39537065769728))) := by
  have hc := buC1
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 1) (budPos 1) (budAbs 1) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL1) h.1, R.le_trans h.2 (R.ofQ_le buH1)⟩

theorem buC2 : (geOK (budL 2) && geChOK (budL 2)) = true := by decide +kernel
theorem buL2 : Q.Le (bdq buD buDp 159635036470212) (geInfI (budL 2) 20).1 := by decide +kernel
theorem buH2 : Q.Le (geInfI (budL 2) 20).2 (bdq buD buDp 159635036470377) := by decide +kernel
/-- **`budq 2` enclosed.** -/
theorem buE2 : R.Le (R.ofQ (bdq buD buDp 159635036470212)) (budq 2) ∧ R.Le (budq 2) (R.ofQ (bdq buD buDp 159635036470377)) := by
  have hc := buC2
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 2) (budPos 2) (budAbs 2) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL2) h.1, R.le_trans h.2 (R.ofQ_le buH2)⟩

theorem buC3 : (geOK (budL 3) && geChOK (budL 3)) = true := by decide +kernel
theorem buL3 : Q.Le (bdq buD buDp 273237539684403) (geInfI (budL 3) 20).1 := by decide +kernel
theorem buH3 : Q.Le (geInfI (budL 3) 20).2 (bdq buD buDp 273237539684443) := by decide +kernel
/-- **`budq 3` enclosed.** -/
theorem buE3 : R.Le (R.ofQ (bdq buD buDp 273237539684403)) (budq 3) ∧ R.Le (budq 3) (R.ofQ (bdq buD buDp 273237539684443)) := by
  have hc := buC3
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 3) (budPos 3) (budAbs 3) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL3) h.1, R.le_trans h.2 (R.ofQ_le buH3)⟩

theorem buC4 : (geOK (budL 4) && geChOK (budL 4)) = true := by decide +kernel
theorem buL4 : Q.Le (bdq buD buDp 342416623733655) (geInfI (budL 4) 20).1 := by decide +kernel
theorem buH4 : Q.Le (geInfI (budL 4) 20).2 (bdq buD buDp 342416623733656) := by decide +kernel
/-- **`budq 4` enclosed.** -/
theorem buE4 : R.Le (R.ofQ (bdq buD buDp 342416623733655)) (budq 4) ∧ R.Le (budq 4) (R.ofQ (bdq buD buDp 342416623733656)) := by
  have hc := buC4
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 4) (budPos 4) (budAbs 4) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL4) h.1, R.le_trans h.2 (R.ofQ_le buH4)⟩

theorem buC5 : (geOK (budL 5) && geChOK (budL 5)) = true := by decide +kernel
theorem buL5 : Q.Le (bdq buD buDp 402629776077176) (geInfI (budL 5) 20).1 := by decide +kernel
theorem buH5 : Q.Le (geInfI (budL 5) 20).2 (bdq buD buDp 402629776077177) := by decide +kernel
/-- **`budq 5` enclosed.** -/
theorem buE5 : R.Le (R.ofQ (bdq buD buDp 402629776077176)) (budq 5) ∧ R.Le (budq 5) (R.ofQ (bdq buD buDp 402629776077177)) := by
  have hc := buC5
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 5) (budPos 5) (budAbs 5) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL5) h.1, R.le_trans h.2 (R.ofQ_le buH5)⟩

theorem buC6 : (geOK (budL 6) && geChOK (budL 6)) = true := by decide +kernel
theorem buL6 : Q.Le (bdq buD buDp 463337405216380) (geInfI (budL 6) 20).1 := by decide +kernel
theorem buH6 : Q.Le (geInfI (budL 6) 20).2 (bdq buD buDp 463337405216381) := by decide +kernel
/-- **`budq 6` enclosed.** -/
theorem buE6 : R.Le (R.ofQ (bdq buD buDp 463337405216380)) (budq 6) ∧ R.Le (budq 6) (R.ofQ (bdq buD buDp 463337405216381)) := by
  have hc := buC6
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 6) (budPos 6) (budAbs 6) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL6) h.1, R.le_trans h.2 (R.ofQ_le buH6)⟩

theorem buC7 : (geOK (budL 7) && geChOK (budL 7)) = true := by decide +kernel
theorem buL7 : Q.Le (bdq buD buDp 528624800936331) (geInfI (budL 7) 20).1 := by decide +kernel
theorem buH7 : Q.Le (geInfI (budL 7) 20).2 (bdq buD buDp 528624800936332) := by decide +kernel
/-- **`budq 7` enclosed.** -/
theorem buE7 : R.Le (R.ofQ (bdq buD buDp 528624800936331)) (budq 7) ∧ R.Le (budq 7) (R.ofQ (bdq buD buDp 528624800936332)) := by
  have hc := buC7
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 7) (budPos 7) (budAbs 7) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL7) h.1, R.le_trans h.2 (R.ofQ_le buH7)⟩

theorem buC8 : (geOK (budL 8) && geChOK (budL 8)) = true := by decide +kernel
theorem buL8 : Q.Le (bdq buD buDp 600873301584987) (geInfI (budL 8) 20).1 := by decide +kernel
theorem buH8 : Q.Le (geInfI (budL 8) 20).2 (bdq buD buDp 600873301584988) := by decide +kernel
/-- **`budq 8` enclosed.** -/
theorem buE8 : R.Le (R.ofQ (bdq buD buDp 600873301584987)) (budq 8) ∧ R.Le (budq 8) (R.ofQ (bdq buD buDp 600873301584988)) := by
  have hc := buC8
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 8) (budPos 8) (budAbs 8) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL8) h.1, R.le_trans h.2 (R.ofQ_le buH8)⟩

theorem buC9 : (geOK (budL 9) && geChOK (budL 9)) = true := by decide +kernel
theorem buL9 : Q.Le (bdq buD buDp 681856866620709) (geInfI (budL 9) 20).1 := by decide +kernel
theorem buH9 : Q.Le (geInfI (budL 9) 20).2 (bdq buD buDp 681856866620710) := by decide +kernel
/-- **`budq 9` enclosed.** -/
theorem buE9 : R.Le (R.ofQ (bdq buD buDp 681856866620709)) (budq 9) ∧ R.Le (budq 9) (R.ofQ (bdq buD buDp 681856866620710)) := by
  have hc := buC9
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 9) (budPos 9) (budAbs 9) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL9) h.1, R.le_trans h.2 (R.ofQ_le buH9)⟩

theorem buC10 : (geOK (budL 10) && geChOK (budL 10)) = true := by decide +kernel
theorem buL10 : Q.Le (bdq buD buDp 773162678377817) (geInfI (budL 10) 20).1 := by decide +kernel
theorem buH10 : Q.Le (geInfI (budL 10) 20).2 (bdq buD buDp 773162678377819) := by decide +kernel
/-- **`budq 10` enclosed.** -/
theorem buE10 : R.Le (R.ofQ (bdq buD buDp 773162678377817)) (budq 10) ∧ R.Le (budq 10) (R.ofQ (bdq buD buDp 773162678377819)) := by
  have hc := buC10
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 10) (budPos 10) (budAbs 10) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL10) h.1, R.le_trans h.2 (R.ofQ_le buH10)⟩


end Cx

end TDLean.Constructive
