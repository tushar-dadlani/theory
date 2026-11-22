/-
  TDLean.Constructive.CxBudEnt2 -- **W1242: the archimedean Toeplitz entries at mesh 1/4, lags 11–20, enclosed**
  (move 20, axis B).

  For each lag `l` in this range, **`Cx.buE<l>`**: `budq l = Re gwInf(cos(l z/4)·ĝ_{1/4})` lies in `[Lo/2⁵⁰, Hi/2⁵⁰]`
  (generic enclosure `Cx.geInf_in`, W1012, one Boolean check per entry; widths about `10⁻¹²`).

  Not progress on RH; RH stays open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBudEnt1

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

theorem buC11 : (geOK (budL 11) && geChOK (budL 11)) = true := by decide +kernel
theorem buL11 : Q.Le (bdq buD buDp 876383250319336) (geInfI (budL 11) 20).1 := by decide +kernel
theorem buH11 : Q.Le (geInfI (budL 11) 20).2 (bdq buD buDp 876383250319337) := by decide +kernel
/-- **`budq 11` enclosed.** -/
theorem buE11 : R.Le (R.ofQ (bdq buD buDp 876383250319336)) (budq 11) ∧ R.Le (budq 11) (R.ofQ (bdq buD buDp 876383250319337)) := by
  have hc := buC11
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 11) (budPos 11) (budAbs 11) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL11) h.1, R.le_trans h.2 (R.ofQ_le buH11)⟩

theorem buC12 : (geOK (budL 12) && geChOK (budL 12)) = true := by decide +kernel
theorem buL12 : Q.Le (bdq buD buDp 993218992649846) (geInfI (budL 12) 20).1 := by decide +kernel
theorem buH12 : Q.Le (geInfI (budL 12) 20).2 (bdq buD buDp 993218992649848) := by decide +kernel
/-- **`budq 12` enclosed.** -/
theorem buE12 : R.Le (R.ofQ (bdq buD buDp 993218992649846)) (budq 12) ∧ R.Le (budq 12) (R.ofQ (bdq buD buDp 993218992649848)) := by
  have hc := buC12
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 12) (budPos 12) (budAbs 12) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL12) h.1, R.le_trans h.2 (R.ofQ_le buH12)⟩

theorem buC13 : (geOK (budL 13) && geChOK (budL 13)) = true := by decide +kernel
theorem buL13 : Q.Le (bdq buD buDp 1125542873202592) (geInfI (budL 13) 20).1 := by decide +kernel
theorem buH13 : Q.Le (geInfI (budL 13) 20).2 (bdq buD buDp 1125542873202593) := by decide +kernel
/-- **`budq 13` enclosed.** -/
theorem buE13 : R.Le (R.ofQ (bdq buD buDp 1125542873202592)) (budq 13) ∧ R.Le (budq 13) (R.ofQ (bdq buD buDp 1125542873202593)) := by
  have hc := buC13
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 13) (budPos 13) (budAbs 13) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL13) h.1, R.le_trans h.2 (R.ofQ_le buH13)⟩

theorem buC14 : (geOK (budL 14) && geChOK (budL 14)) = true := by decide +kernel
theorem buL14 : Q.Le (bdq buD buDp 1275449016993570) (geInfI (budL 14) 20).1 := by decide +kernel
theorem buH14 : Q.Le (geInfI (budL 14) 20).2 (bdq buD buDp 1275449016993571) := by decide +kernel
/-- **`budq 14` enclosed.** -/
theorem buE14 : R.Le (R.ofQ (bdq buD buDp 1275449016993570)) (budq 14) ∧ R.Le (budq 14) (R.ofQ (bdq buD buDp 1275449016993571)) := by
  have hc := buC14
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 14) (budPos 14) (budAbs 14) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL14) h.1, R.le_trans h.2 (R.ofQ_le buH14)⟩

theorem buC15 : (geOK (budL 15) && geChOK (budL 15)) = true := by decide +kernel
theorem buL15 : Q.Le (bdq buD buDp 1445295461276492) (geInfI (budL 15) 20).1 := by decide +kernel
theorem buH15 : Q.Le (geInfI (budL 15) 20).2 (bdq buD buDp 1445295461276493) := by decide +kernel
/-- **`budq 15` enclosed.** -/
theorem buE15 : R.Le (R.ofQ (bdq buD buDp 1445295461276492)) (budq 15) ∧ R.Le (budq 15) (R.ofQ (bdq buD buDp 1445295461276493)) := by
  have hc := buC15
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 15) (budPos 15) (budAbs 15) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL15) h.1, R.le_trans h.2 (R.ofQ_le buH15)⟩

theorem buC16 : (geOK (budL 16) && geChOK (budL 16)) = true := by decide +kernel
theorem buL16 : Q.Le (bdq buD buDp 1637746288981614) (geInfI (budL 16) 20).1 := by decide +kernel
theorem buH16 : Q.Le (geInfI (budL 16) 20).2 (bdq buD buDp 1637746288981615) := by decide +kernel
/-- **`budq 16` enclosed.** -/
theorem buE16 : R.Le (R.ofQ (bdq buD buDp 1637746288981614)) (budq 16) ∧ R.Le (budq 16) (R.ofQ (bdq buD buDp 1637746288981615)) := by
  have hc := buC16
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 16) (budPos 16) (budAbs 16) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL16) h.1, R.le_trans h.2 (R.ofQ_le buH16)⟩

theorem buC17 : (geOK (budL 17) && geChOK (budL 17)) = true := by decide +kernel
theorem buL17 : Q.Le (bdq buD buDp 1855816080281082) (geInfI (budL 17) 20).1 := by decide +kernel
theorem buH17 : Q.Le (geInfI (budL 17) 20).2 (bdq buD buDp 1855816080281084) := by decide +kernel
/-- **`budq 17` enclosed.** -/
theorem buE17 : R.Le (R.ofQ (bdq buD buDp 1855816080281082)) (budq 17) ∧ R.Le (budq 17) (R.ofQ (bdq buD buDp 1855816080281084)) := by
  have hc := buC17
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 17) (budPos 17) (budAbs 17) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL17) h.1, R.le_trans h.2 (R.ofQ_le buH17)⟩

theorem buC18 : (geOK (budL 18) && geChOK (budL 18)) = true := by decide +kernel
theorem buL18 : Q.Le (bdq buD buDp 2102918548941937) (geInfI (budL 18) 20).1 := by decide +kernel
theorem buH18 : Q.Le (geInfI (budL 18) 20).2 (bdq buD buDp 2102918548941938) := by decide +kernel
/-- **`budq 18` enclosed.** -/
theorem buE18 : R.Le (R.ofQ (bdq buD buDp 2102918548941937)) (budq 18) ∧ R.Le (budq 18) (R.ofQ (bdq buD buDp 2102918548941938)) := by
  have hc := buC18
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 18) (budPos 18) (budAbs 18) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL18) h.1, R.le_trans h.2 (R.ofQ_le buH18)⟩

theorem buC19 : (geOK (budL 19) && geChOK (budL 19)) = true := by decide +kernel
theorem buL19 : Q.Le (bdq buD buDp 2382920735517196) (geInfI (budL 19) 20).1 := by decide +kernel
theorem buH19 : Q.Le (geInfI (budL 19) 20).2 (bdq buD buDp 2382920735517197) := by decide +kernel
/-- **`budq 19` enclosed.** -/
theorem buE19 : R.Le (R.ofQ (bdq buD buDp 2382920735517196)) (budq 19) ∧ R.Le (budq 19) (R.ofQ (bdq buD buDp 2382920735517197)) := by
  have hc := buC19
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 19) (budPos 19) (budAbs 19) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL19) h.1, R.le_trans h.2 (R.ofQ_le buH19)⟩

theorem buC20 : (geOK (budL 20) && geChOK (budL 20)) = true := by decide +kernel
theorem buL20 : Q.Le (bdq buD buDp 2700203927286470) (geInfI (budL 20) 20).1 := by decide +kernel
theorem buH20 : Q.Le (geInfI (budL 20) 20).2 (bdq buD buDp 2700203927286472) := by decide +kernel
/-- **`budq 20` enclosed.** -/
theorem buE20 : R.Le (R.ofQ (bdq buD buDp 2700203927286470)) (budq 20) ∧ R.Le (budq 20) (R.ofQ (bdq buD buDp 2700203927286472)) := by
  have hc := buC20
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 20) (budPos 20) (budAbs 20) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL20) h.1, R.le_trans h.2 (R.ofQ_le buH20)⟩


end Cx

end TDLean.Constructive
