/-
  TDLean.Constructive.CxBudEnt3 -- **W1243: the archimedean Toeplitz entries at mesh 1/4, lags 21–30, enclosed**
  (move 20, axis B).

  For each lag `l` in this range, **`Cx.buE<l>`**: `budq l = Re gwInf(cos(l z/4)·ĝ_{1/4})` lies in `[Lo/2⁵⁰, Hi/2⁵⁰]`
  (generic enclosure `Cx.geInf_in`, W1012, one Boolean check per entry; widths about `10⁻¹²`).

  Not progress on RH; RH stays open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBudEnt2

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

theorem buC21 : (geOK (budL 21) && geChOK (budL 21)) = true := by decide +kernel
theorem buL21 : Q.Le (bdq buD buDp 3059732428801243) (geInfI (budL 21) 20).1 := by decide +kernel
theorem buH21 : Q.Le (geInfI (budL 21) 20).2 (bdq buD buDp 3059732428801244) := by decide +kernel
/-- **`budq 21` enclosed.** -/
theorem buE21 : R.Le (R.ofQ (bdq buD buDp 3059732428801243)) (budq 21) ∧ R.Le (budq 21) (R.ofQ (bdq buD buDp 3059732428801244)) := by
  have hc := buC21
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 21) (budPos 21) (budAbs 21) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL21) h.1, R.le_trans h.2 (R.ofQ_le buH21)⟩

theorem buC22 : (geOK (budL 22) && geChOK (budL 22)) = true := by decide +kernel
theorem buL22 : Q.Le (bdq buD buDp 3467131349837010) (geInfI (budL 22) 20).1 := by decide +kernel
theorem buH22 : Q.Le (geInfI (budL 22) 20).2 (bdq buD buDp 3467131349837011) := by decide +kernel
/-- **`budq 22` enclosed.** -/
theorem buE22 : R.Le (R.ofQ (bdq buD buDp 3467131349837010)) (budq 22) ∧ R.Le (budq 22) (R.ofQ (bdq buD buDp 3467131349837011)) := by
  have hc := buC22
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 22) (budPos 22) (budAbs 22) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL22) h.1, R.le_trans h.2 (R.ofQ_le buH22)⟩

theorem buC23 : (geOK (budL 23) && geChOK (budL 23)) = true := by decide +kernel
theorem buL23 : Q.Le (bdq buD buDp 3928774676236534) (geInfI (budL 23) 20).1 := by decide +kernel
theorem buH23 : Q.Le (geInfI (budL 23) 20).2 (bdq buD buDp 3928774676236536) := by decide +kernel
/-- **`budq 23` enclosed.** -/
theorem buE23 : R.Le (R.ofQ (bdq buD buDp 3928774676236534)) (budq 23) ∧ R.Le (budq 23) (R.ofQ (bdq buD buDp 3928774676236536)) := by
  have hc := buC23
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 23) (budPos 23) (budAbs 23) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL23) h.1, R.le_trans h.2 (R.ofQ_le buH23)⟩

theorem buC24 : (geOK (budL 24) && geChOK (budL 24)) = true := by decide +kernel
theorem buL24 : Q.Le (bdq buD buDp 4451885027429328) (geInfI (budL 24) 20).1 := by decide +kernel
theorem buH24 : Q.Le (geInfI (budL 24) 20).2 (bdq buD buDp 4451885027429332) := by decide +kernel
/-- **`budq 24` enclosed.** -/
theorem buE24 : R.Le (R.ofQ (bdq buD buDp 4451885027429328)) (budq 24) ∧ R.Le (budq 24) (R.ofQ (bdq buD buDp 4451885027429332)) := by
  have hc := buC24
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 24) (budPos 24) (budAbs 24) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL24) h.1, R.le_trans h.2 (R.ofQ_le buH24)⟩

theorem buC25 : (geOK (budL 25) && geChOK (budL 25)) = true := by decide +kernel
theorem buL25 : Q.Le (bdq buD buDp 5044646675206732) (geInfI (budL 25) 20).1 := by decide +kernel
theorem buH25 : Q.Le (geInfI (budL 25) 20).2 (bdq buD buDp 5044646675206740) := by decide +kernel
/-- **`budq 25` enclosed.** -/
theorem buE25 : R.Le (R.ofQ (bdq buD buDp 5044646675206732)) (budq 25) ∧ R.Le (budq 25) (R.ofQ (bdq buD buDp 5044646675206740)) := by
  have hc := buC25
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 25) (budPos 25) (budAbs 25) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL25) h.1, R.le_trans h.2 (R.ofQ_le buH25)⟩

theorem buC26 : (geOK (budL 26) && geChOK (budL 26)) = true := by decide +kernel
theorem buL26 : Q.Le (bdq buD buDp 5716333599372354) (geInfI (budL 26) 20).1 := by decide +kernel
theorem buH26 : Q.Le (geInfI (budL 26) 20).2 (bdq buD buDp 5716333599372365) := by decide +kernel
/-- **`budq 26` enclosed.** -/
theorem buE26 : R.Le (R.ofQ (bdq buD buDp 5716333599372354)) (budq 26) ∧ R.Le (budq 26) (R.ofQ (bdq buD buDp 5716333599372365)) := by
  have hc := buC26
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 26) (budPos 26) (budAbs 26) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL26) h.1, R.le_trans h.2 (R.ofQ_le buH26)⟩

theorem buC27 : (geOK (budL 27) && geChOK (budL 27)) = true := by decide +kernel
theorem buL27 : Q.Le (bdq buD buDp 6477454587703545) (geInfI (budL 27) 20).1 := by decide +kernel
theorem buH27 : Q.Le (geInfI (budL 27) 20).2 (bdq buD buDp 6477454587703556) := by decide +kernel
/-- **`budq 27` enclosed.** -/
theorem buE27 : R.Le (R.ofQ (bdq buD buDp 6477454587703545)) (budq 27) ∧ R.Le (budq 27) (R.ofQ (bdq buD buDp 6477454587703556)) := by
  have hc := buC27
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 27) (budPos 27) (budAbs 27) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL27) h.1, R.le_trans h.2 (R.ofQ_le buH27)⟩

theorem buC28 : (geOK (budL 28) && geChOK (budL 28)) = true := by decide +kernel
theorem buL28 : Q.Le (bdq buD buDp 7339917652483161) (geInfI (budL 28) 20).1 := by decide +kernel
theorem buH28 : Q.Le (geInfI (budL 28) 20).2 (bdq buD buDp 7339917652483172) := by decide +kernel
/-- **`budq 28` enclosed.** -/
theorem buE28 : R.Le (R.ofQ (bdq buD buDp 7339917652483161)) (budq 28) ∧ R.Le (budq 28) (R.ofQ (bdq buD buDp 7339917652483172)) := by
  have hc := buC28
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 28) (budPos 28) (budAbs 28) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL28) h.1, R.le_trans h.2 (R.ofQ_le buH28)⟩

theorem buC29 : (geOK (budL 29) && geChOK (budL 29)) = true := by decide +kernel
theorem buL29 : Q.Le (bdq buD buDp 8317216337090617) (geInfI (budL 29) 20).1 := by decide +kernel
theorem buH29 : Q.Le (geInfI (budL 29) 20).2 (bdq buD buDp 8317216337090628) := by decide +kernel
/-- **`budq 29` enclosed.** -/
theorem buE29 : R.Le (R.ofQ (bdq buD buDp 8317216337090617)) (budq 29) ∧ R.Le (budq 29) (R.ofQ (bdq buD buDp 8317216337090628)) := by
  have hc := buC29
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 29) (budPos 29) (budAbs 29) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL29) h.1, R.le_trans h.2 (R.ofQ_le buH29)⟩

theorem buC30 : (geOK (budL 30) && geChOK (budL 30)) = true := by decide +kernel
theorem buL30 : Q.Le (bdq buD buDp 9424640828091959) (geInfI (budL 30) 20).1 := by decide +kernel
theorem buH30 : Q.Le (geInfI (budL 30) 20).2 (bdq buD buDp 9424640828091970) := by decide +kernel
/-- **`budq 30` enclosed.** -/
theorem buE30 : R.Le (R.ofQ (bdq buD buDp 9424640828091959)) (budq 30) ∧ R.Le (budq 30) (R.ofQ (bdq buD buDp 9424640828091970)) := by
  have hc := buC30
  simp only [Bool.and_eq_true] at hc
  have h := (geInf_in (budS 30) (budPos 30) (budAbs 30) 20 hc.1 hc.2).1
  exact ⟨R.le_trans (R.ofQ_le buL30) h.1, R.le_trans h.2 (R.ofQ_le buH30)⟩

/-- The entry boxes as lists (units `2⁻⁵⁰`). -/
def budLo : List Int := [45746235684285, (-39537065770040), 159635036470212, 273237539684403, 342416623733655, 402629776077176, 463337405216380, 528624800936331, 600873301584987, 681856866620709, 773162678377817, 876383250319336, 993218992649846, 1125542873202592, 1275449016993570, 1445295461276492, 1637746288981614, 1855816080281082, 2102918548941937, 2382920735517196, 2700203927286470, 3059732428801243, 3467131349837010, 3928774676236534, 4451885027429328, 5044646675206732, 5716333599372354, 6477454587703545, 7339917652483161, 8317216337090617, 9424640828091959]
def budHi : List Int := [45746235684656, (-39537065769728), 159635036470377, 273237539684443, 342416623733656, 402629776077177, 463337405216381, 528624800936332, 600873301584988, 681856866620710, 773162678377819, 876383250319337, 993218992649848, 1125542873202593, 1275449016993571, 1445295461276493, 1637746288981615, 1855816080281084, 2102918548941938, 2382920735517197, 2700203927286472, 3059732428801244, 3467131349837011, 3928774676236536, 4451885027429332, 5044646675206740, 5716333599372365, 6477454587703556, 7339917652483172, 8317216337090628, 9424640828091970]

/-- **All 31 entries `budq l`, `l ≤ 30`, in their boxes.** -/
theorem budBox (l : Nat) (hl : l < 31) :
    R.Le (R.ofQ (bdq buD buDp (budLo.getD l 0))) (budq l) ∧ R.Le (budq l) (R.ofQ (bdq buD buDp (budHi.getD l 0))) :=
  match l, hl with
  | 0, _ => buE0
  | 1, _ => buE1
  | 2, _ => buE2
  | 3, _ => buE3
  | 4, _ => buE4
  | 5, _ => buE5
  | 6, _ => buE6
  | 7, _ => buE7
  | 8, _ => buE8
  | 9, _ => buE9
  | 10, _ => buE10
  | 11, _ => buE11
  | 12, _ => buE12
  | 13, _ => buE13
  | 14, _ => buE14
  | 15, _ => buE15
  | 16, _ => buE16
  | 17, _ => buE17
  | 18, _ => buE18
  | 19, _ => buE19
  | 20, _ => buE20
  | 21, _ => buE21
  | 22, _ => buE22
  | 23, _ => buE23
  | 24, _ => buE24
  | 25, _ => buE25
  | 26, _ => buE26
  | 27, _ => buE27
  | 28, _ => buE28
  | 29, _ => buE29
  | 30, _ => buE30
  | n + 31, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 31 n))


end Cx

end TDLean.Constructive
