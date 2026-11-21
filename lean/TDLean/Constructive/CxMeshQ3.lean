/-
  TDLean.Constructive.CxMeshQ3 -- **W1128: the mesh entry `qM 3` enclosed**
  (move 16, hypothesis H1; mesh 1, the weight `cos(3z)·ĝ(z)`, frequencies 1…5).

  * generic: `Cx.prIf`, `Cx.prf_spec`, **`Cx.gWArith_fun`** (the list certificate of W1126 as a function of `m`, one
    kernel check per entry: a single check over 149 entries exceeds the 8 GB cap);
  * `Cx.mQ3c`: the prime certificate (`n ≤ 149`; prime powers carry log brackets), one check per entry;
  * **`Cx.qM3_in`**: `qM 3 ∈ [mQ3L, mQ3U]` via `Cx.qM_mesh`, `Cx.gWArith_fun` (archimedean part by
    `Cx.geInf_in`). mpmath: `0.0002681522247318479`. Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMeshQ2

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

/-! ## Certificates as functions of `m` (one kernel check per entry) -/

def prIf (S : Spec) (cert : Nat → PEnt) : Nat → Q × Q
  | 0 => (0, 0)
  | n + 1 => iva (prIf S cert n) (entI S (cert n))

theorem prf_spec (S : Spec) (cert : Nat → PEnt) : ∀ N, (∀ m, m < N → entOK S m (cert m) = true) →
    (∀ m, m < N → Eqv (gwPrimeT S.adm m) (ofR (pT1r S m))) ∧ InIv (sR S N) (prIf S cert N)
  | 0, _ => ⟨fun m hm => absurd hm (Nat.not_lt_zero m), const_in 0⟩
  | N + 1, h => by
    have ih := prf_spec S cert N (fun m hm => h m (Nat.lt_succ_of_lt hm))
    have he := pent_spec S N (cert N) (h N (Nat.lt_succ_self N))
    refine ⟨fun m hm => ?_, iva_spec ih.2 he.1⟩
    rcases Nat.lt_or_ge m N with h1 | h1
    · exact ih.1 m h1
    · have : m = N := Nat.le_antisymm (Nat.le_of_lt_succ hm) h1
      subst this; exact he.2

theorem ltS {P : Nat → Prop} {N : Nat} (h : ∀ m, m < N → P m) (hN : P N) : ∀ m, m < N + 1 → P m := fun m hm => by
  rcases Nat.lt_or_ge m N with h1 | h1
  · exact h m h1
  · have : m = N := Nat.le_antisymm (Nat.le_of_lt_succ hm) h1
    subst this; exact hN

theorem lt0 {P : Nat → Prop} : ∀ m, m < 0 → P m := fun m hm => absurd hm (Nat.not_lt_zero m)

/-- **`Re gWArith S.adm` in a certified interval** from a function-form prime certificate. -/
theorem gWArith_fun (S : Spec) (hp : SpecPos S.L) {B : Nat} (hB : Q.Le (spAbsq S.L) (mq B)) (mG : Nat)
    (hL : geOK S.L = true) (hC : geChOK S.L = true) (cert : Nat → PEnt) (N : Nat)
    (h : ∀ m, m < N + 1 → entOK S m (cert m) = true)
    {c : Q} (hk : knotB S.L c = true) (hc : R.Le (R.exp (R.ofQ c)) (R.ofQ (mq (N + 1)))) :
    InIv (gWArith S.adm).re (iva (geInfI S.L mG) (ivNegR (ivMulR (2, 2) (prIf S cert (N + 1))))) ∧
      R.Eqv (gWArith S.adm).im (R.ofQ 0) := by
  have hi := geInf_in S hp hB mG hL hC
  have hr := prf_spec S cert (N + 1) h
  have hz : ∀ m, N < m → Eqv (gwPrimeT S.adm m) (ofR (R.ofQ 0)) := fun m hm =>
    spPrimeT_zero S m (knot_of (R.le_trans (lnat_geQ hc) (R.lnat_le (Nat.le_of_lt hm))) S.L hk)
  have hl : Eqv (gwLam S.adm) (ofR (sR S (N + 1))) :=
    eqv_trans (gwLam_sum S.adm hz) (dsum_sR S N (fun m hm => hr.1 m (Nat.lt_succ_of_le hm)))
  have he := gWArith_list_eqv S.adm _ _ hi.2 (R.eqv_refl _) hl
  exact ⟨inIv_respects (R.eqv_symm he.1) (iva_spec hi.1 (iv_in_negR (ivMulR_spec (const_in _) hr.2))), he.2⟩

def mQ3c : Nat → PEnt
  | 1 => .pp 2 (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩) (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩)
  | 2 => .pp 3 (⟨1098612288668109, 1000000000000000, by decide⟩, ⟨1098612288668110, 1000000000000000, by decide⟩) (⟨1098612288668109, 1000000000000000, by decide⟩, ⟨1098612288668110, 1000000000000000, by decide⟩)
  | 3 => .pp 2 (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩) (⟨1386294361119890, 1000000000000000, by decide⟩, ⟨1386294361119891, 1000000000000000, by decide⟩)
  | 4 => .pp 5 (⟨1609437912434100, 1000000000000000, by decide⟩, ⟨1609437912434101, 1000000000000000, by decide⟩) (⟨1609437912434100, 1000000000000000, by decide⟩, ⟨1609437912434101, 1000000000000000, by decide⟩)
  | 6 => .pp 7 (⟨1945910149055313, 1000000000000000, by decide⟩, ⟨1945910149055314, 1000000000000000, by decide⟩) (⟨1945910149055313, 1000000000000000, by decide⟩, ⟨1945910149055314, 1000000000000000, by decide⟩)
  | 7 => .pp 2 (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩) (⟨2079441541679835, 1000000000000000, by decide⟩, ⟨2079441541679836, 1000000000000000, by decide⟩)
  | 8 => .pp 3 (⟨1098612288668109, 1000000000000000, by decide⟩, ⟨1098612288668110, 1000000000000000, by decide⟩) (⟨2197224577336219, 1000000000000000, by decide⟩, ⟨2197224577336220, 1000000000000000, by decide⟩)
  | 10 => .pp 11 (⟨2397895272798370, 1000000000000000, by decide⟩, ⟨2397895272798371, 1000000000000000, by decide⟩) (⟨2397895272798370, 1000000000000000, by decide⟩, ⟨2397895272798371, 1000000000000000, by decide⟩)
  | 12 => .pp 13 (⟨2564949357461536, 1000000000000000, by decide⟩, ⟨2564949357461537, 1000000000000000, by decide⟩) (⟨2564949357461536, 1000000000000000, by decide⟩, ⟨2564949357461537, 1000000000000000, by decide⟩)
  | 15 => .pp 2 (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩) (⟨2772588722239781, 1000000000000000, by decide⟩, ⟨2772588722239782, 1000000000000000, by decide⟩)
  | 16 => .pp 17 (⟨2833213344056216, 1000000000000000, by decide⟩, ⟨2833213344056217, 1000000000000000, by decide⟩) (⟨2833213344056216, 1000000000000000, by decide⟩, ⟨2833213344056217, 1000000000000000, by decide⟩)
  | 18 => .pp 19 (⟨2944438979166440, 1000000000000000, by decide⟩, ⟨2944438979166441, 1000000000000000, by decide⟩) (⟨2944438979166440, 1000000000000000, by decide⟩, ⟨2944438979166441, 1000000000000000, by decide⟩)
  | 22 => .pp 23 (⟨3135494215929149, 1000000000000000, by decide⟩, ⟨3135494215929150, 1000000000000000, by decide⟩) (⟨3135494215929149, 1000000000000000, by decide⟩, ⟨3135494215929150, 1000000000000000, by decide⟩)
  | 24 => .pp 5 (⟨1609437912434100, 1000000000000000, by decide⟩, ⟨1609437912434101, 1000000000000000, by decide⟩) (⟨3218875824868200, 1000000000000000, by decide⟩, ⟨3218875824868201, 1000000000000000, by decide⟩)
  | 26 => .pp 3 (⟨1098612288668109, 1000000000000000, by decide⟩, ⟨1098612288668110, 1000000000000000, by decide⟩) (⟨3295836866004329, 1000000000000000, by decide⟩, ⟨3295836866004330, 1000000000000000, by decide⟩)
  | 28 => .pp 29 (⟨3367295829986474, 1000000000000000, by decide⟩, ⟨3367295829986475, 1000000000000000, by decide⟩) (⟨3367295829986474, 1000000000000000, by decide⟩, ⟨3367295829986475, 1000000000000000, by decide⟩)
  | 30 => .pp 31 (⟨3433987204485146, 1000000000000000, by decide⟩, ⟨3433987204485147, 1000000000000000, by decide⟩) (⟨3433987204485146, 1000000000000000, by decide⟩, ⟨3433987204485147, 1000000000000000, by decide⟩)
  | 31 => .pp 2 (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩) (⟨3465735902799726, 1000000000000000, by decide⟩, ⟨3465735902799727, 1000000000000000, by decide⟩)
  | 36 => .pp 37 (⟨3610917912644224, 1000000000000000, by decide⟩, ⟨3610917912644225, 1000000000000000, by decide⟩) (⟨3610917912644224, 1000000000000000, by decide⟩, ⟨3610917912644225, 1000000000000000, by decide⟩)
  | 40 => .pp 41 (⟨3713572066704307, 1000000000000000, by decide⟩, ⟨3713572066704308, 1000000000000000, by decide⟩) (⟨3713572066704307, 1000000000000000, by decide⟩, ⟨3713572066704308, 1000000000000000, by decide⟩)
  | 42 => .pp 43 (⟨3761200115693562, 1000000000000000, by decide⟩, ⟨3761200115693563, 1000000000000000, by decide⟩) (⟨3761200115693562, 1000000000000000, by decide⟩, ⟨3761200115693563, 1000000000000000, by decide⟩)
  | 46 => .pp 47 (⟨3850147601710058, 1000000000000000, by decide⟩, ⟨3850147601710059, 1000000000000000, by decide⟩) (⟨3850147601710058, 1000000000000000, by decide⟩, ⟨3850147601710059, 1000000000000000, by decide⟩)
  | 48 => .pp 7 (⟨1945910149055313, 1000000000000000, by decide⟩, ⟨1945910149055314, 1000000000000000, by decide⟩) (⟨3891820298110626, 1000000000000000, by decide⟩, ⟨3891820298110627, 1000000000000000, by decide⟩)
  | 52 => .pp 53 (⟨3970291913552121, 1000000000000000, by decide⟩, ⟨3970291913552122, 1000000000000000, by decide⟩) (⟨3970291913552121, 1000000000000000, by decide⟩, ⟨3970291913552122, 1000000000000000, by decide⟩)
  | 58 => .pp 59 (⟨4077537443905719, 1000000000000000, by decide⟩, ⟨4077537443905720, 1000000000000000, by decide⟩) (⟨4077537443905719, 1000000000000000, by decide⟩, ⟨4077537443905720, 1000000000000000, by decide⟩)
  | 60 => .pp 61 (⟨4110873864173311, 1000000000000000, by decide⟩, ⟨4110873864173312, 1000000000000000, by decide⟩) (⟨4110873864173311, 1000000000000000, by decide⟩, ⟨4110873864173312, 1000000000000000, by decide⟩)
  | 63 => .pp 2 (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩) (⟨4158883083359671, 1000000000000000, by decide⟩, ⟨4158883083359672, 1000000000000000, by decide⟩)
  | 66 => .pp 67 (⟨4204692619390966, 1000000000000000, by decide⟩, ⟨4204692619390967, 1000000000000000, by decide⟩) (⟨4204692619390966, 1000000000000000, by decide⟩, ⟨4204692619390967, 1000000000000000, by decide⟩)
  | 70 => .pp 71 (⟨4262679877041315, 1000000000000000, by decide⟩, ⟨4262679877041316, 1000000000000000, by decide⟩) (⟨4262679877041315, 1000000000000000, by decide⟩, ⟨4262679877041316, 1000000000000000, by decide⟩)
  | 72 => .pp 73 (⟨4290459441148391, 1000000000000000, by decide⟩, ⟨4290459441148392, 1000000000000000, by decide⟩) (⟨4290459441148391, 1000000000000000, by decide⟩, ⟨4290459441148392, 1000000000000000, by decide⟩)
  | 78 => .pp 79 (⟨4369447852467021, 1000000000000000, by decide⟩, ⟨4369447852467022, 1000000000000000, by decide⟩) (⟨4369447852467021, 1000000000000000, by decide⟩, ⟨4369447852467022, 1000000000000000, by decide⟩)
  | 80 => .pp 3 (⟨1098612288668109, 1000000000000000, by decide⟩, ⟨1098612288668110, 1000000000000000, by decide⟩) (⟨4394449154672438, 1000000000000000, by decide⟩, ⟨4394449154672439, 1000000000000000, by decide⟩)
  | 82 => .pp 83 (⟨4418840607796597, 1000000000000000, by decide⟩, ⟨4418840607796598, 1000000000000000, by decide⟩) (⟨4418840607796597, 1000000000000000, by decide⟩, ⟨4418840607796598, 1000000000000000, by decide⟩)
  | 88 => .pp 89 (⟨4488636369732139, 1000000000000000, by decide⟩, ⟨4488636369732140, 1000000000000000, by decide⟩) (⟨4488636369732139, 1000000000000000, by decide⟩, ⟨4488636369732140, 1000000000000000, by decide⟩)
  | 96 => .pp 97 (⟨4574710978503382, 1000000000000000, by decide⟩, ⟨4574710978503383, 1000000000000000, by decide⟩) (⟨4574710978503382, 1000000000000000, by decide⟩, ⟨4574710978503383, 1000000000000000, by decide⟩)
  | 100 => .pp 101 (⟨4615120516841259, 1000000000000000, by decide⟩, ⟨4615120516841260, 1000000000000000, by decide⟩) (⟨4615120516841259, 1000000000000000, by decide⟩, ⟨4615120516841260, 1000000000000000, by decide⟩)
  | 102 => .pp 103 (⟨4634728988229635, 1000000000000000, by decide⟩, ⟨4634728988229636, 1000000000000000, by decide⟩) (⟨4634728988229635, 1000000000000000, by decide⟩, ⟨4634728988229636, 1000000000000000, by decide⟩)
  | 106 => .pp 107 (⟨4672828834461906, 1000000000000000, by decide⟩, ⟨4672828834461907, 1000000000000000, by decide⟩) (⟨4672828834461906, 1000000000000000, by decide⟩, ⟨4672828834461907, 1000000000000000, by decide⟩)
  | 108 => .pp 109 (⟨4691347882229143, 1000000000000000, by decide⟩, ⟨4691347882229144, 1000000000000000, by decide⟩) (⟨4691347882229143, 1000000000000000, by decide⟩, ⟨4691347882229144, 1000000000000000, by decide⟩)
  | 112 => .pp 113 (⟨4727387818712340, 1000000000000000, by decide⟩, ⟨4727387818712341, 1000000000000000, by decide⟩) (⟨4727387818712340, 1000000000000000, by decide⟩, ⟨4727387818712341, 1000000000000000, by decide⟩)
  | 120 => .pp 11 (⟨2397895272798370, 1000000000000000, by decide⟩, ⟨2397895272798371, 1000000000000000, by decide⟩) (⟨4795790545596741, 1000000000000000, by decide⟩, ⟨4795790545596742, 1000000000000000, by decide⟩)
  | 124 => .pp 5 (⟨1609437912434100, 1000000000000000, by decide⟩, ⟨1609437912434101, 1000000000000000, by decide⟩) (⟨4828313737302301, 1000000000000000, by decide⟩, ⟨4828313737302302, 1000000000000000, by decide⟩)
  | 126 => .pp 127 (⟨4844187086458591, 1000000000000000, by decide⟩, ⟨4844187086458592, 1000000000000000, by decide⟩) (⟨4844187086458591, 1000000000000000, by decide⟩, ⟨4844187086458592, 1000000000000000, by decide⟩)
  | 127 => .pp 2 (⟨693147180559945, 1000000000000000, by decide⟩, ⟨693147180559946, 1000000000000000, by decide⟩) (⟨4852030263919617, 1000000000000000, by decide⟩, ⟨4852030263919618, 1000000000000000, by decide⟩)
  | 130 => .pp 131 (⟨4875197323201151, 1000000000000000, by decide⟩, ⟨4875197323201152, 1000000000000000, by decide⟩) (⟨4875197323201151, 1000000000000000, by decide⟩, ⟨4875197323201152, 1000000000000000, by decide⟩)
  | 136 => .pp 137 (⟨4919980925828124, 1000000000000000, by decide⟩, ⟨4919980925828125, 1000000000000000, by decide⟩) (⟨4919980925828124, 1000000000000000, by decide⟩, ⟨4919980925828125, 1000000000000000, by decide⟩)
  | 138 => .pp 139 (⟨4934473933130691, 1000000000000000, by decide⟩, ⟨4934473933130692, 1000000000000000, by decide⟩) (⟨4934473933130691, 1000000000000000, by decide⟩, ⟨4934473933130692, 1000000000000000, by decide⟩)
  | 148 => .pp 149 (⟨5003946305945459, 1000000000000000, by decide⟩, ⟨5003946305945460, 1000000000000000, by decide⟩) (⟨5003946305945459, 1000000000000000, by decide⟩, ⟨5003946305945460, 1000000000000000, by decide⟩)
  | _ => .z

theorem mQ3e0 : entOK (meshW 1) 0 (mQ3c 0) = true := by decide +kernel
theorem mQ3e1 : entOK (meshW 1) 1 (mQ3c 1) = true := by decide +kernel
theorem mQ3e2 : entOK (meshW 1) 2 (mQ3c 2) = true := by decide +kernel
theorem mQ3e3 : entOK (meshW 1) 3 (mQ3c 3) = true := by decide +kernel
theorem mQ3e4 : entOK (meshW 1) 4 (mQ3c 4) = true := by decide +kernel
theorem mQ3e5 : entOK (meshW 1) 5 (mQ3c 5) = true := by decide +kernel
theorem mQ3e6 : entOK (meshW 1) 6 (mQ3c 6) = true := by decide +kernel
theorem mQ3e7 : entOK (meshW 1) 7 (mQ3c 7) = true := by decide +kernel
theorem mQ3e8 : entOK (meshW 1) 8 (mQ3c 8) = true := by decide +kernel
theorem mQ3e9 : entOK (meshW 1) 9 (mQ3c 9) = true := by decide +kernel
theorem mQ3e10 : entOK (meshW 1) 10 (mQ3c 10) = true := by decide +kernel
theorem mQ3e11 : entOK (meshW 1) 11 (mQ3c 11) = true := by decide +kernel
theorem mQ3e12 : entOK (meshW 1) 12 (mQ3c 12) = true := by decide +kernel
theorem mQ3e13 : entOK (meshW 1) 13 (mQ3c 13) = true := by decide +kernel
theorem mQ3e14 : entOK (meshW 1) 14 (mQ3c 14) = true := by decide +kernel
theorem mQ3e15 : entOK (meshW 1) 15 (mQ3c 15) = true := by decide +kernel
theorem mQ3e16 : entOK (meshW 1) 16 (mQ3c 16) = true := by decide +kernel
theorem mQ3e17 : entOK (meshW 1) 17 (mQ3c 17) = true := by decide +kernel
theorem mQ3e18 : entOK (meshW 1) 18 (mQ3c 18) = true := by decide +kernel
theorem mQ3e19 : entOK (meshW 1) 19 (mQ3c 19) = true := by decide +kernel
theorem mQ3e20 : entOK (meshW 1) 20 (mQ3c 20) = true := by decide +kernel
theorem mQ3e21 : entOK (meshW 1) 21 (mQ3c 21) = true := by decide +kernel
theorem mQ3e22 : entOK (meshW 1) 22 (mQ3c 22) = true := by decide +kernel
theorem mQ3e23 : entOK (meshW 1) 23 (mQ3c 23) = true := by decide +kernel
theorem mQ3e24 : entOK (meshW 1) 24 (mQ3c 24) = true := by decide +kernel
theorem mQ3e25 : entOK (meshW 1) 25 (mQ3c 25) = true := by decide +kernel
theorem mQ3e26 : entOK (meshW 1) 26 (mQ3c 26) = true := by decide +kernel
theorem mQ3e27 : entOK (meshW 1) 27 (mQ3c 27) = true := by decide +kernel
theorem mQ3e28 : entOK (meshW 1) 28 (mQ3c 28) = true := by decide +kernel
theorem mQ3e29 : entOK (meshW 1) 29 (mQ3c 29) = true := by decide +kernel
theorem mQ3e30 : entOK (meshW 1) 30 (mQ3c 30) = true := by decide +kernel
theorem mQ3e31 : entOK (meshW 1) 31 (mQ3c 31) = true := by decide +kernel
theorem mQ3e32 : entOK (meshW 1) 32 (mQ3c 32) = true := by decide +kernel
theorem mQ3e33 : entOK (meshW 1) 33 (mQ3c 33) = true := by decide +kernel
theorem mQ3e34 : entOK (meshW 1) 34 (mQ3c 34) = true := by decide +kernel
theorem mQ3e35 : entOK (meshW 1) 35 (mQ3c 35) = true := by decide +kernel
theorem mQ3e36 : entOK (meshW 1) 36 (mQ3c 36) = true := by decide +kernel
theorem mQ3e37 : entOK (meshW 1) 37 (mQ3c 37) = true := by decide +kernel
theorem mQ3e38 : entOK (meshW 1) 38 (mQ3c 38) = true := by decide +kernel
theorem mQ3e39 : entOK (meshW 1) 39 (mQ3c 39) = true := by decide +kernel
theorem mQ3e40 : entOK (meshW 1) 40 (mQ3c 40) = true := by decide +kernel
theorem mQ3e41 : entOK (meshW 1) 41 (mQ3c 41) = true := by decide +kernel
theorem mQ3e42 : entOK (meshW 1) 42 (mQ3c 42) = true := by decide +kernel
theorem mQ3e43 : entOK (meshW 1) 43 (mQ3c 43) = true := by decide +kernel
theorem mQ3e44 : entOK (meshW 1) 44 (mQ3c 44) = true := by decide +kernel
theorem mQ3e45 : entOK (meshW 1) 45 (mQ3c 45) = true := by decide +kernel
theorem mQ3e46 : entOK (meshW 1) 46 (mQ3c 46) = true := by decide +kernel
theorem mQ3e47 : entOK (meshW 1) 47 (mQ3c 47) = true := by decide +kernel
theorem mQ3e48 : entOK (meshW 1) 48 (mQ3c 48) = true := by decide +kernel
theorem mQ3e49 : entOK (meshW 1) 49 (mQ3c 49) = true := by decide +kernel
theorem mQ3e50 : entOK (meshW 1) 50 (mQ3c 50) = true := by decide +kernel
theorem mQ3e51 : entOK (meshW 1) 51 (mQ3c 51) = true := by decide +kernel
theorem mQ3e52 : entOK (meshW 1) 52 (mQ3c 52) = true := by decide +kernel
theorem mQ3e53 : entOK (meshW 1) 53 (mQ3c 53) = true := by decide +kernel
theorem mQ3e54 : entOK (meshW 1) 54 (mQ3c 54) = true := by decide +kernel
theorem mQ3e55 : entOK (meshW 1) 55 (mQ3c 55) = true := by decide +kernel
theorem mQ3e56 : entOK (meshW 1) 56 (mQ3c 56) = true := by decide +kernel
theorem mQ3e57 : entOK (meshW 1) 57 (mQ3c 57) = true := by decide +kernel
theorem mQ3e58 : entOK (meshW 1) 58 (mQ3c 58) = true := by decide +kernel
theorem mQ3e59 : entOK (meshW 1) 59 (mQ3c 59) = true := by decide +kernel
theorem mQ3e60 : entOK (meshW 1) 60 (mQ3c 60) = true := by decide +kernel
theorem mQ3e61 : entOK (meshW 1) 61 (mQ3c 61) = true := by decide +kernel
theorem mQ3e62 : entOK (meshW 1) 62 (mQ3c 62) = true := by decide +kernel
theorem mQ3e63 : entOK (meshW 1) 63 (mQ3c 63) = true := by decide +kernel
theorem mQ3e64 : entOK (meshW 1) 64 (mQ3c 64) = true := by decide +kernel
theorem mQ3e65 : entOK (meshW 1) 65 (mQ3c 65) = true := by decide +kernel
theorem mQ3e66 : entOK (meshW 1) 66 (mQ3c 66) = true := by decide +kernel
theorem mQ3e67 : entOK (meshW 1) 67 (mQ3c 67) = true := by decide +kernel
theorem mQ3e68 : entOK (meshW 1) 68 (mQ3c 68) = true := by decide +kernel
theorem mQ3e69 : entOK (meshW 1) 69 (mQ3c 69) = true := by decide +kernel
theorem mQ3e70 : entOK (meshW 1) 70 (mQ3c 70) = true := by decide +kernel
theorem mQ3e71 : entOK (meshW 1) 71 (mQ3c 71) = true := by decide +kernel
theorem mQ3e72 : entOK (meshW 1) 72 (mQ3c 72) = true := by decide +kernel
theorem mQ3e73 : entOK (meshW 1) 73 (mQ3c 73) = true := by decide +kernel
theorem mQ3e74 : entOK (meshW 1) 74 (mQ3c 74) = true := by decide +kernel
theorem mQ3e75 : entOK (meshW 1) 75 (mQ3c 75) = true := by decide +kernel
theorem mQ3e76 : entOK (meshW 1) 76 (mQ3c 76) = true := by decide +kernel
theorem mQ3e77 : entOK (meshW 1) 77 (mQ3c 77) = true := by decide +kernel
theorem mQ3e78 : entOK (meshW 1) 78 (mQ3c 78) = true := by decide +kernel
theorem mQ3e79 : entOK (meshW 1) 79 (mQ3c 79) = true := by decide +kernel
theorem mQ3e80 : entOK (meshW 1) 80 (mQ3c 80) = true := by decide +kernel
theorem mQ3e81 : entOK (meshW 1) 81 (mQ3c 81) = true := by decide +kernel
theorem mQ3e82 : entOK (meshW 1) 82 (mQ3c 82) = true := by decide +kernel
theorem mQ3e83 : entOK (meshW 1) 83 (mQ3c 83) = true := by decide +kernel
theorem mQ3e84 : entOK (meshW 1) 84 (mQ3c 84) = true := by decide +kernel
theorem mQ3e85 : entOK (meshW 1) 85 (mQ3c 85) = true := by decide +kernel
theorem mQ3e86 : entOK (meshW 1) 86 (mQ3c 86) = true := by decide +kernel
theorem mQ3e87 : entOK (meshW 1) 87 (mQ3c 87) = true := by decide +kernel
theorem mQ3e88 : entOK (meshW 1) 88 (mQ3c 88) = true := by decide +kernel
theorem mQ3e89 : entOK (meshW 1) 89 (mQ3c 89) = true := by decide +kernel
theorem mQ3e90 : entOK (meshW 1) 90 (mQ3c 90) = true := by decide +kernel
theorem mQ3e91 : entOK (meshW 1) 91 (mQ3c 91) = true := by decide +kernel
theorem mQ3e92 : entOK (meshW 1) 92 (mQ3c 92) = true := by decide +kernel
theorem mQ3e93 : entOK (meshW 1) 93 (mQ3c 93) = true := by decide +kernel
theorem mQ3e94 : entOK (meshW 1) 94 (mQ3c 94) = true := by decide +kernel
theorem mQ3e95 : entOK (meshW 1) 95 (mQ3c 95) = true := by decide +kernel
theorem mQ3e96 : entOK (meshW 1) 96 (mQ3c 96) = true := by decide +kernel
theorem mQ3e97 : entOK (meshW 1) 97 (mQ3c 97) = true := by decide +kernel
theorem mQ3e98 : entOK (meshW 1) 98 (mQ3c 98) = true := by decide +kernel
theorem mQ3e99 : entOK (meshW 1) 99 (mQ3c 99) = true := by decide +kernel
theorem mQ3e100 : entOK (meshW 1) 100 (mQ3c 100) = true := by decide +kernel
theorem mQ3e101 : entOK (meshW 1) 101 (mQ3c 101) = true := by decide +kernel
theorem mQ3e102 : entOK (meshW 1) 102 (mQ3c 102) = true := by decide +kernel
theorem mQ3e103 : entOK (meshW 1) 103 (mQ3c 103) = true := by decide +kernel
theorem mQ3e104 : entOK (meshW 1) 104 (mQ3c 104) = true := by decide +kernel
theorem mQ3e105 : entOK (meshW 1) 105 (mQ3c 105) = true := by decide +kernel
theorem mQ3e106 : entOK (meshW 1) 106 (mQ3c 106) = true := by decide +kernel
theorem mQ3e107 : entOK (meshW 1) 107 (mQ3c 107) = true := by decide +kernel
theorem mQ3e108 : entOK (meshW 1) 108 (mQ3c 108) = true := by decide +kernel
theorem mQ3e109 : entOK (meshW 1) 109 (mQ3c 109) = true := by decide +kernel
theorem mQ3e110 : entOK (meshW 1) 110 (mQ3c 110) = true := by decide +kernel
theorem mQ3e111 : entOK (meshW 1) 111 (mQ3c 111) = true := by decide +kernel
theorem mQ3e112 : entOK (meshW 1) 112 (mQ3c 112) = true := by decide +kernel
theorem mQ3e113 : entOK (meshW 1) 113 (mQ3c 113) = true := by decide +kernel
theorem mQ3e114 : entOK (meshW 1) 114 (mQ3c 114) = true := by decide +kernel
theorem mQ3e115 : entOK (meshW 1) 115 (mQ3c 115) = true := by decide +kernel
theorem mQ3e116 : entOK (meshW 1) 116 (mQ3c 116) = true := by decide +kernel
theorem mQ3e117 : entOK (meshW 1) 117 (mQ3c 117) = true := by decide +kernel
theorem mQ3e118 : entOK (meshW 1) 118 (mQ3c 118) = true := by decide +kernel
theorem mQ3e119 : entOK (meshW 1) 119 (mQ3c 119) = true := by decide +kernel
theorem mQ3e120 : entOK (meshW 1) 120 (mQ3c 120) = true := by decide +kernel
theorem mQ3e121 : entOK (meshW 1) 121 (mQ3c 121) = true := by decide +kernel
theorem mQ3e122 : entOK (meshW 1) 122 (mQ3c 122) = true := by decide +kernel
theorem mQ3e123 : entOK (meshW 1) 123 (mQ3c 123) = true := by decide +kernel
theorem mQ3e124 : entOK (meshW 1) 124 (mQ3c 124) = true := by decide +kernel
theorem mQ3e125 : entOK (meshW 1) 125 (mQ3c 125) = true := by decide +kernel
theorem mQ3e126 : entOK (meshW 1) 126 (mQ3c 126) = true := by decide +kernel
theorem mQ3e127 : entOK (meshW 1) 127 (mQ3c 127) = true := by decide +kernel
theorem mQ3e128 : entOK (meshW 1) 128 (mQ3c 128) = true := by decide +kernel
theorem mQ3e129 : entOK (meshW 1) 129 (mQ3c 129) = true := by decide +kernel
theorem mQ3e130 : entOK (meshW 1) 130 (mQ3c 130) = true := by decide +kernel
theorem mQ3e131 : entOK (meshW 1) 131 (mQ3c 131) = true := by decide +kernel
theorem mQ3e132 : entOK (meshW 1) 132 (mQ3c 132) = true := by decide +kernel
theorem mQ3e133 : entOK (meshW 1) 133 (mQ3c 133) = true := by decide +kernel
theorem mQ3e134 : entOK (meshW 1) 134 (mQ3c 134) = true := by decide +kernel
theorem mQ3e135 : entOK (meshW 1) 135 (mQ3c 135) = true := by decide +kernel
theorem mQ3e136 : entOK (meshW 1) 136 (mQ3c 136) = true := by decide +kernel
theorem mQ3e137 : entOK (meshW 1) 137 (mQ3c 137) = true := by decide +kernel
theorem mQ3e138 : entOK (meshW 1) 138 (mQ3c 138) = true := by decide +kernel
theorem mQ3e139 : entOK (meshW 1) 139 (mQ3c 139) = true := by decide +kernel
theorem mQ3e140 : entOK (meshW 1) 140 (mQ3c 140) = true := by decide +kernel
theorem mQ3e141 : entOK (meshW 1) 141 (mQ3c 141) = true := by decide +kernel
theorem mQ3e142 : entOK (meshW 1) 142 (mQ3c 142) = true := by decide +kernel
theorem mQ3e143 : entOK (meshW 1) 143 (mQ3c 143) = true := by decide +kernel
theorem mQ3e144 : entOK (meshW 1) 144 (mQ3c 144) = true := by decide +kernel
theorem mQ3e145 : entOK (meshW 1) 145 (mQ3c 145) = true := by decide +kernel
theorem mQ3e146 : entOK (meshW 1) 146 (mQ3c 146) = true := by decide +kernel
theorem mQ3e147 : entOK (meshW 1) 147 (mQ3c 147) = true := by decide +kernel
theorem mQ3e148 : entOK (meshW 1) 148 (mQ3c 148) = true := by decide +kernel

theorem mQ3_all : ∀ m, m < 148 + 1 → entOK (meshW 1) m (mQ3c m) = true := (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS (ltS lt0 mQ3e0) mQ3e1) mQ3e2) mQ3e3) mQ3e4) mQ3e5) mQ3e6) mQ3e7) mQ3e8) mQ3e9) mQ3e10) mQ3e11) mQ3e12) mQ3e13) mQ3e14) mQ3e15) mQ3e16) mQ3e17) mQ3e18) mQ3e19) mQ3e20) mQ3e21) mQ3e22) mQ3e23) mQ3e24) mQ3e25) mQ3e26) mQ3e27) mQ3e28) mQ3e29) mQ3e30) mQ3e31) mQ3e32) mQ3e33) mQ3e34) mQ3e35) mQ3e36) mQ3e37) mQ3e38) mQ3e39) mQ3e40) mQ3e41) mQ3e42) mQ3e43) mQ3e44) mQ3e45) mQ3e46) mQ3e47) mQ3e48) mQ3e49) mQ3e50) mQ3e51) mQ3e52) mQ3e53) mQ3e54) mQ3e55) mQ3e56) mQ3e57) mQ3e58) mQ3e59) mQ3e60) mQ3e61) mQ3e62) mQ3e63) mQ3e64) mQ3e65) mQ3e66) mQ3e67) mQ3e68) mQ3e69) mQ3e70) mQ3e71) mQ3e72) mQ3e73) mQ3e74) mQ3e75) mQ3e76) mQ3e77) mQ3e78) mQ3e79) mQ3e80) mQ3e81) mQ3e82) mQ3e83) mQ3e84) mQ3e85) mQ3e86) mQ3e87) mQ3e88) mQ3e89) mQ3e90) mQ3e91) mQ3e92) mQ3e93) mQ3e94) mQ3e95) mQ3e96) mQ3e97) mQ3e98) mQ3e99) mQ3e100) mQ3e101) mQ3e102) mQ3e103) mQ3e104) mQ3e105) mQ3e106) mQ3e107) mQ3e108) mQ3e109) mQ3e110) mQ3e111) mQ3e112) mQ3e113) mQ3e114) mQ3e115) mQ3e116) mQ3e117) mQ3e118) mQ3e119) mQ3e120) mQ3e121) mQ3e122) mQ3e123) mQ3e124) mQ3e125) mQ3e126) mQ3e127) mQ3e128) mQ3e129) mQ3e130) mQ3e131) mQ3e132) mQ3e133) mQ3e134) mQ3e135) mQ3e136) mQ3e137) mQ3e138) mQ3e139) mQ3e140) mQ3e141) mQ3e142) mQ3e143) mQ3e144) mQ3e145) mQ3e146) mQ3e147) mQ3e148)

theorem mQ3_pos : SpecPos (meshW 1).L := gePos_of _ (by decide +kernel)
theorem mQ3_B : Q.Le (spAbsq (meshW 1).L) (mq 100) := by decide +kernel
theorem mQ3_ge : geOK (meshW 1).L = true := by decide +kernel
theorem mQ3_ch : geChOK (meshW 1).L = true := by decide +kernel
theorem mQ3_kn : knotB (meshW 1).L (mq 5) = true := by decide +kernel
theorem mQ3_exp : R.Le (R.exp (R.ofQ (mq 5))) (R.ofQ (mq (148 + 1))) :=
  R.le_trans (R.exp_ofQ_le (mq 5) (K := 40) (by decide)) (R.ofQ_le (by decide +kernel))

abbrev mQ3I : Q × Q := iva (geInfI (meshW 1).L 0) (ivNegR (ivMulR (2, 2) (prIf (meshW 1) mQ3c (148 + 1))))

theorem mQ3_arith : InIv (gWArith (meshW 1).adm).re mQ3I ∧ R.Eqv (gWArith (meshW 1).adm).im (R.ofQ 0) :=
  gWArith_fun (meshW 1) mQ3_pos mQ3_B 0 mQ3_ge mQ3_ch mQ3c 148 mQ3_all mQ3_kn mQ3_exp

abbrev mQ3L : Q := ⟨268132224732, 1000000000000000, by decide⟩
abbrev mQ3U : Q := ⟨268172224732, 1000000000000000, by decide⟩

theorem mQ3_lo : Q.Le mQ3L mQ3I.1 := by decide +kernel
theorem mQ3_hi : Q.Le mQ3I.2 mQ3U := by decide +kernel

/-- **`qM 3 ∈ [mQ3L, mQ3U]`** (mpmath: `0.0002681522247318479`). -/
theorem qM3_in : R.Le (R.ofQ mQ3L) (qM 3) ∧ R.Le (qM 3) (R.ofQ mQ3U) :=
  ⟨R.le_trans (R.ofQ_le mQ3_lo) (R.le_trans mQ3_arith.1.1 (R.le_of_eqv (R.eqv_symm (qM_mesh 1)))),
   R.le_trans (R.le_of_eqv (qM_mesh 1)) (R.le_trans mQ3_arith.1.2 (R.ofQ_le mQ3_hi))⟩

end Cx

end TDLean.Constructive
