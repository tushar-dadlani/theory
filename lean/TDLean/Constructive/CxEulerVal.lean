/-
  TDLean.Constructive.CxEulerVal -- **W888–W889: Euler's constant `γ = Re Cx.eulerGamma` enclosed to
  about `10⁻¹⁶`**: `57721566490153259·10⁻¹⁷ ≤ Re γ ≤ 57721566490153291·10⁻¹⁷`.

  With `g(N) = H_{N+1} − log(N+2)` (`Cx.gN`) and `z = N + 2`, `N = 20 + m`:
  * upper certificate `Φ_U(m) = g(20+m) + log((A_m+1)/(B_m+1))`, nonincreasing (`Cx.eulPhiU_step`: one
    exponentiated step with `e^{1/z} ≤ T_10(1/z) + 2/(11! z^{11})`, a polynomial inequality in `m`
    of degree 21 with natural remainder), `A_m ≥ B_m`, so `g(20+d) ≤ Φ_U(0)`;
  * lower certificate `Φ_L(m)`, nondecreasing (with `T_10(1/z) ≤ e^{1/z}`), and
    `Φ_L(m) ≤ g(20+m) + C/(m+1)` (`log x ≤ x − 1`);
  * `(A+1)/(B+1)` is `exp(log z − ψ(z))` truncated at order `u^9`, `u = 1/z`, shifted by `±ε u^{10}`
    (generator `/home/dev/pureport/port308/weil/tele/gen_euler.py`);
  * `Φ_U(0)`, `Φ_L(0)` against rationals by one `exp` enclosure each (`exp_hi_step`, `exp_lo_step`);
  * `|g(N) − Re γ| ≤ 2/(k+1)` for large `N` (`Cx.gam_close`) closes both sides
    (**`Cx.eulerGamma_le`**, **`Cx.eulerGamma_ge`**, **`Cx.eulerGamma_in`**).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEulerEnc
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

theorem le_add_nonneg' {x y : R} (h : R.Le (R.ofQ 0) y) : R.Le x (x + y) :=
  R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
    simp only [RE.ev]; glq) (R.add_le_add (R.le_refl x) h)

theorem qfin {w a b c : Q} (h : Q.Le (a + b) c) : Q.Le (w + -c) (w + -a + -b) := by
  have e : Q.Eqv (w + -(a + b)) (w + -a + -b) := by glq
  refine Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl w) ?_) e
  exact Q.neg_le_neg' h


/-- `A − 1` of the upper certificate, in `m` (`z = 22 + m`). -/
def gAU (m : Nat) : Nat := ((((((((((2786918400 * m + 614515507200) * m + 60975568281600) * m + 3585394849075200) * m + 138353244654804480) * m + 3660891147048764160) * m + 67270352745249055680) * m + 847628808407941065120) * m + 7009046620140790188878) * m + 34345538482477875256423) * m + 75734916346915380020833)
def gBU (m : Nat) : Nat := ((((((((((2786918400 * m + 613122048000) * m + 60699082752000) * m + 3561012854784000) * m + 137098994909184000) * m + 3619413465602457600) * m + 66355913536045056000) * m + 834188627310280704000) * m + 6882056175309815808000) * m + 33645607968181321728000) * m + 74020337529998907801599)
def r0U (m : Nat) : Nat := (((((((((1393459200 * m + 276485529600) * m + 24381994291200) * m + 1254249745620480) * m + 41477681446306560) * m + 914439209203999680) * m + 13440181097660361120) * m + 126990444830974380878) * m + 699930514296553528423) * m + 1714578816916472219234)
theorem gAU_eq (m : Nat) : gAU m = gBU m + r0U m := by simp only [gAU, gBU, r0U]; iring
def eulPhiU (m : Nat) : R := gN (20 + m) + (R.lnat (gAU m) + -R.lnat (gBU m))

theorem eulPhiU_step (m : Nat) : R.Le (eulPhiU (m + 1)) (eulPhiU m) :=
  rearr_up (H := tqsum invSucc (20 + m)) (c := invSucc (20 + m + 1))
    (lnat_lin (p1 := 20 + m + 1) (p2 := gAU (m + 1)) (p3 := gBU m) (q1 := 20 + m + 1 + 1)
      (q2 := gAU m) (q3 := gBU (m + 1)) (exp_inv_le (20 + m + 1) 10) (by
        unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, expNum, expDen, gAU, gBU]
        apply le_of_sub_eq_nat (((((((((((((((((((((3320339098289008803840000 * m + 1540064903587043074375680000) * m + 340217142021434087564378112000) * m + 47608801418073064837913247744000) * m + 4734582093032513901843482542080000) * m + 355817453586898059663359238438912000) * m + 20977272853593028780256608767197184000) * m + 993992727760977957804175376301952204800) * m + 38472608892723850109205442706922263347200) * m + 1229344920053445098359572309360580357324800) * m + 32641385227414682363375338439292676600627200) * m + 722396872499011144291985331238571113611264000) * m + 13325911027966770171908491599446653715231539200) * m + 204265332408757657221086830769288048623799500800) * m + 2584953524702868942491452520009129703370339123200) * m + 26721100091333958471123501803701892499271109836800) * m + 222013923920653444077505979738899182504590180352000) * m + 1447094020004468942159961324275495203378136560435200) * m + 7128226810905607428880984949987697673554294000844800) * m + 24954517255693365790145944538137269816699479339827200) * m + 55341733633031806440642905188550975133907357060300800) * m + 58457656577467417355455069457750086491174233702400000)
        push_cast; iring))

/-- `A − 1` of the lower certificate, in `m` (`z = 22 + m`). -/
def gAL (m : Nat) : Nat := ((((((((((45660871065600 * m + 10068222069964800) * m + 999023710725734400) * m + 58743109207248076800) * m + 2266779560424316600320) * m + 59980040553246951997440) * m + 1102157459378160528261120) * m + 13887550396955706410926080) * m + 114836219824386706454577152) * m + 562717302496917508201234432) * m + 1240840869427861229535746530)
def gBL (m : Nat) : Nat := ((((((((((45660871065600 * m + 10045391634432000) * m + 994493771808768000) * m + 58343634612781056000) * m + 2246229932592070656000) * m + 59300470220430665318400) * m + 1087175287374562197504000) * m + 13667346469851639054336000) * m + 112755608376276022198272000) * m + 551249640950682775191552000) * m + 1212749210091502105421414399)
def r0L (m : Nat) : Nat := (((((((((22830435532800 * m + 4529938916966400) * m + 399474594467020800) * m + 20549627832245944320) * m + 679570332816286679040) * m + 14982172003598330757120) * m + 220203927104067356590080) * m + 2080611448110684256305152) * m + 11467661546234733009682432) * m + 28091659336359124114332131)
theorem gAL_eq (m : Nat) : gAL m = gBL m + r0L m := by simp only [gAL, gBL, r0L]; iring
def eulPhiL (m : Nat) : R := gN (20 + m) + (R.lnat (gAL m) + -R.lnat (gBL m))

theorem eulPhiL_step (m : Nat) : R.Le (eulPhiL m) (eulPhiL (m + 1)) :=
  rearr_lo (H := tqsum invSucc (20 + m)) (c := invSucc (20 + m + 1))
    (lnat_lin_ge (p1 := 20 + m + 1) (p2 := gAL (m + 1)) (p3 := gBL m) (q1 := 20 + m + 1 + 1)
      (q2 := gAL m) (q3 := gBL (m + 1)) (exp_inv_ge (20 + m + 1) 10) (by
        unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, expNum, expDen, gAL, gBL]
        apply le_of_sub_eq_nat ((((((((((((((((((((510046159053311484840734883840000 * m + 227493572037185925485022979031040000) * m + 48196555399626617961456609659977728000) * m + 6448877793791307358322268526985871360000) * m + 611200391048131266468581914506204020736000) * m + 43615194788382298995922960718482926206976000) * m + 2431508132782105965764971842164358471745536000) * m + 108441952537098828754164678271785971259487027200) * m + 3929488511845369259266470453371470011502166016000) * m + 116829853065146790925503539734296131726564602675200) * m + 2865624917430067354885392423133227286170225868800000) * m + 58088915069097391896217756208452625586227817480192000) * m + 971437642180334140566491610472059505533889603751116800) * m + 13329558746411447703296303876552664336658379883675648000) * m + 148605134829269147866210700265589773869112533627751628800) * m + 1325365591438503277894934346509088384886863983926050816000) * m + 9234671674729468435959849113389231493029115439234416640000) * m + 48446471821573656631562421126490798974825952595189484748800) * m + 180025665403176072731286737094208805715287584173333676032000) * m + 422501497213818741670645435859871769662901184461395512524800) * m + 470987756647549444114235348911101243521710656777407692800000)
        push_cast; iring))

theorem gN_le_PhiU (d : Nat) : R.Le (gN (20 + d)) (eulPhiU d) :=
  le_add_nonneg' (R.sub_nonneg (R.lnat_le (by rw [gAU_eq d]; exact Nat.le_add_right _ _)))

theorem eulPhiL_small (d : Nat) : R.Le (eulPhiL d) (gN (20 + d) + R.ofQ ⟨1, d + 1, Nat.succ_pos d⟩) := by
  have h := lnat_sub_le (gBL d) (r0L d)
  rw [← gAL_eq d] at h
  refine R.add_le_add (R.le_refl _) (R.le_trans h (R.ofQ_le (q_le_frac ?_)))
  show ((r0L d : Nat) : Int) * ((d + 1 : Nat) : Int) ≤ (1 : Nat) * ((gBL d + 1 : Nat) : Int)
  apply le_of_sub_eq_nat ((((((((((22830435532800 * d + 5492622281932800) * d + 590489238424780800) * d + 37394532186068090880) * d + 1546109971943538032640) * d + 43638727884016047882240) * d + 851989188266896510156800) * d + 11366531094636887441440768) * d + 99207335381930604932284416) * d + 511690320068088918067537437) * d + 1184657550755142981307082269)
  simp only [r0L, gBL]; push_cast; iring

def uQ : Q := ⟨57721566490153291, 100000000000000000, by decide⟩
def eulwQ : Q := ⟨57721566490153259, 100000000000000000, by decide⟩
def xU : Q := tqsum invSucc 20 + -uQ
def xL : Q := tqsum invSucc 20 + -eulwQ
def EUv : Q := (stepHi 80 xU 50).2 + tm (mq (R.bound (R.ofQ xU))) 50
def ELv : Q := (stepLo 80 xL 50).2 + -(tm (mq (R.bound (R.ofQ xL))) 50)
theorem xU_nn : Q.Le 0 xU := by decide +kernel
theorem xU_bd : 2 * R.bound (R.ofQ xU) ≤ 50 := by decide +kernel
theorem xL_nn : Q.Le 0 xL := by decide +kernel
theorem xL_bd : 2 * R.bound (R.ofQ xL) ≤ 50 := by decide +kernel
theorem expU : R.Le (R.exp (R.ofQ xU)) (R.ofQ EUv) := exp_hi_step xU_nn 80 xU_bd
theorem expL : R.Le (R.ofQ ELv) (R.exp (R.ofQ xL)) := exp_lo_step xL_nn 80 xL_bd
theorem numU_q : Q.Le (EUv * mq ((gAU 0 + 1) * (0 + 1) * (0 + 1))) (mq ((21 + 1) * (gBU 0 + 1) * (0 + 1))) := by
  decide +kernel
theorem numL_q : Q.Le (mq ((21 + 1) * (gBL 0 + 1) * (0 + 1))) (ELv * mq ((gAL 0 + 1) * (0 + 1) * (0 + 1))) := by
  decide +kernel
theorem eulPhiU0_eq : eulPhiU 0 = R.ofQ (tqsum invSucc 20) + -R.lnat 21 + (R.lnat (gAU 0) + -R.lnat (gBU 0)) := rfl
theorem eulPhiL0_eq : eulPhiL 0 = R.ofQ (tqsum invSucc 20) + -R.lnat 21 + (R.lnat (gAL 0) + -R.lnat (gBL 0)) := rfl

theorem eulPhiU_num : R.Le (eulPhiU 0) (R.ofQ uQ) := by
  rw [eulPhiU0_eq]; exact num_up (H := tqsum invSucc 20) (u := uQ) expU numU_q

theorem eulPhiL_num : R.Le (R.ofQ eulwQ) (eulPhiL 0) := by
  rw [eulPhiL0_eq]; exact num_lo (H := tqsum invSucc 20) (w := eulwQ) expL numL_q

/-- **`Re γ ≤ 57721566490153291·10⁻¹⁷`**. -/
theorem eulerGamma_le : R.Le eulerGamma.re (R.ofQ uQ) := R.le_of_le_add_all fun i => by
  have hc := gam_close (2 * i + 1) (20 + dμ (2 * Kb 1) 0 (2 * i + 1)) (by omega)
  have h2 := R.le_trans (gN_le_PhiU (dμ (2 * Kb 1) 0 (2 * i + 1)))
    (R.le_trans (rtele_dn eulPhiU_step (dμ (2 * Kb 1) 0 (2 * i + 1))) eulPhiU_num)
  refine R.le_trans (ga_up hc) (R.le_of_le_of_eqv (R.add_le_add h2 (R.le_refl _)) ?_)
  exact R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.add_respects (Q.eqv_refl _) (invSucc_double i)))

/-- **`57721566490153259·10⁻¹⁷ ≤ Re γ`**. -/
theorem eulerGamma_ge : R.Le (R.ofQ eulwQ) eulerGamma.re := R.ge_of_all_sub fun i => by
  have hc := gam_close (4 * i + 3) (20 + (dμ (2 * Kb 1) 0 (4 * i + 3) + 1 * (2 * i + 1 + 1))) (by omega)
  have h1 := ga_dn hc
  have h3 := R.le_trans eulPhiL_num (R.le_trans (rtele_up eulPhiL_step (dμ (2 * Kb 1) 0 (4 * i + 3) + 1 * (2 * i + 1 + 1)))
    (eulPhiL_small (dμ (2 * Kb 1) 0 (4 * i + 3) + 1 * (2 * i + 1 + 1))))
  have ha : Q.Le (⟨1, dμ (2 * Kb 1) 0 (4 * i + 3) + 1 * (2 * i + 1 + 1) + 1, Nat.succ_pos _⟩ : Q)
      (invSucc (2 * i + 1)) := frac_le_inv (Nat.le_succ_of_le (Nat.le_add_left _ _))
  have hb := invSucc_double (2 * i + 1)
  have hq : Q.Le (eulwQ + -invSucc i) (eulwQ +
      -⟨1, dμ (2 * Kb 1) 0 (4 * i + 3) + 1 * (2 * i + 1 + 1) + 1, Nat.succ_pos _⟩ +
      -(invSucc (2 * (2 * i + 1) + 1) + invSucc (2 * (2 * i + 1) + 1))) :=
    qfin (Q.le_of_le_of_eqv (Q.add_le_add ha (Q.le_of_le_of_eqv (Q.le_refl _) hb)) (invSucc_double i))
  refine R.le_trans (R.ofQ_le hq) (R.le_trans ?_ h1)
  -- `w − a − b ≤ g + a − a − b`
  have h4 := R.add_le_add (R.add_le_add h3 (R.le_refl (-R.ofQ ⟨1, dμ (2 * Kb 1) 0 (4 * i + 3) + 1 * (2 * i + 1 + 1) + 1, Nat.succ_pos _⟩)))
    (R.le_refl (-R.ofQ (invSucc (2 * (2 * i + 1) + 1) + invSucc (2 * (2 * i + 1) + 1))))
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv h4 ?_)
  · exact RE.eqv [] (e1 := .const _) (e2 := .add (.add (.const _) (.neg (.const _))) (.neg (.const _)))
      fun v => by simp only [RE.ev]; exact Q.eqv_refl _
  · exact RE.eqv [gN (20 + (dμ (2 * Kb 1) 0 (4 * i + 3) + 1 * (2 * i + 1 + 1)))]
      (e1 := .add (.add (.add (.var 0) (.const _)) (.neg (.const _))) (.neg (.const _)))
      (e2 := .add (.var 0) (.neg (.const _))) fun v => by simp only [RE.ev]; glq

/-- **`Re γ ∈ [57721566490153259, 57721566490153291]·10⁻¹⁷`** (`γ = 0.5772156649015328606…`). -/
theorem eulerGamma_in : R.Le (R.ofQ ⟨57721566490153259, 100000000000000000, by decide⟩) eulerGamma.re ∧
    R.Le eulerGamma.re (R.ofQ ⟨57721566490153291, 100000000000000000, by decide⟩) := ⟨eulerGamma_ge, eulerGamma_le⟩

end Cx

end TDLean.Constructive
