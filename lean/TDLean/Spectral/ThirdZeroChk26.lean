/-
  TDLean.Spectral.ThirdZeroChk26

  ORACLE: spectral-theory/ThirdZeroChk26.v

  WHAT THE ROCQ FILE PROVES. One lemma, `chk26`: a `vm_compute` run of Rocq's interval Simpson
  sum (`XirSignChange.Issum`, `t = 26`, `1024` panels of width `1/512` on `[0, 2]`) returns an
  interval with lower end `≥ 0.0007393721`. No sign of `Ξ` is stated in the file.

  PORT. `chk26` is PENDING (`chk26_statement`), for the reason given in `SecondZeroChk22`
  (a run of Rocq's evaluator; no `native_decide`). Its meaning is proved (`chk26_meaning`:
  it implies `ssum (gint 26) 0 (1/512) 1024 ≥ 0.0007393721`), and that conclusion holds
  unconditionally: `ssum26_ge`, by `128` kernel-checked blocks of the integer evaluator of
  `SecondZeroChk22` (`g_sound`, `cert`) against exact block sums `tbl26`.

  BEYOND ROCQ.
  * With `ReTCSimpson.ReTC_simpson` (`L = 2`, `M4fin 26 ≤ 3360`, truncation `≤ 4·10⁻¹¹`):
    **`xir_26_neg : Ξ(26) < 0`** (margin about `9·10⁻¹⁰` in `Re TC`, error bound `1.8·10⁻¹⁰`).
  * With `SecondZeroChk22.xir_22_pos`: `xir_zero_22_26`, `zetaCont_zero_22_26`
    (the zero `25.010…`).
  * **`three_zeros_critical_line`**: `ζ(½ + itᵢ) = 0` (`ζ = TDLean.Zeta.zetaCont`) for some
    `14 < t₁ < 15 < t₂ < 22 < t₃ < 26`, from the kernel-checked signs
    `Ξ(14) > 0 > Ξ(15)`, `Ξ(22) > 0 > Ξ(26)`; `three_le_encard_zeros`: at least three zeros of
    `ζ(½ + it)` with `0 < t < 26`. A lower bound only: nothing about other zeros, their
    simplicity, or RH.

  FINDINGS. `chk26` is a finite computation, not a sign theorem; the sign and the zeros are
  not in the Rocq file. `decide +kernel` only. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.XirSignChange
import TDLean.Spectral.SecondZeroChk22

namespace TDLean.Spectral.ThirdZeroChk26

open Real
open TDLean.Spectral.IntegrandLip (gint)
open TDLean.Spectral.SecondZeroChk22 (gLo gOK g_sound blkChk allBlk allBlk_cons tsum cert
  ssum_neg S S_pos)

/-! ## A. The Rocq lemma `chk26` -/

/-- ORACLE (pending): spectral-theory/ThirdZeroChk26.v : chk26.
Rocq's statement: the accumulated interval Simpson sum `XirSignChange.Issum` (precisions
`80 36 56 24 56 22 40 5 4 80`, `t = 26`, `h = 1/512`, `1024` panels) returns an interval with
lower end `≥ 0.0007393721`. Pending for the reason given at `SecondZeroChk22.chk22_statement`
(`3072` evaluations of Rocq's evaluator, about `1.5 s` each in Lean's kernel; no
`native_decide`). Its real content, `chk26_meaning`, is proved as `ssum26_ge`. -/
def chk26_statement : Prop :=
  (match XirSignChange.Issum 80 36 56 24 56 22 40 5 4 80 26 (1 / 512) 1024 with
    | some i => decide (7393721 / 10000000000 ≤ i.ilo)
    | none => false) = true

/-- What `chk26` means: `ssum (gint 26) 0 (1/512) 1024 ≥ 0.0007393721`. -/
theorem chk26_meaning (h : chk26_statement) :
    7393721 / 10000000000 ≤ TDLean.Spectral.SimpsonQuad.ssum (gint 26) 0 (1 / 512) 1024 := by
  unfold chk26_statement at h
  split at h
  · rename_i i hi
    have H := XirSignChange.Issum_sound 80 36 56 24 56 22 40 5 4 80 26 (1 / 512) 1024 i
      (by norm_num) hi
    have h2 : ((7393721 / 10000000000 : ℚ) : ℝ) ≤ ((i.ilo : ℚ) : ℝ) := by
      exact_mod_cast of_decide_eq_true h
    have := H.1
    push_cast at this h2 ⊢
    linarith
  · cases h

/-! ## B. The certificate at `t = 26` (beyond Rocq) -/

/-- Negated node lower bounds (`× 2⁻¹⁹²`) for `gint 26` at `x = j/1024`. -/
def F26 (j : ℕ) : ℤ := -gLo 26 j 1024

/-- Guards at `x = j/1024`. -/
def ok26 (j : ℕ) : Bool := gOK 26 j 1024

/-- Exact pair sums of the `128` blocks (`8` panels each) for `F26`. -/
def tbl26 : List ℤ :=
  [-12661024559345558186390253770055938256401075660163245980672,
    -11607602104563947090775639096519989963552264794238190879330,
    -10159506007398637748783464961602474817305768540293278077952,
    -8414126041171421205530858116809103414113901549891511802564,
    -6473773954683320041251548534683945398933640512729922877518,
    -4440557253141366002338755503636746055391456298410219257468,
    -2411685526373415277050705764982748740747163308133112873540,
    -475402275651915219030597629565657125946961278194642941650,
    1292310955819048959662274402505172456255067132669545614112,
    2830161463696885454901934772477278519051646365572198597092,
    4093057826311945380306044052019735430065994277748989551290,
    5052711987998153401130019986586578329083947447197623707544,
    5697380486834223906624773194345102332800197688889612844468,
    6030833545572984654734598162730350683451851363530783886028,
    6070672169878221406289723729419873720707257881361749558206,
    5846135994925487460673272060186963579673072218152601976462,
    5395557895965625724038219213807127515083465708627318862724,
    4763625384630642901820201063328098512439333529048182552152,
    3998604103729269623613437028171101504118801347167058548362,
    3149666293745222433675393393941008334447867620590434324216,
    2264448262587148132793954013172137470822969685101347132482,
    1386937217325687262205933063710426207418951025741716756872,
    555761018860516842358414884681748538200427160887500209184,
    -197073767611230242547620167105064869764698131064248549178,
    -846978072277146942513555743996961796187657030276681890226,
    -1377119460189665197400414771569599363603926037613191052346,
    -1778335999450338241428878828046056387747795768413015154596,
    -2048675738919494177878531594591116600418841286075622719522,
    -2192627057086366415595779748581842720545542940323124398658,
    -2220114513172089889642218230952758957666544688651825671010,
    -2145339148471377561953502942236198166298164510448054210592,
    -1985541726456453857844900183746652349986500803058460234712,
    -1759762680731949333607035844237987400699027482510217130464,
    -1487664271356049068079788708507759545520250796277189130608,
    -1188469476460751397489841440927179988501884118572045574496,
    -880059382033827472708748879629970171842936093577985870408,
    -578257201798451707191402464363893078601218295079312736628,
    -296313438063391321955435092108132791559988961986292736870,
    -44593865243235003113905460792407940316564523390096339448,
    169539369570321527429550374073069735052234209127687104576,
    341672685239194784438429008407433307839618866022132858394,
    470138400439275106104784737694608200622289051238438332472,
    555695600817383677782423788487033270390325526149600217920,
    601128072234877934571327935937837834384726540857269945040,
    610792981908971674007671459115277175130967583160451956786,
    590152168488531741564828523568520073404383507634718049880,
    545314470577274714287386616745640765318913119887654959580,
    482612893379827047751082810454755070132124089037184230844,
    408235020137041811116150105140718788482301308489175496380,
    327919345737388682347433180237710891609496296733160449424,
    246724537097039113435170174494681019680535648751962555642,
    168873346468614905102954986196751533430843465107265281954,
    97668288105010099324694156900180446528652031325957162664,
    35472426161972370940721661509545996868238290844952787520,
    -16254177076574942400021768992185859784698517564195909454,
    -56873605027504700832256364176674523562243826827819429740,
    -86456912912411865732650883139644728111795018282626800136,
    -105650692628522102401284867663295847006739852949618051498,
    -115534663038477404040014921674370702595106497699685194400,
    -117480225541535336561678080803219768843680168692275964518,
    -113018180217440586233057109813739665128615873290409054308,
    -103721828395601862960180226568633818247598103317989420946,
    -91109656781341505854405986700142921292450561730245467856,
    -76569847672973124884978633887015465388736845124301796812,
    -61307103039105411428370868931239160666603001032763205686,
    -46310789723816566914679795148167420616771300825652364722,
    -32342259172060760836044215916805645109611176522151167716,
    -19938387720560000492774326778452144853734328940784013916,
    -9427915641093582721340115649125797216855976390314213314,
    -957005667472702051525312361732109157403884945732973110,
    5479450741860725771125018097115417738011603228326701244,
    10003934367346934537989046042469460948551576783744291280,
    12822496138683959103525631859906456691191328287998246628,
    14193187103133172256399749388171259845109918245361804404,
    14398267824342578937782514968526178013966682109884077220,
    13721170235965568235917657054679994492105281834190030690,
    12428661718656910474419348910423991960441822680876232602,
    10758215537796886039865040683909406989013785932316584016,
    8910239544514282928677751940788043490851062824619472166,
    7044562097723431887008545750024245673818763026811250712,
    5280417955988969975177371063693253493892267764068870976,
    3699108256814095735855222622488992461441981891774122420,
    2348513884242405731227123781992349654123613132310146080,
    1248704127999964338318690416986417260049461150209743806,
    397985324207513742077631669543767105215639784873169092,
    -221139429952931123151453246247660443481374741324018518,
    -636493142324263873852141061377103201331313281422334392,
    -881492076866544961999987350468396035352115926954273168,
    -991299465757349523944119994779114790555355330030675684,
    -999907279049794108619335278382304336179250975901714776,
    -938108641283850278951400491831198344575780367051093158,
    -832267278063014523525637404102382489608818627469869868,
    -703755624872818173589101220428518659033772854657250370,
    -568917315965606045955390969749100242688713239380807708,
    -439409184952296189297505728187385216058087695544270258,
    -322788768823717119791616117511965646626831109000985780,
    -223231769722080095264986318101395609859050186935686566,
    -142286501465941903498752028020561541987823437221727386,
    -79596097330042323199570603657757071161316786675142274,
    -33541916623004717313136869438114308943612315249146028,
    -1781586521767921542250651863891291540348149135075578,
    18328472802248756727930375479340937023499923872469212,
    29423733801286000119367307451604939862799352054222914,
    33924574158397416024121251559777946090619714919345942,
    33915639390781658157248764039655758421355041729654350,
    31093390051154360106961298420822660071709251312374726,
    26763706181758639333122093804416170231756039355422686,
    21873012840600950416669104813731035571827168872114698,
    17058918990180011847436757720127918106123583019643520,
    12709311836798699031585251705823590421955297900280146,
    9021822088538850760708785538120790178381573324480172,
    6058295037107146263223990691491562921603363611457938,
    3791200516344055299429898168656517450414423901218732,
    2140716727349368683576417817420056982556056111822698,
    1002524701090901078304898739118154769588911609898186,
    267196903739822335588797183744093531187665082370582,
    -167470687445598427609549590889746341219210960518964,
    -389662336145465454072620222742584857057343636073122,
    -470798297513020112899018420819413159834729270558646,
    -465526599748802719572148528955256297479749657872940,
    -413370108608392347975160842132904553474633274361286,
    -341202662293680143227773297167122496009327804952152,
    -265969063473460961677562736290998584381752935006998,
    -197271531658469413873857604832552141281594754749816,
    -139610890273871745905711296713423917114459312533448,
    -94193077898146189124422447684784262135484725346638,
    -60294394999399511072997826542884923414913400440036,
    -36228868812141576733087361489781165959734190194842]

/-! Each block of `16` nodes is one kernel evaluation (`decide +kernel`). -/

theorem blk26_0 : blkChk F26 ok26 0 (tbl26.getD 0 0) = true := by decide +kernel
theorem blk26_1 : blkChk F26 ok26 1 (tbl26.getD 1 0) = true := by decide +kernel
theorem blk26_2 : blkChk F26 ok26 2 (tbl26.getD 2 0) = true := by decide +kernel
theorem blk26_3 : blkChk F26 ok26 3 (tbl26.getD 3 0) = true := by decide +kernel
theorem blk26_4 : blkChk F26 ok26 4 (tbl26.getD 4 0) = true := by decide +kernel
theorem blk26_5 : blkChk F26 ok26 5 (tbl26.getD 5 0) = true := by decide +kernel
theorem blk26_6 : blkChk F26 ok26 6 (tbl26.getD 6 0) = true := by decide +kernel
theorem blk26_7 : blkChk F26 ok26 7 (tbl26.getD 7 0) = true := by decide +kernel
theorem blk26_8 : blkChk F26 ok26 8 (tbl26.getD 8 0) = true := by decide +kernel
theorem blk26_9 : blkChk F26 ok26 9 (tbl26.getD 9 0) = true := by decide +kernel
theorem blk26_10 : blkChk F26 ok26 10 (tbl26.getD 10 0) = true := by decide +kernel
theorem blk26_11 : blkChk F26 ok26 11 (tbl26.getD 11 0) = true := by decide +kernel
theorem blk26_12 : blkChk F26 ok26 12 (tbl26.getD 12 0) = true := by decide +kernel
theorem blk26_13 : blkChk F26 ok26 13 (tbl26.getD 13 0) = true := by decide +kernel
theorem blk26_14 : blkChk F26 ok26 14 (tbl26.getD 14 0) = true := by decide +kernel
theorem blk26_15 : blkChk F26 ok26 15 (tbl26.getD 15 0) = true := by decide +kernel
theorem blk26_16 : blkChk F26 ok26 16 (tbl26.getD 16 0) = true := by decide +kernel
theorem blk26_17 : blkChk F26 ok26 17 (tbl26.getD 17 0) = true := by decide +kernel
theorem blk26_18 : blkChk F26 ok26 18 (tbl26.getD 18 0) = true := by decide +kernel
theorem blk26_19 : blkChk F26 ok26 19 (tbl26.getD 19 0) = true := by decide +kernel
theorem blk26_20 : blkChk F26 ok26 20 (tbl26.getD 20 0) = true := by decide +kernel
theorem blk26_21 : blkChk F26 ok26 21 (tbl26.getD 21 0) = true := by decide +kernel
theorem blk26_22 : blkChk F26 ok26 22 (tbl26.getD 22 0) = true := by decide +kernel
theorem blk26_23 : blkChk F26 ok26 23 (tbl26.getD 23 0) = true := by decide +kernel
theorem blk26_24 : blkChk F26 ok26 24 (tbl26.getD 24 0) = true := by decide +kernel
theorem blk26_25 : blkChk F26 ok26 25 (tbl26.getD 25 0) = true := by decide +kernel
theorem blk26_26 : blkChk F26 ok26 26 (tbl26.getD 26 0) = true := by decide +kernel
theorem blk26_27 : blkChk F26 ok26 27 (tbl26.getD 27 0) = true := by decide +kernel
theorem blk26_28 : blkChk F26 ok26 28 (tbl26.getD 28 0) = true := by decide +kernel
theorem blk26_29 : blkChk F26 ok26 29 (tbl26.getD 29 0) = true := by decide +kernel
theorem blk26_30 : blkChk F26 ok26 30 (tbl26.getD 30 0) = true := by decide +kernel
theorem blk26_31 : blkChk F26 ok26 31 (tbl26.getD 31 0) = true := by decide +kernel
theorem blk26_32 : blkChk F26 ok26 32 (tbl26.getD 32 0) = true := by decide +kernel
theorem blk26_33 : blkChk F26 ok26 33 (tbl26.getD 33 0) = true := by decide +kernel
theorem blk26_34 : blkChk F26 ok26 34 (tbl26.getD 34 0) = true := by decide +kernel
theorem blk26_35 : blkChk F26 ok26 35 (tbl26.getD 35 0) = true := by decide +kernel
theorem blk26_36 : blkChk F26 ok26 36 (tbl26.getD 36 0) = true := by decide +kernel
theorem blk26_37 : blkChk F26 ok26 37 (tbl26.getD 37 0) = true := by decide +kernel
theorem blk26_38 : blkChk F26 ok26 38 (tbl26.getD 38 0) = true := by decide +kernel
theorem blk26_39 : blkChk F26 ok26 39 (tbl26.getD 39 0) = true := by decide +kernel
theorem blk26_40 : blkChk F26 ok26 40 (tbl26.getD 40 0) = true := by decide +kernel
theorem blk26_41 : blkChk F26 ok26 41 (tbl26.getD 41 0) = true := by decide +kernel
theorem blk26_42 : blkChk F26 ok26 42 (tbl26.getD 42 0) = true := by decide +kernel
theorem blk26_43 : blkChk F26 ok26 43 (tbl26.getD 43 0) = true := by decide +kernel
theorem blk26_44 : blkChk F26 ok26 44 (tbl26.getD 44 0) = true := by decide +kernel
theorem blk26_45 : blkChk F26 ok26 45 (tbl26.getD 45 0) = true := by decide +kernel
theorem blk26_46 : blkChk F26 ok26 46 (tbl26.getD 46 0) = true := by decide +kernel
theorem blk26_47 : blkChk F26 ok26 47 (tbl26.getD 47 0) = true := by decide +kernel
theorem blk26_48 : blkChk F26 ok26 48 (tbl26.getD 48 0) = true := by decide +kernel
theorem blk26_49 : blkChk F26 ok26 49 (tbl26.getD 49 0) = true := by decide +kernel
theorem blk26_50 : blkChk F26 ok26 50 (tbl26.getD 50 0) = true := by decide +kernel
theorem blk26_51 : blkChk F26 ok26 51 (tbl26.getD 51 0) = true := by decide +kernel
theorem blk26_52 : blkChk F26 ok26 52 (tbl26.getD 52 0) = true := by decide +kernel
theorem blk26_53 : blkChk F26 ok26 53 (tbl26.getD 53 0) = true := by decide +kernel
theorem blk26_54 : blkChk F26 ok26 54 (tbl26.getD 54 0) = true := by decide +kernel
theorem blk26_55 : blkChk F26 ok26 55 (tbl26.getD 55 0) = true := by decide +kernel
theorem blk26_56 : blkChk F26 ok26 56 (tbl26.getD 56 0) = true := by decide +kernel
theorem blk26_57 : blkChk F26 ok26 57 (tbl26.getD 57 0) = true := by decide +kernel
theorem blk26_58 : blkChk F26 ok26 58 (tbl26.getD 58 0) = true := by decide +kernel
theorem blk26_59 : blkChk F26 ok26 59 (tbl26.getD 59 0) = true := by decide +kernel
theorem blk26_60 : blkChk F26 ok26 60 (tbl26.getD 60 0) = true := by decide +kernel
theorem blk26_61 : blkChk F26 ok26 61 (tbl26.getD 61 0) = true := by decide +kernel
theorem blk26_62 : blkChk F26 ok26 62 (tbl26.getD 62 0) = true := by decide +kernel
theorem blk26_63 : blkChk F26 ok26 63 (tbl26.getD 63 0) = true := by decide +kernel
theorem blk26_64 : blkChk F26 ok26 64 (tbl26.getD 64 0) = true := by decide +kernel
theorem blk26_65 : blkChk F26 ok26 65 (tbl26.getD 65 0) = true := by decide +kernel
theorem blk26_66 : blkChk F26 ok26 66 (tbl26.getD 66 0) = true := by decide +kernel
theorem blk26_67 : blkChk F26 ok26 67 (tbl26.getD 67 0) = true := by decide +kernel
theorem blk26_68 : blkChk F26 ok26 68 (tbl26.getD 68 0) = true := by decide +kernel
theorem blk26_69 : blkChk F26 ok26 69 (tbl26.getD 69 0) = true := by decide +kernel
theorem blk26_70 : blkChk F26 ok26 70 (tbl26.getD 70 0) = true := by decide +kernel
theorem blk26_71 : blkChk F26 ok26 71 (tbl26.getD 71 0) = true := by decide +kernel
theorem blk26_72 : blkChk F26 ok26 72 (tbl26.getD 72 0) = true := by decide +kernel
theorem blk26_73 : blkChk F26 ok26 73 (tbl26.getD 73 0) = true := by decide +kernel
theorem blk26_74 : blkChk F26 ok26 74 (tbl26.getD 74 0) = true := by decide +kernel
theorem blk26_75 : blkChk F26 ok26 75 (tbl26.getD 75 0) = true := by decide +kernel
theorem blk26_76 : blkChk F26 ok26 76 (tbl26.getD 76 0) = true := by decide +kernel
theorem blk26_77 : blkChk F26 ok26 77 (tbl26.getD 77 0) = true := by decide +kernel
theorem blk26_78 : blkChk F26 ok26 78 (tbl26.getD 78 0) = true := by decide +kernel
theorem blk26_79 : blkChk F26 ok26 79 (tbl26.getD 79 0) = true := by decide +kernel
theorem blk26_80 : blkChk F26 ok26 80 (tbl26.getD 80 0) = true := by decide +kernel
theorem blk26_81 : blkChk F26 ok26 81 (tbl26.getD 81 0) = true := by decide +kernel
theorem blk26_82 : blkChk F26 ok26 82 (tbl26.getD 82 0) = true := by decide +kernel
theorem blk26_83 : blkChk F26 ok26 83 (tbl26.getD 83 0) = true := by decide +kernel
theorem blk26_84 : blkChk F26 ok26 84 (tbl26.getD 84 0) = true := by decide +kernel
theorem blk26_85 : blkChk F26 ok26 85 (tbl26.getD 85 0) = true := by decide +kernel
theorem blk26_86 : blkChk F26 ok26 86 (tbl26.getD 86 0) = true := by decide +kernel
theorem blk26_87 : blkChk F26 ok26 87 (tbl26.getD 87 0) = true := by decide +kernel
theorem blk26_88 : blkChk F26 ok26 88 (tbl26.getD 88 0) = true := by decide +kernel
theorem blk26_89 : blkChk F26 ok26 89 (tbl26.getD 89 0) = true := by decide +kernel
theorem blk26_90 : blkChk F26 ok26 90 (tbl26.getD 90 0) = true := by decide +kernel
theorem blk26_91 : blkChk F26 ok26 91 (tbl26.getD 91 0) = true := by decide +kernel
theorem blk26_92 : blkChk F26 ok26 92 (tbl26.getD 92 0) = true := by decide +kernel
theorem blk26_93 : blkChk F26 ok26 93 (tbl26.getD 93 0) = true := by decide +kernel
theorem blk26_94 : blkChk F26 ok26 94 (tbl26.getD 94 0) = true := by decide +kernel
theorem blk26_95 : blkChk F26 ok26 95 (tbl26.getD 95 0) = true := by decide +kernel
theorem blk26_96 : blkChk F26 ok26 96 (tbl26.getD 96 0) = true := by decide +kernel
theorem blk26_97 : blkChk F26 ok26 97 (tbl26.getD 97 0) = true := by decide +kernel
theorem blk26_98 : blkChk F26 ok26 98 (tbl26.getD 98 0) = true := by decide +kernel
theorem blk26_99 : blkChk F26 ok26 99 (tbl26.getD 99 0) = true := by decide +kernel
theorem blk26_100 : blkChk F26 ok26 100 (tbl26.getD 100 0) = true := by decide +kernel
theorem blk26_101 : blkChk F26 ok26 101 (tbl26.getD 101 0) = true := by decide +kernel
theorem blk26_102 : blkChk F26 ok26 102 (tbl26.getD 102 0) = true := by decide +kernel
theorem blk26_103 : blkChk F26 ok26 103 (tbl26.getD 103 0) = true := by decide +kernel
theorem blk26_104 : blkChk F26 ok26 104 (tbl26.getD 104 0) = true := by decide +kernel
theorem blk26_105 : blkChk F26 ok26 105 (tbl26.getD 105 0) = true := by decide +kernel
theorem blk26_106 : blkChk F26 ok26 106 (tbl26.getD 106 0) = true := by decide +kernel
theorem blk26_107 : blkChk F26 ok26 107 (tbl26.getD 107 0) = true := by decide +kernel
theorem blk26_108 : blkChk F26 ok26 108 (tbl26.getD 108 0) = true := by decide +kernel
theorem blk26_109 : blkChk F26 ok26 109 (tbl26.getD 109 0) = true := by decide +kernel
theorem blk26_110 : blkChk F26 ok26 110 (tbl26.getD 110 0) = true := by decide +kernel
theorem blk26_111 : blkChk F26 ok26 111 (tbl26.getD 111 0) = true := by decide +kernel
theorem blk26_112 : blkChk F26 ok26 112 (tbl26.getD 112 0) = true := by decide +kernel
theorem blk26_113 : blkChk F26 ok26 113 (tbl26.getD 113 0) = true := by decide +kernel
theorem blk26_114 : blkChk F26 ok26 114 (tbl26.getD 114 0) = true := by decide +kernel
theorem blk26_115 : blkChk F26 ok26 115 (tbl26.getD 115 0) = true := by decide +kernel
theorem blk26_116 : blkChk F26 ok26 116 (tbl26.getD 116 0) = true := by decide +kernel
theorem blk26_117 : blkChk F26 ok26 117 (tbl26.getD 117 0) = true := by decide +kernel
theorem blk26_118 : blkChk F26 ok26 118 (tbl26.getD 118 0) = true := by decide +kernel
theorem blk26_119 : blkChk F26 ok26 119 (tbl26.getD 119 0) = true := by decide +kernel
theorem blk26_120 : blkChk F26 ok26 120 (tbl26.getD 120 0) = true := by decide +kernel
theorem blk26_121 : blkChk F26 ok26 121 (tbl26.getD 121 0) = true := by decide +kernel
theorem blk26_122 : blkChk F26 ok26 122 (tbl26.getD 122 0) = true := by decide +kernel
theorem blk26_123 : blkChk F26 ok26 123 (tbl26.getD 123 0) = true := by decide +kernel
theorem blk26_124 : blkChk F26 ok26 124 (tbl26.getD 124 0) = true := by decide +kernel
theorem blk26_125 : blkChk F26 ok26 125 (tbl26.getD 125 0) = true := by decide +kernel
theorem blk26_126 : blkChk F26 ok26 126 (tbl26.getD 126 0) = true := by decide +kernel
theorem blk26_127 : blkChk F26 ok26 127 (tbl26.getD 127 0) = true := by decide +kernel

/-- All `128` blocks. -/
theorem all26 : allBlk F26 ok26 tbl26 0 128 = true := by
  refine allBlk_cons _ _ _ 0 127 blk26_0 ?_
  refine allBlk_cons _ _ _ 1 126 blk26_1 ?_
  refine allBlk_cons _ _ _ 2 125 blk26_2 ?_
  refine allBlk_cons _ _ _ 3 124 blk26_3 ?_
  refine allBlk_cons _ _ _ 4 123 blk26_4 ?_
  refine allBlk_cons _ _ _ 5 122 blk26_5 ?_
  refine allBlk_cons _ _ _ 6 121 blk26_6 ?_
  refine allBlk_cons _ _ _ 7 120 blk26_7 ?_
  refine allBlk_cons _ _ _ 8 119 blk26_8 ?_
  refine allBlk_cons _ _ _ 9 118 blk26_9 ?_
  refine allBlk_cons _ _ _ 10 117 blk26_10 ?_
  refine allBlk_cons _ _ _ 11 116 blk26_11 ?_
  refine allBlk_cons _ _ _ 12 115 blk26_12 ?_
  refine allBlk_cons _ _ _ 13 114 blk26_13 ?_
  refine allBlk_cons _ _ _ 14 113 blk26_14 ?_
  refine allBlk_cons _ _ _ 15 112 blk26_15 ?_
  refine allBlk_cons _ _ _ 16 111 blk26_16 ?_
  refine allBlk_cons _ _ _ 17 110 blk26_17 ?_
  refine allBlk_cons _ _ _ 18 109 blk26_18 ?_
  refine allBlk_cons _ _ _ 19 108 blk26_19 ?_
  refine allBlk_cons _ _ _ 20 107 blk26_20 ?_
  refine allBlk_cons _ _ _ 21 106 blk26_21 ?_
  refine allBlk_cons _ _ _ 22 105 blk26_22 ?_
  refine allBlk_cons _ _ _ 23 104 blk26_23 ?_
  refine allBlk_cons _ _ _ 24 103 blk26_24 ?_
  refine allBlk_cons _ _ _ 25 102 blk26_25 ?_
  refine allBlk_cons _ _ _ 26 101 blk26_26 ?_
  refine allBlk_cons _ _ _ 27 100 blk26_27 ?_
  refine allBlk_cons _ _ _ 28 99 blk26_28 ?_
  refine allBlk_cons _ _ _ 29 98 blk26_29 ?_
  refine allBlk_cons _ _ _ 30 97 blk26_30 ?_
  refine allBlk_cons _ _ _ 31 96 blk26_31 ?_
  refine allBlk_cons _ _ _ 32 95 blk26_32 ?_
  refine allBlk_cons _ _ _ 33 94 blk26_33 ?_
  refine allBlk_cons _ _ _ 34 93 blk26_34 ?_
  refine allBlk_cons _ _ _ 35 92 blk26_35 ?_
  refine allBlk_cons _ _ _ 36 91 blk26_36 ?_
  refine allBlk_cons _ _ _ 37 90 blk26_37 ?_
  refine allBlk_cons _ _ _ 38 89 blk26_38 ?_
  refine allBlk_cons _ _ _ 39 88 blk26_39 ?_
  refine allBlk_cons _ _ _ 40 87 blk26_40 ?_
  refine allBlk_cons _ _ _ 41 86 blk26_41 ?_
  refine allBlk_cons _ _ _ 42 85 blk26_42 ?_
  refine allBlk_cons _ _ _ 43 84 blk26_43 ?_
  refine allBlk_cons _ _ _ 44 83 blk26_44 ?_
  refine allBlk_cons _ _ _ 45 82 blk26_45 ?_
  refine allBlk_cons _ _ _ 46 81 blk26_46 ?_
  refine allBlk_cons _ _ _ 47 80 blk26_47 ?_
  refine allBlk_cons _ _ _ 48 79 blk26_48 ?_
  refine allBlk_cons _ _ _ 49 78 blk26_49 ?_
  refine allBlk_cons _ _ _ 50 77 blk26_50 ?_
  refine allBlk_cons _ _ _ 51 76 blk26_51 ?_
  refine allBlk_cons _ _ _ 52 75 blk26_52 ?_
  refine allBlk_cons _ _ _ 53 74 blk26_53 ?_
  refine allBlk_cons _ _ _ 54 73 blk26_54 ?_
  refine allBlk_cons _ _ _ 55 72 blk26_55 ?_
  refine allBlk_cons _ _ _ 56 71 blk26_56 ?_
  refine allBlk_cons _ _ _ 57 70 blk26_57 ?_
  refine allBlk_cons _ _ _ 58 69 blk26_58 ?_
  refine allBlk_cons _ _ _ 59 68 blk26_59 ?_
  refine allBlk_cons _ _ _ 60 67 blk26_60 ?_
  refine allBlk_cons _ _ _ 61 66 blk26_61 ?_
  refine allBlk_cons _ _ _ 62 65 blk26_62 ?_
  refine allBlk_cons _ _ _ 63 64 blk26_63 ?_
  refine allBlk_cons _ _ _ 64 63 blk26_64 ?_
  refine allBlk_cons _ _ _ 65 62 blk26_65 ?_
  refine allBlk_cons _ _ _ 66 61 blk26_66 ?_
  refine allBlk_cons _ _ _ 67 60 blk26_67 ?_
  refine allBlk_cons _ _ _ 68 59 blk26_68 ?_
  refine allBlk_cons _ _ _ 69 58 blk26_69 ?_
  refine allBlk_cons _ _ _ 70 57 blk26_70 ?_
  refine allBlk_cons _ _ _ 71 56 blk26_71 ?_
  refine allBlk_cons _ _ _ 72 55 blk26_72 ?_
  refine allBlk_cons _ _ _ 73 54 blk26_73 ?_
  refine allBlk_cons _ _ _ 74 53 blk26_74 ?_
  refine allBlk_cons _ _ _ 75 52 blk26_75 ?_
  refine allBlk_cons _ _ _ 76 51 blk26_76 ?_
  refine allBlk_cons _ _ _ 77 50 blk26_77 ?_
  refine allBlk_cons _ _ _ 78 49 blk26_78 ?_
  refine allBlk_cons _ _ _ 79 48 blk26_79 ?_
  refine allBlk_cons _ _ _ 80 47 blk26_80 ?_
  refine allBlk_cons _ _ _ 81 46 blk26_81 ?_
  refine allBlk_cons _ _ _ 82 45 blk26_82 ?_
  refine allBlk_cons _ _ _ 83 44 blk26_83 ?_
  refine allBlk_cons _ _ _ 84 43 blk26_84 ?_
  refine allBlk_cons _ _ _ 85 42 blk26_85 ?_
  refine allBlk_cons _ _ _ 86 41 blk26_86 ?_
  refine allBlk_cons _ _ _ 87 40 blk26_87 ?_
  refine allBlk_cons _ _ _ 88 39 blk26_88 ?_
  refine allBlk_cons _ _ _ 89 38 blk26_89 ?_
  refine allBlk_cons _ _ _ 90 37 blk26_90 ?_
  refine allBlk_cons _ _ _ 91 36 blk26_91 ?_
  refine allBlk_cons _ _ _ 92 35 blk26_92 ?_
  refine allBlk_cons _ _ _ 93 34 blk26_93 ?_
  refine allBlk_cons _ _ _ 94 33 blk26_94 ?_
  refine allBlk_cons _ _ _ 95 32 blk26_95 ?_
  refine allBlk_cons _ _ _ 96 31 blk26_96 ?_
  refine allBlk_cons _ _ _ 97 30 blk26_97 ?_
  refine allBlk_cons _ _ _ 98 29 blk26_98 ?_
  refine allBlk_cons _ _ _ 99 28 blk26_99 ?_
  refine allBlk_cons _ _ _ 100 27 blk26_100 ?_
  refine allBlk_cons _ _ _ 101 26 blk26_101 ?_
  refine allBlk_cons _ _ _ 102 25 blk26_102 ?_
  refine allBlk_cons _ _ _ 103 24 blk26_103 ?_
  refine allBlk_cons _ _ _ 104 23 blk26_104 ?_
  refine allBlk_cons _ _ _ 105 22 blk26_105 ?_
  refine allBlk_cons _ _ _ 106 21 blk26_106 ?_
  refine allBlk_cons _ _ _ 107 20 blk26_107 ?_
  refine allBlk_cons _ _ _ 108 19 blk26_108 ?_
  refine allBlk_cons _ _ _ 109 18 blk26_109 ?_
  refine allBlk_cons _ _ _ 110 17 blk26_110 ?_
  refine allBlk_cons _ _ _ 111 16 blk26_111 ?_
  refine allBlk_cons _ _ _ 112 15 blk26_112 ?_
  refine allBlk_cons _ _ _ 113 14 blk26_113 ?_
  refine allBlk_cons _ _ _ 114 13 blk26_114 ?_
  refine allBlk_cons _ _ _ 115 12 blk26_115 ?_
  refine allBlk_cons _ _ _ 116 11 blk26_116 ?_
  refine allBlk_cons _ _ _ 117 10 blk26_117 ?_
  refine allBlk_cons _ _ _ 118 9 blk26_118 ?_
  refine allBlk_cons _ _ _ 119 8 blk26_119 ?_
  refine allBlk_cons _ _ _ 120 7 blk26_120 ?_
  refine allBlk_cons _ _ _ 121 6 blk26_121 ?_
  refine allBlk_cons _ _ _ 122 5 blk26_122 ?_
  refine allBlk_cons _ _ _ 123 4 blk26_123 ?_
  refine allBlk_cons _ _ _ 124 3 blk26_124 ?_
  refine allBlk_cons _ _ _ 125 2 blk26_125 ?_
  refine allBlk_cons _ _ _ 126 1 blk26_126 ?_
  exact allBlk_cons _ _ _ 127 0 blk26_127 rfl

theorem end26 : ok26 2048 = true := by decide +kernel

/-- The final rational comparison (`Σ tbl26`, two end nodes). -/
theorem fin26 : decide (7393721 * 3072 * S ^ 3 + (tsum tbl26 128 - F26 0 + F26 2048) * 10000000000
    ≤ 0) = true := by decide +kernel

/-- **`ssum (gint 26) 0 (1/512) 1024 ≥ 0.0007393721`**, kernel-checked: the conclusion of the
Rocq `chk26`, proved without it. -/
theorem ssum26_ge :
    7393721 / 10000000000 ≤ TDLean.Spectral.SimpsonQuad.ssum (gint 26) 0 (1 / 512) 1024 := by
  have H := cert (fun x => -gint 26 x) F26 ok26 tbl26 128 (fun j hj => ?_) all26 end26
  · have e : (((2 / (8 * 128 : ℕ) : ℚ)) : ℝ) = 1 / 512 := by push_cast; norm_num
    rw [e, ssum_neg, show 8 * 128 = 1024 by norm_num] at H
    have hf : ((7393721 * 3072 * S ^ 3 + (tsum tbl26 128 - F26 0 + F26 2048) * 10000000000 : ℤ)
        : ℝ) ≤ 0 := by exact_mod_cast of_decide_eq_true fin26
    have hS := S_pos
    rw [show 16 * 128 = 2048 by norm_num] at H
    push_cast at hf H
    have h3 : (0 : ℝ) < S ^ 3 := by positivity
    have key : 1 / 512 / 6 * ((tsum tbl26 128 : ℝ) - F26 0 + F26 2048) / S ^ 3
        ≤ -(7393721 / 10000000000) := by
      rw [div_le_iff₀ h3]; nlinarith
    linarith
  · have h := (g_sound 26 j 1024 hj).1
    have e : ((j : ℤ) : ℝ) / ((1024 : ℤ) : ℝ) = (j : ℝ) / ((8 * 128 : ℕ) : ℝ) := by
      push_cast; norm_num
    rw [e, show ((26 : ℤ) : ℝ) = 26 by norm_num] at h
    simp only [F26]; push_cast
    rw [neg_div]; exact neg_le_neg h

/-! ## C. `Ξ(26) < 0` and three zeros (beyond Rocq) -/

/-- The Simpson error at `L = 2`, `n = 1024`, `t = 26`. -/
theorem ReTC_simpson_26 :
    |(ThetaTailEntire.TC (CoherenceSingularity.crit 26)).re
        - TDLean.Spectral.SimpsonQuad.ssum (gint 26) 0 (1 / 512) 1024|
      ≤ 3360 * 2 ^ 5 / (720 * 1024 ^ 4) + 4 / 100000000000 := by
  have H := ReTCSimpson.ReTC_simpson 26 2 1024 (by norm_num) (by norm_num)
  have e : (2 : ℝ) / ((1024 : ℕ) : ℝ) = 1 / 512 := by norm_num
  rw [e] at H
  have hM := XirConstants.M4fin_26
  have hT := XirConstants.ET_ub2
  have hM' : IntegrandLip4.M4fin 26 * 2 ^ 5 / (720 * ((1024 : ℕ) : ℝ) ^ 4)
      ≤ 3360 * 2 ^ 5 / (720 * 1024 ^ 4) := by
    push_cast
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right hM (by norm_num)
  linarith

/-- **`Ξ(26) < 0`**, kernel-checked (beyond Rocq: the Rocq file proves only `chk26`). -/
theorem xir_26_neg : CoherenceSingularity.xir 26 < 0 := by
  have HE := ReTC_simpson_26
  have HS := ssum26_ge
  exact XirSignChange.xir_neg_of_gen 26 _ _ HE (by norm_num; linarith) (by norm_num)

/-- **A zero of `Ξ` in `(22, 26)`** (IVT from `Ξ(22) > 0 > Ξ(26)`). -/
theorem xir_zero_22_26 : ∃ t ∈ Set.Ioo (22 : ℝ) 26, CoherenceSingularity.xir t = 0 := by
  obtain ⟨t, ht, hz⟩ := ZeroCounting.sign_change_zero_down 22 26 (by norm_num)
    SecondZeroChk22.xir_22_pos xir_26_neg
  exact ⟨t, ht, (BerryKeatingDilation.spec_Bxi_xir t).1 hz⟩

/-- **A third zero of `ζ` on the critical line**: `ζ(½ + it) = 0` for some `t ∈ (22, 26)`
(the zero `25.010…`). -/
theorem zetaCont_zero_22_26 :
    ∃ t ∈ Set.Ioo (22 : ℝ) 26, TDLean.Zeta.zetaCont (1 / 2 + t * Complex.I) = 0 := by
  obtain ⟨t, ht, hz⟩ := xir_zero_22_26
  exact ⟨t, ht, SecondZeroChk22.zetaCont_zero_of_xir t hz⟩

/-- **Three distinct zeros of `ζ` on the critical line with `0 < t < 26`**, kernel-checked:
`ζ(½ + itᵢ) = 0` for some `14 < t₁ < 15 < t₂ < 22 < t₃ < 26` (`ζ = TDLean.Zeta.zetaCont`).
A lower bound only: nothing is said about other zeros, multiplicities or RH. -/
theorem three_zeros_critical_line :
    ∃ t₁ t₂ t₃ : ℝ, (14 < t₁ ∧ t₁ < 15) ∧ (15 < t₂ ∧ t₂ < 22) ∧ (22 < t₃ ∧ t₃ < 26) ∧
      TDLean.Zeta.zetaCont (1 / 2 + t₁ * Complex.I) = 0 ∧
      TDLean.Zeta.zetaCont (1 / 2 + t₂ * Complex.I) = 0 ∧
      TDLean.Zeta.zetaCont (1 / 2 + t₃ * Complex.I) = 0 := by
  obtain ⟨t₁, h₁, z₁⟩ := XirSignChange.zetaCont_zero_14_15
  obtain ⟨t₂, h₂, z₂⟩ := SecondZeroChk22.zetaCont_zero_15_22
  obtain ⟨t₃, h₃, z₃⟩ := zetaCont_zero_22_26
  exact ⟨t₁, t₂, t₃, h₁, h₂, h₃, z₁, z₂, z₃⟩

/-- The same as a count: at least three `t ∈ (0, 26)` with `ζ(½ + it) = 0`. -/
theorem three_le_encard_zeros :
    3 ≤ {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 26 ∧
      TDLean.Zeta.zetaCont (1 / 2 + t * Complex.I) = 0}.encard := by
  obtain ⟨t₁, t₂, t₃, h₁, h₂, h₃, z₁, z₂, z₃⟩ := three_zeros_critical_line
  have hsub : ({t₁, t₂, t₃} : Set ℝ) ⊆ {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 26 ∧
      TDLean.Zeta.zetaCont (1 / 2 + t * Complex.I) = 0} := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, z₁⟩
    · exact ⟨⟨by linarith [h₂.1], by linarith [h₂.2]⟩, z₂⟩
    · exact ⟨⟨by linarith [h₃.1], by linarith [h₃.2]⟩, z₃⟩
  refine le_trans (le_of_eq ?_) (Set.encard_le_encard hsub)
  rw [Set.encard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor <;> intro h <;> linarith [h₁.2, h₂.1, h₂.2, h₃.1]),
    Set.encard_pair (by intro h; linarith [h₂.2, h₃.1])]
  norm_num

end TDLean.Spectral.ThirdZeroChk26
