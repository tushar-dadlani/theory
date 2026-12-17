/-
  TDLean.Constructive.CxQuarterConst -- **W883–W885: `ζ(3, 1/4)`, `ζ(4, 1/4)` and `S = ψ(1/4) + γ` as named
  constructive reals, with certified enclosures to about `10⁻¹⁵`**.

  * **`hurQ e = ζ(e+2, 1/4) = Σ_{k≥0} (k + 1/4)^{−(e+2)}`**, the series of `hqT e k = 4^{e+2}/(4k+1)^{e+2}`
    (a `TSer`: crude bound `4^{e+2}(j+1)(j+2) ≤ 2(4j+5)^{e+2}`, `hq_crude_nat`).
  * **`digS = Σ_{k≥0} (1/(k+1) − 1/(k+1/4))`** (`= ψ(1/4) + γ = −π/2 − 3 log 2`), written as `−Σ sqT k`
    with `sqT k = 3/((k+1)(4k+1)) = 1/(k+1/4) − 1/(k+1)` (`sq_term`).
  * Enclosures (`hurQ1_in`, `hurQ2_in`, `digS_in`): the exact sum of the first `N + 1 = 21` terms plus a
    telescoping certificate `T(j) = P(4j+5)/(d (4j+5)^{11})` (the Euler–Maclaurin tail to order 10, shifted
    by `±ε (4j+5)^{−11}`), each step inequality a polynomial identity in `m` (`j = 20 + m`) with natural
    remainder (generator `/home/dev/pureport/port308/weil/tele/gen_quarter.py`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTeleCert
import TDLean.Constructive.PiFacts
import TDLean.Constructive.Deriv
import Mathlib.Tactic.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## The terms -/

/-- `(k + 1/4)^{−(e+2)} = 4^{e+2}/(4k+1)^{e+2}`. -/
def hqT (e k : Nat) : Q := ⟨((4 ^ (e + 2) : Nat) : Int), (4 * k + 1) ^ (e + 2), Nat.pow_pos (Nat.succ_pos _)⟩

theorem hq_crude_nat (j : Nat) : ∀ e, 4 ^ (e + 2) * ((j + 1) * (j + 2)) ≤ 2 * (4 * (j + 1) + 1) ^ (e + 2)
  | 0 => Nat.le.intro (k := 16 * j * j + 32 * j + 18) (by ring)
  | e + 1 => by
    have ih := hq_crude_nat j e
    calc 4 ^ (e + 1 + 2) * ((j + 1) * (j + 2)) = 4 * (4 ^ (e + 2) * ((j + 1) * (j + 2))) := by ring
      _ ≤ (4 * (j + 1) + 1) * (2 * (4 * (j + 1) + 1) ^ (e + 2)) := Nat.mul_le_mul (by omega) ih
      _ = 2 * (4 * (j + 1) + 1) ^ (e + 1 + 2) := by ring

theorem hq_nonneg (e k : Nat) : Q.Le 0 (hqT e k) := tq_nonneg_of (Int.natCast_nonneg _)

theorem hq_crude (e j : Nat) : Q.Le (hqT e (j + 1) + wtw (j + 1)) (wtw j) := by
  have h := hq_crude_nat j e
  have h2 : (4 ^ (e + 2) * (j + 1 + 1) + 2 * (4 * (j + 1) + 1) ^ (e + 2)) * (j + 1) ≤
      2 * ((4 * (j + 1) + 1) ^ (e + 2) * (j + 1 + 1)) := by
    calc _ = 4 ^ (e + 2) * ((j + 1) * (j + 2)) + 2 * (4 * (j + 1) + 1) ^ (e + 2) * (j + 1) := by ring
      _ ≤ 2 * (4 * (j + 1) + 1) ^ (e + 2) + 2 * (4 * (j + 1) + 1) ^ (e + 2) * (j + 1) :=
        Nat.add_le_add_right h _
      _ = _ := by ring
  unfold Q.Le; simp only [add_num, add_den, hqT, wtw]
  have h3 := Int.ofNat_le.2 h2
  push_cast at h3 ⊢; exact h3

def hqS (e : Nat) : TSer := ⟨hqT e, hq_nonneg e, hq_crude e⟩

/-- **The Hurwitz zeta value `ζ(e+2, 1/4) = Σ_{k≥0} (k + 1/4)^{−(e+2)}`**. -/
def hurQ (e : Nat) : R := (hqS e).toR

/-- `3/((k+1)(4k+1))`. -/
def sqT (k : Nat) : Q := ⟨3, (k + 1) * (4 * k + 1), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩

/-- `sqT k = 1/(k + 1/4) − 1/(k+1)`. -/
theorem sq_term (k : Nat) : Q.Eqv (sqT k) (⟨4, 4 * k + 1, Nat.succ_pos _⟩ + -invSucc k) := by
  unfold sqT; tlq

theorem sq_crude (j : Nat) : Q.Le (sqT (j + 1) + wtw (j + 1)) (wtw j) := by
  unfold Q.Le; simp only [add_num, add_den, sqT, wtw]
  apply le_of_sub_eq_nat (5 * j * j + 17 * j + 14); push_cast; ring

def sqS : TSer := ⟨sqT, fun _ => tq_nonneg_of (by show (0 : Int) ≤ 3; decide), sq_crude⟩

/-- **`S = Σ_{k≥0} (1/(k+1) − 1/(k+1/4))`** (`= ψ(1/4) + γ`), as `−Σ sqT k`. -/
def digS : R := -sqS.toR


/-! ## Certificates for `hqT 1` from `N = 20` (ε = 1/32) -/

/-- Upper certificate numerator, in `y = 4j+5`. -/
def pUZ3 (y : Int) : Int := (((((((((120 * y + 480) * y + 960) * y + 0) * y + (-5120)) * y + 0) * y + 81920) * y + 0) * y + (-2359296)) * y + 1966080)
def cUZ3 (j : Nat) : Q := ⟨pUZ3 ((4 * j + 5 : Nat) : Int), 15 * (4 * j + 5) ^ 11,
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))⟩
theorem cUZ3_step (m : Nat) :
    Q.Le (hqT 1 (20 + m + 1) + cUZ3 (20 + m + 1)) (cUZ3 (20 + m)) :=
  q3_le (15 * (4 * (20 + m) + 5) ^ 11 * (4 * (20 + m) + 9) ^ 11) (15 * (4 * (20 + m) + 5) ^ 8 * (4 * (20 + m) + 9) ^ 11) ((4 * (20 + m) + 5) ^ 11) ((4 * (20 + m) + 9) ^ 11)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _)))
    (by first | (simp only [hqT]; done) | (simp only [hqT]; ring)) (by first | (simp only [cUZ3]; done) | (simp only [cUZ3]; ring)) (by first | (simp only [cUZ3]; done) | (simp only [cUZ3]; ring))
    (le_of_sub_eq_nat ((((((((((90709709291520 * m + 18409947817574400) * m + 1673076163372646400) * m + 89587593972419657728) * m + 3127059246442535190528) * m + 74252104386325575106560) * m + 1212678707137081119866880) * m + 13421210173902431075696640) * m + 96036511442911257484591104) * m + 399420446951961937527701504) * m + 728231236736094677701754880)
      (by simp only [hqT, cUZ3, pUZ3]; push_cast; ring))
theorem cUZ3_nn (m : Nat) : Q.Le 0 (cUZ3 (20 + m)) :=
  tq_nonneg_of (le_of_sub_eq_nat (((((((((31457280 * m + 6047662080) * m + 516740874240) * m + 25755874099200) * m + 825269023621120) * m + 17628881068544000) * m + 251052075306362880) * m + 2298361779139033600) * m + 12274129530016526816) * m + 29132740807045420920) (by simp only [cUZ3, pUZ3]; push_cast; ring))

/-- Lower certificate numerator, in `y = 4j+5`. -/
def pLZ3 (y : Int) : Int := (((((((((120 * y + 480) * y + 960) * y + 0) * y + (-5120)) * y + 0) * y + 81920) * y + 0) * y + (-2359296)) * y + (-1966080))
def cLZ3 (j : Nat) : Q := ⟨pLZ3 ((4 * j + 5 : Nat) : Int), 15 * (4 * j + 5) ^ 11,
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))⟩
theorem cLZ3_step (m : Nat) :
    Q.Le (cLZ3 (20 + m)) (hqT 1 (20 + m + 1) + cLZ3 (20 + m + 1)) :=
  q3_ge (15 * (4 * (20 + m) + 5) ^ 11 * (4 * (20 + m) + 9) ^ 11) (15 * (4 * (20 + m) + 5) ^ 8 * (4 * (20 + m) + 9) ^ 11) ((4 * (20 + m) + 5) ^ 11) ((4 * (20 + m) + 9) ^ 11)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _)))
    (by first | (simp only [hqT]; done) | (simp only [hqT]; ring)) (by first | (simp only [cLZ3]; done) | (simp only [cLZ3]; ring)) (by first | (simp only [cLZ3]; done) | (simp only [cLZ3]; ring))
    (le_of_sub_eq_nat ((((((((((90709709291520 * m + 21048775724236800) * m + 2189626726101811200) * m + 134528091064182505472) * m + 5407850184483538993152) * m + 148665879595042807480320) * m + 2831264462777054731960320) * m + 36892264735590474275880960) * m + 314837728073897977206276096) * m + 1589262779801304116846657536) * m + 3603989225941978059555471360)
      (by simp only [hqT, cLZ3, pLZ3]; push_cast; ring))
theorem cLZ3_small (m : Nat) : Q.Le (cLZ3 (20 + m)) ⟨1, m + 1, Nat.succ_pos m⟩ :=
  q_le_frac (le_of_sub_eq_nat (((((((((((62914560 * m + 14674821120) * m + 1556462960640) * m + 99089269063680) * m + 4207239833026560) * m + 125095970430279680) * m + 2657919500627834880) * m + 40354847670625093120) * m + 429075577807429603520) * m + 3042771199629125689584) * m + 12952303816150637296924) * m + 25072353812635097183115) (by simp only [cLZ3, pLZ3]; push_cast; ring))

/-- **`hurQ 1 ∈ [6466386996876846003, 6466386996876846020]·10⁻¹⁷`.** -/
theorem hurQ1_in : R.Le (R.ofQ ⟨6466386996876846003, 100000000000000000, by decide⟩) (hurQ 1) ∧ R.Le (hurQ 1) (R.ofQ ⟨6466386996876846020, 100000000000000000, by decide⟩) :=
  ⟨R.le_trans (R.ofQ_le (by decide +kernel)) ((hqS 1).le_lo cLZ3_step cLZ3_small),
   R.le_trans ((hqS 1).le_up cUZ3_step cUZ3_nn) (R.ofQ_le (by decide +kernel))⟩

/-! ## Certificates for `hqT 2` from `N = 20` (ε = 1/2) -/

/-- Upper certificate numerator, in `y = 4j+5`. -/
def pUZ4 (y : Int) : Int := ((((((((192 * y + 1152) * y + 3072) * y + 0) * y + (-24576)) * y + 0) * y + 524288) * y + 0) * y + 18874368)
def cUZ4 (j : Nat) : Q := ⟨pUZ4 ((4 * j + 5 : Nat) : Int), 9 * (4 * j + 5) ^ 11,
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))⟩
theorem cUZ4_step (m : Nat) :
    Q.Le (hqT 2 (20 + m + 1) + cUZ4 (20 + m + 1)) (cUZ4 (20 + m)) :=
  q3_le (9 * (4 * (20 + m) + 5) ^ 11 * (4 * (20 + m) + 9) ^ 11) (9 * (4 * (20 + m) + 5) ^ 7 * (4 * (20 + m) + 9) ^ 11) ((4 * (20 + m) + 5) ^ 11) ((4 * (20 + m) + 9) ^ 11)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _)))
    (by first | (simp only [hqT]; done) | (simp only [hqT]; ring)) (by first | (simp only [cUZ4]; done) | (simp only [cUZ4]; ring)) (by first | (simp only [cUZ4]; done) | (simp only [cUZ4]; ring))
    (le_of_sub_eq_nat ((((((((((1741626418397184 * m + 378803746001387520) * m + 37078517262676131840) * m + 2150913673478893731840) * m + 81889688957165399703552) * m + 2138035733178657967964160) * m + 38768098774826832569040896) * m + 482073817366340709428232192) * m + 3934216054016227254764306432) * m + 19028098789037028327504740352) * m + 41417265603410027430545457152)
      (by simp only [hqT, cUZ4, pUZ4]; push_cast; ring))
theorem cUZ4_nn (m : Nat) : Q.Le 0 (cUZ4 (20 + m)) :=
  tq_nonneg_of (le_of_sub_eq_nat ((((((((12582912 * m + 2157969408) * m + 161915338752) * m + 6942132142080) * m + 186027730796544) * m + 3190377464586240) * m + 34196821202475008) * m + 209454791741539840) * m + 561269612881295168) (by simp only [cUZ4, pUZ4]; push_cast; ring))

/-- Lower certificate numerator, in `y = 4j+5`. -/
def pLZ4 (y : Int) : Int := ((((((((192 * y + 1152) * y + 3072) * y + 0) * y + (-24576)) * y + 0) * y + 524288) * y + 0) * y + (-18874368))
def cLZ4 (j : Nat) : Q := ⟨pLZ4 ((4 * j + 5 : Nat) : Int), 9 * (4 * j + 5) ^ 11,
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))⟩
theorem cLZ4_step (m : Nat) :
    Q.Le (cLZ4 (20 + m)) (hqT 2 (20 + m + 1) + cLZ4 (20 + m + 1)) :=
  q3_ge (9 * (4 * (20 + m) + 5) ^ 11 * (4 * (20 + m) + 9) ^ 11) (9 * (4 * (20 + m) + 5) ^ 7 * (4 * (20 + m) + 9) ^ 11) ((4 * (20 + m) + 5) ^ 11) ((4 * (20 + m) + 9) ^ 11)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _)))
    (by first | (simp only [hqT]; done) | (simp only [hqT]; ring)) (by first | (simp only [cLZ4]; done) | (simp only [cLZ4]; ring)) (by first | (simp only [cLZ4]; done) | (simp only [cLZ4]; ring))
    (le_of_sub_eq_nat ((((((((3430476278661120 * m + 596902872487034880) * m + 45441579724912459776) * m + 1976913042478504869888) * m + 53755656348871608500224) * m + 935541764791181946912768) * m + 10176645345141398268018688) * m + 63260187794325794489106432) * m + 172050838299470847123914752)
      (by simp only [hqT, cLZ4, pLZ4]; push_cast; ring))
theorem cLZ4_small (m : Nat) : Q.Le (cLZ4 (20 + m)) ⟨1, m + 1, Nat.succ_pos m⟩ :=
  q_le_frac (le_of_sub_eq_nat (((((((((((37748736 * m + 8823767040) * m + 937512665088) * m + 59765064007680) * m + 2539943395491840) * m + 75561093149319168) * m + 1605631220569061376) * m + 24370740771004617216) * m + 258937607798457938752) * m + 1834162562950024735152) * m + 7795455687488032101228) * m + 15060330662452439656693) (by simp only [cLZ4, pLZ4]; push_cast; ring))

/-- **`hurQ 2 ∈ [25646369066819806599, 25646369066819806851]·10⁻¹⁷`.** -/
theorem hurQ2_in : R.Le (R.ofQ ⟨25646369066819806599, 100000000000000000, by decide⟩) (hurQ 2) ∧ R.Le (hurQ 2) (R.ofQ ⟨25646369066819806851, 100000000000000000, by decide⟩) :=
  ⟨R.le_trans (R.ofQ_le (by decide +kernel)) ((hqS 2).le_lo cLZ4_step cLZ4_small),
   R.le_trans ((hqS 2).le_up cUZ4_step cUZ4_nn) (R.ofQ_le (by decide +kernel))⟩

/-! ## Certificates for `sqT` from `N = 20` (ε = 1/64) -/

/-- Upper certificate numerator, in `y = 4j+5`. -/
def pUS (y : Int) : Int := ((((((((((24 * y + 12) * y + (-8)) * y + (-18)) * y + 40) * y + 132) * y + (-488)) * y + (-2193)) * y + 11080) * y + 63612) * y + 524288)
def cUS (j : Nat) : Q := ⟨pUS ((4 * j + 5 : Nat) : Int), 8 * (4 * j + 5) ^ 11,
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))⟩
theorem cUS_step (m : Nat) :
    Q.Le (sqT (20 + m + 1) + cUS (20 + m + 1)) (cUS (20 + m)) :=
  q3_le (8 * (4 * (20 + m) + 5) ^ 11 * (4 * (20 + m) + 9) ^ 11 * (20 + m + 2)) (8 * (4 * (20 + m) + 5) ^ 10 * (4 * (20 + m) + 9) ^ 11) ((4 * (20 + m) + 5) ^ 11 * (20 + m + 2)) ((4 * (20 + m) + 9) ^ 11 * (20 + m + 2))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _))) (Nat.succ_pos _))
    (by first | (simp only [sqT]; done) | (simp only [sqT]; ring)) (by first | (simp only [cUS]; done) | (simp only [cUS]; ring)) (by first | (simp only [cUS]; done) | (simp only [cUS]; ring))
    (le_of_sub_eq_nat (((((((((((42836493860864 * m + 10294971538079744) * m + 1124713530543570944) * m + 73728925705307684864) * m + 3222332506309201231872) * m + 98588966953472693305344) * m + 2154693406071696930521088) * m + 33638887024277178845663232) * m + 367639840431904764163595776) * m + 2678790868587271154194937728) * m + 11712042216764310311506484640) * m + 23277153929476453737431551464)
      (by simp only [sqT, cUS, pUS]; push_cast; ring))
theorem cUS_nn (m : Nat) : Q.Le 0 (cUS (20 + m)) :=
  tq_nonneg_of (le_of_sub_eq_nat ((((((((((25165824 * m + 5350883328) * m + 511978504192) * m + 29029101436928) * m + 1080150257377280) * m + 27559881529837568) * m + 488323268663516672) * m + 5933078268878408768) * m + 47306567584757773040) * m + 223521035035631092748) * m + 475255613137307721933) (by simp only [cUS, pUS]; push_cast; ring))

/-- Lower certificate numerator, in `y = 4j+5`. -/
def pLS (y : Int) : Int := ((((((((((24 * y + 12) * y + (-8)) * y + (-18)) * y + 40) * y + 132) * y + (-488)) * y + (-2193)) * y + 11080) * y + 63612) * y + (-524288))
def cLS (j : Nat) : Q := ⟨pLS ((4 * j + 5 : Nat) : Int), 8 * (4 * j + 5) ^ 11,
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))⟩
theorem cLS_step (m : Nat) :
    Q.Le (cLS (20 + m)) (sqT (20 + m + 1) + cLS (20 + m + 1)) :=
  q3_ge (8 * (4 * (20 + m) + 5) ^ 11 * (4 * (20 + m) + 9) ^ 11 * (20 + m + 2)) (8 * (4 * (20 + m) + 5) ^ 10 * (4 * (20 + m) + 9) ^ 11) ((4 * (20 + m) + 5) ^ 11 * (20 + m + 2)) ((4 * (20 + m) + 9) ^ 11 * (20 + m + 2))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _))) (Nat.succ_pos _))
    (by first | (simp only [sqT]; done) | (simp only [sqT]; ring)) (by first | (simp only [cLS]; done) | (simp only [cLS]; ring)) (by first | (simp only [cLS]; done) | (simp only [cLS]; ring))
    (le_of_sub_eq_nat (((((((((((5542017761280 * m + 1291681995423744) * m + 136831751428243456) * m + 8696447256036376576) * m + 368455360819151241216) * m + 10927297436325177262080) * m + 231476945262767141142528) * m + 3502506215083859578810368) * m + 37099009574936076483224064) * m + 261986863712213970491312256) * m + 1110158170235669937425015392) * m + 2138539451568239654477509144)
      (by simp only [sqT, cLS, pLS]; push_cast; ring))
theorem cLS_small (m : Nat) : Q.Le (cLS (20 + m)) ⟨1, m + 1, Nat.succ_pos m⟩ :=
  q_le_frac (le_of_sub_eq_nat (((((((((((8388608 * m + 2467299328) * m + 316026388480) * m + 23585350778880) * m + 1148693946785792) * m + 38531699054385152) * m + 911516130190645760) * m + 15244480396858074560) * m + 176960349699363818192) * m + 1359755699213361134212) * m + 6231202384620499733895) * m + 12912203882031833951643) (by simp only [cLS, pLS]; push_cast; ring))

theorem sqS_in : R.Le (R.ofQ ⟨365023786847473254, 100000000000000000, by decide⟩) sqS.toR ∧ R.Le sqS.toR (R.ofQ ⟨365023786847473262, 100000000000000000, by decide⟩) :=
  ⟨R.le_trans (R.ofQ_le (by decide +kernel)) ((sqS).le_lo cLS_step cLS_small),
   R.le_trans ((sqS).le_up cUS_step cUS_nn) (R.ofQ_le (by decide +kernel))⟩

/-- **`S ∈ [−365023786847473262, −365023786847473254]·10⁻¹⁷`** (`S = −π/2 − 3 log 2 ≈ −3.6503`). -/
theorem digS_in : R.Le (R.ofQ ⟨-365023786847473262, 100000000000000000, by decide⟩) digS ∧ R.Le digS (R.ofQ ⟨-365023786847473254, 100000000000000000, by decide⟩) :=
  ⟨R.le_trans (fun n => R.le_refl (R.ofQ ⟨-365023786847473262, 100000000000000000, by decide⟩) n) (R.neg_le_neg sqS_in.2),
   R.le_trans (R.neg_le_neg sqS_in.1) (fun n => R.le_refl (R.ofQ ⟨-365023786847473254, 100000000000000000, by decide⟩) n)⟩

end TDLean.Constructive
