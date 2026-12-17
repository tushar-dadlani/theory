/-
  TDLean.Constructive.CxDHConst -- **W1188: `ζ(3, 3/4)`, `ζ(4, 3/4)` and `S′ = ψ(3/4) + γ` as named constructive
  reals with certified enclosures (the Davenport–Heilbronn control, step 1)**.

  CONTROL, NOT PROGRESS ON RH. Moves W1188–W1192 build a control experiment on the Davenport–Heilbronn function
  `f(s) = Σ a(n) n^{−s}`, `a = (1, κ, −κ, −1, 0)` periodic mod 5, a function KNOWN TO VIOLATE ITS OWN Riemann
  hypothesis (zeros off the line, e.g. near `0.8085 + 85.699i`). It has a functional equation of ζ's kind but no
  Euler product. The control shows that the Weil-positivity criterion of moves 16–18 is a real constraint which the
  functional equation alone does not imply. It says nothing about ζ; RH stays open.

  The Γ-factor of `f` is `Γ((s+1)/2)` (odd character), so its archimedean term involves `ψ(3/4 + it/2)` where ζ has
  `ψ(1/4 + it/2)`; this module supplies the constants of the shift `3/4` (the analogue of `CxQuarterConst`, W883):
  * **`Cx.dhur3 e = ζ(e+2, 3/4) = Σ_{k≥0} (k + 3/4)^{−(e+2)}`** (terms `dhT3 e k = 4^{e+2}/(4k+3)^{e+2}`, a `TSer`);
  * **`Cx.dhDig3 = Σ_{k≥0} (1/(k+1) − 1/(k+3/4))`** (`= ψ(3/4) + γ = π/2 − 3 log 2`), as `−Σ dsT3 k`,
    `dsT3 k = 1/((k+1)(4k+3))`;
  * enclosures `dhur3_1_in`, `dhur3_2_in`, `dhDig3_in` (width about `10⁻¹⁵`) and the tail certificate
    **`Cx.dhcUZ4`** of `Σ (k+3/4)^{−4}` used for the digamma series; the exact sum of 21 terms plus a telescoping
    certificate `T(j) = P(4j+7)/(d (4j+7)^{11})`, each step a polynomial identity in `m` with natural remainder
    (generator `/home/dev/pureport/port308/dh/gen/gen_dhconst.py`, adapted from `weil/tele/gen_quarter.py`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQuarterConst
import Mathlib.Tactic.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Cx

/-! ## The terms -/

/-- `(k + 3/4)^{−(e+2)} = 4^{e+2}/(4k+3)^{e+2}`. -/
def dhT3 (e k : Nat) : Q := ⟨((4 ^ (e + 2) : Nat) : Int), (4 * k + 3) ^ (e + 2), Nat.pow_pos (Nat.succ_pos _)⟩

theorem dh3_crude_nat (j : Nat) : ∀ e, 4 ^ (e + 2) * ((j + 1) * (j + 2)) ≤ 2 * (4 * (j + 1) + 3) ^ (e + 2)
  | 0 => Nat.le.intro (k := 16 * j * j + 64 * j + 66) (by ring)
  | e + 1 => by
    have ih := dh3_crude_nat j e
    calc 4 ^ (e + 1 + 2) * ((j + 1) * (j + 2)) = 4 * (4 ^ (e + 2) * ((j + 1) * (j + 2))) := by ring
      _ ≤ (4 * (j + 1) + 3) * (2 * (4 * (j + 1) + 3) ^ (e + 2)) := Nat.mul_le_mul (by omega) ih
      _ = 2 * (4 * (j + 1) + 3) ^ (e + 1 + 2) := by ring

theorem dh3_nonneg (e k : Nat) : Q.Le 0 (dhT3 e k) := tq_nonneg_of (Int.natCast_nonneg _)

theorem dh3_crude (e j : Nat) : Q.Le (dhT3 e (j + 1) + wtw (j + 1)) (wtw j) := by
  have h := dh3_crude_nat j e
  have h2 : (4 ^ (e + 2) * (j + 1 + 1) + 2 * (4 * (j + 1) + 3) ^ (e + 2)) * (j + 1) ≤
      2 * ((4 * (j + 1) + 3) ^ (e + 2) * (j + 1 + 1)) := by
    calc _ = 4 ^ (e + 2) * ((j + 1) * (j + 2)) + 2 * (4 * (j + 1) + 3) ^ (e + 2) * (j + 1) := by ring
      _ ≤ 2 * (4 * (j + 1) + 3) ^ (e + 2) + 2 * (4 * (j + 1) + 3) ^ (e + 2) * (j + 1) :=
        Nat.add_le_add_right h _
      _ = _ := by ring
  unfold Q.Le; simp only [add_num, add_den, dhT3, wtw]
  have h3 := Int.ofNat_le.2 h2
  push_cast at h3 ⊢; exact h3

def dhS3 (e : Nat) : TSer := ⟨dhT3 e, dh3_nonneg e, dh3_crude e⟩

/-- **The Hurwitz zeta value `ζ(e+2, 3/4) = Σ_{k≥0} (k + 3/4)^{−(e+2)}`**. -/
def dhur3 (e : Nat) : R := (dhS3 e).toR

/-- `1/((k+1)(4k+3))`. -/
def dsT3 (k : Nat) : Q := ⟨1, (k + 1) * (4 * k + 3), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩

/-- `dsT3 k = 1/(k + 3/4) − 1/(k+1)`. -/
theorem ds3_term (k : Nat) : Q.Eqv (dsT3 k) (⟨4, 4 * k + 3, Nat.succ_pos _⟩ + -invSucc k) := by
  unfold dsT3; tlq

theorem ds3_crude (j : Nat) : Q.Le (dsT3 (j + 1) + wtw (j + 1)) (wtw j) := by
  unfold Q.Le; simp only [add_num, add_den, dsT3, wtw]
  apply le_of_sub_eq_nat (7 * j * j + 27 * j + 26); push_cast; ring

def dsS3 : TSer := ⟨dsT3, fun _ => tq_nonneg_of (by show (0 : Int) ≤ 1; decide), ds3_crude⟩

/-- **`S′ = Σ_{k≥0} (1/(k+1) − 1/(k+3/4))`** (`= ψ(3/4) + γ`), as `−Σ dsT3 k`. -/
def dhDig3 : R := -dsS3.toR


/-! ## Certificates for `dhT3 1` from `N = 20` (ε = 1/32) -/

/-- Upper certificate numerator, in `y = 4j+7`. -/
def dhpUZ3 (y : Int) : Int := (((((((((120 * y + 480) * y + 960) * y + 0) * y + (-5120)) * y + 0) * y + 81920) * y + 0) * y + (-2359296)) * y + 1966080)
def dhcUZ3 (j : Nat) : Q := ⟨dhpUZ3 ((4 * j + 7 : Nat) : Int), 15 * (4 * j + 7) ^ 11,
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))⟩
theorem dhcUZ3_step (m : Nat) :
    Q.Le (dhT3 1 (20 + m + 1) + dhcUZ3 (20 + m + 1)) (dhcUZ3 (20 + m)) :=
  q3_le (15 * (4 * (20 + m) + 7) ^ 11 * (4 * (20 + m) + 11) ^ 11) (15 * (4 * (20 + m) + 7) ^ 8 * (4 * (20 + m) + 11) ^ 11) ((4 * (20 + m) + 7) ^ 11) ((4 * (20 + m) + 11) ^ 11)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _)))
    (by first | (simp only [dhT3]; done) | (simp only [dhT3]; ring)) (by first | (simp only [dhcUZ3]; done) | (simp only [dhcUZ3]; ring)) (by first | (simp only [dhcUZ3]; done) | (simp only [dhcUZ3]; ring))
    (le_of_sub_eq_nat ((((((((((90709709291520 * m + 18863496364032000) * m + 1756941412781260800) * m + 96446948801907785728) * m + 3452521853506631499776) * m + 84115474219830016475136) * m + 1410434778495709421240320) * m + 16040214422251711024332800) * m + 118083151042020081389273088) * m + 506153005388957340942729216) * m + 953706401708774707815776256)
      (by simp only [dhT3, dhcUZ3, dhpUZ3]; push_cast; ring))
theorem dhcUZ3_nn (m : Nat) : Q.Le 0 (dhcUZ3 (20 + m)) :=
  tq_nonneg_of (le_of_sub_eq_nat (((((((((31457280 * m + 6189219840) * m + 541214638080) * m + 27607131095040) * m + 905292116869120) * m + 19790925479178240) * m + 288438540683110400) * m + 2702439287878786560) * m + 14769857588863497696) * m + 35876905527471766248) (by simp only [dhcUZ3, dhpUZ3]; push_cast; ring))

/-- Lower certificate numerator, in `y = 4j+7`. -/
def dhpLZ3 (y : Int) : Int := (((((((((120 * y + 480) * y + 960) * y + 0) * y + (-5120)) * y + 0) * y + 81920) * y + 0) * y + (-2359296)) * y + (-1966080))
def dhcLZ3 (j : Nat) : Q := ⟨dhpLZ3 ((4 * j + 7 : Nat) : Int), 15 * (4 * j + 7) ^ 11,
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))⟩
theorem dhcLZ3_step (m : Nat) :
    Q.Le (dhcLZ3 (20 + m)) (dhT3 1 (20 + m + 1) + dhcLZ3 (20 + m + 1)) :=
  q3_ge (15 * (4 * (20 + m) + 7) ^ 11 * (4 * (20 + m) + 11) ^ 11) (15 * (4 * (20 + m) + 7) ^ 8 * (4 * (20 + m) + 11) ^ 11) ((4 * (20 + m) + 7) ^ 11) ((4 * (20 + m) + 11) ^ 11)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _)))
    (by first | (simp only [dhT3]; done) | (simp only [dhT3]; ring)) (by first | (simp only [dhcLZ3]; done) | (simp only [dhcLZ3]; ring)) (by first | (simp only [dhcLZ3]; done) | (simp only [dhcLZ3]; ring))
    (le_of_sub_eq_nat ((((((((((90709709291520 * m + 21502324270694400) * m + 2285366701090406400) * m + 143477397595747254272) * m + 5894248093000929378304) * m + 165611196487110884327424) * m + 3223806823149003163566080) * m + 42940276125350931673907200) * m + 374614013328448394323034112) * m + 1933232825569169916888612864) * m + 4482123266347968605440180224)
      (by simp only [dhT3, dhcLZ3, dhpLZ3]; push_cast; ring))
theorem dhcLZ3_small (m : Nat) : Q.Le (dhcLZ3 (20 + m)) ⟨1, m + 1, Nat.succ_pos m⟩ :=
  q_le_frac (le_of_sub_eq_nat (((((((((((62914560 * m + 15020851200) * m + 1630717870080) * m + 106262836346880) * m + 4618097103175680) * m + 140545274671308800) * m + 3056454065148139520) * m + 47497498140756328960) * m + 516896409896678069440) * m + 3751710539131247472144) * m + 16345298573518424108556) * m + 32383378646454889513857) (by simp only [dhcLZ3, dhpLZ3]; push_cast; ring))

/-- **`dhur3 1 ∈ [265131660816881971, 265131660816881984]·10⁻¹⁷`.** -/
theorem dhur3_1_in : R.Le (R.ofQ ⟨265131660816881971, 100000000000000000, by decide⟩) (dhur3 1) ∧ R.Le (dhur3 1) (R.ofQ ⟨265131660816881984, 100000000000000000, by decide⟩) :=
  ⟨R.le_trans (R.ofQ_le (by decide +kernel)) ((dhS3 1).le_lo dhcLZ3_step dhcLZ3_small),
   R.le_trans ((dhS3 1).le_up dhcUZ3_step dhcUZ3_nn) (R.ofQ_le (by decide +kernel))⟩

/-! ## Certificates for `dhT3 2` from `N = 20` (ε = 1/2) -/

/-- Upper certificate numerator, in `y = 4j+7`. -/
def dhpUZ4 (y : Int) : Int := ((((((((192 * y + 1152) * y + 3072) * y + 0) * y + (-24576)) * y + 0) * y + 524288) * y + 0) * y + 18874368)
def dhcUZ4 (j : Nat) : Q := ⟨dhpUZ4 ((4 * j + 7 : Nat) : Int), 9 * (4 * j + 7) ^ 11,
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))⟩
theorem dhcUZ4_step (m : Nat) :
    Q.Le (dhT3 2 (20 + m + 1) + dhcUZ4 (20 + m + 1)) (dhcUZ4 (20 + m)) :=
  q3_le (9 * (4 * (20 + m) + 7) ^ 11 * (4 * (20 + m) + 11) ^ 11) (9 * (4 * (20 + m) + 7) ^ 7 * (4 * (20 + m) + 11) ^ 11) ((4 * (20 + m) + 7) ^ 11) ((4 * (20 + m) + 11) ^ 11)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _)))
    (by first | (simp only [dhT3]; done) | (simp only [dhT3]; ring)) (by first | (simp only [dhcUZ4]; done) | (simp only [dhcUZ4]; ring)) (by first | (simp only [dhcUZ4]; done) | (simp only [dhcUZ4]; ring))
    (le_of_sub_eq_nat ((((((((((1741626418397184 * m + 387511878093373440) * m + 38802727416889344000) * m + 2302663100639886704640) * m + 89681436733360016719872) * m + 2395259643251564897894400) * m + 44429848404451803671822336) * m + 565164598981212569142820864) * m + 4718229672343643454558961664) * m + 23343937983535664030759780352) * m + 51977619354869462046458511360)
      (by simp only [dhT3, dhcUZ4, dhpUZ4]; push_cast; ring))
theorem dhcUZ4_nn (m : Nat) : Q.Le 0 (dhcUZ4 (20 + m)) :=
  tq_nonneg_of (le_of_sub_eq_nat ((((((((12582912 * m + 2208301056) * m + 169556312064) * m + 7439295578112) * m + 203999739838464) * m + 3580197787459584) * m + 39270259878029312) * m + 246139609920087552) * m + 674956857457396800) (by simp only [dhcUZ4, dhpUZ4]; push_cast; ring))

/-- Lower certificate numerator, in `y = 4j+7`. -/
def dhpLZ4 (y : Int) : Int := ((((((((192 * y + 1152) * y + 3072) * y + 0) * y + (-24576)) * y + 0) * y + 524288) * y + 0) * y + (-18874368))
def dhcLZ4 (j : Nat) : Q := ⟨dhpLZ4 ((4 * j + 7 : Nat) : Int), 9 * (4 * j + 7) ^ 11,
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))⟩
theorem dhcLZ4_step (m : Nat) :
    Q.Le (dhcLZ4 (20 + m)) (dhT3 2 (20 + m + 1) + dhcLZ4 (20 + m + 1)) :=
  q3_ge (9 * (4 * (20 + m) + 7) ^ 11 * (4 * (20 + m) + 11) ^ 11) (9 * (4 * (20 + m) + 7) ^ 7 * (4 * (20 + m) + 11) ^ 11) ((4 * (20 + m) + 7) ^ 11) ((4 * (20 + m) + 11) ^ 11)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _)))
    (by first | (simp only [dhT3]; done) | (simp only [dhT3]; ring)) (by first | (simp only [dhcLZ4]; done) | (simp only [dhcLZ4]; ring)) (by first | (simp only [dhcLZ4]; done) | (simp only [dhcLZ4]; ring))
    (le_of_sub_eq_nat ((((((((3430476278661120 * m + 610624777601679360) * m + 47554753112567709696) * m + 2116395535067749810176) * m + 58870971337437142319104) * m + 1048110275772800760283136) * m + 11663105612853912279187456) * m + 74165993662357644421103616) * m + 206345458475273760798670848)
      (by simp only [dhT3, dhcLZ4, dhpLZ4]; push_cast; ring))
theorem dhcLZ4_small (m : Nat) : Q.Le (dhcLZ4 (20 + m)) ⟨1, m + 1, Nat.succ_pos m⟩ :=
  q_le_frac (le_of_sub_eq_nat (((((((((((37748736 * m + 9031385088) * m + 982150545408) * m + 64083923238912) * m + 2787575504732160) * m + 84879295499673600) * m + 1846078730611095552) * m + 28679652366623872512) * m + 311889522177478490944) * m + 2261224291734995736976) * m + 9836646105513513528588) * m + 19450878374331994760703) (by simp only [dhcLZ4, dhpLZ4]; push_cast; ring))

/-- **`dhur3 2 ∈ [329388542247509995, 329388542247510190]·10⁻¹⁷`.** -/
theorem dhur3_2_in : R.Le (R.ofQ ⟨329388542247509995, 100000000000000000, by decide⟩) (dhur3 2) ∧ R.Le (dhur3 2) (R.ofQ ⟨329388542247510190, 100000000000000000, by decide⟩) :=
  ⟨R.le_trans (R.ofQ_le (by decide +kernel)) ((dhS3 2).le_lo dhcLZ4_step dhcLZ4_small),
   R.le_trans ((dhS3 2).le_up dhcUZ4_step dhcUZ4_nn) (R.ofQ_le (by decide +kernel))⟩

/-! ## Certificates for `dsT3` from `N = 20` (ε = 1/64) -/

/-- Upper certificate numerator, in `y = 4j+7`. -/
def dhpUS (y : Int) : Int := ((((((((((8 * y + 12) * y + 8) * y + (-18)) * y + (-40)) * y + 132) * y + 488) * y + (-2193)) * y + (-11080)) * y + 63612) * y + 524288)
def dhcUS (j : Nat) : Q := ⟨dhpUS ((4 * j + 7 : Nat) : Int), 8 * (4 * j + 7) ^ 11,
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))⟩
theorem dhcUS_step (m : Nat) :
    Q.Le (dsT3 (20 + m + 1) + dhcUS (20 + m + 1)) (dhcUS (20 + m)) :=
  q3_le (8 * (4 * (20 + m) + 7) ^ 11 * (4 * (20 + m) + 11) ^ 11 * (20 + m + 2)) (8 * (4 * (20 + m) + 7) ^ 10 * (4 * (20 + m) + 11) ^ 11) ((4 * (20 + m) + 7) ^ 11 * (20 + m + 2)) ((4 * (20 + m) + 11) ^ 11 * (20 + m + 2))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _))) (Nat.succ_pos _))
    (by first | (simp only [dsT3]; done) | (simp only [dsT3]; ring)) (by first | (simp only [dhcUS]; done) | (simp only [dhcUS]; ring)) (by first | (simp only [dhcUS]; done) | (simp only [dhcUS]; ring))
    (le_of_sub_eq_nat (((((((((((5542017761280 * m + 1390654601035776) * m + 158605724662890496) * m + 10852645629415915520) * m + 495019801440290078720) * m + 15803925170767265202176) * m + 360357112896814040858624) * m + 5868454351798957775753216) * m + 66889823247904467829776896) * m + 508218175940337249702510464) * m + 2316511274516785550537872992) * m + 4798846031418910808738360936)
      (by simp only [dsT3, dhcUS, dhpUS]; push_cast; ring))
theorem dhcUS_nn (m : Nat) : Q.Le 0 (dhcUS (20 + m)) :=
  tq_nonneg_of (le_of_sub_eq_nat ((((((((((8388608 * m + 1827667968) * m + 179191414784) * m + 10411020091392) * m + 396952592211968) * m + 10378321927636992) * m + 188431310065121792) * m + 2345968117466903616) * m + 19167274231215640400) * m + 92801438325320927532) * m + 202190822418460697255) (by simp only [dhcUS, dhpUS]; push_cast; ring))

/-- Lower certificate numerator, in `y = 4j+7`. -/
def dhpLS (y : Int) : Int := ((((((((((8 * y + 12) * y + 8) * y + (-18)) * y + (-40)) * y + 132) * y + 488) * y + (-2193)) * y + (-11080)) * y + 63612) * y + (-524288))
def dhcLS (j : Nat) : Q := ⟨dhpLS ((4 * j + 7 : Nat) : Int), 8 * (4 * j + 7) ^ 11,
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))⟩
theorem dhcLS_step (m : Nat) :
    Q.Le (dhcLS (20 + m)) (dsT3 (20 + m + 1) + dhcLS (20 + m + 1)) :=
  q3_ge (8 * (4 * (20 + m) + 7) ^ 11 * (4 * (20 + m) + 11) ^ 11 * (20 + m + 2)) (8 * (4 * (20 + m) + 7) ^ 10 * (4 * (20 + m) + 11) ^ 11) ((4 * (20 + m) + 7) ^ 11 * (20 + m + 2)) ((4 * (20 + m) + 11) ^ 11 * (20 + m + 2))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _))) (Nat.succ_pos _))
    (by first | (simp only [dsT3]; done) | (simp only [dsT3]; ring)) (by first | (simp only [dhcLS]; done) | (simp only [dhcLS]; ring)) (by first | (simp only [dhcLS]; done) | (simp only [dhcLS]; ring))
    (le_of_sub_eq_nat (((((((((((42836493860864 * m + 10437891490578432) * m + 1156155920093282304) * m + 76842054344672542720) * m + 3405008349827969056768) * m + 105624237370594665496576) * m + 2340503782355829266464768) * m + 37047227190544060774641664) * m + 410514965130155962856513024) * m + 3032774743288578409898049664) * m + 13444106845252692578940922272) * m + 27091354687847316629029917080)
      (by simp only [dsT3, dhcLS, dhpLS]; push_cast; ring))
theorem dhcLS_small (m : Nat) : Q.Le (dhcLS (20 + m)) ⟨1, m + 1, Nat.succ_pos m⟩ :=
  q_le_frac (le_of_sub_eq_nat (((((((((((25165824 * m + 6191841280) * m + 692014809088) * m + 46375249936384) * m + 2070633960448000) * m + 64679751570429952) * m + 1442337185470807552) * m + 22961988629491237312) * m + 255759977771445438064) * m + 1898262133314391302148) * m + 8449511918794755658637) * m + 17088078805305464270225) (by simp only [dhcLS, dhpLS]; push_cast; ring))

theorem dsS3_in : R.Le (R.ofQ ⟨50864521488493925, 100000000000000000, by decide⟩) dsS3.toR ∧ R.Le dsS3.toR (R.ofQ ⟨50864521488493932, 100000000000000000, by decide⟩) :=
  ⟨R.le_trans (R.ofQ_le (by decide +kernel)) ((dsS3).le_lo dhcLS_step dhcLS_small),
   R.le_trans ((dsS3).le_up dhcUS_step dhcUS_nn) (R.ofQ_le (by decide +kernel))⟩

/-- **`S′ ∈ [−50864521488493932, −50864521488493925]·10⁻¹⁷`** (`S′ = π/2 − 3 log 2 ≈ −0.5087`). -/
theorem dhDig3_in : R.Le (R.ofQ ⟨-50864521488493932, 100000000000000000, by decide⟩) dhDig3 ∧ R.Le dhDig3 (R.ofQ ⟨-50864521488493925, 100000000000000000, by decide⟩) :=
  ⟨R.le_trans (fun n => R.le_refl (R.ofQ ⟨-50864521488493932, 100000000000000000, by decide⟩) n) (R.neg_le_neg dsS3_in.2),
   R.le_trans (R.neg_le_neg dsS3_in.1) (fun n => R.le_refl (R.ofQ ⟨-50864521488493925, 100000000000000000, by decide⟩) n)⟩

end Cx

end TDLean.Constructive
