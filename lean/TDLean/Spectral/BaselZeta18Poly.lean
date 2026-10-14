/-
  TDLean.Spectral.BaselZeta18Poly

  ORACLE: spectral-theory/BaselZeta18Poly.v

  What the Rocq file proves (over the classical `Reals`, by `field`). One polynomial identity
  in a real variable `x`, `cot18_poly_id`: Newton's identity expressing the power sum
  `p_9` through elementary symmetric values `e_1, …, e_9`, with each `e_j` replaced by an
  explicit polynomial in `x` (`e_1 = x(2x−1)/3`,
  `e_2 = (16x⁴−48x³+44x²−12x)/120`, …), equals
  one explicit polynomial of degree 18 divided by an integer.

  What is proved here. The same identity over ℝ, by `ring` (it is a polynomial identity with
  rational coefficients, so it holds in every field of characteristic 0; `ring` checks it
  by normal form, independently of Coq's `field`).

  Intended meaning (the file's claim, via the BaselZeta18 development it feeds): with
  `x = m`, the `e_j(m)` are the elementary symmetric functions of `cot²(jπ/(2m+1))`,
  `1 ≤ j ≤ m`, so the right-hand side is `Σ_{j=1}^m cot^18(jπ/(2m+1))`. That link is NOT part
  of this file and is not proved here. As a consistency check we prove the `m = 1` instance
  of it outright: the right-hand side at `x = 1` equals `cot(π/3)^18 = 3^(-9)`
  (`cot18_poly_rhs_one`). Floating-point checks at `m = 2, 3, 5` (outside Lean) also agree.

  mathlib identification: `Real.cot` (`Real.cot_eq_cos_div_sin`) for the sanity check.
  Findings: the identity is true and correctly stated. No `Admitted`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace TDLean.Spectral.BaselZeta18Poly

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
-- elaborating and normalising a degree-2k polynomial identity with large numerals
/-- The right-hand side of `cot18_poly_id`, as a function of `x`. -/
noncomputable def rhs (x : ℝ) : ℝ :=
    (57497354240*x^18 + 517476188160*x^17 + 1348049829888*x^16 - 945061625856*x^15 -
      8729222676480*x^14 - 3512869355520*x^13 + 27870040670208*x^12 + 17404258222080*x^11 -
      63854225021952*x^10 - 30585496898560*x^9 + 114647373646848*x^8 + 11944485550080*x^7 -
      151382565118080*x^6 + 58945806642816*x^5 + 114858861928128*x^4 - 140954177203200*x^3 +
      62637378970950*x^2 - 10257709336875*x) / 194896477400625

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
-- elaborating and normalising a degree-2k polynomial identity with large numerals
/-- ORACLE: spectral-theory/BaselZeta18Poly.v : cot18_poly_id.
    Newton's identity for `p_9` with the `e_j` specialised to the stated polynomials. -/
theorem cot18_poly_id (x : ℝ) :
    (x*(2*x - 1)/3)^9 - 9*(x*(2*x - 1)/3)^7*((16*x^4 - 48*x^3 + 44*x^2 - 12*x) / 120) +
      27*(x*(2*x - 1)/3)^5*((16*x^4 - 48*x^3 + 44*x^2 - 12*x) / 120)^2 + 9*(x*(2*x -
      1)/3)^6*((64*x^6 - 480*x^5 + 1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) / 5040) - 30*(x*(2*x -
      1)/3)^3*((16*x^4 - 48*x^3 + 44*x^2 - 12*x) / 120)^3 - 45*(x*(2*x - 1)/3)^4*((16*x^4 -
      48*x^3 + 44*x^2 - 12*x) / 120)*((64*x^6 - 480*x^5 + 1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x)
      / 5040) - 9*(x*(2*x - 1)/3)^5*((256*x^8 - 3584*x^7 + 20608*x^6 - 62720*x^5 + 108304*x^4 -
      105056*x^3 + 52272*x^2 - 10080*x) / 362880) + 9*(x*(2*x - 1)/3)*((16*x^4 - 48*x^3 + 44*x^2
      - 12*x) / 120)^4 + 54*(x*(2*x - 1)/3)^2*((16*x^4 - 48*x^3 + 44*x^2 - 12*x) /
      120)^2*((64*x^6 - 480*x^5 + 1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) / 5040) + 18*(x*(2*x -
      1)/3)^3*((64*x^6 - 480*x^5 + 1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) / 5040)^2 + 36*(x*(2*x
      - 1)/3)^3*((16*x^4 - 48*x^3 + 44*x^2 - 12*x) / 120)*((256*x^8 - 3584*x^7 + 20608*x^6 -
      62720*x^5 + 108304*x^4 - 105056*x^3 + 52272*x^2 - 10080*x) / 362880) + 9*(x*(2*x -
      1)/3)^4*((1024*x^10 - 23040*x^9 + 222720*x^8 - 1209600*x^7 + 4049472*x^6 - 8618400*x^5 +
      11578880*x^4 - 9381600*x^3 + 4106304*x^2 - 725760*x) / 39916800) - 9*((16*x^4 - 48*x^3 +
      44*x^2 - 12*x) / 120)^3*((64*x^6 - 480*x^5 + 1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) /
      5040) - 27*(x*(2*x - 1)/3)*((16*x^4 - 48*x^3 + 44*x^2 - 12*x) / 120)*((64*x^6 - 480*x^5 +
      1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) / 5040)^2 - 27*(x*(2*x - 1)/3)*((16*x^4 - 48*x^3 +
      44*x^2 - 12*x) / 120)^2*((256*x^8 - 3584*x^7 + 20608*x^6 - 62720*x^5 + 108304*x^4 -
      105056*x^3 + 52272*x^2 - 10080*x) / 362880) - 27*(x*(2*x - 1)/3)^2*((64*x^6 - 480*x^5 +
      1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) / 5040)*((256*x^8 - 3584*x^7 + 20608*x^6 -
      62720*x^5 + 108304*x^4 - 105056*x^3 + 52272*x^2 - 10080*x) / 362880) - 27*(x*(2*x -
      1)/3)^2*((16*x^4 - 48*x^3 + 44*x^2 - 12*x) / 120)*((1024*x^10 - 23040*x^9 + 222720*x^8 -
      1209600*x^7 + 4049472*x^6 - 8618400*x^5 + 11578880*x^4 - 9381600*x^3 + 4106304*x^2 -
      725760*x) / 39916800) - 9*(x*(2*x - 1)/3)^3*((4096*x^12 - 135168*x^11 + 1971200*x^10 -
      16727040*x^9 + 91500288*x^8 - 337607424*x^7 + 853730240*x^6 - 1471863360*x^5 +
      1684129216*x^4 - 1207343808*x^3 + 482175360*x^2 - 79833600*x) / 6227020800) + 3*((64*x^6 -
      480*x^5 + 1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) / 5040)^3 + 18*((16*x^4 - 48*x^3 + 44*x^2
      - 12*x) / 120)*((64*x^6 - 480*x^5 + 1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) /
      5040)*((256*x^8 - 3584*x^7 + 20608*x^6 - 62720*x^5 + 108304*x^4 - 105056*x^3 + 52272*x^2 -
      10080*x) / 362880) + 9*((16*x^4 - 48*x^3 + 44*x^2 - 12*x) / 120)^2*((1024*x^10 - 23040*x^9
      + 222720*x^8 - 1209600*x^7 + 4049472*x^6 - 8618400*x^5 + 11578880*x^4 - 9381600*x^3 +
      4106304*x^2 - 725760*x) / 39916800) + 9*(x*(2*x - 1)/3)*((256*x^8 - 3584*x^7 + 20608*x^6 -
      62720*x^5 + 108304*x^4 - 105056*x^3 + 52272*x^2 - 10080*x) / 362880)^2 + 18*(x*(2*x -
      1)/3)*((64*x^6 - 480*x^5 + 1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) / 5040)*((1024*x^10 -
      23040*x^9 + 222720*x^8 - 1209600*x^7 + 4049472*x^6 - 8618400*x^5 + 11578880*x^4 -
      9381600*x^3 + 4106304*x^2 - 725760*x) / 39916800) + 18*(x*(2*x - 1)/3)*((16*x^4 - 48*x^3 +
      44*x^2 - 12*x) / 120)*((4096*x^12 - 135168*x^11 + 1971200*x^10 - 16727040*x^9 +
      91500288*x^8 - 337607424*x^7 + 853730240*x^6 - 1471863360*x^5 + 1684129216*x^4 -
      1207343808*x^3 + 482175360*x^2 - 79833600*x) / 6227020800) + 9*(x*(2*x -
      1)/3)^2*((16384*x^14 - 745472*x^13 + 15282176*x^12 - 186554368*x^11 + 1509860352*x^10 -
      8534862336*x^9 + 34569337088*x^8 - 101240723584*x^7 + 213511602304*x^6 - 318646520192*x^5 +
      325020049536*x^4 - 212773736448*x^3 + 79211036160*x^2 - 12454041600*x) / 1307674368000) -
      9*((256*x^8 - 3584*x^7 + 20608*x^6 - 62720*x^5 + 108304*x^4 - 105056*x^3 + 52272*x^2 -
      10080*x) / 362880)*((1024*x^10 - 23040*x^9 + 222720*x^8 - 1209600*x^7 + 4049472*x^6 -
      8618400*x^5 + 11578880*x^4 - 9381600*x^3 + 4106304*x^2 - 725760*x) / 39916800) - 9*((64*x^6
      - 480*x^5 + 1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) / 5040)*((4096*x^12 - 135168*x^11 +
      1971200*x^10 - 16727040*x^9 + 91500288*x^8 - 337607424*x^7 + 853730240*x^6 - 1471863360*x^5
      + 1684129216*x^4 - 1207343808*x^3 + 482175360*x^2 - 79833600*x) / 6227020800) - 9*((16*x^4
      - 48*x^3 + 44*x^2 - 12*x) / 120)*((16384*x^14 - 745472*x^13 + 15282176*x^12 -
      186554368*x^11 + 1509860352*x^10 - 8534862336*x^9 + 34569337088*x^8 - 101240723584*x^7 +
      213511602304*x^6 - 318646520192*x^5 + 325020049536*x^4 - 212773736448*x^3 + 79211036160*x^2
      - 12454041600*x) / 1307674368000) - 9*(x*(2*x - 1)/3)*((65536*x^16 - 3932160*x^15 +
      107806720*x^14 - 1789132800*x^13 + 20068851712*x^12 - 160887767040*x^11 + 950370037760*x^10
      - 4202305536000*x^9 + 13985569165568*x^8 - 34918810967040*x^7 + 64619014853120*x^6 -
      86618027059200*x^5 + 80911931261184*x^4 - 49326540917760*x^3 + 17356652006400*x^2 -
      2615348736000*x) / 355687428096000) + 9*((262144*x^18 - 20054016*x^17 + 708575232*x^16 -
      15341322240*x^15 + 227681599488*x^14 - 2454739402752*x^13 + 19878800441344*x^12 -
      123295117271040*x^11 + 591795092308992*x^10 - 2205749914587648*x^9 + 6367192396271616*x^8 -
      14109243671577600*x^7 + 23616809551000576*x^6 - 29097596987011584*x^5 +
      25333023611639808*x^4 - 14572819556997120*x^3 + 4893622362316800*x^2 - 711374856192000*x) /
      121645100408832000)
      = rhs x := by
  unfold rhs
  ring

/-- `cot²(π/3) = 1/3`. -/
theorem cot_pi_div_three_sq : Real.cot (Real.pi / 3) ^ 2 = 1 / 3 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  simp only [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  norm_num

/-- Consistency check of the intended meaning at `m = 1`: the only cotangent is `cot(π/3)`,
    and the right-hand side at `x = 1` is its `18`-th power. -/
theorem cot18_poly_rhs_one : rhs 1 = Real.cot (Real.pi / 3) ^ 18 := by
  rw [show (18 : ℕ) = 2 * 9 by norm_num, pow_mul, cot_pi_div_three_sq]
  unfold rhs
  norm_num

end TDLean.Spectral.BaselZeta18Poly
