/-
  TDLean.Spectral.BaselZeta14Poly

  ORACLE: spectral-theory/BaselZeta14Poly.v

  What the Rocq file proves (over the classical `Reals`, by `field`). One polynomial identity
  in a real variable `x`, `cot14_poly_id`: Newton's identity expressing the power sum
  `p_7` through elementary symmetric values `e_1, …, e_7`, with each `e_j` replaced by an
  explicit polynomial in `x` (`e_1 = x(2x−1)/3`,
  `e_2 = (16x⁴−48x³+44x²−12x)/120`, …), equals
  one explicit polynomial of degree 14 divided by an integer.

  What is proved here. The same identity over ℝ, by `ring` (it is a polynomial identity with
  rational coefficients, so it holds in every field of characteristic 0; `ring` checks it
  by normal form, independently of Coq's `field`).

  Intended meaning (the file's claim, via the BaselZeta14 development it feeds): with
  `x = m`, the `e_j(m)` are the elementary symmetric functions of `cot²(jπ/(2m+1))`,
  `1 ≤ j ≤ m`, so the right-hand side is `Σ_{j=1}^m cot^14(jπ/(2m+1))`. That link is NOT part
  of this file and is not proved here. As a consistency check we prove the `m = 1` instance
  of it outright: the right-hand side at `x = 1` equals `cot(π/3)^14 = 3^(-7)`
  (`cot14_poly_rhs_one`). Floating-point checks at `m = 2, 3, 5` (outside Lean) also agree.

  mathlib identification: `Real.cot` (`Real.cot_eq_cos_div_sin`) for the sanity check.
  Findings: the identity is true and correctly stated. No `Admitted`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace TDLean.Spectral.BaselZeta14Poly

set_option maxHeartbeats 2000000 in
-- elaborating and normalising a degree-2k polynomial identity with large numerals
/-- The right-hand side of `cot14_poly_id`, as a function of `x`. -/
noncomputable def rhs (x : ℝ) : ℝ :=
    (491520*x^14 + 3440640*x^13 + 5521408*x^12 - 11599872*x^11 - 33297408*x^10 + 21847040*x^9 +
      87991296*x^8 - 47290368*x^7 - 139644800*x^6 + 113541504*x^5 + 113995584*x^4 - 198457344*x^3
      + 101829150*x^2 - 18243225*x) / 273648375

set_option maxHeartbeats 4000000 in
-- elaborating and normalising a degree-2k polynomial identity with large numerals
/-- ORACLE: spectral-theory/BaselZeta14Poly.v : cot14_poly_id.
    Newton's identity for `p_7` with the `e_j` specialised to the stated polynomials. -/
theorem cot14_poly_id (x : ℝ) :
    (x*(2*x - 1)/3)^7 - 7*(x*(2*x - 1)/3)^5*((16*x^4 - 48*x^3 + 44*x^2 - 12*x) / 120) +
      14*(x*(2*x - 1)/3)^3*((16*x^4 - 48*x^3 + 44*x^2 - 12*x) / 120)^2 + 7*(x*(2*x -
      1)/3)^4*((64*x^6 - 480*x^5 + 1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) / 5040) - 7*(x*(2*x -
      1)/3)*((16*x^4 - 48*x^3 + 44*x^2 - 12*x) / 120)^3 - 21*(x*(2*x - 1)/3)^2*((16*x^4 - 48*x^3
      + 44*x^2 - 12*x) / 120)*((64*x^6 - 480*x^5 + 1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) /
      5040) - 7*(x*(2*x - 1)/3)^3*((256*x^8 - 3584*x^7 + 20608*x^6 - 62720*x^5 + 108304*x^4 -
      105056*x^3 + 52272*x^2 - 10080*x) / 362880) + 7*((16*x^4 - 48*x^3 + 44*x^2 - 12*x) /
      120)^2*((64*x^6 - 480*x^5 + 1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) / 5040) + 7*(x*(2*x -
      1)/3)*((64*x^6 - 480*x^5 + 1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) / 5040)^2 + 14*(x*(2*x -
      1)/3)*((16*x^4 - 48*x^3 + 44*x^2 - 12*x) / 120)*((256*x^8 - 3584*x^7 + 20608*x^6 -
      62720*x^5 + 108304*x^4 - 105056*x^3 + 52272*x^2 - 10080*x) / 362880) + 7*(x*(2*x -
      1)/3)^2*((1024*x^10 - 23040*x^9 + 222720*x^8 - 1209600*x^7 + 4049472*x^6 - 8618400*x^5 +
      11578880*x^4 - 9381600*x^3 + 4106304*x^2 - 725760*x) / 39916800) - 7*((64*x^6 - 480*x^5 +
      1360*x^4 - 1800*x^3 + 1096*x^2 - 240*x) / 5040)*((256*x^8 - 3584*x^7 + 20608*x^6 -
      62720*x^5 + 108304*x^4 - 105056*x^3 + 52272*x^2 - 10080*x) / 362880) - 7*((16*x^4 - 48*x^3
      + 44*x^2 - 12*x) / 120)*((1024*x^10 - 23040*x^9 + 222720*x^8 - 1209600*x^7 + 4049472*x^6 -
      8618400*x^5 + 11578880*x^4 - 9381600*x^3 + 4106304*x^2 - 725760*x) / 39916800) - 7*(x*(2*x
      - 1)/3)*((4096*x^12 - 135168*x^11 + 1971200*x^10 - 16727040*x^9 + 91500288*x^8 -
      337607424*x^7 + 853730240*x^6 - 1471863360*x^5 + 1684129216*x^4 - 1207343808*x^3 +
      482175360*x^2 - 79833600*x) / 6227020800) + 7*((16384*x^14 - 745472*x^13 + 15282176*x^12 -
      186554368*x^11 + 1509860352*x^10 - 8534862336*x^9 + 34569337088*x^8 - 101240723584*x^7 +
      213511602304*x^6 - 318646520192*x^5 + 325020049536*x^4 - 212773736448*x^3 + 79211036160*x^2
      - 12454041600*x) / 1307674368000)
      = rhs x := by
  unfold rhs
  ring

/-- `cot²(π/3) = 1/3`. -/
theorem cot_pi_div_three_sq : Real.cot (Real.pi / 3) ^ 2 = 1 / 3 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  simp only [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  norm_num

/-- Consistency check of the intended meaning at `m = 1`: the only cotangent is `cot(π/3)`,
    and the right-hand side at `x = 1` is its `14`-th power. -/
theorem cot14_poly_rhs_one : rhs 1 = Real.cot (Real.pi / 3) ^ 14 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num, pow_mul, cot_pi_div_three_sq]
  unfold rhs
  norm_num

end TDLean.Spectral.BaselZeta14Poly
