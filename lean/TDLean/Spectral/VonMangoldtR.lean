/-
  TDLean.Spectral.VonMangoldtR

  ORACLE: spectral-theory/VonMangoldtR.v

  WHAT IS PROVED. For real `p > 1` and `s > 0`, with `fug = fugacity p s = exp (-s log p)`
  (`= p^{-s}`), the logarithm of the Euler factor `Z_p(s) = 1/(1 - fug)` has derivative
  `-log p · fug/(1 - fug)` at `s` (`vonmangoldt_logderiv`, stated with `HasDerivAt`).

  Beyond the Coq file (its prose claim, now a theorem): for a prime `p` and `s > 0`,
  `log p · fug/(1-fug) = ∑_{k ≥ 1} Λ(p^k) p^{-ks}` with mathlib's von Mangoldt function
  `Λ = ArithmeticFunction.vonMangoldt` (`neg_logderiv_hasSum_vonMangoldt`, a `HasSum`).

  MATHLIB IDENTIFICATIONS. `derivable_pt_lim f s l` ↦ `HasDerivAt f l s`
  (`CoqReals.derivable_pt_lim_iff`); Coq's `ln` agrees with `Real.log` here since every
  argument is positive (`1/(1-fug) > 0`, `p > 1`); `fugacity p s = p ^ (-s)`
  (`LadderDerivR.fugacity_eq_rpow`); `Λ(p^k) = log p` (`vonMangoldt_apply_pow`,
  `vonMangoldt_apply_prime`).

  FINDINGS. True as stated. The hypothesis `0 < s` is what makes `fug < 1`; for `s < 0`,
  `1/(1-fug) < 0` and Coq's `ln` (zero on `(-∞,0]`) and mathlib's `log |·|` would differ.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.LadderDerivR
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace TDLean.Spectral.VonMangoldtR

open Real TDLean.Spectral.LadderDerivR

theorem fugacity_pos (p s : ℝ) : 0 < fugacity p s := exp_pos _

theorem fugacity_lt_one {p s : ℝ} (hp : 1 < p) (hs : 0 < s) : fugacity p s < 1 := by
  unfold fugacity
  rw [Real.exp_lt_one_iff]
  have := log_pos hp
  nlinarith

/-- ORACLE: spectral-theory/VonMangoldtR.v : vonmangoldt_logderiv.
  `d/ds log (1/(1 - p^{-s})) = -log p · p^{-s}/(1 - p^{-s})` for `p > 1`, `s > 0`. -/
theorem vonmangoldt_logderiv (p s : ℝ) (hp : 1 < p) (hs : 0 < s) :
    HasDerivAt (fun s => Real.log (1 / (1 - fugacity p s)))
      (-Real.log p * (fugacity p s / (1 - fugacity p s))) s := by
  have hlt := fugacity_lt_one hp hs
  have hne : 1 - fugacity p s ≠ 0 := by linarith
  have hZ := euler_factor_energy_deriv p s hlt.ne
  have hpos : 1 / (1 - fugacity p s) ≠ 0 := by positivity
  have h := hZ.log hpos
  convert h using 1
  field_simp

/-- The Dirichlet series side: for a prime `p` and `s > 0`,
  `∑_{k ≥ 0} Λ(p^{k+1}) · (p^{-s})^{k+1} = log p · fug/(1 - fug)`. -/
theorem neg_logderiv_hasSum_vonMangoldt {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0 < s) :
    HasSum (fun k : ℕ => ArithmeticFunction.vonMangoldt (p ^ (k + 1)) *
        fugacity p s ^ (k + 1))
      (Real.log p * (fugacity p s / (1 - fugacity p s))) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 := (fugacity_pos p s).le
  have h1 := fugacity_lt_one hp1 hs
  have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left (Real.log p * fugacity p s)
  convert hg using 1
  · funext k
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
      ArithmeticFunction.vonMangoldt_apply_prime hp, pow_succ]
    ring
  · field_simp

/-- The terms are `Λ(p^k) · p^{-ks}` with the real power `p^{-ks}`. -/
theorem fugacity_pow_eq_rpow {p : ℕ} (hp : p.Prime) (s : ℝ) (k : ℕ) :
    fugacity p s ^ k = (p : ℝ) ^ (-(k * s)) := by
  rw [fugacity_eq_rpow _ _ (by exact_mod_cast hp.pos), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  ring_nf

end TDLean.Spectral.VonMangoldtR
