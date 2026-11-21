/-
  TDLean.Audit.BridgeCxExp -- wave B3 of the `cx_rh_iff_zeta_rh` cross-check: transcendentals.

  * `toC_exp`: the tower's `Cx.exp` is `Complex.exp` (through `exp_eqv_expS`, `Σ zⁿ/n!`);
  * `toReal_exp`, `toReal_log` (through `R.exp_log`, no log series), `toReal_lnat`;
  * `toC_npow`: the tower's `(n+1)^{−s}` is `((n+1 : ℝ) : ℂ) ^ (−s)`.

  Only pushed `Eqv` lemmas are used; `R.exp`, `R.log` are never unfolded. Classical (Audit only).
-/
import TDLean.Audit.BridgeCxLim
import TDLean.Constructive.CxExpSeries
import TDLean.Constructive.DirichletTerm
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace TDLean.Audit.BridgeCx

open TDLean.Constructive Q Filter Topology

theorem qR_mq (M : ℕ) : qR (mq M) = M := by
  rw [qR_ofInt]; push_cast; rfl

theorem qR_tm (q : Q) : ∀ n, qR (tm q n) = qR q ^ n / (n.factorial : ℝ)
  | 0 => by
    show qR (1 : Q) = _
    show ((1 : Int) : ℝ) / ((1 : Nat) : ℝ) = _
    simp
  | n + 1 => by
    show qR (tm q n * q * invSucc n) = _
    rw [qR_mul, qR_mul, qR_tm q n, qR_invSucc, Nat.factorial_succ]
    have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    push_cast
    field_simp
    ring

theorem toC_ecoef (n : ℕ) : toC (Cx.ecoef n) = 1 / (n.factorial : ℂ) := by
  show toC (Cx.ofR (R.ofQ (tm (mq 1) n))) = _
  rw [toC_ofR, toReal_ofQ, qR_tm, qR_mq]
  push_cast; simp

theorem toC_expS (z : Cx) : toC (Cx.expS z) = Complex.exp (toC z) := by
  apply toC_psum
  have h := NormedSpace.expSeries_div_hasSum_exp (toC z)
  rw [← Complex.exp_eq_exp_ℂ] at h
  convert h using 1
  funext n
  rw [toC_ecoef]; ring

/-- **The tower's exponential is `Complex.exp`.** -/
theorem toC_exp (z : Cx) : toC (Cx.exp z) = Complex.exp (toC z) := by
  rw [toC_respects (Cx.exp_eqv_expS z), toC_expS]

theorem toReal_exp (x : R) : toReal (R.exp x) = Real.exp (toReal x) := by
  have h := toC_respects (Cx.exp_ofR x)
  rw [toC_exp, toC_ofR, toC_ofR, ← Complex.ofReal_exp] at h
  exact (Complex.ofReal_inj.1 h).symm

theorem toReal_log (y : R) (hy : R.PosBound y) : toReal (R.log y hy) = Real.log (toReal y) := by
  have h := eqv_iff.1 (R.exp_log y hy)
  rw [toReal_exp] at h
  rw [← h, Real.log_exp]

theorem toReal_lnat (n : ℕ) : toReal (R.lnat n) = Real.log ((n : ℝ) + 1) := by
  show toReal (R.log (R.ofQ (mq (n + 1))) (R.natPB n)) = _
  rw [toReal_log, toReal_ofQ, qR_mq]; push_cast; rfl

/-- `x^y = exp (log x · y)` for real `x > 0`. -/
theorem cpow_pos {x : ℝ} (hx : 0 < x) (y : ℂ) :
    (x : ℂ) ^ y = Complex.exp ((Real.log x : ℂ) * y) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]

theorem toC_npow_exp (s : Cx) (n : ℕ) :
    toC (Cx.npow s n) = Complex.exp (-(toC s * (Real.log ((n : ℝ) + 1) : ℂ))) := by
  show toC (Cx.exp (-(s * Cx.ofR (R.lnat n)))) = _
  rw [toC_exp, toC_neg, toC_mul, toC_ofR, toReal_lnat]

/-- **The tower's `(n+1)^{−s}`.** -/
theorem toC_npow (s : Cx) (n : ℕ) :
    toC (Cx.npow s n) = (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-toC s) := by
  rw [toC_npow_exp, cpow_pos (by positivity)]
  congr 1; ring

end TDLean.Audit.BridgeCx
