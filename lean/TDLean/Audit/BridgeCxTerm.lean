/-
  TDLean.Audit.BridgeCxTerm -- wave B4 of the `cx_rh_iff_zeta_rh` cross-check: the terms of `η`.

  * `toC_phi_mul`: `w · φ(w) = 1 − e^{−w}` read classically (from `Cx.phi_identity`);
  * `toReal_lgap`, `toReal_xgap`;
  * **`toC_cterm`**: for `toC s ≠ 1` the tower's term `cₙ(s)` is the classical `zetaDiff (toC s) n`
    (through `TDLean.Zeta.zetaDiff_eq_T`; no constructive apartness witness is needed).

  Classical (Audit only).
-/
import TDLean.Audit.BridgeCxExp
import TDLean.Constructive.CxZetaCont
import TDLean.Zeta.Telescope

namespace TDLean.Audit.BridgeCx

open TDLean.Constructive Q Filter Topology

theorem toC_phi_mul (w : Cx) : toC w * toC (Cx.phi w) = 1 - Complex.exp (-toC w) := by
  have h := toC_respects (Cx.phi_identity w)
  rwa [toC_mul, toC_add, toC_one, toC_neg, toC_exp, toC_neg, ← sub_eq_add_neg] at h

theorem toReal_lgap (n : ℕ) :
    toReal (Cx.lgap n) = Real.log (((n + 1 : ℕ) : ℝ) + 1) - Real.log ((n : ℝ) + 1) := by
  show toReal (R.lnat (n + 1) + -R.lnat n) = _
  rw [toReal_add, toReal_neg, toReal_lnat, toReal_lnat]; ring

theorem toReal_xgap (n : ℕ) :
    toReal (Cx.xgap n) = ((n + 1 : ℕ) : ℝ) * toReal (Cx.lgap n) := by
  show toReal (R.ofQ (mq (n + 1)) * Cx.lgap n) = _
  rw [toReal_mul, toReal_ofQ, qR_mq]

/-- **The terms of `η` are the classical difference terms.** -/
theorem toC_cterm (s : Cx) (n : ℕ) (hs : toC s ≠ 1) :
    toC (Cx.cterm s n) = TDLean.Zeta.zetaDiff (toC s) n := by
  -- the left side
  have hL : toC (Cx.cterm s n) = Complex.exp (-(toC s * (Real.log ((n : ℝ) + 1) : ℂ))) *
      (1 - (((n + 1 : ℕ) : ℝ) : ℂ) * (toReal (Cx.lgap n) : ℂ) * toC (Cx.phi (Cx.wgap s n))) := by
    show toC (Cx.npow s n * (Cx.ofR (R.ofQ 1) + -(Cx.ofR (Cx.xgap n) * Cx.phi (Cx.wgap s n)))) = _
    rw [toC_mul, toC_npow_exp, toC_add, toC_one, toC_neg, toC_mul, toC_ofR, toReal_xgap,
      ← sub_eq_add_neg]
    push_cast; ring
  have hP := toC_phi_mul (Cx.wgap s n)
  have hw : toC (Cx.wgap s n) = (toReal (Cx.lgap n) : ℂ) * (toC s - 1) := by
    show toC (Cx.ofR (Cx.lgap n) * (s + -Cx.ofR (R.ofQ 1))) = _
    rw [toC_mul, toC_ofR, toC_sub, toC_one]
  rw [hw] at hP
  rw [hL, TDLean.Zeta.zetaDiff_eq_T n hs, TDLean.Zeta.zetaT, TDLean.Zeta.zetaT,
    cpow_pos (x := (n : ℝ) + 1) (by positivity) (-toC s),
    cpow_pos (x := (n : ℝ) + 1) (by positivity) (1 - toC s),
    cpow_pos (x := ((n + 1 : ℕ) : ℝ) + 1) (by positivity) (1 - toC s)]
  rw [toReal_lgap] at hP ⊢
  -- abstract the logarithms
  generalize hz : toC s = z at hs hP ⊢
  generalize hP' : toC (Cx.phi _) = P at hP ⊢
  have hA : Complex.exp ((Real.log ((n : ℝ) + 1) : ℝ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by positivity)]; push_cast; ring
  generalize ha : Real.log ((n : ℝ) + 1) = a at hA hP ⊢
  generalize hb : Real.log (((n + 1 : ℕ) : ℝ) + 1) = b at hP ⊢
  generalize hN : (((n + 1 : ℕ) : ℝ) : ℂ) = N at hA ⊢
  push_cast at hP ⊢
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 hs
  -- exponential identities
  have e0 : Complex.exp ((a : ℂ) * -z) = Complex.exp (-(z * a)) := by congr 1; ring
  have e1 : Complex.exp ((a : ℂ) * (1 - z)) = Complex.exp (-(z * a)) * N := by
    rw [← hA, ← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp ((b : ℂ) * (1 - z)) =
      Complex.exp (-(z * a)) * N * Complex.exp (-(((b : ℂ) - a) * (z - 1))) := by
    rw [← e1, ← Complex.exp_add]; congr 1; ring
  have key : ((b : ℂ) - a) * P = (1 - Complex.exp (-(((b : ℂ) - a) * (z - 1)))) / (z - 1) := by
    rw [eq_div_iff hz1, ← hP]; ring
  rw [e0, e1, e2, show N * ((b : ℂ) - a) * P = N * (((b : ℂ) - a) * P) by ring, key]
  field_simp

end TDLean.Audit.BridgeCx
