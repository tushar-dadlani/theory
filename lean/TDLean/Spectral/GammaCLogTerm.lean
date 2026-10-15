/-
  TDLean.Spectral.GammaCLogTerm

  ORACLE: spectral-theory/GammaCLogTerm.v

  WHAT THE ROCQ FILE PROVES. On the convex open half-plane `RG = {Re z > −½}`, with
  `k = n + 1`, `gterm n z = 1/(k + z) − 1/k` has derivative `dgterm n z = −1/(k + z)²`
  (`gterm_deriv`), and `|dgterm n z| ≤ 1/k²` for `Re z ≥ 0` (`Cmod_dgterm_le`). The primitive
  `tterm n = PrimC (ghat n) 0` (segment integral from `0`) of the clamped integrand
  `ghat n w = 1/(k + cl w) − 1/k` (`cl` clamps `Re` to `≥ −½`; `ghat = gterm` on `RG`,
  `ghat_eq_gterm`; `ghat` is continuous, `ghat_cc`) satisfies `tterm n' = gterm n` on `RG`
  (`tterm_deriv`) and `tterm n 0 = 0` (`tterm_0`). All 16 Rocq results and the definitions
  `RG`, `gterm`, `dgterm`, `cl`, `ghat`, `tterm` are ported with their names.

  TRANSCRIPTION. `C` is `ℂ`, `RtoC (INR (S n))` is `(n : ℂ) + 1`, `Cmod` is `‖·‖`,
  `is_Cderiv F z d` is `HasDerivAt F d z`, `Ccont` is `CIntegral2.Ccont` (`↔ Continuous`),
  `CcontC`, `Convex`, `Open`, `PrimC` are `CSegInt.CcontC`, `CPrimConv.Convex`/`Open`/`PrimC`.
  `mkC (Rmax (Re w) (−/2)) (Im w)` is `⟨max w.re (−2⁻¹), w.im⟩`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `tterm_eq_log`: on `RG`, `tterm n z = log (1 + z/k) − z/k` (principal `Complex.log`):
    the header's intended "log-derivative term" is what `tterm` is (identity on the
    preconnected `RG` via `IsOpen.eqOn_of_deriv_eq`, both vanish at `0`).
  * `RG_set_convex`, `RG_set_open`: `RG` is mathlib-`Convex ℝ` and `IsOpen`;
    `continuous_ghat`: `ghat n` is `Continuous`.

  FINDINGS. All true as stated; nothing vacuous. `kz_ne0` and `gterm_deriv` hold on the larger
  set `Re z > −k`; `Cmod_dgterm_le` needs only `Re z ≥ 0`, as stated. The header also calls
  `gterm` "`−z/(k(k+z))`", which is the same function (`gterm_eq`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CSegInt
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.CWindingOffCenter
import TDLean.Spectral.CImproperIntegral
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.CDeriv
import TDLean.Spectral.CHoloCalculus
import TDLean.Spectral.CPrimConv
import TDLean.Spectral.CZetaDeriv2
import TDLean.Spectral.CTruncDisk
import TDLean.Spectral.CSeries
import TDLean.Spectral.PerronRemovable
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace TDLean.Spectral.GammaCLogTerm

open Complex Set TDLean.Spectral.CIntegral2 TDLean.Spectral.CSegInt TDLean.Spectral.CPrimConv

/-- ORACLE: spectral-theory/GammaCLogTerm.v : Snpos. `1 ≤ n + 1`. -/
theorem Snpos (n : ℕ) : (1 : ℝ) ≤ (n : ℝ) + 1 := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- ORACLE (definition): spectral-theory/GammaCLogTerm.v : RG. `Re z > −½`. -/
def RG (z : ℂ) : Prop := -2⁻¹ < z.re

/-- ORACLE: spectral-theory/GammaCLogTerm.v : RG_C0. -/
theorem RG_C0 : RG 0 := by unfold RG; norm_num

/-- `RG` as a set is mathlib-convex. -/
theorem RG_set_convex : _root_.Convex ℝ {z : ℂ | RG z} := convex_halfSpace_re_gt _

/-- `RG` as a set is open. -/
theorem RG_set_open : IsOpen {z : ℂ | RG z} := isOpen_lt continuous_const continuous_re

/-- ORACLE: spectral-theory/GammaCLogTerm.v : RG_convex. -/
theorem RG_convex : Convex RG := (Convex_iff {z : ℂ | RG z}).2 RG_set_convex

/-- ORACLE: spectral-theory/GammaCLogTerm.v : RG_open. -/
theorem RG_open : Open RG := (Open_iff {z : ℂ | RG z}).2 RG_set_open

/-- ORACLE (definition): spectral-theory/GammaCLogTerm.v : gterm. `1/(k + z) − 1/k`. -/
noncomputable def gterm (n : ℕ) (z : ℂ) : ℂ := ((n : ℂ) + 1 + z)⁻¹ - ((n : ℂ) + 1)⁻¹

/-- ORACLE (definition): spectral-theory/GammaCLogTerm.v : dgterm. `−1/(k + z)²`. -/
noncomputable def dgterm (n : ℕ) (z : ℂ) : ℂ := -(((n : ℂ) + 1 + z) * ((n : ℂ) + 1 + z))⁻¹

theorem k_ne0 (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by
  have := Snpos n
  intro h; have h' := congrArg re h; simp at h'; linarith

/-- ORACLE: spectral-theory/GammaCLogTerm.v : kz_ne0. -/
theorem kz_ne0 (n : ℕ) (z : ℂ) (hz : RG z) : (n : ℂ) + 1 + z ≠ 0 := by
  have := Snpos n
  unfold RG at hz
  intro h; have h' := congrArg re h; simp at h'; linarith

/-- The header's form `gterm n z = −z/(k(k + z))` (on `RG`). -/
theorem gterm_eq (n : ℕ) (z : ℂ) (hz : RG z) :
    gterm n z = -z / (((n : ℂ) + 1) * ((n : ℂ) + 1 + z)) := by
  have h1 := k_ne0 n
  have h2 := kz_ne0 n z hz
  rw [gterm]; field_simp; ring

/-- ORACLE: spectral-theory/GammaCLogTerm.v : gterm_deriv. -/
theorem gterm_deriv (n : ℕ) (z : ℂ) (hz : RG z) : HasDerivAt (gterm n) (dgterm n z) z := by
  have hG : HasDerivAt (fun w => (n : ℂ) + 1 + w) 1 z := (hasDerivAt_id z).const_add _
  have h := (hG.inv (kz_ne0 n z hz)).sub_const ((n : ℂ) + 1)⁻¹
  convert h using 1
  rw [dgterm, neg_div, one_div, pow_two]

/-- ORACLE: spectral-theory/GammaCLogTerm.v : Cmod_dgterm_le.
`‖dgterm n z‖ ≤ 1/k²` for `Re z ≥ 0`. -/
theorem Cmod_dgterm_le (n : ℕ) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖dgterm n z‖ ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have hS := Snpos n
  have hk : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + z‖ := by
    refine le_trans ?_ (re_le_norm _)
    simp; linarith
  rw [dgterm, norm_neg, norm_inv, norm_mul, pow_two]
  exact inv_anti₀ (by positivity) (mul_le_mul hk hk (by linarith) (by linarith))

/-! ## The globally continuous clamp -/

/-- ORACLE (definition): spectral-theory/GammaCLogTerm.v : cl. `Re` clamped to `≥ −½`. -/
noncomputable def cl (w : ℂ) : ℂ := ⟨max w.re (-2⁻¹), w.im⟩

/-- ORACLE (definition): spectral-theory/GammaCLogTerm.v : ghat. -/
noncomputable def ghat (n : ℕ) (w : ℂ) : ℂ := ((n : ℂ) + 1 + cl w)⁻¹ - ((n : ℂ) + 1)⁻¹

/-- ORACLE: spectral-theory/GammaCLogTerm.v : cl_id. -/
theorem cl_id (w : ℂ) (hw : -2⁻¹ < w.re) : cl w = w := by
  apply Complex.ext
  · simp [cl, max_eq_left hw.le]
  · simp [cl]

/-- ORACLE: spectral-theory/GammaCLogTerm.v : ghat_eq_gterm. -/
theorem ghat_eq_gterm (n : ℕ) (w : ℂ) (hw : RG w) : ghat n w = gterm n w := by
  rw [ghat, gterm, cl_id w hw]

/-- ORACLE: spectral-theory/GammaCLogTerm.v : Ccont_minus. -/
theorem Ccont_minus (f g : ℝ → ℂ) (hf : Ccont f) (hg : Ccont g) :
    Ccont fun u => f u - g u := by
  rw [Ccont_iff] at *; exact hf.sub hg

theorem continuous_cl : Continuous cl := by
  have : cl = fun w => ((max w.re (-2⁻¹) : ℝ) : ℂ) + (w.im : ℂ) * I := by
    funext w; apply Complex.ext <;> simp [cl]
  rw [this]
  exact (continuous_ofReal.comp (continuous_re.max continuous_const)).add
    ((continuous_ofReal.comp continuous_im).mul continuous_const)

/-- ORACLE: spectral-theory/GammaCLogTerm.v : cont_cl. -/
theorem cont_cl (g : ℝ → ℂ) (hg : Ccont g) : Ccont fun u => cl (g u) := by
  rw [Ccont_iff] at *; exact continuous_cl.comp hg

/-- ORACLE: spectral-theory/GammaCLogTerm.v : denom_ne0. -/
theorem denom_ne0 (n : ℕ) (w : ℂ) : (n : ℂ) + 1 + cl w ≠ 0 := by
  have := Snpos n
  have hm := le_max_right w.re (-2⁻¹)
  intro h; have h' := congrArg re h; simp [cl] at h'; linarith

/-- `ghat n` is continuous on all of `ℂ`. -/
theorem continuous_ghat (n : ℕ) : Continuous (ghat n) :=
  ((continuous_const.add continuous_cl).inv₀ (denom_ne0 n)).sub continuous_const

/-- ORACLE: spectral-theory/GammaCLogTerm.v : ghat_cc. -/
theorem ghat_cc (n : ℕ) : CcontC (ghat n) := CcontC_of_continuous (continuous_ghat n)

/-- ORACLE: spectral-theory/GammaCLogTerm.v : ghat_hol. -/
theorem ghat_hol (n : ℕ) (z : ℂ) (hz : RG z) : ∃ d, HasDerivAt (ghat n) d z := by
  refine ⟨dgterm n z, (gterm_deriv n z hz).congr_of_eventuallyEq ?_⟩
  filter_upwards [RG_set_open.mem_nhds hz] with w hw
  exact ghat_eq_gterm n w hw

/-! ## The primitive `tterm = PrimC ghat` -/

/-- ORACLE (definition): spectral-theory/GammaCLogTerm.v : tterm. `∫_{[0, z]} ghat n`. -/
noncomputable def tterm (n : ℕ) : ℂ → ℂ := PrimC (ghat n) 0

/-- ORACLE: spectral-theory/GammaCLogTerm.v : tterm_deriv. -/
theorem tterm_deriv (n : ℕ) (z : ℂ) (hz : RG z) : HasDerivAt (tterm n) (gterm n z) z := by
  have h := PrimC_deriv RG_convex RG_open (ghat_cc n) (ghat_hol n) RG_C0 z hz
  rwa [ghat_eq_gterm n z hz] at h

/-- ORACLE: spectral-theory/GammaCLogTerm.v : tterm_0. -/
theorem tterm_0 (n : ℕ) : tterm n 0 = 0 := seg_int_self _ _

/-! ## Beyond Rocq: `tterm` is `log (1 + z/k) − z/k` -/

theorem one_add_div_mem_slitPlane (n : ℕ) (z : ℂ) (hz : RG z) :
    1 + z / ((n : ℂ) + 1) ∈ slitPlane := by
  have hS := Snpos n
  unfold RG at hz
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  have hk : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hk, add_re, one_re, div_ofReal_re]
  have : -2⁻¹ / ((n : ℝ) + 1) < z.re / ((n : ℝ) + 1) :=
    div_lt_div_of_pos_right hz (by linarith)
  have h2 : -2⁻¹ / ((n : ℝ) + 1) ≥ -2⁻¹ := by
    rw [ge_iff_le, le_div_iff₀ (by linarith)]; nlinarith
  linarith

/-- The log term `L n z = log (1 + z/k) − z/k`. -/
noncomputable def logTerm (n : ℕ) (z : ℂ) : ℂ :=
  log (1 + z / ((n : ℂ) + 1)) - z / ((n : ℂ) + 1)

theorem logTerm_deriv (n : ℕ) (z : ℂ) (hz : RG z) :
    HasDerivAt (logTerm n) (gterm n z) z := by
  have hk := k_ne0 n
  have hkz := kz_ne0 n z hz
  have hf : HasDerivAt (fun w => 1 + w / ((n : ℂ) + 1)) (1 / ((n : ℂ) + 1)) z :=
    ((hasDerivAt_id z).div_const _).const_add 1
  have h := (hf.clog (one_add_div_mem_slitPlane n z hz)).sub
    ((hasDerivAt_id z).div_const ((n : ℂ) + 1))
  convert h using 1
  rw [gterm]
  have h3 : 1 + z / ((n : ℂ) + 1) ≠ 0 := by
    rw [one_add_div hk]; exact div_ne_zero hkz hk
  field_simp

/-- **`tterm n z = log (1 + z/(n+1)) − z/(n+1)`** on `RG` (principal branch). -/
theorem tterm_eq_log (n : ℕ) (z : ℂ) (hz : RG z) : tterm n z = logTerm n z := by
  have hU := RG_set_open
  have hd1 : DifferentiableOn ℂ (tterm n) {z | RG z} := fun w hw =>
    (tterm_deriv n w hw).differentiableAt.differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (logTerm n) {z | RG z} := fun w hw =>
    (logTerm_deriv n w hw).differentiableAt.differentiableWithinAt
  refine hU.eqOn_of_deriv_eq RG_set_convex.isPreconnected hd1 hd2 (fun w hw => ?_)
    (show (0 : ℂ) ∈ {z | RG z} from RG_C0) ?_ hz
  · rw [(tterm_deriv n w hw).deriv, (logTerm_deriv n w hw).deriv]
  · simp [tterm_0, logTerm]

end TDLean.Spectral.GammaCLogTerm
