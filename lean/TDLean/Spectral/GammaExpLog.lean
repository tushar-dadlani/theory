/-
  TDLean.Spectral.GammaExpLog

  ORACLE: spectral-theory/GammaExpLog.v

  WHAT THE ROCQ FILE PROVES. With `k = n + 1`, the Weierstrass factor
  `wcf z k = (1 + z/k) e^{−z/k}` (`GammaCWeierstrass`) and the primitive `tterm n` of
  `gterm n z = 1/(k + z) − 1/k` (`GammaCLogTerm`), on `RG = {Re z > −½}`:
  * `exp_tterm`: `e^{tterm n z} = wcf z k`, since both solve `F' = F · gterm n`, `F 0 = 1`
    (`wcf_deriv`, the quotient `Qf` has derivative `0`: `Qf_deriv0`, then
    `CDerivConst.Cderiv0_const` on the convex `RG`: `RG_convex`, `RG_C0`);
  * the bookkeeping `Cexpf_zero`, `tterm_C0`, `wcf_val`, `wcf_C0`, `wcf_ne0`, `wcf_zero`,
    `RG_of_Re`, `Cderiv_mul_cst_r`, and the sequence facts `CUn_cv_Cexpf` (continuity of
    `exp`), `CUn_cv_shift`, `CUn_cv_unique`;
  * `Cexpf_Cpsum`: `e^{Σ_{k ≤ N} tterm k z} = Π_{k ≤ N+1} wcf z k`;
  * `Cexpf_Lf`: `e^{Lf z} = Wc z` and `Wc_ne0`: `Wc z ≠ 0`, both on `Re z > 0`.
  All 19 results (and the definition `Qf`) are ported with the same statements (`Cexpf` is
  `Complex.exp`, `is_Cderiv` is `HasDerivAt`, `RtoC (INR (S n))` is `((n + 1 : ℕ) : ℂ)`,
  `CUn_cv`/`Cpsum`/`Pprod` the repository's transcriptions).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `Cexpf_Lf` is `GammaCLogSum.Wc_eq_exp_Lf`; `exp_tterm` is `tterm = log(1 + z/k) − z/k`
    (`GammaCLogTerm.tterm_eq_log`, principal `Complex.log`) plus `exp ∘ log = id`; so
    `inv_Gamma_eq`: `1/Γ(z) = z e^{γz} e^{Lf z}` (mathlib's `Complex.Gamma`, `Re z > 0`).
  * `Wc_eq_zero_iff`: `Wc z = 0 ↔ z ∈ {−1, −2, …}` (`Wc = e^{−γz}/Γ(z+1)`,
    `GammaCHolo.Wc_eq`), so `Wc_ne0` holds on all of `ℂ` minus the negative integers;
    `wcf_eq_zero_iff`: `wcf z k = 0 ↔ z = −k`.
  * `Qf_eq_one`: the quotient is identically `1` on `RG`.

  FINDINGS. All true, none vacuous. `Wc_ne0`'s hypothesis `Re z > 0` is far from needed
  (`Wc_eq_zero_iff`); `exp_tterm` needs only that `RG` avoid `z = −k` (the Rocq domain
  `Re z > −½` is the domain on which `tterm` was built).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.CDeriv
import TDLean.Spectral.CHoloCalculus
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CexpfDeriv
import TDLean.Spectral.CSeries
import TDLean.Spectral.CInfProd
import TDLean.Spectral.CPrimConv
import TDLean.Spectral.CDerivConst
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.GammaCLogTerm
import TDLean.Spectral.GammaCLogSum
import TDLean.Spectral.GammaCWeierstrass
import TDLean.Spectral.CPolarDir
import TDLean.Spectral.GammaCHolo

namespace TDLean.Spectral.GammaExpLog

open Complex Filter Topology Finset
open TDLean.Spectral.GammaCLogTerm (RG gterm tterm tterm_deriv logTerm logTerm_deriv
  tterm_eq_log)
open TDLean.Spectral.GammaCLogSum (Lf exp_logTerm)
open TDLean.Spectral.GammaCWeierstrass (wcf Wc Wc_tendsto)
open TDLean.Spectral.CSeries (CUn_cv CUn_cv_iff Cpsum Cpsum_eq)
open TDLean.Spectral.CInfProd (Pprod)
open TDLean.Spectral.CPrimConv (Convex)
open TDLean.Spectral.EulerMascheroni (gamma)

/-! ## The domain -/

/-- ORACLE: spectral-theory/GammaExpLog.v : RG_convex. `RG = {Re z > −½}` is convex. -/
theorem RG_convex : Convex RG := GammaCLogTerm.RG_convex

/-- ORACLE: spectral-theory/GammaExpLog.v : RG_C0. `0 ∈ RG`. -/
theorem RG_C0 : RG 0 := GammaCLogTerm.RG_C0

/-- ORACLE: spectral-theory/GammaExpLog.v : Cexpf_zero. `e⁰ = 1`. -/
theorem Cexpf_zero : Complex.exp 0 = 1 := Complex.exp_zero

/-- ORACLE: spectral-theory/GammaExpLog.v : tterm_C0. `tterm n 0 = 0`. -/
theorem tterm_C0 (n : ℕ) : tterm n 0 = 0 := GammaCLogTerm.tterm_0 n

/-! ## The `k`-th product factor -/

/-- ORACLE: spectral-theory/GammaExpLog.v : wcf_val. `wcf w k = (1 + w/k) e^{−w/k}`. -/
theorem wcf_val (w : ℂ) (n : ℕ) :
    wcf w (n + 1) = (1 + w / ((n + 1 : ℕ) : ℂ)) * Complex.exp (-(w / ((n + 1 : ℕ) : ℂ))) :=
  rfl

/-- ORACLE: spectral-theory/GammaExpLog.v : wcf_C0. `wcf 0 k = 1`. -/
theorem wcf_C0 (n : ℕ) : wcf 0 (n + 1) = 1 := GammaCHolo.wcf_zero _

theorem kcast (n : ℕ) : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring

/-- `wcf z k = e^{log(1 + z/k) − z/k}` on `RG` (principal log). -/
theorem wcf_eq_exp_logTerm (z : ℂ) (n : ℕ) (hz : RG z) :
    wcf z (n + 1) = Complex.exp (logTerm n z) := (exp_logTerm n z hz).symm

/-- **Beyond Rocq.** `wcf z k = 0 ↔ z = −k`. -/
theorem wcf_eq_zero_iff (z : ℂ) (n : ℕ) : wcf z (n + 1) = 0 ↔ z = -((n + 1 : ℕ) : ℂ) := by
  have hk : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [wcf_val, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]
  constructor
  · intro h
    have : z = (1 + z / ((n + 1 : ℕ) : ℂ)) * ((n + 1 : ℕ) : ℂ) - ((n + 1 : ℕ) : ℂ) := by
      field_simp; ring
    rw [this, h]; ring
  · rintro rfl; field_simp; ring

/-- ORACLE: spectral-theory/GammaExpLog.v : wcf_ne0. `wcf z k ≠ 0` on `RG`. -/
theorem wcf_ne0 (z : ℂ) (n : ℕ) (Hz : RG z) : wcf z (n + 1) ≠ 0 := by
  rw [wcf_eq_exp_logTerm z n Hz]; exact Complex.exp_ne_zero _

/-- ORACLE: spectral-theory/GammaExpLog.v : Cderiv_mul_cst_r.
`(F · c)' = F' · c`. -/
theorem Cderiv_mul_cst_r (F : ℂ → ℂ) (z dF c : ℂ) (HF : HasDerivAt F dF z) :
    HasDerivAt (fun w => F w * c) (dF * c) z := HF.mul_const c

/-! ## Both sides solve `F' = F · gterm` -/

/-- ORACLE: spectral-theory/GammaExpLog.v : wcf_deriv.
`(wcf · k)' = wcf · k · gterm n` on `RG`. -/
theorem wcf_deriv (z : ℂ) (n : ℕ) (Hz : RG z) :
    HasDerivAt (fun w => wcf w (n + 1)) (wcf z (n + 1) * gterm n z) z := by
  have h := (logTerm_deriv n z Hz).cexp
  rw [← wcf_eq_exp_logTerm z n Hz] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [GammaCLogTerm.RG_set_open.mem_nhds (show z ∈ {w | RG w} from Hz)] with w hw
  exact wcf_eq_exp_logTerm w n hw

/-! ## The quotient is constant -/

/-- ORACLE (definition): spectral-theory/GammaExpLog.v : Qf. `e^{tterm n w} / wcf w k`. -/
noncomputable def Qf (n : ℕ) (w : ℂ) : ℂ := Complex.exp (tterm n w) * (wcf w (n + 1))⁻¹

/-- **Beyond Rocq.** `Qf n = 1` on `RG`. -/
theorem Qf_eq_one (n : ℕ) (z : ℂ) (Hz : RG z) : Qf n z = 1 := by
  rw [Qf, tterm_eq_log n z Hz, wcf_eq_exp_logTerm z n Hz, mul_inv_cancel₀ (exp_ne_zero _)]

/-- ORACLE: spectral-theory/GammaExpLog.v : Qf_deriv0. `Qf n` has derivative `0` on `RG`. -/
theorem Qf_deriv0 (n : ℕ) (z : ℂ) (Hz : RG z) : HasDerivAt (Qf n) 0 z := by
  refine (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [GammaCLogTerm.RG_set_open.mem_nhds (show z ∈ {w | RG w} from Hz)] with w hw
  exact Qf_eq_one n w hw

/-- ORACLE: spectral-theory/GammaExpLog.v : exp_tterm. `e^{tterm n z} = wcf z k` on `RG`. -/
theorem exp_tterm (n : ℕ) (z : ℂ) (Hz : RG z) : Complex.exp (tterm n z) = wcf z (n + 1) := by
  have HQ : Qf n z = Qf n 0 :=
    CDerivConst.Cderiv0_const RG RG_convex (Qf n) (fun w hw => Qf_deriv0 n w hw) z 0 Hz RG_C0
  rw [Qf, Qf, tterm_C0, wcf_C0, Cexpf_zero, inv_one, mul_one] at HQ
  have hne := wcf_ne0 z n Hz
  calc Complex.exp (tterm n z) = Complex.exp (tterm n z) * (wcf z (n + 1))⁻¹ * wcf z (n + 1) :=
        by field_simp
    _ = wcf z (n + 1) := by rw [HQ, one_mul]

/-! ## From the factors to the product -/

/-- ORACLE: spectral-theory/GammaExpLog.v : RG_of_Re. `Re z > 0 → RG z`. -/
theorem RG_of_Re (z : ℂ) (Hz : 0 < z.re) : RG z := by unfold RG; linarith

/-- ORACLE: spectral-theory/GammaExpLog.v : wcf_zero. `wcf z 0 = 1`. -/
theorem wcf_zero (z : ℂ) : wcf z 0 = 1 := rfl

/-- ORACLE: spectral-theory/GammaExpLog.v : Cexpf_Cpsum.
`e^{Σ_{k ≤ N} tterm k z} = Π_{k ≤ N+1} wcf z k` on `RG`. -/
theorem Cexpf_Cpsum (z : ℂ) (N : ℕ) (Hz : RG z) :
    Complex.exp (Cpsum (fun k => tterm k z) N) = Pprod (wcf z) (N + 1) := by
  induction N with
  | zero =>
    rw [Cpsum_eq, CInfProd.Pprod_S]
    simp [Pprod, wcf_zero, exp_tterm 0 z Hz]
  | succ N IH =>
    rw [Cpsum_eq, sum_range_succ, ← Cpsum_eq, Complex.exp_add, IH, CInfProd.Pprod_S _ (N + 1),
      exp_tterm (N + 1) z Hz]

/-- ORACLE: spectral-theory/GammaExpLog.v : CUn_cv_Cexpf. `exp` is sequentially continuous. -/
theorem CUn_cv_Cexpf (u : ℕ → ℂ) (l : ℂ) (H : CUn_cv u l) :
    CUn_cv (fun n => Complex.exp (u n)) (Complex.exp l) := by
  rw [CUn_cv_iff] at H ⊢
  exact (Complex.continuous_exp.tendsto l).comp H

/-- ORACLE: spectral-theory/GammaExpLog.v : CUn_cv_shift. -/
theorem CUn_cv_shift (u : ℕ → ℂ) (l : ℂ) (H : CUn_cv u l) : CUn_cv (fun n => u (n + 1)) l := by
  rw [CUn_cv_iff] at H ⊢
  exact H.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/GammaExpLog.v : CUn_cv_unique. Limits are unique. -/
theorem CUn_cv_unique (u : ℕ → ℂ) (l1 l2 : ℂ) (H1 : CUn_cv u l1) (H2 : CUn_cv u l2) :
    l1 = l2 := by
  rw [CUn_cv_iff] at H1 H2
  exact tendsto_nhds_unique H1 H2

/-- ORACLE: spectral-theory/GammaExpLog.v : Cexpf_Lf. `e^{Lf z} = Wc z` on `Re z > 0`. -/
theorem Cexpf_Lf (z : ℂ) (Hz : 0 < z.re) : Complex.exp (Lf z) = Wc z := by
  have HL : CUn_cv (Cpsum fun k => tterm k z) (Lf z) := GammaCLogSum.Lf_series z Hz
  have H1 := CUn_cv_Cexpf _ _ HL
  have H2 : CUn_cv (fun N => Pprod (wcf z) (N + 1)) (Complex.exp (Lf z)) := by
    simpa only [Cexpf_Cpsum z _ (RG_of_Re z Hz)] using H1
  have H3 : CUn_cv (fun N => Pprod (wcf z) (N + 1)) (Wc z) :=
    CUn_cv_shift _ _ (GammaCWeierstrass.Wc_spec z)
  exact CUn_cv_unique _ _ _ H2 H3

/-- ORACLE: spectral-theory/GammaExpLog.v : Wc_ne0. `Wc z ≠ 0` on `Re z > 0`. -/
theorem Wc_ne0 (z : ℂ) (Hz : 0 < z.re) : Wc z ≠ 0 := by
  rw [← Cexpf_Lf z Hz]; exact Complex.exp_ne_zero _

/-! ## Beyond Rocq -/

/-- **`Wc z = 0 ↔ z ∈ {−1, −2, …}`** (`Wc = e^{−γz}/Γ(z + 1)`, mathlib's `Complex.Gamma`). -/
theorem Wc_eq_zero_iff (z : ℂ) : Wc z = 0 ↔ ∃ m : ℕ, z = -((m + 1 : ℕ) : ℂ) := by
  rw [GammaCHolo.Wc_eq, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), inv_eq_zero,
    Complex.Gamma_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, by push_cast; linear_combination hm⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by rw [hm]; push_cast; ring⟩

/-- **`1/Γ(z) = z e^{γz} e^{Lf z}`** on `Re z > 0` (the product side `Pc`, rewritten with
`exp_tterm`'s consequence `Cexpf_Lf`). -/
theorem inv_Gamma_eq (z : ℂ) (Hz : 0 < z.re) :
    (Complex.Gamma z)⁻¹ = z * Complex.exp ((gamma : ℂ) * z) * Complex.exp (Lf z) := by
  rw [← GammaCWeierstrass.Pc_eq_inv_Gamma, GammaCWeierstrass.Pc, Cexpf_Lf z Hz]

end TDLean.Spectral.GammaExpLog
