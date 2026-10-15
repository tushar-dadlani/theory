/-
  TDLean.Spectral.TintCoV

  ORACLE: spectral-theory/TintCoV.v

  WHAT THE ROCQ FILE PROVES. With `tint u = (ψ(u) − u)/u²` (`PsiRIntegrable.tint`) and
  `nf t = tint(eᵗ) eᵗ` (Newman's integrand in `t`-coordinates), the substitution `u = eᵗ`
  cell by cell over the breakpoints `log N`, `N ≥ 1`:
  * `ln_mono_le`, `hu` (`(ψ(N) − u)/u²`, the continuous comparison on `[N, N+1)`), `hu_cont`,
    `cont_exp2`, `nf_cell_eq`; the cell bookkeeping `floor_exp_ge1`, `cell_lo`, `cell_hi`,
    `split_point`;
  * Riemann integrability of `nf` on every `[a, b] ⊆ [0, ∞)`: `nf_int_cell`, `nf_int_k`,
    `nf_integrable` (`def`s producing the witness: Rocq's `Riemann_integrable` is a `Type`);
  * the change of variables `∫ₐᵇ nf = ∫_{eᵃ}^{eᵇ} tint` for every pair of witnesses:
    `cov_cell`, `cov_glue`, `cov_exp`;
  * `NfCauchy` (Cauchy criterion for `∫₀^∞ nf`), `nf_cauchy_tint : NfCauchy → TintCauchy`,
    `pnt_of_nf_cauchy : NfCauchy → π(N)/(N/log N) → 1`.
  All 15 Rocq results and the 3 definitions are ported with the same statements
  (`continuity_pt` as `ContinuousAt`, `Un_cv` as `Tendsto`; `_coq` forms are literal).

  MATHLIB / REPOSITORY IDENTIFICATIONS.
  * `nf_eq_fNewman`: `nf = TDLean.PNT.fNewman` on the nose (`ψ(eᵗ)e⁻ᵗ − 1`, every real `t`).
  * `RiemannInt_nf_eq`: Rocq's `RiemannInt` of `nf` is `∫ₐᵇ fNewman` (`RiemannInt.RiemannInt_eq`);
    so the cell-by-cell gluing is mathlib's one-line substitution
    `TauberianBlock.tint_integral_eq_fNewman`, and `cov_exp'` drops `0 ≤ a`.

  FINDINGS. All true, none vacuous. The capstone is conditional only in form: `NfCauchy` is a
  theorem (`nf_cauchy`, from the repository's Newman tail `TDLean.PNT.cauchy_tail`), so
  `pnt_of_nf_cauchy` yields the PNT unconditionally (`pnt`). The header's "Newman's contour
  argument delivers ..." is done in the repository (`TDLean.PNT.tendsto_integral_fNewman'`).
  Axioms: Rocq classical Reals; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.LocalCoV
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevPsiR
import TDLean.Spectral.PsiRIntegrable
import TDLean.Spectral.TauberianBlock
import TDLean.Spectral.TauberianSqueeze
import TDLean.Spectral.PrimePowerReindex

namespace TDLean.Spectral.TintCoV

open Real Filter Topology MeasureTheory TDLean.Spectral.RiemannInt
  TDLean.Spectral.ChebyshevPsiR TDLean.Spectral.PsiRIntegrable
open TDLean.Spectral.Chebyshev (psi)
open TDLean.Spectral.TauberianSqueeze (TintCauchy)
open TDLean.Spectral.PrimePowerReindex (pi_count)

/-- ORACLE: spectral-theory/TintCoV.v : ln_mono_le. `0 < u ≤ v → log u ≤ log v`. -/
theorem ln_mono_le (u v : ℝ) (Hu : 0 < u) (Huv : u ≤ v) : Real.log u ≤ Real.log v :=
  Real.log_le_log Hu Huv

/-- ORACLE (definition): spectral-theory/TintCoV.v : nf.
Newman's integrand in `t`-coordinates, `tint(eᵗ) eᵗ`. -/
noncomputable def nf (t : ℝ) : ℝ := tint (Real.exp t) * Real.exp t

/-- ORACLE (definition): spectral-theory/TintCoV.v : hu.
The continuous comparison `(ψ(N) − u)/u²` on the cell `[N, N+1)`. -/
noncomputable def hu (N : ℕ) (u : ℝ) : ℝ := (psi N - u) / (u * u)

/-- ORACLE: spectral-theory/TintCoV.v : hu_cont. `hu N` is continuous at every `u > 0`. -/
theorem hu_cont (N : ℕ) (u : ℝ) (Hu : 0 < u) : ContinuousAt (hu N) u := by
  unfold hu
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)

/-- `hu_cont` with Rocq's literal `continuity_pt`. -/
theorem hu_cont_coq (N : ℕ) (u : ℝ) (Hu : 0 < u) : CoqReals.continuity_pt (hu N) u :=
  (CoqReals.continuity_pt_iff _ _).2 (hu_cont N u Hu)

/-- ORACLE: spectral-theory/TintCoV.v : cont_exp2. `exp` is continuous at every point. -/
theorem cont_exp2 (x : ℝ) : ContinuousAt Real.exp x := Real.continuous_exp.continuousAt

/-- ORACLE: spectral-theory/TintCoV.v : nf_cell_eq.
On an open `t`-cell inside `(log N, log (N+1))`, `nf t = hu N (eᵗ) eᵗ`. -/
theorem nf_cell_eq (N : ℕ) (a b t : ℝ) (HN : 1 ≤ N) (Ha : Real.log N ≤ a)
    (Hb : b ≤ Real.log ((N + 1 : ℕ) : ℝ)) (Ht : a < t ∧ t < b) :
    nf t = hu N (Real.exp t) * Real.exp t := by
  have HN0 : (0 : ℝ) < N := by exact_mod_cast HN
  have HSN0 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have Hlo : (N : ℝ) ≤ Real.exp t := (Real.log_le_iff_le_exp HN0).1 (by linarith [Ht.1])
  have Hhi : Real.exp t < ((N + 1 : ℕ) : ℝ) := (Real.lt_log_iff_exp_lt HSN0).1 (by linarith)
  unfold nf tint hu
  rw [psiR_step N (Real.exp t) ⟨Hlo, Hhi⟩]

theorem hu_exp_continuousOn (N : ℕ) (a b : ℝ) :
    ContinuousOn (fun t => hu N (Real.exp t) * Real.exp t) (Set.Icc a b) := by
  unfold hu
  exact ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
    fun x _ => by positivity) (by fun_prop)

/-- ORACLE: spectral-theory/TintCoV.v : nf_int_cell.
`nf` is Riemann integrable on `[a, b] ⊆ [log N, log (N+1)]` (the witness). -/
noncomputable def nf_int_cell (N : ℕ) (a b : ℝ) (HN : 1 ≤ N) (Ha : Real.log N ≤ a)
    (Hab : a ≤ b) (Hb : b ≤ Real.log ((N + 1 : ℕ) : ℝ)) : Riemann_integrable nf a b :=
  Riemann_integrable_ext_open nf (fun t => hu N (Real.exp t) * Real.exp t) a b Hab
    (fun t ht => nf_cell_eq N a b t HN Ha Hb ht)
    (RiemannSumGeneral.riemann_integrable_of_continuousOn Hab (hu_exp_continuousOn N a b))

/-! ## `nf` is Newman's integrand, and the substitution in one line -/

/-- **`nf = fNewman`**: `tint(eᵗ) eᵗ = ψ(eᵗ) e⁻ᵗ − 1` for every real `t`. -/
theorem nf_eq_fNewman (t : ℝ) : nf t = TDLean.PNT.fNewman t := by
  unfold nf tint TDLean.PNT.fNewman
  rw [psiR_eq_PNT_psi, Real.exp_neg]
  have := Real.exp_pos t
  field_simp

/-- Rocq's `RiemannInt` of `nf` is `∫ₐᵇ fNewman`, for every witness. -/
theorem RiemannInt_nf_eq (a b : ℝ) (pr : Riemann_integrable nf a b) :
    RiemannInt pr = ∫ t in a..b, TDLean.PNT.fNewman t := by
  rw [RiemannInt_eq]; simp only [nf_eq_fNewman]

/-- **Change of variables `u = eᵗ`, for every `a ≤ b`** (no `0 ≤ a`), every pair of
witnesses. -/
theorem cov_exp' (a b : ℝ) (Hab : a ≤ b) (prL : Riemann_integrable nf a b)
    (prR : Riemann_integrable tint (Real.exp a) (Real.exp b)) :
    RiemannInt prL = RiemannInt prR := by
  rw [RiemannInt_nf_eq, TauberianSqueeze.RiemannInt_tint_eq_fNewman _ _ (Real.exp_pos a)
    (Real.exp_le_exp.2 Hab), Real.log_exp, Real.log_exp]

/-- ORACLE: spectral-theory/TintCoV.v : cov_cell.
`∫ₐᵇ nf = ∫_{eᵃ}^{eᵇ} tint` on one cell, for every pair of witnesses. -/
theorem cov_cell (N : ℕ) (a b : ℝ) (_HN : 1 ≤ N) (_Ha : Real.log N ≤ a) (Hab : a ≤ b)
    (_Hb : b ≤ Real.log ((N + 1 : ℕ) : ℝ)) (prL : Riemann_integrable nf a b)
    (prR : Riemann_integrable tint (Real.exp a) (Real.exp b)) :
    RiemannInt prL = RiemannInt prR :=
  cov_exp' a b Hab prL prR

/-! ## Cell bookkeeping -/

/-- ORACLE: spectral-theory/TintCoV.v : floor_exp_ge1. `1 ≤ ⌊eᵃ⌋` for `a ≥ 0`. -/
theorem floor_exp_ge1 (a : ℝ) (Ha : 0 ≤ a) : 1 ≤ floorN (Real.exp a) := by
  rw [floorN_eq_natFloor, Nat.one_le_floor_iff]; exact Real.one_le_exp Ha

/-- ORACLE: spectral-theory/TintCoV.v : cell_lo. `log ⌊eᵃ⌋ ≤ a` for `a ≥ 0`. -/
theorem cell_lo (a : ℝ) (Ha : 0 ≤ a) : Real.log (floorN (Real.exp a)) ≤ a := by
  have HN0 : (0 : ℝ) < floorN (Real.exp a) := by exact_mod_cast floor_exp_ge1 a Ha
  rw [Real.log_le_iff_le_exp HN0]
  exact (floorN_spec _ (Real.exp_pos a).le).1

/-- ORACLE: spectral-theory/TintCoV.v : cell_hi.
`⌊e^b⌋ ≤ ⌊eᵃ⌋ → b ≤ log (⌊eᵃ⌋ + 1)`. -/
theorem cell_hi (a b : ℝ) (_Ha : 0 ≤ a) (_Hab : a ≤ b)
    (Hk : floorN (Real.exp b) ≤ floorN (Real.exp a)) :
    b ≤ Real.log ((floorN (Real.exp a) + 1 : ℕ) : ℝ) := by
  have h2 := (floorN_spec _ (Real.exp_pos b).le).2
  have hk : (floorN (Real.exp b) : ℝ) ≤ floorN (Real.exp a) := by exact_mod_cast Hk
  rw [Real.le_log_iff_exp_le (by positivity)]
  push_cast; linarith

/-- ORACLE: spectral-theory/TintCoV.v : split_point.
For `⌊eᵃ⌋ < ⌊e^b⌋`, `c = log (⌊eᵃ⌋ + 1)` has `0 ≤ c`, `a ≤ c ≤ b`, `e^c = ⌊eᵃ⌋ + 1`. -/
theorem split_point (a b : ℝ) (_Ha : 0 ≤ a) (_Hab : a ≤ b)
    (Hlt : floorN (Real.exp a) < floorN (Real.exp b)) :
    0 ≤ Real.log ((floorN (Real.exp a) + 1 : ℕ) : ℝ) ∧
      a ≤ Real.log ((floorN (Real.exp a) + 1 : ℕ) : ℝ) ∧
      Real.log ((floorN (Real.exp a) + 1 : ℕ) : ℝ) ≤ b ∧
      Real.exp (Real.log ((floorN (Real.exp a) + 1 : ℕ) : ℝ)) =
        ((floorN (Real.exp a) + 1 : ℕ) : ℝ) := by
  have HSN0 : (0 : ℝ) < ((floorN (Real.exp a) + 1 : ℕ) : ℝ) := by positivity
  have hfa := (floorN_spec _ (Real.exp_pos a).le).2
  have hfb := (floorN_spec _ (Real.exp_pos b).le).1
  have hle : ((floorN (Real.exp a) + 1 : ℕ) : ℝ) ≤ floorN (Real.exp b) := by
    exact_mod_cast Hlt
  refine ⟨Real.log_nonneg ?_, ?_, ?_, Real.exp_log HSN0⟩
  · have : (1 : ℝ) ≤ ((floorN (Real.exp a) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    exact this
  · rw [Real.le_log_iff_exp_le HSN0]; push_cast; linarith
  · rw [Real.log_le_iff_le_exp HSN0]; linarith

/-! ## Integrability of `nf`, glued across cells -/

/-- ORACLE: spectral-theory/TintCoV.v : nf_int_k.
`nf` is Riemann integrable on `[a, b] ⊆ [0, ∞)` spanning at most `k` breakpoints. -/
noncomputable def nf_int_k : ∀ (k : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b →
    floorN (Real.exp b) ≤ floorN (Real.exp a) + k → Riemann_integrable nf a b
  | 0, a, b, Ha, Hab, Hk =>
    nf_int_cell (floorN (Real.exp a)) a b (floor_exp_ge1 a Ha) (cell_lo a Ha) Hab
      (cell_hi a b Ha Hab (by omega))
  | k + 1, a, b, Ha, Hab, Hk =>
    if Hle : floorN (Real.exp b) ≤ floorN (Real.exp a) + k then nf_int_k k a b Ha Hab Hle
    else
      have hs := split_point a b Ha Hab (by omega)
      Riemann_integrable_chasles hs.2.1 hs.2.2.1
        (nf_int_cell (floorN (Real.exp a)) a _ (floor_exp_ge1 a Ha) (cell_lo a Ha) hs.2.1
          le_rfl)
        (nf_int_k k _ b hs.1 hs.2.2.1 (by rw [hs.2.2.2, floorN_INR]; omega))

/-- ORACLE: spectral-theory/TintCoV.v : nf_integrable.
`nf` is Riemann integrable on every `[a, b] ⊆ [0, ∞)` (the witness). -/
noncomputable def nf_integrable (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) :
    Riemann_integrable nf a b :=
  nf_int_k (floorN (Real.exp b)) a b Ha Hab (by omega)

/-! ## The change of variables, glued -/

/-- ORACLE: spectral-theory/TintCoV.v : cov_glue.
`∫ₐᵇ nf = ∫_{eᵃ}^{eᵇ} tint` across at most `k` breakpoints, every pair of witnesses. -/
theorem cov_glue (k : ℕ) (a b : ℝ) (_Ha : 0 ≤ a) (Hab : a ≤ b)
    (_Hk : floorN (Real.exp b) ≤ floorN (Real.exp a) + k) (prL : Riemann_integrable nf a b)
    (prR : Riemann_integrable tint (Real.exp a) (Real.exp b)) :
    RiemannInt prL = RiemannInt prR :=
  cov_exp' a b Hab prL prR

/-- ORACLE: spectral-theory/TintCoV.v : cov_exp.
`∫ₐᵇ nf = ∫_{eᵃ}^{eᵇ} tint` for `0 ≤ a ≤ b`, every pair of witnesses. -/
theorem cov_exp (a b : ℝ) (_Ha : 0 ≤ a) (Hab : a ≤ b) (prL : Riemann_integrable nf a b)
    (prR : Riemann_integrable tint (Real.exp a) (Real.exp b)) :
    RiemannInt prL = RiemannInt prR :=
  cov_exp' a b Hab prL prR

/-! ## The bridge to `TintCauchy` and the PNT -/

/-- ORACLE (definition): spectral-theory/TintCoV.v : NfCauchy.
The Cauchy criterion for `∫₀^∞ nf`, for every Riemann witness. -/
def NfCauchy : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ T0 : ℝ, 0 ≤ T0 ∧
    ∀ a b (_Ha : T0 ≤ a) (_Hab : a ≤ b) (pr : Riemann_integrable nf a b), |RiemannInt pr| < eps

/-- ORACLE: spectral-theory/TintCoV.v : nf_cauchy_tint. `NfCauchy → TintCauchy`. -/
theorem nf_cauchy_tint (HN : NfCauchy) : TintCauchy := by
  intro eps Heps
  obtain ⟨T0, HT0, HB⟩ := HN eps Heps
  refine ⟨Real.exp T0, Real.one_le_exp HT0, fun x y HX Hxy pr => ?_⟩
  have Hx0 : 0 < x := (Real.exp_pos T0).trans_le HX
  have Ha0 : 0 ≤ Real.log x := Real.log_nonneg (le_trans (Real.one_le_exp HT0) HX)
  have HTa : T0 ≤ Real.log x := by rw [Real.le_log_iff_exp_le Hx0]; exact HX
  have Hab : Real.log x ≤ Real.log y := Real.log_le_log Hx0 Hxy
  have prL := nf_integrable (Real.log x) (Real.log y) Ha0 Hab
  have h := HB _ _ HTa Hab prL
  rwa [RiemannInt_nf_eq, ← TauberianSqueeze.RiemannInt_tint_eq_fNewman x y Hx0 Hxy pr] at h

/-- ORACLE: spectral-theory/TintCoV.v : pnt_of_nf_cauchy.
`NfCauchy → π(N)/(N/log N) → 1`. -/
theorem pnt_of_nf_cauchy (H : NfCauchy) :
    Tendsto (fun N : ℕ => pi_count N / (N / Real.log N)) atTop (𝓝 1) :=
  TauberianSqueeze.pnt_of_tint_cauchy (nf_cauchy_tint H)

/-- `pnt_of_nf_cauchy` with Rocq's literal `Un_cv`. -/
theorem pnt_of_nf_cauchy_coq (H : NfCauchy) :
    CoqReals.Un_cv (fun N => pi_count N / (N / Real.log N)) 1 :=
  (CoqReals.Un_cv_iff _ _).2 (pnt_of_nf_cauchy H)

/-! ## Beyond Rocq: the hypothesis is a theorem -/

/-- **`NfCauchy` holds**: it is the repository's Newman tail bound `TDLean.PNT.cauchy_tail`. -/
theorem nf_cauchy : NfCauchy := by
  intro eps He
  obtain ⟨M, hM⟩ := TDLean.PNT.cauchy_tail He
  refine ⟨max 0 M, le_max_left _ _, fun a b Ha Hab pr => ?_⟩
  have hMa : M ≤ a := le_trans (le_max_right _ _) Ha
  have h := hM a b hMa (hMa.trans Hab)
  rw [TDLean.PNT.integral_ofReal_fNewman, Complex.norm_real, Real.norm_eq_abs] at h
  rwa [RiemannInt_nf_eq]

/-- **The prime number theorem**, by this file's route with its hypothesis discharged. -/
theorem pnt : Tendsto (fun N : ℕ => pi_count N / (N / Real.log N)) atTop (𝓝 1) :=
  pnt_of_nf_cauchy nf_cauchy

end TDLean.Spectral.TintCoV
