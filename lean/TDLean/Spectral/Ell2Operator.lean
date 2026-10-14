/-
  TDLean.Spectral.Ell2Operator -- the diagonal operator on real ℓ².

  ORACLE: spectral-theory/Ell2Operator.v

  What the Rocq file proves (7 results, all ported). For a real symbol `a : ℕ → ℝ` with
  `|a n| ≤ M`, the multiplication operator `(D_a f)(n) = a n · f n` maps ℓ² to ℓ²
  (`Dmul_Ell2`), is pointwise linear (`Dmul_add`, `Dmul_scal`), satisfies
  `⟨D f, g⟩ = ⟨f, D g⟩` (`Dmul_selfadjoint`) and `‖D f‖ ≤ M ‖f‖` (`Dmul_bound`); plus two
  helpers (`sq_le_of_abs_le`, `sum_f_R0_le`).

  Transcription. Over `TDLean.Spectral.Ell2` (`Ell2 f`, total `ip = ∑'`, `l2norm = √ip`);
  Coq's membership-proof arguments become `Ell2` hypotheses, and are dropped where unneeded.

  mathlib identifications (the edges this port adds).
  * `DmulL a M Ha : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2` is the operator as a
    mathlib continuous linear map (`LinearMap.mkContinuous`), with `‖DmulL‖ ≤ M`
    (`DmulL_opNorm_le`) and `IsSelfAdjoint (DmulL a M Ha)` (`DmulL_isSelfAdjoint`), the
    latter from `Dmul_selfadjoint` via `Ell2.ip_coe`.
  * `toC_Dmul`: under `Ell2.toC` it is `TDLean.Operator.diag` (the complex diagonal operator
    with a genuine Hermitian adjoint).

  Findings.
  * `Dmul_selfadjoint` needs NO hypothesis: the two series have identical terms, so the
    identity holds for all `f g` (and the Coq `Ell2` arguments are only there because Coq's
    `ip` takes membership proofs). Over ℝ "self-adjoint" here is symmetry of a real bilinear
    form; in `lp ℝ 2` this IS mathlib's `IsSelfAdjoint` (real inner product), so the claim is
    honest, but it says nothing about complex spectral theory (see `TDLean.Operator.Ell2C`).
  * `M ≥ 0` is not assumed in Coq but follows from `|a 0| ≤ M`.
  * Linearity is only pointwise in Coq; `DmulL` makes it genuine linearity on ℓ².
  * All statements true as stated. No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace TDLean.Spectral.Ell2Operator

open Filter Topology Finset TDLean.Spectral.Ell2

/-- ORACLE: spectral-theory/Ell2Operator.v : sq_le_of_abs_le. `|x| ≤ M → x² ≤ M²`. -/
theorem sq_le_of_abs_le (x M : ℝ) (h : |x| ≤ M) : x ^ 2 ≤ M ^ 2 := by
  have := abs_nonneg x
  rw [← sq_abs x]; nlinarith

/-- ORACLE: spectral-theory/Ell2Operator.v : sum_f_R0_le.
    Partial sums are monotone in the summand (`Finset.sum_le_sum`). -/
theorem sum_f_R0_le (A B : ℕ → ℝ) (N : ℕ) (h : ∀ i, A i ≤ B i) :
    ∑ i ∈ range (N + 1), A i ≤ ∑ i ∈ range (N + 1), B i :=
  Finset.sum_le_sum fun i _ => h i

/-- Coq `Dmul`: the diagonal (multiplication) operator `(D_a f)(n) = a n · f n`. -/
def Dmul (a f : ℕ → ℝ) : ℕ → ℝ := fun n => a n * f n

/-- ORACLE: spectral-theory/Ell2Operator.v : Dmul_add. -/
theorem Dmul_add (a f g : ℕ → ℝ) (n : ℕ) :
    Dmul a (fun m => f m + g m) n = Dmul a f n + Dmul a g n := by
  simp [Dmul, mul_add]

/-- ORACLE: spectral-theory/Ell2Operator.v : Dmul_scal. -/
theorem Dmul_scal (a : ℕ → ℝ) (c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    Dmul a (fun m => c * f m) n = c * Dmul a f n := by
  simp only [Dmul]; ring

theorem Dmul_sq_le {a : ℕ → ℝ} {M : ℝ} (Ha : ∀ n, |a n| ≤ M) (f : ℕ → ℝ) (n : ℕ) :
    Dmul a f n ^ 2 ≤ M ^ 2 * f n ^ 2 := by
  rw [Dmul, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_of_abs_le _ _ (Ha n)) (sq_nonneg _)

/-- ORACLE: spectral-theory/Ell2Operator.v : Dmul_Ell2.
    A bounded symbol maps ℓ² into ℓ². -/
theorem Dmul_Ell2 {a : ℕ → ℝ} {M : ℝ} (Ha : ∀ n, |a n| ≤ M) {f : ℕ → ℝ} (hf : Ell2 f) :
    Ell2 (Dmul a f) := by
  rw [ell2_iff_summable] at hf ⊢
  exact (hf.mul_left (M ^ 2)).of_nonneg_of_le (fun n => sq_nonneg _) (Dmul_sq_le Ha f)

/-- ORACLE: spectral-theory/Ell2Operator.v : Dmul_selfadjoint.
    `⟨D_a f, g⟩ = ⟨f, D_a g⟩`. No hypothesis is needed (the series have identical terms). -/
theorem Dmul_selfadjoint (a f g : ℕ → ℝ) : ip (Dmul a f) g = ip f (Dmul a g) := by
  simp only [ip, Dmul]
  exact tsum_congr fun n => by ring

/-- ORACLE: spectral-theory/Ell2Operator.v : Dmul_bound. `‖D_a f‖ ≤ M ‖f‖` on ℓ². -/
theorem Dmul_bound {a : ℕ → ℝ} {M : ℝ} (Ha : ∀ n, |a n| ≤ M) {f : ℕ → ℝ} (hf : Ell2 f) :
    l2norm (Dmul a f) ≤ M * l2norm f := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (Ha 0)
  have hDf := Dmul_Ell2 Ha hf
  have hip : ip (Dmul a f) (Dmul a f) ≤ M ^ 2 * ip f f := by
    rw [ip, ip, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) (summable_mul hDf hDf)
      ((summable_mul hf hf).mul_left _)
    have := Dmul_sq_le Ha f n
    simpa [sq] using this
  unfold l2norm
  calc Real.sqrt (ip (Dmul a f) (Dmul a f)) ≤ Real.sqrt (M ^ 2 * ip f f) :=
        Real.sqrt_le_sqrt hip
    _ = M * Real.sqrt (ip f f) := by
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

/-! ### The operator on mathlib's `lp _ 2` -/

/-- `D_a` as a mathlib continuous linear operator on `ℓ²(ℕ, ℝ) = lp (fun _ => ℝ) 2`. -/
noncomputable def DmulL (a : ℕ → ℝ) (M : ℝ) (Ha : ∀ n, |a n| ≤ M) :
    lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun F => toL2 (Dmul a ⇑F) (Dmul_Ell2 Ha (ell2_coe F))
      map_add' := fun F G => by
        ext n; simp only [toL2, lp.coeFn_add, Pi.add_apply, Dmul]; ring
      map_smul' := fun c F => by
        ext n; simp [toL2, Dmul]; ring }
    M (fun F => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← l2norm_coe, ← l2norm_coe]
      exact Dmul_bound Ha (ell2_coe F))

theorem DmulL_apply (a : ℕ → ℝ) (M : ℝ) (Ha : ∀ n, |a n| ≤ M)
    (F : lp (fun _ : ℕ => ℝ) 2) : ⇑(DmulL a M Ha F) = Dmul a ⇑F := rfl

/-- The operator norm of `D_a` on ℓ² is at most `M` (`Dmul_bound`, bundled). -/
theorem DmulL_opNorm_le (a : ℕ → ℝ) (M : ℝ) (Ha : ∀ n, |a n| ≤ M) : ‖DmulL a M Ha‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ ((abs_nonneg _).trans (Ha 0)) _

/-- `D_a` is self-adjoint on the real Hilbert space ℓ² in mathlib's sense
    (`Dmul_selfadjoint`, bundled). -/
theorem DmulL_isSelfAdjoint (a : ℕ → ℝ) (M : ℝ) (Ha : ∀ n, |a n| ≤ M) :
    IsSelfAdjoint (DmulL a M Ha) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro F G
  rw [← ip_coe, ← ip_coe]
  exact Dmul_selfadjoint a F G

/-- Under `Ell2.toC`, `D_a` is the complex diagonal operator `TDLean.Operator.diag`. -/
theorem toC_Dmul (a f : ℕ → ℝ) :
    toC (Dmul a f) = TDLean.Operator.diag (toC a) (toC f) := by
  funext n; simp [toC, Dmul, TDLean.Operator.diag]

end TDLean.Spectral.Ell2Operator
