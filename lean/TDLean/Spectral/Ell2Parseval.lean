/-
  TDLean.Spectral.Ell2Parseval

  ORACLE: spectral-theory/Ell2Parseval.v

  WHAT THE ROCQ FILE PROVES. For the standard sequences `e i n = [n = i]` of real `ℓ²`:
  the weighted partial sums `Σ_{n ≤ N} f n · e i n = [i ≤ N] f i` (`sum_fe_closed`), an
  eventually-constant sequence converges (`Un_cv_stepc`), the Fourier coefficient is the
  coordinate, `⟨f, e i⟩ = f i` (`ip_coord`), Bessel's inequality in partial-sum form
  `Σ_{i ≤ N} ⟨f, e i⟩² ≤ ⟨f, f⟩` (`bessel`), and Parseval, `Σ_i ⟨f, e i⟩² → ⟨f, f⟩`
  (`parseval`). All 5 results ported.

  MATHLIB IDENTIFICATIONS. Through `Ell2.toL2 : Ell2 f → lp _ 2` and wave 3's
  `Ell2Basis.stdBasis : HilbertBasis ℕ ℝ (lp _ 2)` (`stdBasis i = toL2 (e i)`):
  * `ip_coord_eq_inner`: `⟨f, e i⟩ = ⟪toL2 f, stdBasis i⟫ = stdBasis.repr (toL2 f) i`
    (mathlib's `HilbertBasis.repr_apply_apply`);
  * `parseval_hilbertBasis`: `HasSum (fun i => ⟨f, e i⟩²) ‖toL2 f‖²`, which is mathlib's
    `HilbertBasis.hasSum_inner_mul_inner` for `stdBasis` (Rocq's `parseval`, with the
    limit identified as the squared `lp` norm);
  * `bessel_mathlib`: Bessel for any orthonormal family is mathlib's
    `Orthonormal.sum_inner_products_le`; Rocq's `bessel` is its instance for `{e i}`.

  FINDINGS. All true as stated; nothing vacuous. Rocq's hypotheses `Ell2 (e i)` in
  `ip_coord` are redundant (`Ell2Basis.Ell2_e`), and in fact `ip_coord` holds for every
  `f : ℕ → ℝ` because `ip` is the total `tsum` and `n ↦ f n · e i n` has finite support
  (`ip_coord_any`). "Complete orthonormal basis" in the trailer is mathlib's `HilbertBasis`
  (`Ell2Basis.stdBasis`); Rocq proves only the coordinate form of Parseval.
  Axioms: Rocq classical Reals + functional extensionality; Lean
  `[propext, Classical.choice, Quot.sound]` (L1).
-/
import TDLean.Spectral.Ell2Basis

namespace TDLean.Spectral.Ell2Parseval

open Filter Topology Finset TDLean.Spectral.Ell2 TDLean.Spectral.Ell2Basis

/-- ORACLE: spectral-theory/Ell2Parseval.v : sum_fe_closed. -/
theorem sum_fe_closed (f : ℕ → ℝ) (i N : ℕ) :
    ∑ n ∈ range (N + 1), f n * e i n = if i ≤ N then f i else 0 := by
  simp [e, Finset.sum_ite_eq']

/-- ORACLE: spectral-theory/Ell2Parseval.v : Un_cv_stepc. -/
theorem Un_cv_stepc (i : ℕ) (c : ℝ) :
    Tendsto (fun N : ℕ => if i ≤ N then c else 0) atTop (𝓝 c) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨i, fun N hN => by simp [hN]⟩)

/-- `⟨f, e i⟩ = f i` for every `f` (no `ℓ²` hypothesis: `ip` is a finitely supported `tsum`). -/
theorem ip_coord_any (f : ℕ → ℝ) (i : ℕ) : ip f (e i) = f i := by
  rw [ip, tsum_eq_single i fun n hn => by simp [e, hn]]
  simp [e]

/-- ORACLE: spectral-theory/Ell2Parseval.v : ip_coord. The Fourier coefficient is the
coordinate. (The hypotheses are those of Rocq; neither is needed, see `ip_coord_any`.) -/
theorem ip_coord (f : ℕ → ℝ) (i : ℕ) (_hf : Ell2 f) (_hei : Ell2 (e i)) : ip f (e i) = f i :=
  ip_coord_any f i

/-- ORACLE: spectral-theory/Ell2Parseval.v : bessel. -/
theorem bessel (f : ℕ → ℝ) (hf : Ell2 f) (N : ℕ) :
    ∑ i ∈ range (N + 1), ip f (e i) ^ 2 ≤ ip f f := by
  simp_rw [ip_coord_any]
  exact partial_le_ip hf N

/-- ORACLE: spectral-theory/Ell2Parseval.v : parseval. -/
theorem parseval (f : ℕ → ℝ) (hf : Ell2 f) :
    Tendsto (fun N => ∑ i ∈ range (N + 1), ip f (e i) ^ 2) atTop (𝓝 (ip f f)) := by
  simp_rw [ip_coord_any, sq]
  exact ip_spec hf hf

/-! ## mathlib: the standard `HilbertBasis` of `lp _ 2` -/

/-- The Rocq coefficient is mathlib's: `⟨f, e i⟩ = ⟪toL2 f, stdBasis i⟫ = repr (toL2 f) i`. -/
theorem ip_coord_eq_inner (f : ℕ → ℝ) (hf : Ell2 f) (i : ℕ) :
    ip f (e i) = inner ℝ (toL2 f hf) (stdBasis i) ∧
      ip f (e i) = stdBasis.repr (toL2 f hf) i := by
  have h1 : ip f (e i) = inner ℝ (toL2 f hf) (stdBasis i) := by
    rw [stdBasis_apply, ← ip_coe]; rfl
  refine ⟨h1, ?_⟩
  rw [stdBasis.repr_apply_apply, real_inner_comm, h1]

/-- Parseval in mathlib's form: `Σ_i ⟨f, e i⟩² = ‖f‖²` in `lp _ 2`, from
`HilbertBasis.hasSum_inner_mul_inner` for the standard basis. -/
theorem parseval_hilbertBasis (f : ℕ → ℝ) (hf : Ell2 f) :
    HasSum (fun i => ip f (e i) ^ 2) (‖toL2 f hf‖ ^ 2) := by
  have h := stdBasis.hasSum_inner_mul_inner (toL2 f hf) (toL2 f hf)
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun i => ?_
  rw [(ip_coord_eq_inner f hf i).1, real_inner_comm (stdBasis i), sq]

/-- The two Parseval limits agree: `⟨f, f⟩ = ‖toL2 f‖²`. -/
theorem ip_self_eq_norm_sq (f : ℕ → ℝ) (hf : Ell2 f) : ip f f = ‖toL2 f hf‖ ^ 2 :=
  tendsto_nhds_unique (parseval f hf)
    ((tendsto_range_succ_iff).2 (parseval_hilbertBasis f hf).tendsto_sum_nat)

/-- Bessel for the orthonormal family `{e i}` via mathlib's
`Orthonormal.sum_inner_products_le`. -/
theorem bessel_mathlib (f : ℕ → ℝ) (hf : Ell2 f) (s : Finset ℕ) :
    ∑ i ∈ s, ‖inner ℝ (toL2 (e i) (Ell2_e i)) (toL2 f hf)‖ ^ 2 ≤ ‖toL2 f hf‖ ^ 2 :=
  orthonormal_e.sum_inner_products_le _

end TDLean.Spectral.Ell2Parseval
