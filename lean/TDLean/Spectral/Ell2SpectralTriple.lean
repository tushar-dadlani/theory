/-
  TDLean.Spectral.Ell2SpectralTriple

  ORACLE: spectral-theory/Ell2SpectralTriple.v

  WHAT IS PROVED. With `D = Dmul Hlog` (`Dop`, the diagonal `n ↦ log n` acting on sequences
  `ℕ → ℝ`), `crea p` the creation map `e_m ↦ e_{pm}` (`Ell2Fock`):
  * `Dop_eigen`, `Dop_e_eq`: `D e_i = (log i) e_i`;
  * `Dop_diag_commute`: `D (Dmul a f) = Dmul a (D f)` pointwise (diagonal maps commute);
  * `crea_scal`: `crea p (c·f) = c·crea p f`;
  * `Dop_crea_derivation`: `D (crea p e_m) = crea p (D e_m) + (log p)·crea p e_m` for
    `p, m ≥ 1`, i.e. `[D, crea p] = (log p)·crea p` on basis vectors;
  * `Dop_partition_is_zeta`: for `b > 1` the partial sums `Σ_{n=1}^N e^{−b log n}` converge;
  * `primon_spectral_triple`: the conjunction of these with `e_n ∈ ℓ²`.
  All 6 Rocq results and the definition `Dop` are ported.

  TRANSCRIPTION. `ln (INR i)` is `Real.log i` (both `0` at `i = 0`); `Ell2Zeta.Hlog`,
  `Ell2Operator.Dmul`, `Ell2Fock.crea`, `Ell2Zeta.diag_trace`; Rocq `{ Z | Un_cv … }` and the
  product type `*` become `∃` and `∧`.

  MATHLIB / REPOSITORY IDENTIFICATIONS.
  * The limit of `Dop_partition_is_zeta` is `Re ζ(b)` of the repository's
    `TDLean.Zeta.zetaSeries` (`Dop_partition_tendsto_zetaSeries`, from
    `Ell2Partition.partition_function_tendsto_zetaSeries`), and the partial sums converge iff
    `b > 1` (`Ell2Partition.partition_function_converges_iff`).
  * `[D, crea p] = (log p)·crea p` holds for every sequence `f` at every index `n ≠ 0`
    (`Dop_crea_commutator`), i.e. on everything orthogonal to the junk coordinate `0`.

  FINDINGS (precise content of the name). Despite the name, no spectral triple is constructed:
  no algebra is defined, `D` is a map on all sequences `ℕ → ℝ` and is not a bounded operator
  on ℓ² (`Dop_unbounded`: `log n` is unbounded), no self-adjoint domain, compact resolvent or
  summability condition is stated, and nothing about the Riemann hypothesis or ζ's zeros
  appears. "The partition function is ζ" is, in Rocq, only the existence of the limit of
  `Σ_{n≤N} n^{−b}`; its identification with `ζ(b)` is the beyond-Rocq theorem above. The
  derivation identity fails at the junk index `0` (`Dop_crea_derivation_fails_at_zero`), which is
  why Rocq requires `m ≥ 1`. Rocq classical Reals + functional extensionality; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2
import TDLean.Spectral.Ell2Operator
import TDLean.Spectral.Ell2Basis
import TDLean.Spectral.Ell2Zeta
import TDLean.Spectral.Ell2Fock
import TDLean.Spectral.Ell2Partition

namespace TDLean.Spectral.Ell2SpectralTriple

open Filter Topology Finset TDLean.Spectral.Ell2 TDLean.Spectral.Ell2Operator
  TDLean.Spectral.Ell2Basis TDLean.Spectral.Ell2Zeta TDLean.Spectral.Ell2Fock
  TDLean.Spectral.Ell2Partition

/-- ORACLE: spectral-theory/Ell2SpectralTriple.v : Dop. `D = diag(log n)` on sequences. -/
noncomputable def Dop : (ℕ → ℝ) → ℕ → ℝ := Dmul Hlog

/-- ORACLE: spectral-theory/Ell2SpectralTriple.v : Dop_eigen. -/
theorem Dop_eigen (i n : ℕ) : Dop (e i) n = Real.log i * e i n := Dmul_e Hlog i n

/-- ORACLE: spectral-theory/Ell2SpectralTriple.v : Dop_e_eq. -/
theorem Dop_e_eq (m : ℕ) : Dop (e m) = fun k => Real.log m * e m k :=
  funext fun k => Dop_eigen m k

/-- ORACLE: spectral-theory/Ell2SpectralTriple.v : Dop_diag_commute. -/
theorem Dop_diag_commute (a f : ℕ → ℝ) (n : ℕ) : Dop (Dmul a f) n = Dmul a (Dop f) n := by
  simp only [Dop, Dmul]; ring

/-- ORACLE: spectral-theory/Ell2SpectralTriple.v : crea_scal. -/
theorem crea_scal (p : ℕ) (c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    crea p (fun k => c * f k) n = c * crea p f n := by
  simp only [crea]; split_ifs <;> ring

/-- `[D, crea p] = (log p)·crea p` for every sequence, at every index `n ≠ 0` (`p ≥ 1`). -/
theorem Dop_crea_commutator (p : ℕ) (hp : 1 ≤ p) (f : ℕ → ℝ) (n : ℕ) (hn : n ≠ 0) :
    Dop (crea p f) n = crea p (Dop f) n + Real.log p * crea p f n := by
  simp only [Dop, Dmul, Hlog, crea_eq_ite]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    rw [Nat.mul_div_cancel_left m (by omega), Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (by omega : p ≠ 0)) (by exact_mod_cast hm)]
    ring
  · ring

/-- ORACLE: spectral-theory/Ell2SpectralTriple.v : Dop_crea_derivation.
`D (crea p e_m) = crea p (D e_m) + (log p)·crea p e_m` for `p, m ≥ 1`. -/
theorem Dop_crea_derivation (p m n : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    Dop (crea p (e m)) n = crea p (Dop (e m)) n + Real.log p * crea p (e m) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [crea_e p m hp, Dop_eigen, Dop_e_eq, crea_scal, crea_e p m hp, e_off (p * m) 0
      (by positivity)]
    ring
  · exact Dop_crea_commutator p hp _ n hn.ne'

/-- The identity fails at the junk index `0` when `f 0 ≠ 0` (here `p = 2`, `f = e 0`). -/
theorem Dop_crea_derivation_fails_at_zero :
    Dop (crea 2 (e 0)) 0 ≠ crea 2 (Dop (e 0)) 0 + Real.log 2 * crea 2 (e 0) 0 := by
  simp only [Dop, Dmul, Hlog, crea, Nat.zero_mod, Nat.zero_div, if_true, e_diag,
    Nat.cast_zero, Real.log_zero, mul_one, zero_add]
  exact (Real.log_pos one_lt_two).ne

/-- ORACLE: spectral-theory/Ell2SpectralTriple.v : Dop_partition_is_zeta.
For `b > 1` the partial sums `Σ_{n=1}^N e^{−b log n}` converge (existence of the limit). -/
theorem Dop_partition_is_zeta (b : ℝ) (hb : 1 < b) :
    ∃ Z : ℝ, Tendsto (fun N => diag_trace (fun n => Real.exp (-b * Hlog n)) N) atTop (𝓝 Z) :=
  heat_partition_converges b hb

/-- Beyond Rocq: the limit is `Re ζ(b)` (the repository's `TDLean.Zeta.zetaSeries`). -/
theorem Dop_partition_tendsto_zetaSeries {b : ℝ} (hb : 1 < b) :
    Tendsto (fun N => diag_trace (fun n => Real.exp (-b * Hlog n)) N) atTop
      (𝓝 (TDLean.Zeta.zetaSeries b).re) :=
  partition_function_tendsto_zetaSeries hb

/-- `D` is not bounded: no `M` bounds `|log n|`, so `Dop` is not a bounded operator on ℓ². -/
theorem Dop_unbounded : ¬ ∃ M : ℝ, ∀ n, |Hlog n| ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp M)
  have hpos : 0 < (n : ℝ) := lt_trans (Real.exp_pos M) hn
  have h1 : M < Real.log n := (Real.lt_log_iff_exp_lt hpos).2 hn
  have h2 := (le_abs_self _).trans (hM n)
  simp only [Hlog] at h2
  linarith

/-- ORACLE: spectral-theory/Ell2SpectralTriple.v : primon_spectral_triple.
The conjunction of `Ell2_e`, `Dop_eigen`, `Dop_diag_commute`, `Dop_crea_derivation`,
`Dop_partition_is_zeta`. (Not a spectral triple in Connes' sense: see the header.) -/
theorem primon_spectral_triple :
    (∀ n, Ell2 (e n)) ∧
    (∀ i n, Dop (e i) n = Real.log i * e i n) ∧
    (∀ a f n, Dop (Dmul a f) n = Dmul a (Dop f) n) ∧
    (∀ p m n, 1 ≤ p → 1 ≤ m →
      Dop (crea p (e m)) n = crea p (Dop (e m)) n + Real.log p * crea p (e m) n) ∧
    (∀ b : ℝ, 1 < b →
      ∃ Z : ℝ, Tendsto (fun N => diag_trace (fun n => Real.exp (-b * Hlog n)) N) atTop
        (𝓝 Z)) :=
  ⟨Ell2_e, Dop_eigen, Dop_diag_commute, Dop_crea_derivation, Dop_partition_is_zeta⟩

end TDLean.Spectral.Ell2SpectralTriple
