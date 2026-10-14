/-
  TDLean.Spectral.CZetaRegular4

  ORACLE: spectral-theory/CZetaRegular4.v

  What the Rocq file proves. Index shifts of convergent real/complex sequences
  (`Un_cv_shiftM`, `CUn_cv_shiftM`: `u → l ⇒ u (M+1+·) → l`), the tail partial-sum identities
  (`Cpsum_tail_eq`, `sum_f_R0_tail_eq`), and the remainder bound
  `cseries_remainder_bound`: if `Σ a → S` (partial sums), `‖a n‖ ≤ b n` and `Σ b → T`, then
  `‖S − Σ_{i≤M} a i‖ ≤ T − Σ_{i≤M} b i`.

  Transcription. `Un_cv`/`CUn_cv` are `Tendsto … (𝓝 l)` (exact bridges `CoqReals.Un_cv_iff`,
  `CSeries.CUn_cv_iff`); `Cpsum a M`, `sum_f_R0 b M` are `∑ i ∈ range (M + 1), ·` (exact
  bridges `CSeries.Cpsum_eq`, `CoqReals.sum_f_R0_eq`); `Cseries_cv` is convergence of the
  partial sums `∑ i ∈ range N` (`CSeries.Cseries_cv_iff`), likewise `Un_cv (sum_f_R0 b)`
  (`CSeries.Un_cv_sum_f_R0_iff`).

  mathlib identification. The tail identity is `Finset.sum_range_add`; the shifts are
  `Tendsto.comp` with `tendsto_atTop_mono`. The remainder bound is the norm comparison
  `‖Σ_{i ≥ M} a i‖ ≤ Σ_{i ≥ M} b i` (for summable `b` this is `norm_tsum_le_tsum_norm` +
  `tsum_le_tsum`), but the Coq version only assumes partial-sum convergence of `a`, which is
  what is proved here.

  Findings. All statements correct. `cseries_remainder_bound` is proved for every cut-off
  `M` in the `range M` indexing (Coq's `M` is `M + 1` here), which includes the trivial
  `M = 0` case `‖S‖ ≤ T` (`CSeries.Cseries_triangle`-style). No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CSeries

namespace TDLean.Spectral.CZetaRegular4

open Filter Topology Finset

theorem tendsto_shift (M : ℕ) : Tendsto (fun J : ℕ => M + J + 1) atTop atTop :=
  tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) fun b => ⟨b, by omega⟩

/-- ORACLE: spectral-theory/CZetaRegular4.v : Un_cv_shiftM. -/
theorem Un_cv_shiftM {u : ℕ → ℝ} {l : ℝ} (M : ℕ) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun J => u (M + J + 1)) atTop (𝓝 l) :=
  h.comp (tendsto_shift M)

/-- ORACLE: spectral-theory/CZetaRegular4.v : CUn_cv_shiftM. -/
theorem CUn_cv_shiftM {u : ℕ → ℂ} {l : ℂ} (M : ℕ) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun J => u (M + J + 1)) atTop (𝓝 l) :=
  h.comp (tendsto_shift M)

/-- ORACLE: spectral-theory/CZetaRegular4.v : Cpsum_tail_eq.
    `Σ_{j≤J} a (M+1+j) = Σ_{i≤M+J+1} a i − Σ_{i≤M} a i` (mathlib `Finset.sum_range_add`). -/
theorem Cpsum_tail_eq (a : ℕ → ℂ) (M J : ℕ) :
    ∑ j ∈ range (J + 1), a (M + j + 1) =
      ∑ i ∈ range (M + J + 1 + 1), a i - ∑ i ∈ range (M + 1), a i := by
  rw [show M + J + 1 + 1 = (M + 1) + (J + 1) by omega, sum_range_add a (M + 1) (J + 1),
    add_sub_cancel_left]
  exact sum_congr rfl fun j _ => by rw [show M + j + 1 = M + 1 + j by omega]

/-- ORACLE: spectral-theory/CZetaRegular4.v : sum_f_R0_tail_eq. -/
theorem sum_f_R0_tail_eq (b : ℕ → ℝ) (M J : ℕ) :
    ∑ j ∈ range (J + 1), b (M + j + 1) =
      ∑ i ∈ range (M + J + 1 + 1), b i - ∑ i ∈ range (M + 1), b i := by
  rw [show M + J + 1 + 1 = (M + 1) + (J + 1) by omega, sum_range_add b (M + 1) (J + 1),
    add_sub_cancel_left]
  exact sum_congr rfl fun j _ => by rw [show M + j + 1 = M + 1 + j by omega]

/-- Tail of a convergent partial-sum sequence (any normed group). -/
theorem tendsto_tail {E : Type*} [NormedAddCommGroup E] {a : ℕ → E} {S : E}
    (hS : Tendsto (fun N => ∑ i ∈ range N, a i) atTop (𝓝 S)) (M : ℕ) :
    Tendsto (fun J => ∑ j ∈ range J, a (M + j)) atTop (𝓝 (S - ∑ i ∈ range M, a i)) := by
  have hM : Tendsto (fun J : ℕ => M + J) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) fun b => ⟨b, by omega⟩
  refine ((hS.comp hM).sub_const (∑ i ∈ range M, a i)).congr fun J => ?_
  simp only [Function.comp_apply, sum_range_add, add_sub_cancel_left]

/-- ORACLE: spectral-theory/CZetaRegular4.v : cseries_remainder_bound.
    If `Σ a → S`, `‖a n‖ ≤ b n` and `Σ b → T` (partial sums), then for every cut-off `M`,
    `‖S − Σ_{i<M} a i‖ ≤ T − Σ_{i<M} b i`. (Coq's `Cpsum a M` is the cut-off `M + 1`;
    see `cseries_remainder_bound_coq`.) -/
theorem cseries_remainder_bound {a : ℕ → ℂ} {b : ℕ → ℝ} {S : ℂ} {T : ℝ}
    (hS : Tendsto (fun N => ∑ i ∈ range N, a i) atTop (𝓝 S))
    (hab : ∀ n, ‖a n‖ ≤ b n)
    (hT : Tendsto (fun N => ∑ i ∈ range N, b i) atTop (𝓝 T)) (M : ℕ) :
    ‖S - ∑ i ∈ range M, a i‖ ≤ T - ∑ i ∈ range M, b i :=
  le_of_tendsto_of_tendsto' ((continuous_norm.tendsto _).comp (tendsto_tail hS M))
    (tendsto_tail hT M) fun _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => hab (M + j))

/-- The Coq statement verbatim, over `Cseries_cv`, `Cpsum`, `Un_cv`, `sum_f_R0`. -/
theorem cseries_remainder_bound_coq {a : ℕ → ℂ} {b : ℕ → ℝ} {S : ℂ} {T : ℝ}
    (hS : CSeries.Cseries_cv a S) (hab : ∀ n, ‖a n‖ ≤ b n)
    (hT : CoqReals.Un_cv (CoqReals.sum_f_R0 b) T) (M : ℕ) :
    ‖S - CSeries.Cpsum a M‖ ≤ T - CoqReals.sum_f_R0 b M := by
  rw [CSeries.Cseries_cv_iff] at hS
  rw [CSeries.Un_cv_sum_f_R0_iff] at hT
  rw [CSeries.Cpsum_eq, CoqReals.sum_f_R0_eq]
  exact cseries_remainder_bound hS hab hT (M + 1)

end TDLean.Spectral.CZetaRegular4
