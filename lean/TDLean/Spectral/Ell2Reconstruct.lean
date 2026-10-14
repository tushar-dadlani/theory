/-
  TDLean.Spectral.Ell2Reconstruct

  ORACLE: spectral-theory/Ell2Reconstruct.v

  WHAT IS PROVED. For `f ∈ ℓ²` the `N`-th Fourier partial sum
  `recon f N = Σ_{i≤N} ⟨f, e i⟩ e i` is the truncation of `f` to coordinates `≤ N`
  (`recon_closed`), `tail f N = f − recon f N` its complement (`tail_closed`); both are in
  `ℓ²`, they are orthogonal (`ip_ortho`), `‖recon‖² = Σ_{n≤N} f(n)²` (`ip_recon_eq`), so by
  Pythagoras `‖tail‖² = ‖f‖² − Σ_{n≤N} f(n)²` (`ip_tail_eq`) and `‖f − recon f N‖² → 0`
  (`reconstruction`). All 12 Rocq results are ported (and the definitions `recon`, `tail`).

  TRANSCRIPTION. As in `Ell2.lean`: Rocq's `ip f g Hf Hg` (membership proofs as arguments) is
  the total `Ell2.ip f g = ∑' n, f n * g n`; `sum_f_R0 u N` is `∑ i ∈ range (N + 1), u i`;
  `Un_cv` is `Tendsto … atTop (𝓝 ·)`.

  MATHLIB IDENTIFICATIONS.
  * `recon f N` is the `N`-th partial sum of the expansion of `toL2 f` in mathlib's standard
    `HilbertBasis` (`Ell2Basis.stdBasis`): `toL2_recon`.
  * `reconstruction` is the convergence `toL2 (recon f N) → toL2 f` in `lp _ 2`
    (`recon_tendsto`), i.e. `HilbertBasis.hasSum_repr` for the standard basis
    (`Ell2Basis.hasSum_repr_e`); `‖f − recon f N‖² = ip (tail f N) (tail f N)`
    (`norm_sub_recon_sq`).

  FINDINGS. All true as stated; nothing vacuous. `recon_closed`, `tail_closed`, `ip_ortho`,
  `ip_ext`, `e_sym` need no `ℓ²` hypothesis. Rocq: classical reals + functional
  extensionality; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2Parseval

namespace TDLean.Spectral.Ell2Reconstruct

open Filter Topology Finset TDLean.Spectral.Ell2 TDLean.Spectral.Ell2Basis
open TDLean.Spectral.Ell2Parseval

/-- ORACLE: spectral-theory/Ell2Reconstruct.v : e_sym. -/
theorem e_sym (i j : ℕ) : e i j = e j i := by
  simp only [e]; by_cases h : i = j <;> simp [h, eq_comm]

/-- ORACLE (definition): spectral-theory/Ell2Reconstruct.v : recon.
The `N`-th Fourier partial sum `Σ_{i≤N} f(i) · e i`, at coordinate `n`. -/
noncomputable def recon (f : ℕ → ℝ) (N : ℕ) : ℕ → ℝ :=
  fun n => ∑ i ∈ range (N + 1), f i * e i n

/-- ORACLE (definition): spectral-theory/Ell2Reconstruct.v : tail. -/
noncomputable def tail (f : ℕ → ℝ) (N : ℕ) : ℕ → ℝ := fun n => f n - recon f N n

/-- ORACLE: spectral-theory/Ell2Reconstruct.v : recon_closed. -/
theorem recon_closed (f : ℕ → ℝ) (N n : ℕ) : recon f N n = if n ≤ N then f n else 0 := by
  rw [recon, ← sum_fe_closed f n N]
  exact sum_congr rfl fun i _ => by rw [e_sym]

/-- ORACLE: spectral-theory/Ell2Reconstruct.v : tail_closed. -/
theorem tail_closed (f : ℕ → ℝ) (N n : ℕ) : tail f N n = if n ≤ N then 0 else f n := by
  rw [tail, recon_closed]; split_ifs <;> ring

theorem sq_le_of_ite (f : ℕ → ℝ) (P : Prop) [Decidable P] (n : ℕ) :
    (if P then f n else 0) ^ 2 ≤ f n ^ 2 := by
  split_ifs <;> simp [sq_nonneg]

/-- ORACLE: spectral-theory/Ell2Reconstruct.v : Ell2_recon. -/
theorem Ell2_recon {f : ℕ → ℝ} (N : ℕ) (hf : Ell2 f) : Ell2 (recon f N) := by
  rw [ell2_iff_summable] at hf ⊢
  refine hf.of_nonneg_of_le (fun n => sq_nonneg _) fun n => ?_
  rw [recon_closed]; exact sq_le_of_ite f _ n

/-- ORACLE: spectral-theory/Ell2Reconstruct.v : Ell2_tailvec. -/
theorem Ell2_tailvec {f : ℕ → ℝ} (N : ℕ) (hf : Ell2 f) : Ell2 (tail f N) := by
  rw [ell2_iff_summable] at hf ⊢
  refine hf.of_nonneg_of_le (fun n => sq_nonneg _) fun n => ?_
  rw [tail_closed]; split_ifs <;> simp [sq_nonneg]

/-- ORACLE: spectral-theory/Ell2Reconstruct.v : Un_cv_eventually. -/
theorem Un_cv_eventually {U V : ℕ → ℝ} {l : ℝ} (h : ∃ K, ∀ M, K ≤ M → U M = V M)
    (hv : Tendsto V atTop (𝓝 l)) : Tendsto U atTop (𝓝 l) := by
  obtain ⟨K, hK⟩ := h
  exact hv.congr' (eventually_atTop.2 ⟨K, fun M hM => (hK M hM).symm⟩)

/-- ORACLE: spectral-theory/Ell2Reconstruct.v : recon_sq_stab. -/
theorem recon_sq_stab (f : ℕ → ℝ) (N d : ℕ) :
    ∑ n ∈ range (N + d + 1), recon f N n * recon f N n = ∑ n ∈ range (N + 1), f n * f n := by
  induction d with
  | zero =>
    refine sum_congr rfl fun n hn => ?_
    rw [recon_closed, if_pos (Nat.lt_succ_iff.1 (mem_range.1 hn))]
  | succ d ih =>
    rw [show N + (d + 1) + 1 = N + d + 1 + 1 by ring, sum_range_succ, ih, recon_closed,
      if_neg (by omega)]
    ring

/-- ORACLE: spectral-theory/Ell2Reconstruct.v : ip_recon_eq. `‖recon f N‖² = Σ_{n≤N} f(n)²`.
(No `ℓ²` hypothesis is needed: `recon f N` has finite support.) -/
theorem ip_recon_eq (f : ℕ → ℝ) (N : ℕ) :
    ip (recon f N) (recon f N) = ∑ n ∈ range (N + 1), f n ^ 2 := by
  rw [ip, tsum_eq_sum (s := range (N + 1)) fun n hn => by
    rw [recon_closed, if_neg (by simpa [Nat.lt_succ_iff] using hn)]; ring]
  refine sum_congr rfl fun n hn => ?_
  rw [recon_closed, if_pos (Nat.lt_succ_iff.1 (mem_range.1 hn)), sq]

/-- ORACLE: spectral-theory/Ell2Reconstruct.v : ip_ext. -/
theorem ip_ext (f g : ℕ → ℝ) (h : ∀ n, f n = g n) : ip f f = ip g g := by
  rw [funext h]

/-- ORACLE: spectral-theory/Ell2Reconstruct.v : ip_ortho. Disjoint supports. -/
theorem ip_ortho (f : ℕ → ℝ) (N : ℕ) : ip (recon f N) (tail f N) = 0 := by
  rw [ip]
  refine (tsum_congr fun n => ?_).trans tsum_zero
  rw [recon_closed, tail_closed]; split_ifs <;> ring

/-- ORACLE: spectral-theory/Ell2Reconstruct.v : ip_tail_eq.
Pythagoras: `‖tail f N‖² = ‖f‖² − Σ_{n≤N} f(n)²`. -/
theorem ip_tail_eq {f : ℕ → ℝ} (N : ℕ) (hf : Ell2 f) :
    ip (tail f N) (tail f N) = ip f f - ∑ n ∈ range (N + 1), f n ^ 2 := by
  have h := ip_plus_self (Ell2_recon N hf) (Ell2_tailvec N hf)
  rw [← ip_ext f _ (fun n => by simp [tail]), ip_ortho, ip_recon_eq] at h
  linarith

/-- ORACLE: spectral-theory/Ell2Reconstruct.v : reconstruction.
`‖f − Σ_{i≤N} ⟨f, e i⟩ e i‖² → 0`. -/
theorem reconstruction {f : ℕ → ℝ} (hf : Ell2 f) :
    Tendsto (fun N => ip (tail f N) (tail f N)) atTop (𝓝 0) := by
  simp_rw [ip_tail_eq _ hf]
  have h := (tendsto_const_nhds (x := ip f f)).sub (ip_spec hf hf)
  rw [sub_self] at h
  simpa [sq] using h

/-! ## mathlib: the expansion in the standard Hilbert basis -/

/-- `recon f N` is the `N`-th partial sum of the expansion of `toL2 f` in mathlib's standard
`HilbertBasis` of `ℓ²(ℕ, ℝ)`. -/
theorem toL2_recon {f : ℕ → ℝ} (hf : Ell2 f) (N : ℕ) :
    toL2 (recon f N) (Ell2_recon N hf)
      = ∑ i ∈ range (N + 1), stdBasis.repr (toL2 f hf) i • stdBasis i := by
  ext n
  rw [lp.coeFn_sum, Finset.sum_apply]
  change recon f N n = _
  refine sum_congr rfl fun i _ => ?_
  rw [← (ip_coord_eq_inner f hf i).2, ip_coord_any, stdBasis_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  rfl

/-- The reconstruction error is the `lp` distance: `‖toL2 f − toL2 (recon f N)‖² =
ip (tail f N) (tail f N)`. -/
theorem norm_sub_recon_sq {f : ℕ → ℝ} (hf : Ell2 f) (N : ℕ) :
    ‖toL2 f hf - toL2 (recon f N) (Ell2_recon N hf)‖ ^ 2 = ip (tail f N) (tail f N) := by
  rw [ip_self_eq_norm_sq _ (Ell2_tailvec N hf)]
  congr 2

/-- `reconstruction` in mathlib's terms: `recon f N → f` in `lp _ 2`. -/
theorem recon_tendsto {f : ℕ → ℝ} (hf : Ell2 f) :
    Tendsto (fun N => toL2 (recon f N) (Ell2_recon N hf)) atTop (𝓝 (toL2 f hf)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (reconstruction hf).sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr fun N => ?_
  rw [← norm_sub_recon_sq hf N, Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

end TDLean.Spectral.Ell2Reconstruct
