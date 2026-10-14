/-
  TDLean.Spectral.HagedornTransition

  ORACLE: spectral-theory/HagedornTransition.v

  WHAT IS PROVED. For the partial sums `Zpart b N = ∑_{k=0}^{N} (k+1)^(-b)`:
  * `b = 1`: they are unbounded, via `1 + m/2 ≤ H_{2^m}` (`harmonic_ge`, `Zpart1_diverges`);
  * `b > 1`: they are increasing and bounded by `1 + 1/(1 - 2^{1-b})` (Cauchy condensation,
    `Hdya`, `Zpart_ub`), hence converge (`Zpart_cv`); bundled in `hagedorn_transition`.
  Added: the sharp dichotomy `Zpart_converges_iff : (∃ l, Zpart b → l) ↔ 1 < b` (for `b ≤ 1`
  the sums tend to `+∞`, `Zpart_tendsto_atTop_of_le_one`), and the limit for `b > 1` is the
  `p`-series sum `∑' n, (n+1)^(-b)` (`Zpart_tendsto_tsum`).

  TRANSCRIPTION. Coq `Rpower x y := exp (y * ln x)` is transcribed verbatim as `Rpower`;
  it agrees with `Real.rpow` for `x > 0` (`Rpower_eq_rpow`) but not in general (Coq's is
  positive everywhere, `Real.rpow 0 1 = 0`). Every base in `Zpart` is `k + 1 > 0`, so `Zpart`
  is stated with `Real.rpow` (`Zpart_eq_Rpower` gives the verbatim form). `sum_f_R0 f N` is
  `∑ k ∈ range (N+1), f k`; `Un_cv` is `Tendsto … atTop (𝓝 l)`; `Un_growing` is the
  one-step inequality (`Zpart_growing`; `Zpart_mono` is mathlib's `Monotone`); `has_ub` is
  `BddAbove (Set.range _)`. `Zpart_cv` returns a subtype, as the Coq `{ l | … }` does.

  IDENTIFICATIONS WITH MATHLIB. Summability of `(n+1)^(-b)` for `b > 1` from
  `Real.summable_nat_rpow_inv`; the harmonic divergence agrees with
  `Real.tendsto_sum_range_one_div_nat_succ_atTop` (not used; proved by condensation here).
  The limit `∑' n, (n+1)^(-b)` is `ζ(b)`, but `riemannZeta` lives in a banned module, so that
  identification is not made here.

  FINDINGS. All statements are correct. `Rpower_pos` is true only for Coq's `Rpower`
  (it is false for `Real.rpow`, see `not_rpow_pos`). The "phase transition" content is the
  `p`-series test at `p = 1`; the Coq file proves divergence only at `b = 1`, not for `b < 1`
  (added here).
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence

namespace TDLean.Spectral.HagedornTransition

open Finset Filter Topology

/-- ORACLE: Coq stdlib `Rpower` (`Rpower x y = exp (y * ln x)`), transcribed verbatim. -/
noncomputable def Rpower (x y : ℝ) : ℝ := Real.exp (y * Real.log x)

/-- Coq's `Rpower` is `Real.rpow` on positive bases. -/
theorem Rpower_eq_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) : Rpower x y = x ^ y := by
  rw [Real.rpow_def_of_pos hx, mul_comm]; rfl

/-- ORACLE: spectral-theory/HagedornTransition.v : Zpart. -/
noncomputable def Zpart (b : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range (N + 1), (((k + 1 : ℕ) : ℝ) ^ (-b))

/-- `Zpart` with Coq's `Rpower`, verbatim. -/
theorem Zpart_eq_Rpower (b : ℝ) (N : ℕ) :
    Zpart b N = ∑ k ∈ range (N + 1), Rpower ((k + 1 : ℕ) : ℝ) (-b) :=
  Finset.sum_congr rfl fun k _ => (Rpower_eq_rpow (by positivity) _).symm

/-- ORACLE: spectral-theory/HagedornTransition.v : Zpart1_eq_harmonic. -/
theorem Zpart1_eq_harmonic : ∀ N,
    Zpart 1 N = ∑ k ∈ range (N + 1), (((k + 1 : ℕ) : ℝ))⁻¹ :=
  fun _ => Finset.sum_congr rfl fun _ _ => Real.rpow_neg_one _

/-- ORACLE: spectral-theory/HagedornTransition.v : sum_split. -/
theorem sum_split : ∀ (f : ℕ → ℝ) (a b : ℕ),
    ∑ k ∈ range (a + (b + 1) + 1), f k =
      ∑ k ∈ range (a + 1), f k + ∑ k ∈ range (b + 1), f (a + 1 + k) := by
  intro f a b
  rw [show a + (b + 1) + 1 = (a + 1) + (b + 1) by omega, Finset.sum_range_add]

/-- ORACLE: spectral-theory/HagedornTransition.v : harmonic_double. -/
theorem harmonic_double : ∀ n : ℕ,
    ∑ k ∈ range (n + 1), (((k + 1 : ℕ) : ℝ))⁻¹ + 2⁻¹ ≤
      ∑ k ∈ range (2 * n + 1 + 1), (((k + 1 : ℕ) : ℝ))⁻¹ := by
  intro n
  rw [show 2 * n + 1 = n + (n + 1) by omega, sum_split]
  gcongr
  have hle : ∀ k ∈ range (n + 1),
      (((2 * (n + 1) : ℕ) : ℝ))⁻¹ ≤ (((n + 1 + k + 1 : ℕ) : ℝ))⁻¹ := by
    intro k hk
    rw [mem_range] at hk
    apply inv_anti₀ (by positivity)
    exact_mod_cast (by omega)
  calc (2 : ℝ)⁻¹ = ∑ _k ∈ range (n + 1), (((2 * (n + 1) : ℕ) : ℝ))⁻¹ := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp
    _ ≤ _ := Finset.sum_le_sum hle

/-- ORACLE: spectral-theory/HagedornTransition.v : harmonic_ge. -/
theorem harmonic_ge : ∀ m : ℕ,
    1 + (m : ℝ) / 2 ≤ ∑ k ∈ range (2 ^ m - 1 + 1), (((k + 1 : ℕ) : ℝ))⁻¹ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [show 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 by rw [pow_succ]; omega]
    have := harmonic_double (2 ^ m - 1)
    rw [Nat.cast_succ]
    linarith

/-- ORACLE: spectral-theory/HagedornTransition.v : harmonic_diverges. -/
theorem harmonic_diverges : ∀ M : ℝ,
    ∃ N, ∑ k ∈ range (N + 1), (((k + 1 : ℕ) : ℝ))⁻¹ > M := by
  intro M
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * M)
  exact ⟨2 ^ m - 1, by have := harmonic_ge m; linarith⟩

/-- ORACLE: spectral-theory/HagedornTransition.v : Zpart1_diverges. -/
theorem Zpart1_diverges : ∀ M : ℝ, ∃ N, Zpart 1 N > M := by
  intro M
  obtain ⟨N, hN⟩ := harmonic_diverges M
  exact ⟨N, by rw [Zpart1_eq_harmonic]; exact hN⟩

/-! ## Part B: convergence for `b > 1` -/

/-- ORACLE: spectral-theory/HagedornTransition.v : Rpower_pos.
True for Coq's `Rpower` (an exponential) for every `x`. -/
theorem Rpower_pos : ∀ x y : ℝ, 0 < Rpower x y := fun _ _ => Real.exp_pos _

/-- The `Real.rpow` analogue of `Rpower_pos` without `0 < x` is false. -/
theorem not_rpow_pos : ¬ ∀ x y : ℝ, 0 < x ^ y := fun h => by
  have := h 0 1; simp at this

/-- ORACLE: spectral-theory/HagedornTransition.v : Rpower_negexp_antimono. -/
theorem Rpower_negexp_antimono : ∀ x y e : ℝ, 0 < x → x ≤ y → 0 ≤ e →
    Rpower y (-e) ≤ Rpower x (-e) := by
  intro x y e hx hxy he
  rw [Rpower_eq_rpow hx, Rpower_eq_rpow (hx.trans_le hxy)]
  exact Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)

/-- ORACLE: spectral-theory/HagedornTransition.v : Zpart_growing. -/
theorem Zpart_growing : ∀ b n, Zpart b n ≤ Zpart b (n + 1) := by
  intro b n
  unfold Zpart
  rw [Finset.sum_range_succ _ (n + 1)]
  have : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) ^ (-b) := Real.rpow_pos_of_pos (by positivity) _
  linarith

/-- ORACLE: spectral-theory/HagedornTransition.v : Zpart_mono. -/
theorem Zpart_mono : ∀ b, Monotone (Zpart b) := fun b => monotone_nat_of_le_succ (Zpart_growing b)

/-- ORACLE: spectral-theory/HagedornTransition.v : pow2_pos. -/
theorem pow2_pos : ∀ m : ℕ, 0 < 2 ^ m := fun _ => by positivity

/-- ORACLE: spectral-theory/HagedornTransition.v : block_val. -/
theorem block_val : ∀ (b : ℝ) (m : ℕ),
    ((2 ^ m : ℕ) : ℝ) ^ (-b) * ((2 ^ m : ℕ) : ℝ) = ((2 : ℝ) ^ (1 - b)) ^ m := by
  intro b m
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul h2,
    ← Real.rpow_natCast ((2 : ℝ) ^ (1 - b)) m, ← Real.rpow_mul h2,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1; ring

/-- ORACLE: spectral-theory/HagedornTransition.v : Zpart_block. -/
theorem Zpart_block : ∀ (b : ℝ) (m : ℕ), 1 < b →
    Zpart b (2 ^ (m + 1) - 1) ≤ Zpart b (2 ^ m - 1) + ((2 : ℝ) ^ (1 - b)) ^ m := by
  intro b m hb
  have h := pow2_pos m
  rw [show 2 ^ (m + 1) - 1 = (2 ^ m - 1) + ((2 ^ m - 1) + 1) by rw [pow_succ]; omega]
  unfold Zpart
  rw [sum_split (fun k => (((k + 1 : ℕ) : ℝ) ^ (-b)))]
  gcongr
  calc ∑ k ∈ range (2 ^ m - 1 + 1), (((2 ^ m - 1 + 1 + k + 1 : ℕ) : ℝ) ^ (-b))
      ≤ ∑ _k ∈ range (2 ^ m - 1 + 1), (((2 ^ m : ℕ) : ℝ) ^ (-b)) := by
        refine Finset.sum_le_sum fun k _ => Real.rpow_le_rpow_of_nonpos (by positivity) ?_
          (by linarith)
        exact_mod_cast (by omega)
    _ = ((2 ^ m : ℕ) : ℝ) ^ (-b) * ((2 ^ m : ℕ) : ℝ) := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_comm, Nat.sub_add_cancel h]
    _ = _ := block_val b m

/-- ORACLE: spectral-theory/HagedornTransition.v : Hdya. -/
theorem Hdya : ∀ b : ℝ, 1 < b → ∀ m : ℕ,
    Zpart b (2 ^ m - 1) ≤ 1 + (1 - ((2 : ℝ) ^ (1 - b)) ^ m) / (1 - (2 : ℝ) ^ (1 - b)) := by
  intro b hb m
  set r := (2 : ℝ) ^ (1 - b) with hr
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr1' : 1 - r ≠ 0 := by linarith
  induction m with
  | zero => simp [Zpart]
  | succ m ih =>
    calc Zpart b (2 ^ (m + 1) - 1) ≤ Zpart b (2 ^ m - 1) + r ^ m := Zpart_block b m hb
      _ ≤ 1 + (1 - r ^ m) / (1 - r) + r ^ m := by linarith
      _ = 1 + (1 - r ^ (m + 1)) / (1 - r) := by field_simp; ring

/-- ORACLE: spectral-theory/HagedornTransition.v : le_pow2. -/
theorem le_pow2 : ∀ n : ℕ, n ≤ 2 ^ n - 1 := fun n => by
  have := Nat.lt_two_pow_self (n := n); omega

/-- ORACLE: spectral-theory/HagedornTransition.v : Zpart_ub. -/
theorem Zpart_ub : ∀ b : ℝ, 1 < b → BddAbove (Set.range (Zpart b)) := by
  intro b hb
  set r := (2 : ℝ) ^ (1 - b) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨1 + 1 / (1 - r), ?_⟩
  rintro x ⟨n, rfl⟩
  calc Zpart b n ≤ Zpart b (2 ^ n - 1) := Zpart_mono b (le_pow2 n)
    _ ≤ 1 + (1 - r ^ n) / (1 - r) := Hdya b hb n
    _ ≤ 1 + 1 / (1 - r) := by
        have : 0 < r ^ n := pow_pos hr0 n
        gcongr
        · linarith
        · linarith

/-- ORACLE: spectral-theory/HagedornTransition.v : Zpart_cv. -/
noncomputable def Zpart_cv (b : ℝ) (hb : 1 < b) :
    { l : ℝ // Tendsto (Zpart b) atTop (𝓝 l) } :=
  ⟨⨆ n, Zpart b n, tendsto_atTop_ciSup (Zpart_mono b) (Zpart_ub b hb)⟩

/-- ORACLE: spectral-theory/HagedornTransition.v : hagedorn_transition. -/
theorem hagedorn_transition :
    (∀ b : ℝ, 1 < b → ∃ l : ℝ, Tendsto (Zpart b) atTop (𝓝 l)) ∧
    (∀ M : ℝ, ∃ N, Zpart 1 N > M) :=
  ⟨fun b hb => ⟨_, (Zpart_cv b hb).2⟩, Zpart1_diverges⟩

/-! ## Additions: the sharp dichotomy and the `p`-series limit -/

theorem Zpart1_tendsto_atTop : Tendsto (Zpart 1) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (Zpart_mono 1) fun M => ?_
  obtain ⟨N, hN⟩ := Zpart1_diverges M
  exact ⟨N, hN.le⟩

theorem Zpart_ge_Zpart1 {b : ℝ} (hb : b ≤ 1) (N : ℕ) : Zpart 1 N ≤ Zpart b N :=
  Finset.sum_le_sum fun k _ =>
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k |>.nat_succ_le) (by linarith)

/-- For `b ≤ 1` the partial sums tend to `+∞`. -/
theorem Zpart_tendsto_atTop_of_le_one {b : ℝ} (hb : b ≤ 1) : Tendsto (Zpart b) atTop atTop :=
  tendsto_atTop_mono (Zpart_ge_Zpart1 hb) Zpart1_tendsto_atTop

/-- The sharp transition: the partial sums converge iff `b > 1`. -/
theorem Zpart_converges_iff (b : ℝ) : (∃ l, Tendsto (Zpart b) atTop (𝓝 l)) ↔ 1 < b := by
  refine ⟨fun ⟨l, hl⟩ => ?_, fun hb => ⟨_, (Zpart_cv b hb).2⟩⟩
  by_contra h
  exact not_tendsto_nhds_of_tendsto_atTop (Zpart_tendsto_atTop_of_le_one (not_lt.1 h)) l hl

theorem summable_shift_rpow {b : ℝ} (hb : 1 < b) :
    Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-b))) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hb)
  refine h.congr fun n => ?_
  rw [Real.rpow_neg (by positivity)]

/-- For `b > 1` the limit is the `p`-series sum `∑' n, (n+1)^(-b)`. -/
theorem Zpart_tendsto_tsum {b : ℝ} (hb : 1 < b) :
    Tendsto (Zpart b) atTop (𝓝 (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-b)))) := by
  have := (summable_shift_rpow hb).hasSum.tendsto_sum_nat
  exact (tendsto_add_atTop_iff_nat 1).2 this

end TDLean.Spectral.HagedornTransition
