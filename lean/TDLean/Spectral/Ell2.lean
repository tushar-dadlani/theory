/-
  TDLean.Spectral.Ell2 -- the real Hilbert space ℓ², identified with mathlib's `lp`.

  ORACLE: spectral-theory/Ell2.v

  What the Rocq file proves (44 results, all accounted for below). A real sequence
  `f : nat → R` is in ℓ² when the partial sums of `Σ f(n)²` converge; `ip f g` is the limit of
  the partial sums of `Σ f(n) g(n)`; `norm f = √(ip f f)`. Stage 1: ℓ² is closed under `0`,
  scaling and `+`, the inner-product series converges, `ip` is symmetric and `ip f f ≥ 0`.
  Stage 2: bilinearity, positive-definiteness, Cauchy–Schwarz, Minkowski. Stage 3:
  Riesz–Fischer completeness, phrased with squared norms. Plus a toolkit of ~25 elementary
  series/limit lemmas, each of which is a one-liner over mathlib.

  Transcription.
  * Coq `Summable u` is an *informative* Σ-type `{l | Un_cv (partial sums) l}`; here
    `SeriesCv u` is its propositional truncation `∃ l, Tendsto (partial sums) (𝓝 l)` with
    partial sums over `range (N + 1)` (= `sum_f_R0 u N`). For nonnegative terms it agrees with
    mathlib's `Summable` (`seriesCv_iff_summable`).
  * Coq `ip f g Hf Hg` / `norm f Hf` take membership proofs; here `ip f g := ∑' n, f n * g n`
    and `l2norm f := √(ip f f)` are total (mathlib's `tsum` is `0` off summable families), so
    every lemma carries explicit `Ell2` hypotheses instead. `ip_pi` (proof-irrelevance of the
    value) becomes uniqueness of the limit of the partial sums.

  mathlib identifications (the edges this port adds).
  * `ell2_iff_memℓp : Ell2 f ↔ Memℓp f 2` — `Ell2.v`'s space *is* `lp (fun _ : ℕ => ℝ) 2`.
  * `ip_coe : ip ⇑F ⇑G = ⟪F, G⟫_ℝ` and `l2norm_coe : l2norm ⇑F = ‖F‖` for `F G : lp _ 2`, so
    `ip`/`norm` are mathlib's `lp.instInnerProductSpace` inner product and norm.
  * `Ell2_complete` is derived from `lp.completeSpace` (mathlib's Riesz–Fischer); Cauchy–Schwarz
    (`ip_CS`) from `real_inner_mul_inner_self_le`; Minkowski (`norm_triangle`) from
    `norm_add_le`; finite Cauchy–Schwarz from `Finset.sum_mul_sq_le_sq_mul_sq`.
  * Bridge to `TDLean.Operator.Ell2C` (complex ℓ² on ℕ⁺): `ell2C_ofReal_iff`, `ipC_ofReal`
    — the real ℓ² of `Ell2.v` embeds, after the reindexing `ℕ⁺ ≃ ℕ`, into the complex ℓ² there,
    and on real vectors the sesquilinear form restricts to `ip`.

  Findings. Every statement is true and says what its name says; `Ell2_complete` is genuine
  Riesz–Fischer (not a vacuous or finite check). Minor: `ip_add_r`, `ip_scal_r`,
  `ip_plus_self`, `norm_triangle` take a membership proof for the combined vector that is
  derivable (`Ell2_plus`, `Ell2_scal`); in Lean it is simply dropped. The real bilinear form
  has no conjugation — the gap recorded in `TDLean.Operator.Ell2C`. No `Admitted`.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TDLean.Operator.Ell2C

namespace TDLean.Spectral.Ell2

-- `Ell2.Ell2` mirrors the Coq file and definition names.
set_option linter.dupNamespace false

open Filter Topology Finset

/-- Coq `Summable u` (propositionally truncated): the partial sums `Σ_{i ≤ N} u i` converge. -/
def SeriesCv (u : ℕ → ℝ) : Prop :=
  ∃ l, Tendsto (fun N => ∑ i ∈ range (N + 1), u i) atTop (𝓝 l)

/-- Coq `Ell2 f`: the squares of `f` have convergent partial sums. -/
def Ell2 (f : ℕ → ℝ) : Prop := SeriesCv (fun n => f n ^ 2)

/-- Coq `ip`: `Σ f(n) g(n)`, total (`0` off summable families). -/
noncomputable def ip (f g : ℕ → ℝ) : ℝ := ∑' n, f n * g n

/-- Coq `norm`: `√⟨f, f⟩`. -/
noncomputable def l2norm (f : ℕ → ℝ) : ℝ := Real.sqrt (ip f f)

/-! ### Partial sums vs `HasSum` -/

theorem tendsto_range_succ_iff {u : ℕ → ℝ} {l : ℝ} :
    Tendsto (fun N => ∑ i ∈ range (N + 1), u i) atTop (𝓝 l) ↔
      Tendsto (fun N => ∑ i ∈ range N, u i) atTop (𝓝 l) :=
  tendsto_add_atTop_iff_nat (f := fun N => ∑ i ∈ range N, u i) 1

theorem tendsto_range_succ_of_summable {u : ℕ → ℝ} (h : Summable u) :
    Tendsto (fun N => ∑ i ∈ range (N + 1), u i) atTop (𝓝 (∑' n, u n)) :=
  tendsto_range_succ_iff.2 h.hasSum.tendsto_sum_nat

theorem seriesCv_of_summable {u : ℕ → ℝ} (h : Summable u) : SeriesCv u :=
  ⟨_, tendsto_range_succ_of_summable h⟩

/-- For nonnegative terms, Coq's `Summable` is mathlib's `Summable`. -/
theorem seriesCv_iff_summable {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) : SeriesCv u ↔ Summable u := by
  refine ⟨fun ⟨l, hl⟩ => ?_, seriesCv_of_summable⟩
  exact ((hasSum_iff_tendsto_nat_of_nonneg hu l).2 (tendsto_range_succ_iff.1 hl)).summable

theorem ell2_iff_summable (f : ℕ → ℝ) : Ell2 f ↔ Summable (fun n => f n ^ 2) :=
  seriesCv_iff_summable (fun _ => sq_nonneg _)

/-- **Identification.** `Ell2.v`'s ℓ² is mathlib's `lp (fun _ : ℕ => ℝ) 2`. -/
theorem ell2_iff_memℓp (f : ℕ → ℝ) : Ell2 f ↔ Memℓp f 2 := by
  rw [ell2_iff_summable, memℓp_gen_iff (by norm_num)]
  simp [Real.norm_eq_abs, sq_abs]

/-- The element of mathlib's `ℓ²` determined by an `Ell2` sequence. -/
def toL2 (f : ℕ → ℝ) (hf : Ell2 f) : lp (fun _ : ℕ => ℝ) 2 := ⟨f, (ell2_iff_memℓp f).1 hf⟩

theorem ell2_coe (F : lp (fun _ : ℕ => ℝ) 2) : Ell2 ⇑F := (ell2_iff_memℓp _).2 F.2

/-- **Identification.** `ip` is the inner product of `lp.instInnerProductSpace`. -/
theorem ip_coe (F G : lp (fun _ : ℕ => ℝ) 2) : ip ⇑F ⇑G = inner ℝ F G := by
  rw [lp.inner_eq_tsum, ip]
  refine tsum_congr fun n => ?_
  erw [RCLike.inner_apply]
  simp [mul_comm]

/-- **Identification.** Coq's `norm` is mathlib's `lp` norm. -/
theorem l2norm_coe (F : lp (fun _ : ℕ => ℝ) 2) : l2norm ⇑F = ‖F‖ := by
  rw [l2norm, ip_coe, norm_eq_sqrt_real_inner]

theorem ip_toL2 {f g : ℕ → ℝ} (hf : Ell2 f) (hg : Ell2 g) :
    ip f g = inner ℝ (toL2 f hf) (toL2 g hg) := ip_coe (toL2 f hf) (toL2 g hg)

/-! ### Elementary series / convergence toolkit -/

/-- ORACLE: spectral-theory/Ell2.v : sum_f_R0_plus. -/
theorem sum_f_R0_plus (A B : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N + 1), (A i + B i) = ∑ i ∈ range (N + 1), A i + ∑ i ∈ range (N + 1), B i :=
  sum_add_distrib

/-- ORACLE: spectral-theory/Ell2.v : sum_f_R0_scal. -/
theorem sum_f_R0_scal (u : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    ∑ i ∈ range (N + 1), c * u i = c * ∑ i ∈ range (N + 1), u i :=
  (mul_sum _ _ _).symm

/-- ORACLE: spectral-theory/Ell2.v : Un_cv_eq. -/
theorem Un_cv_eq {U V : ℕ → ℝ} {l : ℝ} (h : ∀ n, U n = V n)
    (hU : Tendsto U atTop (𝓝 l)) : Tendsto V atTop (𝓝 l) := by
  rwa [← funext h]

/-- ORACLE: spectral-theory/Ell2.v : Un_cv_const. -/
theorem Un_cv_const (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/Ell2.v : Un_cv_scal. -/
theorem Un_cv_scal {U : ℕ → ℝ} {l : ℝ} (c : ℝ) (h : Tendsto U atTop (𝓝 l)) :
    Tendsto (fun n => c * U n) atTop (𝓝 (c * l)) := h.const_mul c

/-- ORACLE: spectral-theory/Ell2.v : Un_cv_nonneg. -/
theorem Un_cv_nonneg {U : ℕ → ℝ} {l : ℝ} (hpos : ∀ n, 0 ≤ U n)
    (h : Tendsto U atTop (𝓝 l)) : 0 ≤ l := ge_of_tendsto' h hpos

/-! ### ℓ² is a vector space -/

/-- ORACLE: spectral-theory/Ell2.v : Summable_scal. -/
theorem Summable_scal {u : ℕ → ℝ} (c : ℝ) (h : SeriesCv u) : SeriesCv (fun i => c * u i) := by
  obtain ⟨l, hl⟩ := h
  exact ⟨c * l, Un_cv_eq (fun N => (sum_f_R0_scal u c N).symm) (hl.const_mul c)⟩

/-- ORACLE: spectral-theory/Ell2.v : Summable_plus. -/
theorem Summable_plus {u v : ℕ → ℝ} (hu : SeriesCv u) (hv : SeriesCv v) :
    SeriesCv (fun i => u i + v i) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  exact ⟨a + b, Un_cv_eq (fun N => (sum_f_R0_plus u v N).symm) (ha.add hb)⟩

/-- ORACLE: spectral-theory/Ell2.v : Ell2_scal. -/
theorem Ell2_scal {f : ℕ → ℝ} (c : ℝ) (hf : Ell2 f) : Ell2 (fun n => c * f n) := by
  rw [ell2_iff_summable] at *
  simpa [mul_pow] using hf.mul_left (c ^ 2)

/-- ORACLE: spectral-theory/Ell2.v : Ell2_plus. Via `(f+g)² ≤ 2f² + 2g²`. -/
theorem Ell2_plus {f g : ℕ → ℝ} (hf : Ell2 f) (hg : Ell2 g) : Ell2 (fun n => f n + g n) := by
  rw [ell2_iff_summable] at *
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    ((hf.mul_left 2).add (hg.mul_left 2))
  nlinarith [sq_nonneg (f n - g n)]

/-- ORACLE: spectral-theory/Ell2.v : Ell2_zero. -/
theorem Ell2_zero : Ell2 (fun _ => 0) := (ell2_iff_summable _).2 (by simp [summable_zero])

/-! ### The inner product is well defined -/

/-- ORACLE: spectral-theory/Ell2.v : ip_bound. -/
theorem ip_bound (x y : ℝ) : |x * y| ≤ x ^ 2 + y ^ 2 := by
  rw [abs_mul]
  nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)]

theorem summable_mul {f g : ℕ → ℝ} (hf : Ell2 f) (hg : Ell2 g) :
    Summable (fun n => f n * g n) := by
  rw [ell2_iff_summable] at hf hg
  exact Summable.of_norm_bounded (hf.add hg) (fun n => ip_bound (f n) (g n))

/-- ORACLE: spectral-theory/Ell2.v : Ell2_ip_summable. The series `Σ f g` converges (indeed
    absolutely). -/
theorem Ell2_ip_summable {f g : ℕ → ℝ} (hf : Ell2 f) (hg : Ell2 g) :
    SeriesCv (fun n => f n * g n) := seriesCv_of_summable (summable_mul hf hg)

/-- ORACLE: spectral-theory/Ell2.v : ip_sym. -/
theorem ip_sym (f g : ℕ → ℝ) : ip f g = ip g f := by
  simp only [ip, mul_comm]

/-- ORACLE: spectral-theory/Ell2.v : ip_diag_nonneg. -/
theorem ip_diag_nonneg (f : ℕ → ℝ) : 0 ≤ ip f f :=
  tsum_nonneg fun _ => mul_self_nonneg _

/-! ### Stage 2 -/

/-- ORACLE: spectral-theory/Ell2.v : ip_spec. -/
theorem ip_spec {f g : ℕ → ℝ} (hf : Ell2 f) (hg : Ell2 g) :
    Tendsto (fun N => ∑ n ∈ range (N + 1), f n * g n) atTop (𝓝 (ip f g)) :=
  tendsto_range_succ_of_summable (summable_mul hf hg)

/-- ORACLE: spectral-theory/Ell2.v : ip_pi. Coq: the value of `ip` does not depend on the
    membership proofs. Lean's `ip` takes none, so the content is uniqueness of the limit: any
    limit of the partial sums is `ip f g`. -/
theorem ip_pi {f g : ℕ → ℝ} (hf : Ell2 f) (hg : Ell2 g) {l : ℝ}
    (hl : Tendsto (fun N => ∑ n ∈ range (N + 1), f n * g n) atTop (𝓝 l)) : l = ip f g :=
  tendsto_nhds_unique hl (ip_spec hf hg)

/-- ORACLE: spectral-theory/Ell2.v : ip_add_r. -/
theorem ip_add_r {f g h : ℕ → ℝ} (hf : Ell2 f) (hg : Ell2 g) (hh : Ell2 h) :
    ip f (fun n => g n + h n) = ip f g + ip f h := by
  simp only [ip, mul_add]
  exact (summable_mul hf hg).tsum_add (summable_mul hf hh)

/-- ORACLE: spectral-theory/Ell2.v : ip_scal_r. -/
theorem ip_scal_r (f g : ℕ → ℝ) (c : ℝ) : ip f (fun n => c * g n) = c * ip f g := by
  simp only [ip, ← tsum_mul_left]
  exact tsum_congr fun n => by ring

/-- ORACLE: spectral-theory/Ell2.v : term_le_sum. -/
theorem term_le_sum (u : ℕ → ℝ) (n : ℕ) (hp : ∀ k, 0 ≤ u k) : u n ≤ ∑ i ∈ range (n + 1), u i :=
  single_le_sum (fun k _ => hp k) (self_mem_range_succ n)

/-- ORACLE: spectral-theory/Ell2.v : term_le_sum_any. -/
theorem term_le_sum_any (u : ℕ → ℝ) {N k : ℕ} (hp : ∀ j, 0 ≤ u j) (hk : k ≤ N) :
    u k ≤ ∑ i ∈ range (N + 1), u i :=
  single_le_sum (fun j _ => hp j) (mem_range.2 (Nat.lt_succ_of_le hk))

/-- ORACLE: spectral-theory/Ell2.v : coord_le_ipdiag. -/
theorem coord_le_ipdiag {f : ℕ → ℝ} (hf : Ell2 f) (n : ℕ) : f n ^ 2 ≤ ip f f := by
  rw [sq]
  exact (summable_mul hf hf).le_tsum n (fun j _ => mul_self_nonneg _)

/-- ORACLE: spectral-theory/Ell2.v : ip_diag_zero. Positive-definiteness. -/
theorem ip_diag_zero {f : ℕ → ℝ} (hf : Ell2 f) (h0 : ip f f = 0) (n : ℕ) : f n = 0 := by
  have := coord_le_ipdiag hf n
  rw [h0] at this
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))

/-- ORACLE: spectral-theory/Ell2.v : sum_quad. -/
theorem sum_quad (f g : ℕ → ℝ) (t : ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), (f k * t - g k) * (f k * t - g k) =
      (∑ k ∈ range (N + 1), f k * f k) * (t * t) - 2 * t * ∑ k ∈ range (N + 1), f k * g k
        + ∑ k ∈ range (N + 1), g k * g k := by
  have e : ∀ k, (f k * t - g k) * (f k * t - g k) =
      f k * f k * (t * t) - 2 * t * (f k * g k) + g k * g k := fun k => by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]

/-- ORACLE: spectral-theory/Ell2.v : finite_CS. mathlib: `Finset.sum_mul_sq_le_sq_mul_sq`. -/
theorem finite_CS (f g : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ range (N + 1), f k * g k) * (∑ k ∈ range (N + 1), f k * g k) ≤
      (∑ k ∈ range (N + 1), f k * f k) * ∑ k ∈ range (N + 1), g k * g k := by
  simpa [sq] using sum_mul_sq_le_sq_mul_sq (range (N + 1)) f g

/-- ORACLE: spectral-theory/Ell2.v : Un_cv_le. -/
theorem Un_cv_le {U V : ℕ → ℝ} {u v : ℝ} (hle : ∀ n, U n ≤ V n)
    (hU : Tendsto U atTop (𝓝 u)) (hV : Tendsto V atTop (𝓝 v)) : u ≤ v :=
  le_of_tendsto_of_tendsto' hU hV hle

/-- ORACLE: spectral-theory/Ell2.v : ip_CS. Cauchy–Schwarz; via the identification with `lp`,
    it is `real_inner_mul_inner_self_le`. -/
theorem ip_CS {f g : ℕ → ℝ} (hf : Ell2 f) (hg : Ell2 g) : ip f g ^ 2 ≤ ip f f * ip g g := by
  rw [ip_toL2 hf hg, ip_toL2 hf hf, ip_toL2 hg hg, sq]
  exact real_inner_mul_inner_self_le _ _

/-- ORACLE: spectral-theory/Ell2.v : norm_nonneg. -/
protected theorem norm_nonneg (f : ℕ → ℝ) : 0 ≤ l2norm f := Real.sqrt_nonneg _

/-- ORACLE: spectral-theory/Ell2.v : ip_plus_self. -/
theorem ip_plus_self {f g : ℕ → ℝ} (hf : Ell2 f) (hg : Ell2 g) :
    ip (fun n => f n + g n) (fun n => f n + g n) = ip f f + 2 * ip f g + ip g g := by
  rw [ip_add_r (Ell2_plus hf hg) hf hg, ip_sym _ f, ip_sym _ g, ip_add_r hf hf hg,
    ip_add_r hg hf hg, ip_sym g f]
  ring

/-- ORACLE: spectral-theory/Ell2.v : ip_CS_sqrt. -/
theorem ip_CS_sqrt {f g : ℕ → ℝ} (hf : Ell2 f) (hg : Ell2 g) :
    ip f g ≤ Real.sqrt (ip f f * ip g g) :=
  (le_abs_self _).trans (Real.abs_le_sqrt (ip_CS hf hg))

theorem toL2_add {f g : ℕ → ℝ} (hf : Ell2 f) (hg : Ell2 g) :
    toL2 (fun n => f n + g n) (Ell2_plus hf hg) = toL2 f hf + toL2 g hg := by
  ext n; rfl

/-- ORACLE: spectral-theory/Ell2.v : norm_triangle. Minkowski; via `lp`, `norm_add_le`. -/
theorem norm_triangle {f g : ℕ → ℝ} (hf : Ell2 f) (hg : Ell2 g) :
    l2norm (fun n => f n + g n) ≤ l2norm f + l2norm g := by
  have h1 : l2norm (fun n => f n + g n) = ‖toL2 f hf + toL2 g hg‖ := by
    rw [← toL2_add hf hg]; exact l2norm_coe (toL2 _ (Ell2_plus hf hg))
  rw [h1, show l2norm f = ‖toL2 f hf‖ from l2norm_coe (toL2 f hf),
    show l2norm g = ‖toL2 g hg‖ from l2norm_coe (toL2 g hg)]
  exact norm_add_le _ _

/-! ### Stage 3: completeness -/

/-- ORACLE: spectral-theory/Ell2.v : sum_f_R0_S. -/
theorem sum_f_R0_S (u : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N + 1 + 1), u i = ∑ i ∈ range (N + 1), u i + u (N + 1) :=
  sum_range_succ u (N + 1)

/-- ORACLE: spectral-theory/Ell2.v : Ell2_ext. -/
theorem Ell2_ext {f g : ℕ → ℝ} (h : ∀ n, f n = g n) (hf : Ell2 f) : Ell2 g := by
  rwa [← funext h]

/-- ORACLE: spectral-theory/Ell2.v : Ell2_minus. -/
theorem Ell2_minus {f g : ℕ → ℝ} (hf : Ell2 f) (hg : Ell2 g) : Ell2 (fun n => f n - g n) :=
  Ell2_ext (fun n => by ring) (Ell2_plus hf (Ell2_scal (-1) hg))

/-- ORACLE: spectral-theory/Ell2.v : Summable_of_bounded. -/
theorem Summable_of_bounded {u : ℕ → ℝ} (B : ℝ) (hpos : ∀ n, 0 ≤ u n)
    (hbd : ∀ N, ∑ i ∈ range (N + 1), u i ≤ B) : SeriesCv u := by
  refine (seriesCv_iff_summable hpos).2 (summable_of_sum_range_le hpos (c := B) fun n => ?_)
  exact (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ n))
    (fun i _ _ => hpos i)).trans (hbd n)

/-- ORACLE: spectral-theory/Ell2.v : partial_le_ip. -/
theorem partial_le_ip {f : ℕ → ℝ} (hf : Ell2 f) (N : ℕ) :
    ∑ n ∈ range (N + 1), f n ^ 2 ≤ ip f f := by
  simp_rw [sq]
  exact (summable_mul hf hf).sum_le_tsum _ (fun i _ => mul_self_nonneg _)

/-- ORACLE: spectral-theory/Ell2.v : Un_cv_sq. -/
theorem Un_cv_sq {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun k => u k ^ 2) atTop (𝓝 (l ^ 2)) := h.pow 2

/-- ORACLE: spectral-theory/Ell2.v : finite_sum_sq_limit. -/
theorem finite_sum_sq_limit (d : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (N : ℕ)
    (hpt : ∀ n, Tendsto (fun k => d k n) atTop (𝓝 (e n))) :
    Tendsto (fun k => ∑ n ∈ range (N + 1), d k n ^ 2) atTop
      (𝓝 (∑ n ∈ range (N + 1), e n ^ 2)) :=
  tendsto_finset_sum _ fun n _ => (hpt n).pow 2

/-- ORACLE: spectral-theory/Ell2.v : Un_cv_le_const. -/
theorem Un_cv_le_const {U : ℕ → ℝ} {l B : ℝ} (hK : ∃ K, ∀ k, K ≤ k → U k ≤ B)
    (h : Tendsto U atTop (𝓝 l)) : l ≤ B := by
  obtain ⟨K, hK⟩ := hK
  exact le_of_tendsto h (eventually_atTop.2 ⟨K, hK⟩)

/-- ORACLE: spectral-theory/Ell2.v : abs_lt_of_sq. -/
theorem abs_lt_of_sq {a e : ℝ} (he : 0 < e) (h : a ^ 2 < e * e) : |a| < e :=
  abs_lt_of_sq_lt_sq (by rwa [sq e]) he.le

/-- ORACLE: spectral-theory/Ell2.v : tail_partial_bound. -/
theorem tail_partial_bound (x : ℕ → ℕ → ℝ) (hx : ∀ k, Ell2 (x k)) (f : ℕ → ℝ)
    (hpt : ∀ n, Tendsto (fun k => x k n) atTop (𝓝 (f n))) (j K : ℕ) (B : ℝ) (_hj : K ≤ j)
    (hbd : ∀ k, K ≤ k → ip (fun n => x j n - x k n) (fun n => x j n - x k n) ≤ B) (N : ℕ) :
    ∑ n ∈ range (N + 1), (x j n - f n) ^ 2 ≤ B := by
  refine Un_cv_le_const ⟨K, fun k hk => ?_⟩
    (finite_sum_sq_limit (fun k n => x j n - x k n) (fun n => x j n - f n) N
      fun n => tendsto_const_nhds.sub (hpt n))
  exact (partial_le_ip (Ell2_minus (hx j) (hx k)) N).trans (hbd k hk)

/-- ORACLE: spectral-theory/Ell2.v : Ell2_tail. -/
theorem Ell2_tail (x : ℕ → ℕ → ℝ) (hx : ∀ k, Ell2 (x k)) (f : ℕ → ℝ)
    (hpt : ∀ n, Tendsto (fun k => x k n) atTop (𝓝 (f n))) (j K : ℕ) (B : ℝ) (hj : K ≤ j)
    (hbd : ∀ k, K ≤ k → ip (fun n => x j n - x k n) (fun n => x j n - x k n) ≤ B) :
    Ell2 (fun n => x j n - f n) :=
  Summable_of_bounded B (fun _ => sq_nonneg _) (tail_partial_bound x hx f hpt j K B hj hbd)

/-- ORACLE: spectral-theory/Ell2.v : Ell2_tail_sqn. -/
theorem Ell2_tail_sqn (x : ℕ → ℕ → ℝ) (hx : ∀ k, Ell2 (x k)) (f : ℕ → ℝ)
    (hpt : ∀ n, Tendsto (fun k => x k n) atTop (𝓝 (f n))) (j K : ℕ) (B : ℝ) (hj : K ≤ j)
    (hbd : ∀ k, K ≤ k → ip (fun n => x j n - x k n) (fun n => x j n - x k n) ≤ B) :
    ip (fun n => x j n - f n) (fun n => x j n - f n) ≤ B := by
  have hjf := Ell2_tail x hx f hpt j K B hj hbd
  refine Un_cv_le_const ⟨0, fun N _ => ?_⟩ (ip_spec hjf hjf)
  simpa [sq] using tail_partial_bound x hx f hpt j K B hj hbd N

/-- ORACLE: spectral-theory/Ell2.v : Ell2_complete. **Riesz–Fischer**, in the Coq file's
    squared-norm form: an `ip`-Cauchy sequence of ℓ² vectors converges in ℓ² to an ℓ² vector.
    Proved from mathlib's `lp.completeSpace` through the identification `ell2_iff_memℓp`. -/
theorem Ell2_complete (x : ℕ → ℕ → ℝ) (hx : ∀ k, Ell2 (x k))
    (hC : ∀ ε > 0, ∃ K, ∀ j k, K ≤ j → K ≤ k →
      ip (fun n => x j n - x k n) (fun n => x j n - x k n) < ε) :
    ∃ f : ℕ → ℝ, Ell2 f ∧ ∀ ε > 0, ∃ K, ∀ k, K ≤ k →
      ip (fun n => x k n - f n) (fun n => x k n - f n) < ε := by
  set X : ℕ → lp (fun _ : ℕ => ℝ) 2 := fun k => toL2 (x k) (hx k) with hXdef
  have hsub : ∀ (F G : lp (fun _ : ℕ => ℝ) 2),
      ip (fun n => F n - G n) (fun n => F n - G n) = ‖F - G‖ ^ 2 := fun F G => by
    rw [← real_inner_self_eq_norm_sq, ← ip_coe, lp.coeFn_sub]; rfl
  have hX : CauchySeq X := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hC (ε ^ 2) (by positivity)
    refine ⟨K, fun j hj k hk => ?_⟩
    have := hK j k hj hk
    rw [show (fun n => x j n - x k n) = fun n => X j n - X k n from rfl, hsub] at this
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le this
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hX
  refine ⟨⇑F, ell2_coe F, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hF (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  refine ⟨K, fun k hk => ?_⟩
  have h := hK k hk
  rw [dist_eq_norm] at h
  rw [show (fun n => x k n - F n) = fun n => X k n - F n from rfl, hsub]
  calc ‖X k - F‖ ^ 2 < Real.sqrt ε ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    _ = ε := Real.sq_sqrt hε.le

/-! ### Bridge to the complex ℓ² of `TDLean.Operator.Ell2C` -/

/-- Reindex a real sequence on `ℕ` to a complex one on `ℕ⁺` (`n ↦ f (n - 1)`). -/
noncomputable def toC (f : ℕ → ℝ) : ℕ+ → ℂ := fun n => (f n.natPred : ℂ)

/-- Real ℓ² embeds into `TDLean.Operator.Ell2` along `ℕ⁺ ≃ ℕ`. -/
theorem ell2C_ofReal_iff (f : ℕ → ℝ) : TDLean.Operator.Ell2 (toC f) ↔ Ell2 f := by
  rw [ell2_iff_summable, TDLean.Operator.Ell2,
    ← Equiv.pnatEquivNat.symm.summable_iff]
  refine Iff.of_eq (congrArg Summable (funext fun n => ?_))
  simp [toC, Equiv.pnatEquivNat, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- On real vectors the sesquilinear form of `TDLean.Operator.Ell2C` restricts to `ip`. -/
theorem ipC_ofReal (f g : ℕ → ℝ) : TDLean.Operator.ip (toC f) (toC g) = (ip f g : ℂ) := by
  rw [TDLean.Operator.ip, ip, Complex.ofReal_tsum,
    ← Equiv.pnatEquivNat.symm.tsum_eq]
  refine tsum_congr fun n => ?_
  simp [toC, Equiv.pnatEquivNat]

end TDLean.Spectral.Ell2
