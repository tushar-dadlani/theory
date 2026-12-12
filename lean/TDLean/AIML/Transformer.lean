/-
  TDLean.AIML.Transformer -- the attention/transformer files of `ai-ml/`.

  ORACLE: ai-ml/Transformer.v, ai-ml/transformer_attention_hidden_witness.v

  WHAT THE ROCQ FILES DO. `Transformer.v` models an "attention distribution" by an
  abstract `weight : nat -> R` (the `AttentionDist` record's `weight_sum` field is a
  `True` placeholder, so it is NOT a probability vector) and studies when the pointwise
  minimum ("Observer") is unique. `transformer_attention_hidden_witness.v` is a narrative
  file over a coinductive `MapOperator` stream: its theorems are `exists … rfl` projections
  of record fields and carry no mathematical content (and one `Axiom zero_witness` that
  merely asserts a coinductive type is inhabited).

  FINDINGS.
  * T2 (`uniform_kills_observer`) is a genuine theorem: a uniform family over `Fin n`,
    `2 ≤ n`, has no unique pointwise minimizer. Ported (`uniform_no_unique_min`).
  * T5 `T5_wall_theorem` and `transformer_other_side`'s final `iff` are **false**: they
    claim `HasUniqueMin ↔ ¬IsUniform`, but the reverse direction fails for `![1,1,2]`
    (not uniform, yet the minimum value `1` is attained at two indices, so no unique
    minimizer). Both are closed in Coq with `Admitted`. Refuted (`wall_iff_false`); the
    honest one-directional fact `unique_min_not_uniform` (= `¬(uniform ∧ unique)`) is
    proved.
  * T4 (`graph_observer_unique`) is genuine: `1/(deg+1)` is antitone, so a unique
    min-degree node is the unique max-weight node. Ported (`graph_unique_min_degree`).
  * T1, T3 are definitional identities (`exact H`); grouped, no Lean row.
  * ABSENT IN COQ: the file is "about" softmax attention but never defines softmax over a
    real family. The honest core — rows of softmax are strictly-positive probability
    vectors, and attention output is a convex combination of the values — is proved here
    over `Fin (n + 1) → ℝ` (`softmax_pos`, `softmax_sum_one`, `attention_le`, `attention_ge`).
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Logic.Equiv.Fin.Basic

open scoped BigOperators

namespace TDLean.AIML.Transformer

/-! ## I. The Observer / unique-minimum model (Transformer.v, §I–III) -/

/-- The attention family has a unique pointwise minimizer ("Observer"). This is the
  Coq `has_unique_observer` with the vacuous `AttentionDist` record replaced by a bare
  family `Fin n → ℝ`. -/
def HasUniqueMin {n : ℕ} (w : Fin n → ℝ) : Prop :=
  ∃! i : Fin n, ∀ j : Fin n, w i ≤ w j

/-- The family is uniform (all weights equal). Coq `is_uniform`. -/
def IsUniform {n : ℕ} (w : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, w i = w j

/-- **T2: a uniform family of ≥ 2 tokens has no unique minimizer.** Every index is a
  minimizer, so none is unique.
  ORACLE: ai-ml/Transformer.v : T2_uniform_kills_observer -/
theorem uniform_no_unique_min {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hu : IsUniform w) : ¬ HasUniqueMin w := by
  rintro ⟨i, _hi, huniq⟩
  have hj : ∃ j : Fin n, j ≠ i := by
    rcases eq_or_ne i.1 0 with h0 | h0
    · exact ⟨⟨1, by omega⟩, by intro h; apply_fun Fin.val at h; simp at h; omega⟩
    · exact ⟨⟨0, by omega⟩, by intro h; apply_fun Fin.val at h; simp at h; omega⟩
  obtain ⟨j, hji⟩ := hj
  have hjmin : ∀ k : Fin n, w j ≤ w k := fun k => le_of_eq (hu j k)
  exact hji (huniq j hjmin)

/-- **T5 forward (honest): a unique minimizer forces non-uniformity**, i.e. uniformity and
  a unique minimizer are incompatible (for `2 ≤ n`). This is the only sound direction of
  the Coq wall `iff`.
  ORACLE: ai-ml/Transformer.v : T5_wall_theorem -/
theorem unique_min_not_uniform {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (h : HasUniqueMin w) : ¬ IsUniform w :=
  fun hu => uniform_no_unique_min hn w hu h

/-- **T5 / `transformer_other_side` are false.** The Coq wall theorem (closed with
  `Admitted`) asserts `HasUniqueMin ↔ ¬IsUniform`. The reverse fails: `![1,1,2]` is not
  uniform, yet its minimum is attained at both index `0` and index `1`, so there is no
  unique minimizer.
  ORACLE: ai-ml/Transformer.v : T5_wall_theorem, transformer_other_side -/
theorem wall_iff_false :
    ¬ ∀ w : Fin 3 → ℝ, HasUniqueMin w ↔ ¬ IsUniform w := by
  intro h
  set w : Fin 3 → ℝ := ![1, 1, 2] with hw
  have hnu : ¬ IsUniform w := by
    intro hu
    have := hu 0 2
    simp [hw] at this
  obtain ⟨i, _hi, huniq⟩ := (h w).mpr hnu
  have h0 : ∀ j : Fin 3, w (0 : Fin 3) ≤ w j := by
    intro j; fin_cases j <;> norm_num [hw]
  have h1 : ∀ j : Fin 3, w (1 : Fin 3) ≤ w j := by
    intro j; fin_cases j <;> norm_num [hw]
  have e0 := huniq 0 h0
  have e1 := huniq 1 h1
  rw [← e0] at e1
  exact absurd e1 (by decide)

/-! ## II. Graph attention (Transformer.v, T4) -/

/-- Graph attention weight: `1/(deg i + 1)`. Coq `graph_weight`. -/
noncomputable def graphWeight {n : ℕ} (deg : Fin n → ℕ) (i : Fin n) : ℝ :=
  1 / ((deg i : ℝ) + 1)

/-- `1/(x+1)` is antitone in a natural number `x`: larger degree ⇒ smaller weight. -/
theorem graphWeight_antitone {n : ℕ} (deg : Fin n → ℕ) {i j : Fin n}
    (h : deg i ≤ deg j) : graphWeight deg j ≤ graphWeight deg i := by
  unfold graphWeight
  have hi : (0:ℝ) < (deg i : ℝ) + 1 := by positivity
  have hle : (deg i : ℝ) + 1 ≤ (deg j : ℝ) + 1 := by
    have : (deg i : ℝ) ≤ (deg j : ℝ) := by exact_mod_cast h
    linarith
  exact one_div_le_one_div_of_le hi hle

/-- **T4: a unique minimum-degree node is the unique maximum-weight node.** Graph attention
  turns a discrete unique min degree into a discrete unique max weight.
  ORACLE: ai-ml/Transformer.v : T4_graph_observer_unique -/
theorem graph_unique_min_degree {n : ℕ} (deg : Fin n → ℕ)
    (h : ∃! i : Fin n, ∀ j : Fin n, deg i ≤ deg j) :
    ∃! i : Fin n, ∀ j : Fin n, graphWeight deg j ≤ graphWeight deg i := by
  obtain ⟨i, hi, huniq⟩ := h
  refine ⟨i, ?_, ?_⟩
  · intro j; exact graphWeight_antitone deg (hi j)
  · intro k hk
    apply huniq
    intro j
    -- from graphWeight j ≤ graphWeight k for all j, recover deg k ≤ deg j
    by_contra hlt
    push_neg at hlt
    -- hlt : deg j < deg k ; derive strict weight inequality contradicting hk j
    have hjp : (0:ℝ) < (deg j : ℝ) + 1 := by positivity
    have hlt' : (deg j : ℝ) + 1 < (deg k : ℝ) + 1 := by
      have : (deg j : ℝ) < (deg k : ℝ) := by exact_mod_cast hlt
      linarith
    have hik : graphWeight deg k < graphWeight deg j := by
      unfold graphWeight
      exact one_div_lt_one_div_of_lt hjp hlt'
    exact absurd (hk j) (not_le.mpr hik)

/-! ## III. ABSENT IN COQ: softmax is an actual probability vector -/

/-- Softmax over a real family: `softmax x i = exp (x i) / ∑ j, exp (x j)`. Mathlib has no
  softmax; defined here over a nonempty index `Fin (n + 1)`. -/
noncomputable def softmax {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  Real.exp (x i) / ∑ j, Real.exp (x j)

theorem softmax_denom_pos {n : ℕ} (x : Fin (n + 1) → ℝ) :
    0 < ∑ j, Real.exp (x j) :=
  Finset.sum_pos (fun j _ => Real.exp_pos (x j)) ⟨0, Finset.mem_univ _⟩

/-- **Each softmax weight is strictly positive.**
  Absent in Coq: `AttentionDist.weight_pos` only asserts what is assumed.
  ORACLE: ai-ml/Transformer.v : AttentionDist -/
theorem softmax_pos {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    0 < softmax x i :=
  div_pos (Real.exp_pos (x i)) (softmax_denom_pos x)

/-- **The softmax row sums to one** — it is a genuine probability vector. Coq's
  `AttentionDist.weight_sum` only carried a `True` placeholder for this.
  Absent in Coq.
  ORACLE: ai-ml/Transformer.v : AttentionDist -/
theorem softmax_sum_one {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ∑ i, softmax x i = 1 := by
  simp only [softmax, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (softmax_denom_pos x))

/-- Attention output: the softmax-weighted average of the value vectors. -/
noncomputable def attention {n : ℕ} (x : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, softmax x i * v i

/-- **Attention output is bounded above by the largest value** — half of "the output is a
  convex combination of the values".
  Absent in Coq.
  ORACLE: ai-ml/Transformer.v : AttentionDist -/
theorem attention_le {n : ℕ} (x : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) {M : ℝ}
    (hM : ∀ i, v i ≤ M) : attention x v ≤ M := by
  unfold attention
  calc ∑ i, softmax x i * v i
      ≤ ∑ i, softmax x i * M := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hM i) (le_of_lt (softmax_pos x i))
    _ = (∑ i, softmax x i) * M := by rw [Finset.sum_mul]
    _ = M := by rw [softmax_sum_one]; ring

/-- **Attention output is bounded below by the smallest value** — the other half of the
  convex-combination property.
  Absent in Coq.
  ORACLE: ai-ml/Transformer.v : AttentionDist -/
theorem attention_ge {n : ℕ} (x : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) {m : ℝ}
    (hm : ∀ i, m ≤ v i) : m ≤ attention x v := by
  unfold attention
  calc m = m * (∑ i, softmax x i) := by rw [softmax_sum_one]; ring
    _ = ∑ i, m * softmax x i := by rw [Finset.mul_sum]
    _ ≤ ∑ i, v i * softmax x i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hm i) (le_of_lt (softmax_pos x i))
    _ = ∑ i, softmax x i * v i := by
        apply Finset.sum_congr rfl; intro i _; ring

/-! ## IV. ABSENT IN COQ: scaled dot-product attention on matrices -/

/-- Row-wise softmax of a score matrix with `n + 1` key columns. -/
noncomputable def softmaxRows {m n : ℕ} (S : Matrix (Fin m) (Fin (n + 1)) ℝ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  fun i => softmax (S i)

/-- Scaled dot-product attention `softmax(Q Kᵀ / √d) V` for `m` queries, `n + 1` keys,
  key dimension `d` and value dimension `e`. -/
noncomputable def attn {m n d e : ℕ} (Q : Matrix (Fin m) (Fin d) ℝ)
    (K : Matrix (Fin (n + 1)) (Fin d) ℝ) (V : Matrix (Fin (n + 1)) (Fin e) ℝ) :
    Matrix (Fin m) (Fin e) ℝ :=
  softmaxRows ((Real.sqrt d)⁻¹ • (Q * K.transpose)) * V

/-- **The attention matrix is row-stochastic**: every entry is positive and every row sums
  to `1`. Absent in Coq.
  ORACLE: ai-ml/Transformer.v : AttentionDist -/
theorem softmaxRows_stochastic {m n : ℕ} (S : Matrix (Fin m) (Fin (n + 1)) ℝ) (i : Fin m) :
    (∀ j, 0 < softmaxRows S i j) ∧ ∑ j, softmaxRows S i j = 1 :=
  ⟨fun j => softmax_pos (S i) j, softmax_sum_one (S i)⟩

/-- **Each output coordinate of attention lies between the least and the greatest value in
  that coordinate**: outputs are convex combinations of the value rows. Absent in Coq.
  ORACLE: ai-ml/Transformer.v : AttentionDist -/
theorem attn_mem_hull {m n d e : ℕ} (Q : Matrix (Fin m) (Fin d) ℝ)
    (K : Matrix (Fin (n + 1)) (Fin d) ℝ) (V : Matrix (Fin (n + 1)) (Fin e) ℝ) (i : Fin m)
    (k : Fin e) {lo hi : ℝ} (hlo : ∀ j, lo ≤ V j k) (hhi : ∀ j, V j k ≤ hi) :
    lo ≤ attn Q K V i k ∧ attn Q K V i k ≤ hi := by
  have h : attn Q K V i k =
      attention (((Real.sqrt d)⁻¹ • (Q * K.transpose)) i) (fun j => V j k) := by
    simp only [attn, Matrix.mul_apply, softmaxRows, attention]
  rw [h]
  exact ⟨attention_ge _ _ hlo, attention_le _ _ hhi⟩

/-- **Attention is invariant under a joint permutation of the key/value pairs** (it is a
  function of the *set* of key-value pairs, not of their order). Absent in Coq.
  ORACLE: ai-ml/Transformer.v : AttentionDist -/
theorem attn_perm_invariant {m n d e : ℕ} (Q : Matrix (Fin m) (Fin d) ℝ)
    (K : Matrix (Fin (n + 1)) (Fin d) ℝ) (V : Matrix (Fin (n + 1)) (Fin e) ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    attn Q (K.submatrix σ id) (V.submatrix σ id) = attn Q K V := by
  ext i k
  simp only [attn, Matrix.mul_apply, softmaxRows, softmax, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.submatrix_apply, id]
  have hden : ∑ j, Real.exp ((Real.sqrt d)⁻¹ • ∑ l, Q i l * K (σ j) l) =
      ∑ j, Real.exp ((Real.sqrt d)⁻¹ • ∑ l, Q i l * K j l) :=
    Equiv.sum_comp σ (fun j => Real.exp ((Real.sqrt d)⁻¹ • ∑ l, Q i l * K j l))
  rw [hden]
  exact Equiv.sum_comp σ (fun j => Real.exp ((Real.sqrt d)⁻¹ • ∑ l, Q i l * K j l) /
    (∑ j, Real.exp ((Real.sqrt d)⁻¹ • ∑ l, Q i l * K j l)) * V j k)

/-- **Attention is equivariant under permuting the queries.** Absent in Coq.
  ORACLE: ai-ml/Transformer.v : AttentionDist -/
theorem attn_query_equivariant {m n d e : ℕ} (Q : Matrix (Fin m) (Fin d) ℝ)
    (K : Matrix (Fin (n + 1)) (Fin d) ℝ) (V : Matrix (Fin (n + 1)) (Fin e) ℝ)
    (τ : Equiv.Perm (Fin m)) :
    attn (Q.submatrix τ id) K V = (attn Q K V).submatrix τ id := by
  ext i k
  simp only [attn, Matrix.mul_apply, softmaxRows, softmax, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.submatrix_apply, id]

end TDLean.AIML.Transformer
