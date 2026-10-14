/-
  TDLean.Spectral.CDyadicSum2

  ORACLE: spectral-theory/CDyadicSum2.v

  WHAT IS PROVED. Under the same counting hypotheses as `CDyadicSum.dyadic_sum_bound` (an
  admissibility predicate `Q` on lists closed under `filter`; every admissible list of
  `P`-points of modulus `< r` has length `≤ B r`; `B (2^{k+1}) ≤ a (k+1) 2^k`):
  * `dyadic_sum_inv1`: every admissible list of `P`-points with `1 ≤ |x| < 2^K` has
    `∑ 1/|x| ≤ a · Aser K = a · K(K+1)/2` (`Aser_closed`);
  * `dyadic_tail_range`: with `2^K ≤ |x| < 2^N`, `K ≤ N`: `∑ 1/|x|² ≤ a (Gser N - Gser K)`;
  * `dyadic_sum_tail`: the same lists have `∑ 1/|x|² ≤ a · 2(K+2)/2^K` (needs `a ≥ 0`).
  The Rocq `Section` variables are explicit hypotheses; each result takes the ones its Rocq
  proof uses (`dyadic_sum_inv1` and `dyadic_tail_range` do not use `0 ≤ a`).

  MATHLIB IDENTIFICATIONS. `Cmod = ‖·‖`, `invmod x = ‖x‖⁻¹` (Rocq `/ 0 = 0` agrees),
  `Aser K = ∑_{k<K} (k+1)` (`Aser_eq_sum`, Gauss summation); `sumlist`, `Gser`, `invsq` are reused from `CDyadicSum`.

  FINDINGS. All results true as stated; none vacuous (the hypotheses hold for `Q := Nodup`,
  `P := (· = 1)`, `B := 1`, `a := 1`). The tail bound does not depend on `N`, as the Rocq
  comment says: it is `a (4 - Gser K)` relaxed via `Gser N ≤ 4`. No `Admitted`.
  Axioms: the standard three.
-/
import TDLean.Spectral.CDyadicSum

namespace TDLean.Spectral.CDyadicSum2

open TDLean.Spectral.CDyadicSum

/-- ORACLE: spectral-theory/CDyadicSum2.v : invmod. `1 / |x|`. -/
noncomputable def invmod (x : ℂ) : ℝ := ‖x‖⁻¹

/-- ORACLE: spectral-theory/CDyadicSum2.v : Aser. `∑_{k<K} (k+1)`. -/
def Aser : ℕ → ℝ
  | 0 => 0
  | k + 1 => Aser k + ((k + 1 : ℕ) : ℝ)

/-- ORACLE: spectral-theory/CDyadicSum2.v : Aser_closed. -/
theorem Aser_closed (K : ℕ) : Aser K = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
  induction K with
  | zero => simp [Aser]
  | succ K ih => rw [Aser, ih]; push_cast; ring

/-- `Aser` as a `Finset` sum. -/
theorem Aser_eq_sum (K : ℕ) : Aser K = ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) := by
  induction K with
  | zero => simp [Aser]
  | succ K ih => rw [Aser, ih, Finset.sum_range_succ]

section Dyadic2

variable (P : ℂ → Prop) (B : ℝ → ℝ) (Q : List ℂ → Prop)

/-- ORACLE: spectral-theory/CDyadicSum2.v : dyadic_sum_inv1.
`∑ 1/|x| ≤ a K(K+1)/2` over admissible `P`-lists in `1 ≤ |x| < 2^K`. -/
theorem dyadic_sum_inv1
    (Qfilter : ∀ (p : ℂ → Bool) s, Q s → Q (s.filter p))
    (Hcount : ∀ (r : ℝ) (s : List ℂ), 0 < r → Q s → (∀ x ∈ s, P x) →
      (∀ x ∈ s, ‖x‖ < r) → (s.length : ℝ) ≤ B r)
    (a : ℝ) (Hgrow : ∀ k : ℕ, B (2 ^ (k + 1)) ≤ a * ((k + 1 : ℕ) : ℝ) * 2 ^ k) :
    ∀ (K : ℕ) (s : List ℂ), Q s → (∀ x ∈ s, P x) → (∀ x ∈ s, 1 ≤ ‖x‖ ∧ ‖x‖ < 2 ^ K) →
      sumlist invmod s ≤ a * Aser K := by
  intro K
  induction K with
  | zero =>
    intro s _ _ hr
    cases s with
    | nil => simp [sumlist, Aser]
    | cons x t =>
      have := hr x (by simp); simp at this; linarith
  | succ K ih =>
    intro s hQ hP hr
    set p : ℂ → Bool := fun x => decide (‖x‖ < 2 ^ K)
    rw [sumlist_split invmod p s]
    have h1 : sumlist invmod (s.filter p) ≤ a * Aser K := by
      refine ih _ (Qfilter _ _ hQ) (fun x hx => hP x (List.mem_filter.1 hx).1) fun x hx => ?_
      obtain ⟨hxs, hpx⟩ := List.mem_filter.1 hx
      exact ⟨(hr x hxs).1, by simpa [p] using hpx⟩
    set t := s.filter fun x => !p x
    have hmem : ∀ x ∈ t, x ∈ s ∧ 2 ^ K ≤ ‖x‖ := by
      intro x hx
      obtain ⟨hxs, hpx⟩ := List.mem_filter.1 hx
      exact ⟨hxs, by simpa [p] using hpx⟩
    have h2p := pow2_pos K
    have hterm : ∀ x ∈ t, invmod x ≤ (2 ^ K)⁻¹ := fun x hx =>
      inv_anti₀ h2p (hmem x hx).2
    have hlen : (t.length : ℝ) ≤ B (2 ^ (K + 1)) :=
      Hcount _ t (pow2_pos _) (Qfilter _ _ hQ) (fun x hx => hP x (hmem x hx).1)
        fun x hx => (hr x (hmem x hx).1).2
    have h2 : sumlist invmod t ≤ a * ((K + 1 : ℕ) : ℝ) := by
      calc sumlist invmod t ≤ (t.length : ℝ) * (2 ^ K)⁻¹ := sumlist_le_count _ _ _ hterm
        _ ≤ B (2 ^ (K + 1)) * (2 ^ K)⁻¹ :=
            mul_le_mul_of_nonneg_right hlen (inv_nonneg.2 h2p.le)
        _ ≤ a * ((K + 1 : ℕ) : ℝ) * 2 ^ K * (2 ^ K)⁻¹ :=
            mul_le_mul_of_nonneg_right (Hgrow K) (inv_nonneg.2 h2p.le)
        _ = a * ((K + 1 : ℕ) : ℝ) := by field_simp
    rw [Aser]; linarith

/-- ORACLE: spectral-theory/CDyadicSum2.v : dyadic_tail_range. -/
theorem dyadic_tail_range
    (Qfilter : ∀ (p : ℂ → Bool) s, Q s → Q (s.filter p))
    (Hcount : ∀ (r : ℝ) (s : List ℂ), 0 < r → Q s → (∀ x ∈ s, P x) →
      (∀ x ∈ s, ‖x‖ < r) → (s.length : ℝ) ≤ B r)
    (a : ℝ) (Hgrow : ∀ k : ℕ, B (2 ^ (k + 1)) ≤ a * ((k + 1 : ℕ) : ℝ) * 2 ^ k) :
    ∀ (K N : ℕ), K ≤ N → ∀ s : List ℂ, Q s → (∀ x ∈ s, P x) →
      (∀ x ∈ s, 2 ^ K ≤ ‖x‖ ∧ ‖x‖ < 2 ^ N) →
      sumlist invsq s ≤ a * (Gser N - Gser K) := by
  intro K N
  induction N generalizing K with
  | zero =>
    intro hKN s _ _ hr
    obtain rfl : K = 0 := by omega
    cases s with
    | nil => simp [sumlist]
    | cons x t => have := hr x (by simp); linarith [this.1, this.2]
  | succ N ih =>
    intro hKN s hQ hP hr
    by_cases hK : K = N + 1
    · subst hK
      cases s with
      | nil => simp [sumlist]
      | cons x t => have := hr x (by simp); linarith [this.1, this.2]
    have hKN' : K ≤ N := by omega
    set p : ℂ → Bool := fun x => decide (‖x‖ < 2 ^ N)
    rw [sumlist_split invsq p s]
    have h1 : sumlist invsq (s.filter p) ≤ a * (Gser N - Gser K) := by
      refine ih K hKN' _ (Qfilter _ _ hQ) (fun x hx => hP x (List.mem_filter.1 hx).1)
        fun x hx => ?_
      obtain ⟨hxs, hpx⟩ := List.mem_filter.1 hx
      exact ⟨(hr x hxs).1, by simpa [p] using hpx⟩
    set t := s.filter fun x => !p x
    have hmem : ∀ x ∈ t, x ∈ s ∧ 2 ^ N ≤ ‖x‖ := by
      intro x hx
      obtain ⟨hxs, hpx⟩ := List.mem_filter.1 hx
      exact ⟨hxs, by simpa [p] using hpx⟩
    have h2p := pow2_pos N
    have h4p := pow4_pos N
    have hterm : ∀ x ∈ t, invsq x ≤ (4 ^ N)⁻¹ := by
      intro x hx
      have hge := (hmem x hx).2
      unfold invsq
      apply inv_anti₀ h4p
      rw [four_pow, sq]
      exact mul_le_mul hge hge h2p.le (h2p.le.trans hge)
    have hlen : (t.length : ℝ) ≤ B (2 ^ (N + 1)) :=
      Hcount _ t (pow2_pos _) (Qfilter _ _ hQ) (fun x hx => hP x (hmem x hx).1)
        fun x hx => (hr x (hmem x hx).1).2
    have h2 : sumlist invsq t ≤ a * (((N + 1 : ℕ) : ℝ) * (2 ^ N)⁻¹) := by
      calc sumlist invsq t ≤ (t.length : ℝ) * (4 ^ N)⁻¹ := sumlist_le_count _ _ _ hterm
        _ ≤ B (2 ^ (N + 1)) * (4 ^ N)⁻¹ :=
            mul_le_mul_of_nonneg_right hlen (inv_nonneg.2 h4p.le)
        _ ≤ a * ((N + 1 : ℕ) : ℝ) * 2 ^ N * (4 ^ N)⁻¹ :=
            mul_le_mul_of_nonneg_right (Hgrow N) (inv_nonneg.2 h4p.le)
        _ = a * (((N + 1 : ℕ) : ℝ) * (2 ^ N)⁻¹) := by rw [four_pow]; field_simp
    have hG : Gser (N + 1) = Gser N + ((N + 1 : ℕ) : ℝ) * (2 ^ N)⁻¹ := by
      rw [Gser]
    rw [hG]; linarith

/-- ORACLE: spectral-theory/CDyadicSum2.v : dyadic_sum_tail.
`∑ 1/|x|² ≤ a · 2(K+2)/2^K` over admissible `P`-lists in `2^K ≤ |x| < 2^N`, uniformly in `N`. -/
theorem dyadic_sum_tail
    (Qfilter : ∀ (p : ℂ → Bool) s, Q s → Q (s.filter p))
    (Hcount : ∀ (r : ℝ) (s : List ℂ), 0 < r → Q s → (∀ x ∈ s, P x) →
      (∀ x ∈ s, ‖x‖ < r) → (s.length : ℝ) ≤ B r)
    (a : ℝ) (Ha : 0 ≤ a)
    (Hgrow : ∀ k : ℕ, B (2 ^ (k + 1)) ≤ a * ((k + 1 : ℕ) : ℝ) * 2 ^ k)
    (K N : ℕ) (hKN : K ≤ N) (s : List ℂ) (hQ : Q s) (hP : ∀ x ∈ s, P x)
    (hr : ∀ x ∈ s, 2 ^ K ≤ ‖x‖ ∧ ‖x‖ < 2 ^ N) :
    sumlist invsq s ≤ a * (2 * ((K : ℝ) + 2) / 2 ^ K) := by
  refine (dyadic_tail_range P B Q Qfilter Hcount a Hgrow K N hKN s hQ hP hr).trans ?_
  apply mul_le_mul_of_nonneg_left _ Ha
  have h4 := Gser_le4 N
  rw [Gser_closed K]; linarith

end Dyadic2

end TDLean.Spectral.CDyadicSum2
