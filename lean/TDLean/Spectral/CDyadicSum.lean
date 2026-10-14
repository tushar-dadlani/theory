/-
  TDLean.Spectral.CDyadicSum

  ORACLE: spectral-theory/CDyadicSum.v

  WHAT IS PROVED. All eleven Rocq results. Lists of complex numbers, `sumlist f l = ∑ f`
  (recursive, `sumlist_eq` identifies it with `(l.map f).sum`), `maxmod l` the largest
  modulus, `Gser K = ∑_{k<K} (k+1) 2^{-k}` with closed form `4 - 2(K+2)/2^K` (`Gser_closed`),
  and the dyadic regrouping `dyadic_sum_bound`: if `Q` (an admissibility predicate on lists)
  is closed under `filter`, if every admissible list of `P`-points of modulus `< r` has length
  `≤ B r`, and `B (2^{k+1}) ≤ a (k+1) 2^k` with `a ≥ 0`, then every admissible list of
  `P`-points of modulus `≥ 1` has `∑ 1/|x|² ≤ 4 a`. The Rocq `Section` variables become
  explicit hypotheses, each result taking exactly the ones its Rocq proof uses.

  MATHLIB IDENTIFICATIONS. `Cmod = ‖·‖` (Cmodulus); `INR (length l)` is `(l.length : ℝ)`;
  `Pow_x_infinity` is `pow_unbounded_of_one_lt`. Extra: `Gser_tendsto` (`Gser → 4`), i.e. the
  bound `4` in `Gser_le4` is the sum of the series and cannot be improved.

  FINDINGS. All results true as stated; none vacuous (all hypotheses hold for, e.g.,
  `Q := List.Nodup`, `P := (· = 1)`, `B := 1`, `a := 1`). `invsq 0 = 0` in both systems
  (`/0 = 0`); since the headline asks `1 ≤ |x|` this never matters.
  The statement is a uniform bound over finite lists — it does not by itself enumerate any
  zero set, as the Rocq comment says.
  Axioms: the standard three.
-/
import TDLean.Spectral.Cmodulus
import Mathlib.Analysis.SpecificLimits.Normed

namespace TDLean.Spectral.CDyadicSum

open Filter Topology

/-! ## A. sums over a list -/

/-- `sumlist f l = f x₁ + … + f xₙ`. -/
def sumlist (f : ℂ → ℝ) : List ℂ → ℝ
  | [] => 0
  | x :: t => f x + sumlist f t

theorem sumlist_eq (f : ℂ → ℝ) (l : List ℂ) : sumlist f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [sumlist, ih]

/-- ORACLE: spectral-theory/CDyadicSum.v : sumlist_split. -/
theorem sumlist_split (f : ℂ → ℝ) (p : ℂ → Bool) (l : List ℂ) :
    sumlist f l = sumlist f (l.filter p) + sumlist f (l.filter fun x => !p x) := by
  induction l with
  | nil => simp [sumlist]
  | cons x t ih =>
    cases hp : p x <;> simp [hp, sumlist, ih] <;> ring

/-- ORACLE: spectral-theory/CDyadicSum.v : sumlist_le_count. -/
theorem sumlist_le_count (f : ℂ → ℝ) (l : List ℂ) (b : ℝ) (h : ∀ x ∈ l, f x ≤ b) :
    sumlist f l ≤ (l.length : ℝ) * b := by
  induction l with
  | nil => simp [sumlist]
  | cons x t ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    simp only [sumlist, List.length_cons, Nat.cast_succ]; linarith

/-- The largest modulus in a list (`0` for the empty list). -/
noncomputable def maxmod : List ℂ → ℝ
  | [] => 0
  | x :: t => max ‖x‖ (maxmod t)

/-- ORACLE: spectral-theory/CDyadicSum.v : maxmod_ub. -/
theorem maxmod_ub (l : List ℂ) (x : ℂ) (hx : x ∈ l) : ‖x‖ ≤ maxmod l := by
  induction l with
  | nil => simp at hx
  | cons y t ih =>
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-! ## B. the model series `∑_{k<K} (k+1) 2^{-k}` -/

/-- `Gser K = ∑_{k<K} (k+1)/2^k`. -/
noncomputable def Gser : ℕ → ℝ
  | 0 => 0
  | k + 1 => Gser k + ((k + 1 : ℕ) : ℝ) * (2 ^ k)⁻¹

/-- ORACLE: spectral-theory/CDyadicSum.v : pow2_pos. -/
theorem pow2_pos (k : ℕ) : (0 : ℝ) < 2 ^ k := by positivity

/-- ORACLE: spectral-theory/CDyadicSum.v : Gser_closed. -/
theorem Gser_closed (K : ℕ) : Gser K = 4 - 2 * ((K : ℝ) + 2) / 2 ^ K := by
  induction K with
  | zero => simp [Gser]; norm_num
  | succ K ih =>
    rw [Gser, ih, pow_succ]
    have := pow2_pos K
    push_cast; field_simp; ring

/-- ORACLE: spectral-theory/CDyadicSum.v : Gser_le4. -/
theorem Gser_le4 (K : ℕ) : Gser K ≤ 4 := by
  rw [Gser_closed]
  have : 0 ≤ 2 * ((K : ℝ) + 2) / 2 ^ K := by positivity
  linarith

/-- Not in Rocq: `Gser K → 4`, so the constant `4` of `Gser_le4` is sharp. -/
theorem Gser_tendsto : Tendsto Gser atTop (𝓝 4) := by
  have h1 : Tendsto (fun K : ℕ => (K : ℝ) ^ 1 / 2 ^ K) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
  have h2 : Tendsto (fun K : ℕ => (1 : ℝ) / 2 ^ K) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have h3 := (h1.const_mul 2).add (h2.const_mul 4)
  have h4 := (tendsto_const_nhds (x := (4 : ℝ))).sub h3
  simp only [mul_zero, add_zero, sub_zero] at h4
  refine h4.congr fun K => ?_
  rw [Gser_closed]; simp only [pow_one]; ring

/-! ## C. the dyadic regrouping -/

/-- `1 / |x|²`. -/
noncomputable def invsq (x : ℂ) : ℝ := (‖x‖ ^ 2)⁻¹

/-- `Dsum B K = ∑_{k<K} B(2^{k+1}) / 4^k`. -/
noncomputable def Dsum (B : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => Dsum B k + B (2 ^ (k + 1)) * (4 ^ k)⁻¹

/-- ORACLE: spectral-theory/CDyadicSum.v : pow4_pos. -/
theorem pow4_pos (k : ℕ) : (0 : ℝ) < 4 ^ k := by positivity

/-- ORACLE: spectral-theory/CDyadicSum.v : four_pow. -/
theorem four_pow (k : ℕ) : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]; norm_num

/-- ORACLE: spectral-theory/CDyadicSum.v : dyadic_bounded.
Every admissible list of `P`-points in the annulus `1 ≤ |x| < 2^K` has `∑ 1/|x|² ≤ Dsum B K`. -/
theorem dyadic_bounded (P : ℂ → Prop) (B : ℝ → ℝ) (Q : List ℂ → Prop)
    (Qfilter : ∀ (p : ℂ → Bool) s, Q s → Q (s.filter p))
    (Hcount : ∀ (r : ℝ) (s : List ℂ), 0 < r → Q s → (∀ x ∈ s, P x) →
      (∀ x ∈ s, ‖x‖ < r) → (s.length : ℝ) ≤ B r) :
    ∀ (K : ℕ) (s : List ℂ), Q s → (∀ x ∈ s, P x) → (∀ x ∈ s, 1 ≤ ‖x‖ ∧ ‖x‖ < 2 ^ K) →
      sumlist invsq s ≤ Dsum B K := by
  intro K
  induction K with
  | zero =>
    intro s _ _ hr
    cases s with
    | nil => simp [sumlist, Dsum]
    | cons x t =>
      have := hr x (by simp); simp at this; linarith
  | succ K ih =>
    intro s hQ hP hr
    set p : ℂ → Bool := fun x => decide (‖x‖ < 2 ^ K)
    rw [sumlist_split invsq p s]
    have h1 : sumlist invsq (s.filter p) ≤ Dsum B K := by
      refine ih _ (Qfilter _ _ hQ) (fun x hx => hP x (List.mem_filter.1 hx).1) fun x hx => ?_
      obtain ⟨hxs, hpx⟩ := List.mem_filter.1 hx
      exact ⟨(hr x hxs).1, by simpa [p] using hpx⟩
    set t := s.filter fun x => !p x
    have hmem : ∀ x ∈ t, x ∈ s ∧ 2 ^ K ≤ ‖x‖ := by
      intro x hx
      obtain ⟨hxs, hpx⟩ := List.mem_filter.1 hx
      exact ⟨hxs, by simpa [p] using hpx⟩
    have hterm : ∀ x ∈ t, invsq x ≤ (4 ^ K)⁻¹ := by
      intro x hx
      have hge := (hmem x hx).2
      unfold invsq
      apply inv_anti₀ (pow4_pos K)
      rw [four_pow, sq]
      exact mul_le_mul hge hge (pow2_pos K).le ((pow2_pos K).le.trans hge)
    have hlen : (t.length : ℝ) ≤ B (2 ^ (K + 1)) :=
      Hcount _ t (pow2_pos _) (Qfilter _ _ hQ) (fun x hx => hP x (hmem x hx).1)
        fun x hx => (hr x (hmem x hx).1).2
    have h2 : sumlist invsq t ≤ B (2 ^ (K + 1)) * (4 ^ K)⁻¹ :=
      (sumlist_le_count _ _ _ hterm).trans
        (mul_le_mul_of_nonneg_right hlen (inv_nonneg.2 (pow4_pos K).le))
    rw [Dsum]; linarith

/-- ORACLE: spectral-theory/CDyadicSum.v : Dsum_le_aG. -/
theorem Dsum_le_aG (B : ℝ → ℝ) (a : ℝ)
    (Hgrow : ∀ k : ℕ, B (2 ^ (k + 1)) ≤ a * ((k + 1 : ℕ) : ℝ) * 2 ^ k) :
    ∀ K : ℕ, Dsum B K ≤ a * Gser K := by
  intro K
  induction K with
  | zero => simp [Dsum, Gser]
  | succ K ih =>
    rw [Dsum, Gser]
    have h4 := pow4_pos K
    have h2 := pow2_pos K
    have hstep : B (2 ^ (K + 1)) * (4 ^ K)⁻¹ ≤ a * (((K + 1 : ℕ) : ℝ) * (2 ^ K)⁻¹) := by
      calc B (2 ^ (K + 1)) * (4 ^ K)⁻¹ ≤ a * ((K + 1 : ℕ) : ℝ) * 2 ^ K * (4 ^ K)⁻¹ :=
            mul_le_mul_of_nonneg_right (Hgrow K) (inv_nonneg.2 h4.le)
        _ = a * (((K + 1 : ℕ) : ℝ) * (2 ^ K)⁻¹) := by
            rw [four_pow]; field_simp
    linarith

/-- ORACLE: spectral-theory/CDyadicSum.v : dyadic_sum_bound.
Counting bound `#{admissible P-points of modulus < r} ≤ B r` with `B (2^{k+1}) ≤ a(k+1)2^k`
gives `∑ 1/|x|² ≤ 4a` over every admissible list of `P`-points with `|x| ≥ 1`. -/
theorem dyadic_sum_bound (P : ℂ → Prop) (B : ℝ → ℝ) (Q : List ℂ → Prop)
    (Qfilter : ∀ (p : ℂ → Bool) s, Q s → Q (s.filter p))
    (Hcount : ∀ (r : ℝ) (s : List ℂ), 0 < r → Q s → (∀ x ∈ s, P x) →
      (∀ x ∈ s, ‖x‖ < r) → (s.length : ℝ) ≤ B r)
    (a : ℝ) (Ha : 0 ≤ a)
    (Hgrow : ∀ k : ℕ, B (2 ^ (k + 1)) ≤ a * ((k + 1 : ℕ) : ℝ) * 2 ^ k)
    (s : List ℂ) (hQ : Q s) (hP : ∀ x ∈ s, P x) (hlow : ∀ x ∈ s, 1 ≤ ‖x‖) :
    sumlist invsq s ≤ 4 * a := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (maxmod s + 1) (by norm_num : (1 : ℝ) < 2)
  have hr : ∀ x ∈ s, 1 ≤ ‖x‖ ∧ ‖x‖ < 2 ^ N := fun x hx =>
    ⟨hlow x hx, by linarith [maxmod_ub s x hx]⟩
  calc sumlist invsq s ≤ Dsum B N := dyadic_bounded P B Q Qfilter Hcount N s hQ hP hr
    _ ≤ a * Gser N := Dsum_le_aG B a Hgrow N
    _ ≤ a * 4 := mul_le_mul_of_nonneg_left (Gser_le4 N) Ha
    _ = 4 * a := mul_comm _ _

end TDLean.Spectral.CDyadicSum
