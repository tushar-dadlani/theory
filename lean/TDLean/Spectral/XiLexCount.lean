/-
  TDLean.Spectral.XiLexCount

  ORACLE: spectral-theory/XiLexCount.v

  WHAT THE ROCQ FILE PROVES. The `XiCountData` construction with "modulus below `r`" replaced
  by "lexicographically below `(r, t)`" in `(‖z‖, Im z)`:
  * `lexlt r t w := ‖w‖ < r ∨ (‖w‖ = r ∧ Im w < t)`, `lexlt_mod`;
  * `PeelLex`, `PeelLex_0`, `PeelLex_down`, `PeelLex_down_le`, `Lpred`, `Lpred_dec`, `Lpred_ex`,
    `Nlex` (here `Nat.find`), `Nlex_not_succ`, `Nlex_min`, `Nlex_spec`, `Nlex_max`;
  * `Nlex_mono_t`, `Ncount_le_Nlex`, `Nlex_jump` (a jump in `t` pins a zero on `‖z‖ = r` with
    `t1 ≤ Im z < t2`);
  * `gapf` (the gap of a coordinate function over a finite list), `gapf_pos`, `gapf_le`,
    `gapf_forces_eq`; `lex_jump_attained` (at a jump in `t` a zero sits at `(r, t)` exactly);
  * `zero_determined`: two zeros of `ξ` with equal modulus and equal imaginary part are equal
    (`0 < Re z` on zeros, `RiemannHypothesisXi.XiC_zeros_in_open_strip`).
  All 21 results and the definitions are ported with their names.

  FINDINGS. All true as stated, none vacuous. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiCountData
import TDLean.Spectral.RiemannHypothesisXi

namespace TDLean.Spectral.XiLexCount

open Classical
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroDensity (XiPeel Bxi xi_count_peel XiPeel_zero)
open TDLean.Spectral.XiCountData (XiPeel_nil XiPeel_tail Ncount Ncount_spec peel_len_lt)
open TDLean.Spectral.XiPeelEntire (xi_XiPeel)

/-! ## A. The lexicographic region and its peel lengths -/

/-- ORACLE (definition): spectral-theory/XiLexCount.v : lexlt. -/
def lexlt (r t : ℝ) (w : ℂ) : Prop := ‖w‖ < r ∨ (‖w‖ = r ∧ w.im < t)

/-- ORACLE: spectral-theory/XiLexCount.v : lexlt_mod. -/
theorem lexlt_mod (r t : ℝ) (w : ℂ) (h : lexlt r t w) : ‖w‖ ≤ r := by
  rcases h with h | ⟨h, -⟩ <;> [exact h.le; exact h.le]

/-- ORACLE (definition): spectral-theory/XiLexCount.v : PeelLex. -/
def PeelLex (r t : ℝ) (n : ℕ) : Prop :=
  ∃ l : List ℂ, XiPeel l ∧ (∀ w ∈ l, lexlt r t w) ∧ l.length = n

/-- ORACLE: spectral-theory/XiLexCount.v : PeelLex_0. -/
theorem PeelLex_0 (r t : ℝ) : PeelLex r t 0 := ⟨[], XiPeel_nil, by simp, rfl⟩

/-- ORACLE: spectral-theory/XiLexCount.v : PeelLex_down. -/
theorem PeelLex_down (r t : ℝ) (n : ℕ) (h : PeelLex r t (n + 1)) : PeelLex r t n := by
  obtain ⟨l, hp, hsm, hlen⟩ := h
  match l, hp, hsm, hlen with
  | a :: l', hp, hsm, hlen =>
    exact ⟨l', XiPeel_tail a l' hp, fun w hw => hsm w (List.mem_cons_of_mem a hw),
      by simpa using hlen⟩

/-- ORACLE: spectral-theory/XiLexCount.v : PeelLex_down_le. -/
theorem PeelLex_down_le (r t : ℝ) (m n : ℕ) (hmn : m ≤ n) (h : PeelLex r t n) :
    PeelLex r t m := by
  induction n with
  | zero => rwa [Nat.le_zero.1 hmn]
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with h' | h'
    · exact ih (by omega) (PeelLex_down r t n h)
    · rwa [le_antisymm hmn h']

/-! ## B. The lexicographic count, as data -/

/-- ORACLE (definition): spectral-theory/XiLexCount.v : Lpred. -/
def Lpred (r t : ℝ) (n : ℕ) : Prop := ¬ PeelLex r t (n + 1)

/-- ORACLE (definition): spectral-theory/XiLexCount.v : Lpred_dec. `Classical.dec`. -/
noncomputable def Lpred_dec (r t : ℝ) (n : ℕ) : Decidable (Lpred r t n) := Classical.dec _

/-- ORACLE: spectral-theory/XiLexCount.v : Lpred_ex. -/
theorem Lpred_ex (r t : ℝ) : ∃ n, Lpred r t n := by
  rcases lt_or_ge r 0 with hr | hr
  · refine ⟨0, fun ⟨l, _, hsm, hlen⟩ => ?_⟩
    match l, hsm, hlen with
    | w :: _, hsm, _ =>
      have := lexlt_mod r t w (hsm w (List.mem_cons_self ..))
      linarith [norm_nonneg w]
  · refine ⟨⌈Bxi (r + 1)⌉₊, fun ⟨l, hp, hsm, hlen⟩ => ?_⟩
    have := peel_len_lt (r + 1) (by linarith) l hp fun x hx => by
      linarith [lexlt_mod r t x (hsm x hx)]
    omega

/-- ORACLE (definition): spectral-theory/XiLexCount.v : Nlex.
The number of zeros (with multiplicity) lexicographically below `(r, t)`. -/
noncomputable def Nlex (r t : ℝ) : ℕ := Nat.find (Lpred_ex r t)

/-- ORACLE: spectral-theory/XiLexCount.v : Nlex_not_succ. -/
theorem Nlex_not_succ (r t : ℝ) : ¬ PeelLex r t (Nlex r t + 1) := Nat.find_spec (Lpred_ex r t)

/-- ORACLE: spectral-theory/XiLexCount.v : Nlex_min. -/
theorem Nlex_min (r t : ℝ) (k : ℕ) (hk : ¬ PeelLex r t (k + 1)) : Nlex r t ≤ k :=
  Nat.find_min' (Lpred_ex r t) hk

/-- ORACLE: spectral-theory/XiLexCount.v : Nlex_spec. -/
theorem Nlex_spec (r t : ℝ) : PeelLex r t (Nlex r t) := by
  rcases h : Nlex r t with _ | n
  · exact PeelLex_0 r t
  · have hlt : n < Nlex r t := by omega
    exact not_not.1 (Nat.find_min (Lpred_ex r t) hlt)

/-- ORACLE: spectral-theory/XiLexCount.v : Nlex_max. -/
theorem Nlex_max (r t : ℝ) (n : ℕ) (hn : PeelLex r t n) : n ≤ Nlex r t := by
  by_contra h
  exact Nlex_not_succ r t (PeelLex_down_le r t _ n (by omega) hn)

/-! ## C. Monotone in `t`, and above the open-disc count -/

/-- ORACLE: spectral-theory/XiLexCount.v : Nlex_mono_t. -/
theorem Nlex_mono_t (r t1 t2 : ℝ) (h12 : t1 ≤ t2) : Nlex r t1 ≤ Nlex r t2 := by
  obtain ⟨l, hp, hsm, hlen⟩ := Nlex_spec r t1
  refine Nlex_max r t2 _ ⟨l, hp, fun w hw => ?_, hlen⟩
  rcases hsm w hw with h | ⟨hm, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨hm, hi.trans_le h12⟩

/-- ORACLE: spectral-theory/XiLexCount.v : Ncount_le_Nlex. -/
theorem Ncount_le_Nlex (r t : ℝ) : Ncount r ≤ Nlex r t := by
  obtain ⟨l, hp, hsm, hlen⟩ := Ncount_spec r
  exact Nlex_max r t _ ⟨l, hp, fun w hw => Or.inl (hsm w hw), hlen⟩

/-! ## D. Where the lexicographic count jumps, there is a zero -/

/-- ORACLE: spectral-theory/XiLexCount.v : Nlex_jump. -/
theorem Nlex_jump (r t1 t2 : ℝ) (_h12 : t1 ≤ t2) (hlt : Nlex r t1 < Nlex r t2) :
    ∃ z, XiC z = 0 ∧ ‖z‖ = r ∧ t1 ≤ z.im ∧ z.im < t2 := by
  obtain ⟨l2, hp2, hsm2, hlen2⟩ := Nlex_spec r t2
  by_cases hall : ∀ w ∈ l2, lexlt r t1 w
  · have := Nlex_max r t1 _ ⟨l2, hp2, hall, hlen2⟩
    omega
  · push_neg at hall
    obtain ⟨w, hw, hn⟩ := hall
    have hnm : ¬ ‖w‖ < r := fun h => hn (Or.inl h)
    rcases hsm2 w hw with hc | ⟨hm, hi2⟩
    · exact absurd hc hnm
    · have hi1 : t1 ≤ w.im := le_of_not_gt fun h => hn (Or.inr ⟨hm, h⟩)
      exact ⟨w, XiPeel_zero l2 hp2 w hw, hm, hi1, hi2⟩

/-! ## E. The gap of a coordinate function over a finite list -/

/-- ORACLE (definition): spectral-theory/XiLexCount.v : gapf. -/
noncomputable def gapf (f : ℂ → ℝ) : List ℂ → ℝ → ℝ
  | [], _ => 1
  | w :: l', t => if f w = t then gapf f l' t else min |f w - t| (gapf f l' t)

/-- ORACLE: spectral-theory/XiLexCount.v : gapf_pos. -/
theorem gapf_pos (f : ℂ → ℝ) (l : List ℂ) (t : ℝ) : 0 < gapf f l t := by
  induction l with
  | nil => simp [gapf]
  | cons w l ih =>
    simp only [gapf]
    split_ifs with h
    · exact ih
    · exact lt_min (abs_pos.2 (sub_ne_zero.2 h)) ih

/-- ORACLE: spectral-theory/XiLexCount.v : gapf_le. -/
theorem gapf_le (f : ℂ → ℝ) (l : List ℂ) (t : ℝ) (w : ℂ) (hin : w ∈ l) (hne : f w ≠ t) :
    gapf f l t ≤ |f w - t| := by
  induction l with
  | nil => simp at hin
  | cons a l ih =>
    simp only [gapf]
    rcases List.mem_cons.1 hin with rfl | hin
    · rw [if_neg hne]; exact min_le_left _ _
    · split_ifs
      · exact ih hin
      · exact (min_le_right _ _).trans (ih hin)

/-- ORACLE: spectral-theory/XiLexCount.v : gapf_forces_eq. -/
theorem gapf_forces_eq (f : ℂ → ℝ) (l : List ℂ) (t : ℝ) (w : ℂ) (hin : w ∈ l)
    (hlt : |f w - t| < gapf f l t) : f w = t := by
  by_contra hne
  exact absurd (gapf_le f l t w hin hne) (not_le.2 hlt)

/-! ## F. Attainment in the second coordinate -/

/-- ORACLE: spectral-theory/XiLexCount.v : lex_jump_attained. -/
theorem lex_jump_attained (r t : ℝ) (hr : 0 < r)
    (hbelow : ∀ s, s < t → Nlex r s ≤ Nlex r t)
    (habove : ∀ s, t < s → Nlex r t < Nlex r s) :
    ∃ z, XiC z = 0 ∧ ‖z‖ = r ∧ z.im = t := by
  obtain ⟨l, -, -, -, hcomp⟩ := xi_XiPeel (r + 1) (by linarith)
  set d := min (gapf Complex.im l t) 1
  have hd : 0 < d := lt_min (gapf_pos _ l t) one_pos
  have hdg : d ≤ gapf Complex.im l t := min_le_left _ _
  have hjump : Nlex r (t - d / 2) < Nlex r (t + d / 2) :=
    (hbelow _ (by linarith)).trans_lt (habove _ (by linarith))
  obtain ⟨z, hz, hm, hlo, hhi⟩ := Nlex_jump r _ _ (by linarith) hjump
  refine ⟨z, hz, hm, gapf_forces_eq Complex.im l t z (hcomp z (by linarith) hz) ?_⟩
  rw [abs_lt]; constructor <;> linarith

/-! ## G. Why two coordinates suffice -/

/-- ORACLE: spectral-theory/XiLexCount.v : zero_determined. -/
theorem zero_determined (z1 z2 : ℂ) (hz1 : XiC z1 = 0) (hz2 : XiC z2 = 0) (hm : ‖z1‖ = ‖z2‖)
    (hi : z1.im = z2.im) : z1 = z2 := by
  have hr1 := (RiemannHypothesisXi.XiC_zeros_in_open_strip hz1).1
  have hr2 := (RiemannHypothesisXi.XiC_zeros_in_open_strip hz2).1
  have hsq : z1.re ^ 2 + z1.im ^ 2 = z2.re ^ 2 + z2.im ^ 2 := by
    have := congrArg (· ^ 2) hm
    simp only [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith [this]
  rw [hi] at hsq
  have hre : z1.re = z2.re := (pow_left_inj₀ hr1.le hr2.le two_ne_zero).1 (by linarith)
  exact Complex.ext hre hi

end TDLean.Spectral.XiLexCount
