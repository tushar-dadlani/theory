/-
  TDLean.Spectral.CGoodRadius

  ORACLE: spectral-theory/CGoodRadius.v

  WHAT IS PROVED. All six Rocq results. Two list facts (`filter_all`; `filter_drop_one`:
  if at most one element of a duplicate-free list fails `p`, filtering by `p` removes at most
  one), the pigeonhole `avoid_candidates` (among more `h`-separated candidates than points,
  one is at distance `≥ h/2` from every point), the separation of an arithmetic progression
  (`INR_gap`, `arith_sep`), and the headline `good_radius_list`: for `r > 0` and any finite
  list `l` of complex numbers there is `rr ∈ [2r, 4r]` with `|w - ρ| ≥ r/(#l + 1)` for every
  `ρ ∈ l` and every `w` with `|w| = rr`.

  MATHLIB IDENTIFICATIONS. `Cmod = ‖·‖`; `filter_all` is `List.filter_eq_self`; the reverse
  triangle inequality used is `abs_norm_sub_norm_le` (CSeries.Cmod_diff_le); `seq 0 (S N)` is
  `List.range (N + 1)` with `List.nodup_range`.

  FINDINGS. None: all true as stated and none vacuous. Duplicates in `l` are allowed (the
  bound only gets weaker with `#l`). `avoid_candidates` does not use its hypothesis `0 < h`
  (kept for fidelity). Axioms: the standard three.
-/
import TDLean.Spectral.CSeries

namespace TDLean.Spectral.CGoodRadius

/-! ## A. two list lemmas -/

/-- ORACLE: spectral-theory/CGoodRadius.v : filter_all. -/
theorem filter_all {A : Type*} (p : A → Bool) (l : List A) (h : ∀ x ∈ l, p x = true) :
    l.filter p = l :=
  List.filter_eq_self.2 h

/-- ORACLE: spectral-theory/CGoodRadius.v : filter_drop_one. -/
theorem filter_drop_one {A : Type*} (p : A → Bool) (cs : List A) (hnd : cs.Nodup)
    (huniq : ∀ c1 c2, c1 ∈ cs → c2 ∈ cs → p c1 = false → p c2 = false → c1 = c2) :
    cs.length ≤ (cs.filter p).length + 1 := by
  induction cs with
  | nil => simp
  | cons c t ih =>
    obtain ⟨hnotin, hndt⟩ := List.nodup_cons.1 hnd
    have huniqt : ∀ a b, a ∈ t → b ∈ t → p a = false → p b = false → a = b :=
      fun a b ha hb => huniq a b (by simp [ha]) (by simp [hb])
    cases hpc : p c
    · have hall : ∀ y ∈ t, p y = true := by
        intro y hy
        by_contra hpy
        have hyc : y = c := huniq y c (by simp [hy]) (by simp) (by simpa using hpy) hpc
        exact hnotin (hyc ▸ hy)
      rw [List.filter_cons_of_neg (by simp [hpc]), filter_all p t hall]
      simp
    · rw [List.filter_cons_of_pos hpc]
      have := ih hndt huniqt
      simp only [List.length_cons]; omega

/-! ## B. the pigeonhole -/

/-- ORACLE: spectral-theory/CGoodRadius.v : avoid_candidates. -/
theorem avoid_candidates (c : ℕ → ℝ) (h : ℝ) (_hh : 0 < h)
    (hsep : ∀ i j, i ≠ j → h ≤ |c i - c j|) (l : List ℝ) :
    ∀ cs : List ℕ, cs.Nodup → l.length < cs.length →
      ∃ j ∈ cs, ∀ x ∈ l, h / 2 ≤ |x - c j| := by
  induction l with
  | nil =>
    intro cs _ hlen
    obtain ⟨j, hj⟩ := List.length_pos_iff_exists_mem.1 (by simpa using hlen)
    exact ⟨j, hj, by simp⟩
  | cons x t ih =>
    intro cs hnd hlen
    set p : ℕ → Bool := fun j => decide (h / 2 ≤ |x - c j|)
    have huniq : ∀ j k, j ∈ cs → k ∈ cs → p j = false → p k = false → j = k := by
      intro j k _ _ hj hk
      simp only [p, decide_eq_false_iff_not, not_le] at hj hk
      by_contra hne
      have hs := hsep j k hne
      have htri : |c j - c k| ≤ |x - c j| + |x - c k| := by
        calc |c j - c k| = |-(x - c j) + (x - c k)| := by ring_nf
          _ ≤ |-(x - c j)| + |x - c k| := abs_add_le _ _
          _ = |x - c j| + |x - c k| := by rw [abs_neg]
      linarith
    have hdrop := filter_drop_one p cs hnd huniq
    simp only [List.length_cons] at hlen
    obtain ⟨j, hjin, hjb⟩ := ih (cs.filter p) (hnd.filter p) (by omega)
    obtain ⟨hjcs, hpj⟩ := List.mem_filter.1 hjin
    refine ⟨j, hjcs, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · simpa [p] using hpj
    · exact hjb y hy

/-! ## C. an arithmetic progression is separated -/

/-- ORACLE: spectral-theory/CGoodRadius.v : INR_gap. -/
theorem INR_gap (i j : ℕ) (hne : i ≠ j) : 1 ≤ |(i : ℝ) - j| := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

/-- ORACLE: spectral-theory/CGoodRadius.v : arith_sep. -/
theorem arith_sep (a h : ℝ) (hh : 0 < h) (i j : ℕ) (hne : i ≠ j) :
    h ≤ |(a + i * h) - (a + j * h)| := by
  have e : (a + i * h) - (a + j * h) = ((i : ℝ) - j) * h := by ring
  rw [e, abs_mul, abs_of_pos hh]
  nlinarith [INR_gap i j hne]

/-! ## D. the good radius -/

/-- ORACLE: spectral-theory/CGoodRadius.v : good_radius_list.
For `r > 0` and a finite list `l ⊂ ℂ`, some circle `|w| = rr` with `2r ≤ rr ≤ 4r` stays at
distance `≥ r / (#l + 1)` from every point of `l`. -/
theorem good_radius_list (r : ℝ) (l : List ℂ) (hr : 0 < r) :
    ∃ rr : ℝ, 2 * r ≤ rr ∧ rr ≤ 4 * r ∧
      ∀ ρ ∈ l, ∀ w : ℂ, ‖w‖ = rr → r / ((l.length : ℝ) + 1) ≤ ‖w - ρ‖ := by
  set N := l.length
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  set h := 2 * r / ((N : ℝ) + 1)
  have hh : 0 < h := by positivity
  obtain ⟨j, hjin, hjb⟩ := avoid_candidates (fun j : ℕ => 2 * r + j * h) h hh
    (arith_sep (2 * r) h hh) (l.map (‖·‖)) (List.range (N + 1)) List.nodup_range
    (by simp [N])
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (List.mem_range.1 hjin)
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hNh : (N : ℝ) * h ≤ 2 * r := by
    have e : (N : ℝ) * h = 2 * r - h := by simp only [h]; field_simp; ring
    linarith
  have hjh : (j : ℝ) * h ≤ 2 * r := (mul_le_mul_of_nonneg_right hjN hh.le).trans hNh
  refine ⟨2 * r + j * h, by nlinarith, by linarith, fun ρ hρ w hw => ?_⟩
  have hdel : r / ((N : ℝ) + 1) = h / 2 := by simp only [h]; field_simp
  have hmod : h / 2 ≤ |‖ρ‖ - (2 * r + j * h)| := hjb _ (List.mem_map_of_mem hρ)
  rw [hdel]
  calc h / 2 ≤ |‖ρ‖ - (2 * r + j * h)| := hmod
    _ = |‖w‖ - ‖ρ‖| := by rw [hw, abs_sub_comm]
    _ ≤ ‖w - ρ‖ := abs_norm_sub_norm_le w ρ

end TDLean.Spectral.CGoodRadius
