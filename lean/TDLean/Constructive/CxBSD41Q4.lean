/-
  TDLean.Constructive.CxBSD41Q4 -- **BSD rank 2, `y² = x³ − 1681x`: the linear bound for the lattice coefficient**,
  choice-free.

  UNCONDITIONAL, finite. **`Cx.c41L_lin`**: `|c41L n| ≤ 6n` — for each `a` at most three `b` lie on the circle
  `a² + b² = n` (`Cx.one41_bd`: a one-sided square condition picks at most one index), and
  `Σ_{1 ≤ a, a² ≤ n} a ≤ n` (`Cx.sqsum41_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Q3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

theorem sq_lt41 {i j : Nat} (h : i < j) : (i + 1) * (i + 1) < (j + 1) * (j + 1) :=
  Nat.mul_lt_mul'' (by omega) (by omega)

/-- **A one-sided square condition picks at most one index.** -/
theorem one41_bd (m : Int) (g : Nat → Int) {B : Nat} (hg : ∀ i, (g i).natAbs ≤ B) (N : Nat) :
    (chIsum (fun i => if ((i : Int) + 1) * ((i : Int) + 1) = m then g i else 0) N).natAbs ≤ B := by
  by_cases h : ∃ i, i < N ∧ ((i : Int) + 1) * ((i : Int) + 1) = m
  · obtain ⟨i0, hi0, he⟩ := h
    rw [cs41_congr (g := fun i => if i = i0 then g i else 0) fun i _ => by
      try dsimp only
      by_cases hi : i = i0
      · rw [if_pos hi, if_pos (by rw [hi]; exact he)]
      · rw [if_neg hi, if_neg (fun h' => hi (by
          rcases Nat.lt_or_gt_of_ne hi with hl | hl
          · have := sq_lt41 hl
            have e : (((i + 1) * (i + 1) : Nat) : Int) = (((i0 + 1) * (i0 + 1) : Nat) : Int) := by
              push_cast; rw [h', he]
            omega
          · have := sq_lt41 hl
            have e : (((i + 1) * (i + 1) : Nat) : Int) = (((i0 + 1) * (i0 + 1) : Nat) : Int) := by
              push_cast; rw [h', he]
            omega))]]
    rw [cs41_pick g hi0]; exact hg i0
  · rw [cs41_zero fun i hi => by rw [if_neg (fun h' => h ⟨i, hi, h'⟩)]]
    exact Nat.zero_le _

/-- `Σ_{i < N, (i+1)² ≤ n} (i+1) ≤ n`. -/
theorem sqsum41_bd (n : Nat) : ∀ N,
    (chIsum (fun i => if (i + 1) * (i + 1) ≤ n then ((i : Int) + 1) else 0) N) ≤ n ∧
    (chIsum (fun i => if (i + 1) * (i + 1) ≤ n then ((i : Int) + 1) else 0) N) ≤ ((N * N : Nat) : Int)
  | 0 => ⟨by show (0 : Int) ≤ n; omega, by show (0 : Int) ≤ ((0 * 0 : Nat) : Int); omega⟩
  | N + 1 => by
    obtain ⟨h1, h2⟩ := sqsum41_bd n N
    show chIsum _ N + (if (N + 1) * (N + 1) ≤ n then ((N : Int) + 1) else 0) ≤ n ∧
      chIsum _ N + (if (N + 1) * (N + 1) ≤ n then ((N : Int) + 1) else 0) ≤ (((N + 1) * (N + 1) : Nat) : Int)
    have hc : (((N + 1) * (N + 1) : Nat) : Int) = ((N * N : Nat) : Int) + 2 * (N : Int) + 1 := by push_cast; iring
    by_cases h : (N + 1) * (N + 1) ≤ n
    · have hh := Int.ofNat_le.mpr h
      rw [if_pos h, hc]
      rw [hc] at hh
      constructor <;> omega
    · rw [if_neg h, hc]
      constructor <;> omega

theorem T41_bd' (a b : Int) : (T41 (md164 a) (md164 b)).natAbs ≤ 1 := T41_bd _ (md164_lt a) _ (md164_lt b)

/-- The inner sum for a fixed `a ≠ 0`. -/
theorem inner41_bd (n : Nat) (a : Int) :
    (zbx41 (fun b => if a * a + b * b = (n : Int) then T41 (md164 a) (md164 b) * a else 0) n).natAbs ≤
      if a * a ≤ (n : Int) then 3 * a.natAbs else 0 := by
  by_cases ha : a * a ≤ (n : Int)
  · rw [if_pos ha, zbx41_split3]
    have hb : ∀ b : Int, (if a * a + b * b = (n : Int) then T41 (md164 a) (md164 b) * a else 0).natAbs ≤ a.natAbs :=
      fun b => by
        by_cases h : a * a + b * b = (n : Int)
        · rw [if_pos h, Int.natAbs_mul]
          calc (T41 (md164 a) (md164 b)).natAbs * a.natAbs ≤ 1 * a.natAbs := Nat.mul_le_mul_right _ (T41_bd' a b)
            _ = a.natAbs := Nat.one_mul _
        · rw [if_neg h]; exact Nat.zero_le _
    have h1 := hb 0
    have h2 : (chIsum (fun i => if a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) then
        T41 (md164 a) (md164 ((i : Int) + 1)) * a else 0) n).natAbs ≤ a.natAbs := by
      rw [cs41_congr (g := fun i => if ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) - a * a then
          T41 (md164 a) (md164 ((i : Int) + 1)) * a else 0) fun i _ => by
        try dsimp only
        by_cases h : a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int)
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]]
      exact one41_bd _ _ (fun i => by
        rw [Int.natAbs_mul]
        calc _ ≤ 1 * a.natAbs := Nat.mul_le_mul_right _ (T41_bd' _ _)
          _ = a.natAbs := Nat.one_mul _) n
    have h3 : (chIsum (fun i => if a * a + -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) then
        T41 (md164 a) (md164 (-((i : Int) + 1))) * a else 0) n).natAbs ≤ a.natAbs := by
      rw [cs41_congr (g := fun i => if ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) - a * a then
          T41 (md164 a) (md164 (-((i : Int) + 1))) * a else 0) fun i _ => by
        try dsimp only
        have e : -((i : Int) + 1) * -((i : Int) + 1) = ((i : Int) + 1) * ((i : Int) + 1) := by iring
        by_cases h : a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int)
        · rw [if_pos (by rw [e]; exact h), if_pos (by omega)]
        · rw [if_neg (by rw [e]; exact h), if_neg (by omega)]]
      exact one41_bd _ _ (fun i => by
        rw [Int.natAbs_mul]
        calc _ ≤ 1 * a.natAbs := Nat.mul_le_mul_right _ (T41_bd' _ _)
          _ = a.natAbs := Nat.one_mul _) n
    have h4 := Int.natAbs_add_le
      ((if a * a + 0 * 0 = (n : Int) then T41 (md164 a) (md164 0) * a else 0) + chIsum (fun i => if a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) then
        T41 (md164 a) (md164 ((i : Int) + 1)) * a else 0) n)
      (chIsum (fun i => if a * a + -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) then
        T41 (md164 a) (md164 (-((i : Int) + 1))) * a else 0) n)
    have h5 := Int.natAbs_add_le (if a * a + 0 * 0 = (n : Int) then T41 (md164 a) (md164 0) * a else 0)
      (chIsum (fun i => if a * a + ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) then
        T41 (md164 a) (md164 ((i : Int) + 1)) * a else 0) n)
    omega
  · rw [if_neg ha]
    have : zbx41 (fun b => if a * a + b * b = (n : Int) then T41 (md164 a) (md164 b) * a else 0) n = 0 :=
      zbx41_zero fun b _ _ => by
        have := sq_nn41 b
        rw [if_neg (by generalize b * b = B at *; generalize a * a = A at *; omega)]
    rw [this]; exact Nat.le_refl _

theorem c41L_lin_aux (n : Nat) (F : Int → Int)
    (hFb : ∀ a, (F a).natAbs ≤ if a * a ≤ (n : Int) then 3 * a.natAbs else 0) :
    (F 0 + chIsum (fun i => F ((i : Int) + 1)) n + chIsum (fun i => F (-((i : Int) + 1))) n).natAbs ≤ 6 * n := by
  have h0 : F 0 = 0 := by
    have := hFb 0
    have h : (if (0 : Int) * 0 ≤ (n : Int) then 3 * (0 : Int).natAbs else 0) = 0 := by
      by_cases hh : (0 : Int) * 0 ≤ (n : Int)
      · rw [if_pos hh]; rfl
      · rw [if_neg hh]
    rw [h] at this; omega
  have hS := (sqsum41_bd n n).1
  have hpos : ∀ (G : Nat → Int), (∀ i, (G i).natAbs ≤ if (i + 1) * (i + 1) ≤ n then 3 * (i + 1) else 0) →
      (chIsum G n).natAbs ≤ 3 * n := by
    intro G hG
    have key : ∀ N, ((chIsum G N).natAbs : Int) ≤
        3 * chIsum (fun i => if (i + 1) * (i + 1) ≤ n then ((i : Int) + 1) else 0) N := by
      intro N
      induction N with
      | zero => show (((0 : Int).natAbs : Nat) : Int) ≤ 3 * 0; simp only [Int.natAbs_zero]; omega
      | succ N ih =>
        show (((chIsum G N + G N).natAbs : Nat) : Int) ≤
          3 * (chIsum (fun i => if (i + 1) * (i + 1) ≤ n then ((i : Int) + 1) else 0) N +
            (if (N + 1) * (N + 1) ≤ n then ((N : Int) + 1) else 0))
        have t := Int.natAbs_add_le (chIsum G N) (G N)
        have g := hG N
        by_cases h : (N + 1) * (N + 1) ≤ n
        · rw [if_pos h] at g ⊢; omega
        · rw [if_neg h] at g ⊢; omega
    have := key n
    omega
  have sqc : ∀ i : Nat, ((i : Int) + 1) * ((i : Int) + 1) = (((i + 1) * (i + 1) : Nat) : Int) := fun i => by
    push_cast; iring
  have hp : (chIsum (fun i => F ((i : Int) + 1)) n).natAbs ≤ 3 * n := hpos _ fun i => by
    have := hFb ((i : Int) + 1)
    rw [sqc] at this
    by_cases h : (i + 1) * (i + 1) ≤ n
    · rw [if_pos h]; rw [if_pos (Int.ofNat_le.mpr h)] at this; omega
    · rw [if_neg h]; rw [if_neg (fun h' => h (Int.ofNat_le.mp h'))] at this; omega
  have hm : (chIsum (fun i => F (-((i : Int) + 1))) n).natAbs ≤ 3 * n := hpos _ fun i => by
    have := hFb (-((i : Int) + 1))
    have e : -((i : Int) + 1) * -((i : Int) + 1) = (((i + 1) * (i + 1) : Nat) : Int) := by push_cast; iring
    rw [e] at this
    by_cases h : (i + 1) * (i + 1) ≤ n
    · rw [if_pos h]; rw [if_pos (Int.ofNat_le.mpr h)] at this; omega
    · rw [if_neg h]; rw [if_neg (fun h' => h (Int.ofNat_le.mp h'))] at this; omega
  rw [h0]
  have t1 := Int.natAbs_add_le (0 + chIsum (fun i => F ((i : Int) + 1)) n) (chIsum (fun i => F (-((i : Int) + 1))) n)
  rw [Int.zero_add] at t1
  omega

/-- **`|c41L n| ≤ 6n`.** -/
theorem c41L_lin (n : Nat) : (c41L n).natAbs ≤ 6 * n := by
  rw [c41L_eq]
  unfold cU41
  rw [zbx41_split3]
  exact c41L_lin_aux n _ (inner41_bd n)

end Cx

end TDLean.Constructive
