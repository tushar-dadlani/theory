/-
  TDLean.Constructive.CxBSD17Q3 -- **BSD rank 2, `y² = x³ − 17x`: the class-sum coefficients from the one-sided
  series, and coefficient bounds** (theta function of conductor 9248, step Q3), choice-free.

  UNCONDITIONAL, finite.
  * `Cx.pw17 w n = Σ_{m ≥ 1, m² = n} w(m)`: the `qⁿ` coefficient of `Σ_{m≥1} w(m) q^{m²}` (`pw17_sq`, `pw17_off`);
  * **`Cx.eS17_split`**, **`Cx.oS17_split`**: the two-sided class coefficients (`CxBSD17Q1`) are the one-sided ones of
    the classes `c` and `−c` (and the constant `1` of the class `0`), matching `Cx.Ecl17`, `Cx.Ocl17`;
  * bounds `|eS17|`, `|oS17|`, `|cU17 U n| ≤ 9(n+1)³` for tables `|U| ≤ 1` (`Cx.cU17_bd`), and `|T17|, |Tq17| ≤ 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD17Q2

namespace TDLean.Constructive

open Q

namespace Cx

/-- `Σ_{m ≥ 1, m² = n} w(m)`. -/
def pw17 (w : Nat → Int) (n : Nat) : Int := chIsum (fun i => if (i + 1) ^ 2 = n then w (i + 1) else 0) n

theorem pw17_sq (w : Nat → Int) (m : Nat) : pw17 w ((m + 1) ^ 2) = w (m + 1) := by
  unfold pw17
  have hm : m < (m + 1) ^ 2 := by
    have : (m + 1) * 1 ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.pow_two]; omega
  rw [cs17_congr (g := fun i => if i = m then w (i + 1) else 0) fun i _ => by
    try dsimp only
    by_cases h : i = m
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun h' => h (by
        have := (Nat.pow_left_inj (n := 2) (by decide)).mp h'
        omega))]]
  exact cs17_pick (fun i => w (i + 1)) hm

theorem pw17_off (w : Nat → Int) (n : Nat) (h : ∀ m, (m + 1) ^ 2 ≠ n) : pw17 w n = 0 :=
  cs17_zero fun i _ => by rw [if_neg (h i)]

theorem pw17_zero (w : Nat → Int) : pw17 w 0 = 0 := rfl

/-- Splitting the box: `Σ_{|a|≤n} f(a) = f(0) + Σ_{i<n} f(i+1) + Σ_{i<n} f(−(i+1))`. -/
theorem zb17_split3 (f : Int → Int) (n : Nat) :
    zb17 f n = f 0 + chIsum (fun i => f ((i : Int) + 1)) n + chIsum (fun i => f (-((i : Int) + 1))) n := by
  unfold zb17
  rw [show 2 * n + 1 = n + (1 + n) by omega, cs17_split, cs17_split]
  have e1 : chIsum (fun i => f ((i : Int) - n)) n = chIsum (fun i => f (-((i : Int) + 1))) n := by
    rw [cs17_rev]; exact cs17_congr fun i hi => by congr 1; omega
  have e2 : chIsum (fun i => f ((((n + i : Nat) : Int)) - n)) 1 = f 0 := by
    show 0 + f (((n + 0 : Nat) : Int) - n) = f 0
    rw [Int.zero_add]; congr 1; omega
  have e3 : chIsum (fun i => f ((((n + (1 + i) : Nat) : Int)) - n)) n = chIsum (fun i => f ((i : Int) + 1)) n :=
    cs17_congr fun i _ => by congr 1; omega
  rw [e1, e2, e3]; iring

theorem eS17_split (s : Nat) (hs : s < 68) (n : Nat) :
    eS17 s n = (if s = 0 ∧ n = 0 then 1 else 0) + pw17 (wcl17 67 s) n + pw17 (wcl17 67 (cng17 67 s)) n := by
  unfold eS17 pw17
  rw [zb17_split3]
  congr 1
  congr 1
  · by_cases h : s = 0 ∧ n = 0
    · rw [if_pos h, if_pos ⟨by omega, by unfold md68; omega⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨by have := h'.2; unfold md68 at this; omega, by omega⟩)]
  · refine cs17_congr fun i _ => ?_
    unfold wcl17
    by_cases h1 : (i + 1) ^ 2 = n
    · have h1' : ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) := by rw [← h1]; push_cast; iring
      rw [if_pos h1]
      by_cases h2 : (i + 1) % (67 + 1) = s
      · rw [if_pos h2, if_pos ⟨h1', by unfold md68; omega⟩]
      · rw [if_neg h2, if_neg (fun h' => h2 (by have := h'.2; unfold md68 at this; omega))]
    · have h1' : ¬ ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) := fun h' => h1 (by
        have : (((i + 1) ^ 2 : Nat) : Int) = (n : Int) := by push_cast; rw [← h']; iring
        omega)
      rw [if_neg h1, if_neg (fun h' => h1' h'.1)]
  · refine cs17_congr fun i _ => ?_
    unfold wcl17
    by_cases h1 : (i + 1) ^ 2 = n
    · have h1' : -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) := by rw [← h1]; push_cast; iring
      rw [if_pos h1]
      by_cases h2 : (i + 1) % (67 + 1) = cng17 67 s
      · rw [if_pos h2, if_pos ⟨h1', by unfold md68; unfold cng17 at h2; omega⟩]
      · rw [if_neg h2, if_neg (fun h' => h2 (by have := h'.2; unfold md68 at this; unfold cng17; omega))]
    · have h1' : ¬ -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) := fun h' => h1 (by
        have : (((i + 1) ^ 2 : Nat) : Int) = (n : Int) := by push_cast; rw [← h']; iring
        omega)
      rw [if_neg h1, if_neg (fun h' => h1' h'.1)]

/-- The weight `w(m)·m`. -/
abbrev wm17 (w : Nat → Int) (m : Nat) : Int := w m * m

theorem oS17_split (r : Nat) (hr : r < 68) (n : Nat) :
    oS17 r n = pw17 (wm17 (wcl17 67 r)) n - pw17 (wm17 (wcl17 67 (cng17 67 r))) n := by
  unfold oS17 pw17
  rw [zb17_split3]
  have e0 : (if (0 : Int) * 0 = (n : Int) ∧ md68 0 = r then (0 : Int) else 0) = 0 := by
    by_cases h : (0 : Int) * 0 = (n : Int) ∧ md68 0 = r
    · rw [if_pos h]
    · rw [if_neg h]
  rw [e0, Int.zero_add, Int.sub_eq_add_neg, Int.neg_eq_neg_one_mul, ← cs17_mul]
  congr 1
  · refine cs17_congr fun i _ => ?_
    unfold wm17 wcl17
    by_cases h1 : (i + 1) ^ 2 = n
    · have h1' : ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) := by rw [← h1]; push_cast; iring
      rw [if_pos h1]
      by_cases h2 : (i + 1) % (67 + 1) = r
      · rw [if_pos h2, if_pos ⟨h1', by unfold md68; omega⟩]; push_cast; iring
      · rw [if_neg h2, if_neg (fun h' => h2 (by have := h'.2; unfold md68 at this; omega)), Int.zero_mul]
    · have h1' : ¬ ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) := fun h' => h1 (by
        have : (((i + 1) ^ 2 : Nat) : Int) = (n : Int) := by push_cast; rw [← h']; iring
        omega)
      rw [if_neg h1, if_neg (fun h' => h1' h'.1)]
  · refine cs17_congr fun i _ => ?_
    unfold wm17 wcl17
    by_cases h1 : (i + 1) ^ 2 = n
    · have h1' : -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) := by rw [← h1]; push_cast; iring
      rw [if_pos h1]
      by_cases h2 : (i + 1) % (67 + 1) = cng17 67 r
      · rw [if_pos h2, if_pos ⟨h1', by unfold md68; unfold cng17 at h2; omega⟩]; push_cast; iring
      · rw [if_neg h2, if_neg (fun h' => h2 (by have := h'.2; unfold md68 at this; unfold cng17; omega))]
        iring
    · have h1' : ¬ -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) := fun h' => h1 (by
        have : (((i + 1) ^ 2 : Nat) : Int) = (n : Int) := by push_cast; rw [← h']; iring
        omega)
      rw [if_neg h1, if_neg (fun h' => h1' h'.1)]; iring

/-! ## Bounds -/

theorem cs17_abs {f : Nat → Int} {B : Nat} : ∀ {N : Nat}, (∀ i, i < N → (f i).natAbs ≤ B) →
    (chIsum f N).natAbs ≤ N * B
  | 0, _ => by show (0 : Int).natAbs ≤ 0 * B; simp only [Int.natAbs_zero, Nat.zero_mul]; exact Nat.le_refl _
  | N + 1, h => by
    show (chIsum f N + f N).natAbs ≤ (N + 1) * B
    have h1 := cs17_abs (N := N) fun i hi => h i (by omega)
    have h2 := h N (by omega)
    have h3 := Int.natAbs_add_le (chIsum f N) (f N)
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem zb17_abs {f : Int → Int} {B n : Nat} (h : ∀ a : Int, -(n : Int) ≤ a → a ≤ n → (f a).natAbs ≤ B) :
    (zb17 f n).natAbs ≤ (2 * n + 1) * B :=
  cs17_abs fun i hi => h _ (by omega) (by omega)

theorem pw17_abs {w : Nat → Int} {B : Nat} (hw : ∀ m, (w m).natAbs ≤ B) (n : Nat) : (pw17 w n).natAbs ≤ n * B :=
  cs17_abs fun i _ => by
    by_cases h : (i + 1) ^ 2 = n
    · rw [if_pos h]; exact hw _
    · rw [if_neg h]; exact Nat.zero_le _

theorem T17_bd : ∀ r, r < 68 → ∀ s, s < 68 → (T17 r s).natAbs ≤ 1 := by decide +kernel

theorem Tq17_bd : ∀ r, r < 68 → ∀ s, s < 68 → (Tq17 r s).natAbs ≤ 1 := by decide +kernel

/-- **`|cU17 U n| ≤ (2n+1)² n`** for a table bounded by `1`. -/
theorem cU17_bd (U : Nat → Nat → Int) (hU : ∀ r, r < 68 → ∀ s, s < 68 → (U r s).natAbs ≤ 1) (n : Nat) :
    (cU17 U n).natAbs ≤ (2 * n + 1) * ((2 * n + 1) * n) := by
  unfold cU17
  refine zb17_abs fun a ha1 ha2 => zb17_abs fun b _ _ => ?_
  by_cases h : a * a + b * b = (n : Int)
  · rw [if_pos h, Int.natAbs_mul]
    have h1 := hU _ (md68_lt a) _ (md68_lt b)
    have h2 : a.natAbs ≤ n := by omega
    calc (U (md68 a) (md68 b)).natAbs * a.natAbs ≤ 1 * n := Nat.mul_le_mul h1 h2
      _ = n := Nat.one_mul n
  · rw [if_neg h]; exact Nat.zero_le _

end Cx

end TDLean.Constructive
