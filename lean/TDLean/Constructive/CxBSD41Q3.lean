/-
  TDLean.Constructive.CxBSD41Q3 -- **BSD rank 2, `y² = x³ − 1681x`: the class-sum coefficients from the one-sided
  series, and coefficient bounds** (theta function of conductor 53792, step Q3), choice-free.

  UNCONDITIONAL, finite.
  * `Cx.pw41 w n = Σ_{m ≥ 1, m² = n} w(m)`: the `qⁿ` coefficient of `Σ_{m≥1} w(m) q^{m²}` (`pw41_sq`, `pw41_off`);
  * **`Cx.eS41_split`**, **`Cx.oS41_split`**: the two-sided class coefficients (`CxBSD41Q1`) are the one-sided ones of
    the classes `c` and `−c` (and the constant `1` of the class `0`), matching `Cx.Ecl41`, `Cx.Ocl41`;
  * bounds `|eS41|`, `|oS41|`, `|cU41 U n| ≤ 9(n+1)³` for tables `|U| ≤ 1` (`Cx.cU41_bd`), and `|T41|, |Tq41| ≤ 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Q2

namespace TDLean.Constructive

open Q

namespace Cx

/-- `Σ_{m ≥ 1, m² = n} w(m)`. -/
def pw41 (w : Nat → Int) (n : Nat) : Int := chIsum (fun i => if (i + 1) ^ 2 = n then w (i + 1) else 0) n

theorem pw41_sq (w : Nat → Int) (m : Nat) : pw41 w ((m + 1) ^ 2) = w (m + 1) := by
  unfold pw41
  have hm : m < (m + 1) ^ 2 := by
    have : (m + 1) * 1 ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.pow_two]; omega
  rw [cs41_congr (g := fun i => if i = m then w (i + 1) else 0) fun i _ => by
    try dsimp only
    by_cases h : i = m
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun h' => h (by
        have := (Nat.pow_left_inj (n := 2) (by decide)).mp h'
        omega))]]
  exact cs41_pick (fun i => w (i + 1)) hm

theorem pw41_off (w : Nat → Int) (n : Nat) (h : ∀ m, (m + 1) ^ 2 ≠ n) : pw41 w n = 0 :=
  cs41_zero fun i _ => by rw [if_neg (h i)]

theorem pw41_zero (w : Nat → Int) : pw41 w 0 = 0 := rfl

/-- Splitting the box: `Σ_{|a|≤n} f(a) = f(0) + Σ_{i<n} f(i+1) + Σ_{i<n} f(−(i+1))`. -/
theorem zbx41_split3 (f : Int → Int) (n : Nat) :
    zbx41 f n = f 0 + chIsum (fun i => f ((i : Int) + 1)) n + chIsum (fun i => f (-((i : Int) + 1))) n := by
  unfold zbx41
  rw [show 2 * n + 1 = n + (1 + n) by omega, cs41_split, cs41_split]
  have e1 : chIsum (fun i => f ((i : Int) - n)) n = chIsum (fun i => f (-((i : Int) + 1))) n := by
    rw [cs41_rev]; exact cs41_congr fun i hi => by congr 1; omega
  have e2 : chIsum (fun i => f ((((n + i : Nat) : Int)) - n)) 1 = f 0 := by
    show 0 + f (((n + 0 : Nat) : Int) - n) = f 0
    rw [Int.zero_add]; congr 1; omega
  have e3 : chIsum (fun i => f ((((n + (1 + i) : Nat) : Int)) - n)) n = chIsum (fun i => f ((i : Int) + 1)) n :=
    cs41_congr fun i _ => by congr 1; omega
  rw [e1, e2, e3]; iring

theorem eS41_split (s : Nat) (hs : s < 164) (n : Nat) :
    eS41 s n = (if s = 0 ∧ n = 0 then 1 else 0) + pw41 (wcl41 163 s) n + pw41 (wcl41 163 (cng41 163 s)) n := by
  unfold eS41 pw41
  rw [zbx41_split3]
  congr 1
  congr 1
  · by_cases h : s = 0 ∧ n = 0
    · rw [if_pos h, if_pos ⟨by omega, by unfold md164; omega⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨by have := h'.2; unfold md164 at this; omega, by omega⟩)]
  · refine cs41_congr fun i _ => ?_
    unfold wcl41
    by_cases h1 : (i + 1) ^ 2 = n
    · have h1' : ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) := by rw [← h1]; push_cast; iring
      rw [if_pos h1]
      by_cases h2 : (i + 1) % (163 + 1) = s
      · rw [if_pos h2, if_pos ⟨h1', by unfold md164; omega⟩]
      · rw [if_neg h2, if_neg (fun h' => h2 (by have := h'.2; unfold md164 at this; omega))]
    · have h1' : ¬ ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) := fun h' => h1 (by
        have : (((i + 1) ^ 2 : Nat) : Int) = (n : Int) := by push_cast; rw [← h']; iring
        omega)
      rw [if_neg h1, if_neg (fun h' => h1' h'.1)]
  · refine cs41_congr fun i _ => ?_
    unfold wcl41
    by_cases h1 : (i + 1) ^ 2 = n
    · have h1' : -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) := by rw [← h1]; push_cast; iring
      rw [if_pos h1]
      by_cases h2 : (i + 1) % (163 + 1) = cng41 163 s
      · rw [if_pos h2, if_pos ⟨h1', by unfold md164; unfold cng41 at h2; omega⟩]
      · rw [if_neg h2, if_neg (fun h' => h2 (by have := h'.2; unfold md164 at this; unfold cng41; omega))]
    · have h1' : ¬ -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) := fun h' => h1 (by
        have : (((i + 1) ^ 2 : Nat) : Int) = (n : Int) := by push_cast; rw [← h']; iring
        omega)
      rw [if_neg h1, if_neg (fun h' => h1' h'.1)]

/-- The weight `w(m)·m`. -/
abbrev wm41 (w : Nat → Int) (m : Nat) : Int := w m * m

theorem oS41_split (r : Nat) (hr : r < 164) (n : Nat) :
    oS41 r n = pw41 (wm41 (wcl41 163 r)) n - pw41 (wm41 (wcl41 163 (cng41 163 r))) n := by
  unfold oS41 pw41
  rw [zbx41_split3]
  have e0 : (if (0 : Int) * 0 = (n : Int) ∧ md164 0 = r then (0 : Int) else 0) = 0 := by
    by_cases h : (0 : Int) * 0 = (n : Int) ∧ md164 0 = r
    · rw [if_pos h]
    · rw [if_neg h]
  rw [e0, Int.zero_add, Int.sub_eq_add_neg, Int.neg_eq_neg_one_mul, ← cs41_mul]
  congr 1
  · refine cs41_congr fun i _ => ?_
    unfold wm41 wcl41
    by_cases h1 : (i + 1) ^ 2 = n
    · have h1' : ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) := by rw [← h1]; push_cast; iring
      rw [if_pos h1]
      by_cases h2 : (i + 1) % (163 + 1) = r
      · rw [if_pos h2, if_pos ⟨h1', by unfold md164; omega⟩]; push_cast; iring
      · rw [if_neg h2, if_neg (fun h' => h2 (by have := h'.2; unfold md164 at this; omega)), Int.zero_mul]
    · have h1' : ¬ ((i : Int) + 1) * ((i : Int) + 1) = (n : Int) := fun h' => h1 (by
        have : (((i + 1) ^ 2 : Nat) : Int) = (n : Int) := by push_cast; rw [← h']; iring
        omega)
      rw [if_neg h1, if_neg (fun h' => h1' h'.1)]
  · refine cs41_congr fun i _ => ?_
    unfold wm41 wcl41
    by_cases h1 : (i + 1) ^ 2 = n
    · have h1' : -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) := by rw [← h1]; push_cast; iring
      rw [if_pos h1]
      by_cases h2 : (i + 1) % (163 + 1) = cng41 163 r
      · rw [if_pos h2, if_pos ⟨h1', by unfold md164; unfold cng41 at h2; omega⟩]; push_cast; iring
      · rw [if_neg h2, if_neg (fun h' => h2 (by have := h'.2; unfold md164 at this; unfold cng41; omega))]
        iring
    · have h1' : ¬ -((i : Int) + 1) * -((i : Int) + 1) = (n : Int) := fun h' => h1 (by
        have : (((i + 1) ^ 2 : Nat) : Int) = (n : Int) := by push_cast; rw [← h']; iring
        omega)
      rw [if_neg h1, if_neg (fun h' => h1' h'.1)]; iring

/-! ## Bounds -/

theorem cs41_abs {f : Nat → Int} {B : Nat} : ∀ {N : Nat}, (∀ i, i < N → (f i).natAbs ≤ B) →
    (chIsum f N).natAbs ≤ N * B
  | 0, _ => by show (0 : Int).natAbs ≤ 0 * B; simp only [Int.natAbs_zero, Nat.zero_mul]; exact Nat.le_refl _
  | N + 1, h => by
    show (chIsum f N + f N).natAbs ≤ (N + 1) * B
    have h1 := cs41_abs (N := N) fun i hi => h i (by omega)
    have h2 := h N (by omega)
    have h3 := Int.natAbs_add_le (chIsum f N) (f N)
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem zbx41_abs {f : Int → Int} {B n : Nat} (h : ∀ a : Int, -(n : Int) ≤ a → a ≤ n → (f a).natAbs ≤ B) :
    (zbx41 f n).natAbs ≤ (2 * n + 1) * B :=
  cs41_abs fun i hi => h _ (by omega) (by omega)

theorem pw41_abs {w : Nat → Int} {B : Nat} (hw : ∀ m, (w m).natAbs ≤ B) (n : Nat) : (pw41 w n).natAbs ≤ n * B :=
  cs41_abs fun i _ => by
    by_cases h : (i + 1) ^ 2 = n
    · rw [if_pos h]; exact hw _
    · rw [if_neg h]; exact Nat.zero_le _

theorem T41_bd : ∀ r, r < 164 → ∀ s, s < 164 → (T41 r s).natAbs ≤ 1 := by decide +kernel

theorem Tq41_bd : ∀ r, r < 164 → ∀ s, s < 164 → (Tq41 r s).natAbs ≤ 1 := by decide +kernel

/-- **`|cU41 U n| ≤ (2n+1)² n`** for a table bounded by `1`. -/
theorem cU41_bd (U : Nat → Nat → Int) (hU : ∀ r, r < 164 → ∀ s, s < 164 → (U r s).natAbs ≤ 1) (n : Nat) :
    (cU41 U n).natAbs ≤ (2 * n + 1) * ((2 * n + 1) * n) := by
  unfold cU41
  refine zbx41_abs fun a ha1 ha2 => zbx41_abs fun b _ _ => ?_
  by_cases h : a * a + b * b = (n : Int)
  · rw [if_pos h, Int.natAbs_mul]
    have h1 := hU _ (md164_lt a) _ (md164_lt b)
    have h2 : a.natAbs ≤ n := by omega
    calc (U (md164 a) (md164 b)).natAbs * a.natAbs ≤ 1 * n := Nat.mul_le_mul h1 h2
      _ = n := Nat.one_mul n
  · rw [if_neg h]; exact Nat.zero_le _

end Cx

end TDLean.Constructive
