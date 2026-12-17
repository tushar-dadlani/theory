/-
  TDLean.Constructive.CxAvgNat -- **the combinatorics of averaging over heights**.

  For an integer `c`, the distances `max(|a + i − c|, 1)`, `i ≤ K`, along any run of `K + 1` integers have product
  `≥ Π_{k≤K} max(⌈k/2⌉, 1)` (`Cx.prange_ge`: drop the endpoint farther from `c`), and that product is
  `≥ K!/2^K` (`Cx.gHalf_fact`).  With lists: products split along filters, commute, and a list of `n` naturals
  has a member `i` with `fᵢⁿ ≥ Π f` (`Cx.exists_pow_ge_prod`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMShift
import TDLean.Core.Ring

namespace TDLean.Constructive

namespace Cx

/-- `max(|x − c|, 1)`. -/
def fd (c x : Int) : Nat := max (x - c).natAbs 1

/-- `Π_{i ≤ K} max(|a + i − c|, 1)`. -/
def prange (c a : Int) : Nat → Nat
  | 0 => fd c a
  | K + 1 => prange c a K * fd c (a + K + 1)

theorem prange_first (c : Int) : ∀ (K : Nat) (a : Int), prange c a (K + 1) = fd c a * prange c (a + 1) K
  | 0, a => by
    show fd c a * fd c (a + 0 + 1) = fd c a * fd c (a + 1); rw [Int.add_zero]
  | K + 1, a => by
    show prange c a (K + 1) * fd c (a + ↑(K + 1) + 1) = fd c a * (prange c (a + 1) K * fd c (a + 1 + ↑K + 1))
    rw [prange_first c K a]
    have : a + ↑(K + 1) + 1 = a + 1 + ↑K + 1 := by push_cast; iring
    rw [this, Nat.mul_assoc]

/-- `Π_{k ≤ K} max(⌈k/2⌉, 1)`. -/
def gHalf : Nat → Nat
  | 0 => 1
  | K + 1 => gHalf K * max ((K + 2) / 2) 1

theorem fd_pos (c x : Int) : 1 ≤ fd c x := Nat.le_max_right _ _

theorem prange_ge (c : Int) : ∀ (K : Nat) (a : Int), gHalf K ≤ prange c a K
  | 0, a => fd_pos c a
  | K + 1, a => by
    have hs : K + 1 ≤ (a - c).natAbs + (a + ↑K + 1 - c).natAbs := by omega
    by_cases h : (K + 2) / 2 ≤ (a + ↑K + 1 - c).natAbs
    · show gHalf K * max ((K + 2) / 2) 1 ≤ prange c a K * fd c (a + ↑K + 1)
      exact Nat.mul_le_mul (prange_ge c K a) (by unfold fd; omega)
    · rw [prange_first c K a]
      show gHalf K * max ((K + 2) / 2) 1 ≤ fd c a * prange c (a + 1) K
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by unfold fd; omega) (prange_ge c K (a + 1))

theorem gHalf_fact : ∀ K, fact K ≤ 2 ^ K * gHalf K
  | 0 => by decide
  | K + 1 => by
    have ih := gHalf_fact K
    show (K + 1) * fact K ≤ 2 ^ (K + 1) * (gHalf K * max ((K + 2) / 2) 1)
    rw [Nat.pow_succ]
    have h2 : K + 1 ≤ 2 * max ((K + 2) / 2) 1 := by omega
    calc (K + 1) * fact K ≤ (2 * max ((K + 2) / 2) 1) * (2 ^ K * gHalf K) := Nat.mul_le_mul h2 ih
      _ = 2 ^ K * 2 * (gHalf K * max ((K + 2) / 2) 1) := by iring

/-- Product of `f` over a list. -/
def lprod (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | i :: l => f i * lprod f l

theorem lprod_filter (f : Nat → Nat) (p : Nat → Bool) : ∀ l : List Nat,
    lprod f l = lprod f (l.filter p) * lprod f (l.filter (fun i => !p i))
  | [] => rfl
  | i :: l => by
    have ih := lprod_filter f p l
    unfold List.filter
    cases hp : p i
    · show f i * lprod f l = lprod f (l.filter p) * (f i * lprod f (l.filter (fun i => !p i)))
      rw [ih]; iring
    · show f i * lprod f l = f i * lprod f (l.filter p) * lprod f (l.filter (fun i => !p i))
      rw [ih]; iring

/-- **Max beats the geometric mean**: some member `i` of a nonempty list has `f(i)^n ≥ Π f`. -/
theorem exists_pow_ge_prod (f : Nat → Nat) : ∀ (l : List Nat), l ≠ [] → ∃ i, i ∈ l ∧ lprod f l ≤ f i ^ l.length
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, by show f a * 1 ≤ f a ^ 1; simp⟩
  | a :: b :: l, _ => by
    obtain ⟨i, hi, hle⟩ := exists_pow_ge_prod f (b :: l) (by simp)
    by_cases h : f a ≤ f i
    · refine ⟨i, List.mem_cons_of_mem _ hi, ?_⟩
      show f a * lprod f (b :: l) ≤ f i ^ ((b :: l).length + 1)
      rw [Nat.pow_succ, Nat.mul_comm (f i ^ _)]
      exact Nat.mul_le_mul h hle
    · refine ⟨a, List.mem_cons_self, ?_⟩
      show f a * lprod f (b :: l) ≤ f a ^ ((b :: l).length + 1)
      rw [Nat.pow_succ, Nat.mul_comm (f a ^ _)]
      exact Nat.mul_le_mul (Nat.le_refl _) (Nat.le_trans hle (Nat.pow_le_pow_left (by omega) _))

theorem lprod_le_pow (f : Nat → Nat) {X : Nat} : ∀ l : List Nat, (∀ i, i ∈ l → f i ≤ X) → lprod f l ≤ X ^ l.length
  | [], _ => Nat.le_refl _
  | i :: l, h => by
    show f i * lprod f l ≤ X ^ (l.length + 1)
    rw [Nat.pow_succ, Nat.mul_comm (X ^ _)]
    exact Nat.mul_le_mul (h i List.mem_cons_self) (lprod_le_pow f l (fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- `Π_{c ∈ cs} fd c i`. -/
def cprod (cs : List Int) (i : Nat) : Nat := (cs.map (fun c => fd c i)).foldr (· * ·) 1

theorem cprod_cons (c : Int) (cs : List Int) (i : Nat) : cprod (c :: cs) i = fd c i * cprod cs i := rfl

theorem lprod_mul (f g : Nat → Nat) : ∀ l : List Nat, lprod (fun i => f i * g i) l = lprod f l * lprod g l
  | [] => rfl
  | i :: l => by show f i * g i * lprod _ l = f i * lprod f l * (g i * lprod g l); rw [lprod_mul f g l]; iring

/-- `Π_{i ∈ range(K+1)} fd c i = prange c 0 K`. -/
theorem lprod_range (c : Int) : ∀ K, lprod (fun i => fd c i) (List.range (K + 1)) = prange c 0 K
  | 0 => by show fd c 0 * 1 = fd c 0; simp
  | K + 1 => by
    rw [List.range_succ]
    have h : ∀ l : List Nat, lprod (fun i => fd c i) (l ++ [K + 1]) = lprod (fun i => fd c i) l * fd c (K + 1) := by
      intro l; induction l with
      | nil => show fd c ↑(K + 1) * 1 = 1 * fd c ↑(K + 1); iring
      | cons x l ih => show fd c ↑x * lprod _ (l ++ [K + 1]) = fd c ↑x * lprod _ l * fd c ↑(K + 1); rw [ih, Nat.mul_assoc]; push_cast; rfl
    rw [h, lprod_range c K]
    show prange c 0 K * fd c ↑(K + 1) = prange c 0 K * fd c (0 + ↑K + 1)
    congr 2; push_cast; iring

/-- **The averaging product over the whole range**: `Π_i Π_c fd c i ≥ (gHalf K)^{|cs|}`. -/
theorem lprod_cprod_ge (K : Nat) : ∀ cs : List Int, gHalf K ^ cs.length ≤ lprod (cprod cs) (List.range (K + 1))
  | [] => by
    show 1 ≤ lprod (fun _ => 1) (List.range (K + 1))
    have : ∀ l : List Nat, lprod (fun _ => 1) l = 1 := by intro l; induction l with
      | nil => rfl
      | cons x l ih => show 1 * lprod _ l = 1; rw [ih]
    rw [this]
  | c :: cs => by
    have e : lprod (cprod (c :: cs)) (List.range (K + 1)) =
        lprod (fun i => fd c i) (List.range (K + 1)) * lprod (cprod cs) (List.range (K + 1)) :=
      lprod_mul (fun i => fd c i) (cprod cs) _
    rw [e, lprod_range]
    show gHalf K ^ (cs.length + 1) ≤ _
    rw [Nat.pow_succ, Nat.mul_comm (gHalf K ^ _)]
    exact Nat.mul_le_mul (prange_ge c K 0) (lprod_cprod_ge K cs)

/-- Boolean membership in a list of integers. -/
def inL : List Int → Int → Bool
  | [], _ => false
  | c :: cs, x => (x == c) || inL cs x

theorem inL_false {cs : List Int} {x : Int} (h : inL cs x = false) : ∀ c, c ∈ cs → x ≠ c := by
  induction cs with
  | nil => intro c hc; exact absurd hc List.not_mem_nil
  | cons c cs ih =>
    intro d hd
    simp only [inL, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    rcases List.mem_cons.mp hd with e | e
    · subst e; exact h.1
    · exact ih h.2 d e

theorem len_filter_or (p q : Nat → Bool) : ∀ l : List Nat,
    (l.filter (fun i => p i || q i)).length ≤ (l.filter p).length + (l.filter q).length
  | [] => Nat.le_refl _
  | i :: l => by
    have ih := len_filter_or p q l
    unfold List.filter
    cases p i <;> cases q i <;> simp only [Bool.or_false, Bool.or_true, List.length_cons] <;> omega

theorem filter_nil_of {p : Nat → Bool} : ∀ l : List Nat, (∀ x, x ∈ l → p x = false) → l.filter p = []
  | [], _ => rfl
  | i :: l, h => by unfold List.filter; rw [h i List.mem_cons_self]; exact filter_nil_of l (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem range_eq_filter_len (c : Int) : ∀ n, ((List.range n).filter (fun (i : Nat) => (i : Int) == c)).length ≤ 1
  | 0 => by rw [List.range_zero]; exact Nat.zero_le _
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : (n : Int) = c
    · rw [filter_nil_of (List.range n) (fun x hx => by
        have := List.mem_range.mp hx; simp only [beq_eq_false_iff_ne]; omega)]
      exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (List.length_filter_le _ _)
    · have hb : ((n : Int) == c) = false := by simp only [beq_eq_false_iff_ne]; exact h
      have : List.filter (fun (i : Nat) => (i : Int) == c) [n] = [] := by simp only [List.filter, hb]
      rw [this]; simp only [List.length_nil, Nat.add_zero]; exact range_eq_filter_len c n

/-- **At most `|cs|` candidates are excluded.** -/
theorem excl_len (n : Nat) : ∀ cs : List Int, ((List.range n).filter (fun (i : Nat) => inL cs i)).length ≤ cs.length
  | [] => by rw [filter_nil_of (p := fun (i : Nat) => inL [] i) (List.range n) (fun _ _ => rfl)]; exact Nat.le_refl _
  | c :: cs => by
    show (List.filter (fun (i : Nat) => ((i : Int) == c) || inL cs i) (List.range n)).length ≤ cs.length + 1
    have := len_filter_or (fun (i : Nat) => (i : Int) == c) (fun (i : Nat) => inL cs i) (List.range n)
    have := range_eq_filter_len c n
    have := excl_len n cs
    omega

theorem len_filter_part (p : Nat → Bool) : ∀ l : List Nat,
    (l.filter p).length + (l.filter (fun i => !p i)).length = l.length
  | [] => rfl
  | i :: l => by
    have ih := len_filter_part p l
    unfold List.filter; cases p i <;> simp only [Bool.not_false, Bool.not_true, List.length_cons] <;> omega

/-- **Averaging over heights, in naturals**: some unexcluded `i ≤ K` has
  `gHalf(K)^{|cs|} ≤ f(i)^{|G|} X^{|cs|}`, `f(i) = Π_c max(|i − c|, 1)`, `G` the unexcluded candidates. -/
theorem nat_avg (K : Nat) (cs : List Int) (hcs : cs.length < K + 1) {X : Nat} (hX1 : 1 ≤ X)
    (hX : ∀ i, i ≤ K → cprod cs i ≤ X) :
    ∃ i, i ≤ K ∧ inL cs i = false ∧
      gHalf K ^ cs.length ≤ cprod cs i ^ ((List.range (K + 1)).filter (fun (i : Nat) => !inL cs i)).length * X ^ cs.length := by
  have hE := excl_len (K + 1) cs
  have hp := len_filter_part (fun (i : Nat) => inL cs i) (List.range (K + 1))
  rw [List.length_range] at hp
  have hG : (List.range (K + 1)).filter (fun (i : Nat) => !inL cs i) ≠ [] := by
    intro h; rw [h] at hp; simp only [List.length_nil] at hp; omega
  obtain ⟨i, hi, hle⟩ := exists_pow_ge_prod (cprod cs) _ hG
  have hi2 := mem_of_mem_filter hi
  refine ⟨i, by have := List.mem_range.mp hi2.1; omega, by simpa using hi2.2, ?_⟩
  have hall := lprod_cprod_ge K cs
  rw [lprod_filter (cprod cs) (fun (i : Nat) => inL cs i)] at hall
  have hPE : lprod (cprod cs) ((List.range (K + 1)).filter (fun (i : Nat) => inL cs i)) ≤ X ^ cs.length :=
    Nat.le_trans (lprod_le_pow _ _ (fun j hj => hX j (by have := List.mem_range.mp (mem_of_mem_filter hj).1; omega)))
      (Nat.pow_le_pow_right hX1 hE)
  calc gHalf K ^ cs.length ≤ _ := hall
    _ ≤ X ^ cs.length * cprod cs i ^ _ := Nat.mul_le_mul hPE hle
    _ = _ := Nat.mul_comm _ _

end Cx

end TDLean.Constructive
