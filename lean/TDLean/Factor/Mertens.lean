/-
  TDLean.Factor.Mertens -- **the Mertens function and the Mertens–Möbius identity**.

  * `mertens x = Σ_{n=1}^{x} μ(n)`; `mertens_abs`: `|M(x)| ≤ x`.
  * `lsum_nodup_eq`: two lists without repetition and with the same members have the same sum (proved by
    `filter`, avoiding the choice-dependent permutation lemmas).
  * `dsum_eq_range`: the divisor sum over `divList m` equals `Σ_{d=1}^{m} [d ∣ m] f(d)`.
  * `div_succ`: `⌊(x+1)/d⌋ = ⌊x/d⌋ + [d ∣ x+1]` (mathlib's `Nat.succ_div` uses choice).
  * **`divisor_swap`**: `Σ_{m=1}^{x} Σ_{d ∣ m} f(d) = Σ_{d=1}^{x} f(d)⌊x/d⌋`.
  * **`mertens_identity`**: `Σ_{d=1}^{x} μ(d)⌊x/d⌋ = 1` for `x ≥ 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Factor.MobiusInv

namespace TDLean.Factor

open TDLean.NumberTheory INF FactorGraph

/-! ## Sums `Σ_{n=1}^{x}` and `Σ_{d<k}` -/

/-- `Σ_{n=1}^{x} f n`. -/
def zsum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | x + 1 => zsum f x + f (x + 1)

/-- `Σ_{d<k} g d`. -/
def rsum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => rsum g k + g k

theorem rsum_succ_eq (g : Nat → Int) : ∀ k, rsum g (k + 1) = g 0 + zsum g k
  | 0 => by show (0 : Int) + g 0 = g 0 + 0; omega
  | k + 1 => by
    show rsum g (k + 1) + g (k + 1) = g 0 + (zsum g k + g (k + 1))
    rw [rsum_succ_eq g k]; omega

theorem zsum_congr {f g : Nat → Int} : ∀ x, (∀ n, 1 ≤ n → n ≤ x → f n = g n) → zsum f x = zsum g x
  | 0, _ => rfl
  | x + 1, h => by
    show zsum f x + f (x + 1) = zsum g x + g (x + 1)
    rw [zsum_congr x (fun n h1 h2 => h n h1 (by omega)), h (x + 1) (by omega) (Nat.le_refl _)]

theorem zsum_add (f g : Nat → Int) : ∀ x, zsum (fun n => f n + g n) x = zsum f x + zsum g x
  | 0 => rfl
  | x + 1 => by
    show zsum (fun n => f n + g n) x + (f (x + 1) + g (x + 1)) = (zsum f x + f (x + 1)) + (zsum g x + g (x + 1))
    rw [zsum_add f g x]; omega

/-- The Mertens function `M(x) = Σ_{n ≤ x} μ(n)`. -/
def mertens (x : Nat) : Int := zsum muNat x

theorem val_cases (a : Sym3) : val a = 1 ∨ val a = -1 ∨ val a = 0 := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- **`|M(x)| ≤ x`.** -/
theorem mertens_abs : ∀ x : Nat, -(x : Int) ≤ mertens x ∧ mertens x ≤ (x : Int)
  | 0 => ⟨by decide, by decide⟩
  | x + 1 => by
    obtain ⟨h1, h2⟩ := mertens_abs x
    show -((x + 1 : Nat) : Int) ≤ zsum muNat x + muNat (x + 1) ∧ zsum muNat x + muNat (x + 1) ≤ ((x + 1 : Nat) : Int)
    have hm : muNat (x + 1) = 1 ∨ muNat (x + 1) = -1 ∨ muNat (x + 1) = 0 := val_cases _
    change -(x : Int) ≤ zsum muNat x at h1
    change zsum muNat x ≤ (x : Int) at h2
    push_cast
    rcases hm with h | h | h <;> rw [h] <;> exact ⟨by omega, by omega⟩

/-! ## Reindexing -/

theorem lsum_remove (f : Nat → Int) : ∀ {m : List Nat}, m.Nodup → ∀ {a : Nat}, a ∈ m →
    lsum f m = f a + lsum f (m.filter (fun b => b != a))
  | [], _, _, ha => absurd ha (List.not_mem_nil)
  | b :: m, hm, a, ha => by
    have hb : b ∉ m := (List.nodup_cons.mp hm).1
    have hm' : m.Nodup := (List.nodup_cons.mp hm).2
    by_cases hba : b = a
    · subst hba
      rw [List.filter_cons, if_neg (by simp only [bne_self_eq_false, Bool.false_eq_true, not_false_eq_true])]
      have : m.filter (fun c => c != b) = m := List.filter_eq_self.mpr fun c hc => by
        simp only [bne_iff_ne, ne_eq]; exact fun h => hb (h ▸ hc)
      rw [this]; rfl
    · have ha' : a ∈ m := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hba
        · exact h
      rw [List.filter_cons, if_pos (by simp only [bne_iff_ne, ne_eq]; exact hba)]
      show f b + lsum f m = f a + (f b + lsum f (m.filter (fun c => c != a)))
      rw [lsum_remove f hm' ha']; omega

/-- **Two lists without repetition and with the same members have the same sum.** -/
theorem lsum_nodup_eq (f : Nat → Int) : ∀ {l m : List Nat}, l.Nodup → m.Nodup → (∀ a, a ∈ l ↔ a ∈ m) → lsum f l = lsum f m
  | [], m, _, _, h => by
    cases m with
    | nil => rfl
    | cons b m => exact absurd ((h b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: l, m, hl, hm, h => by
    have ha : a ∈ m := (h a).mp List.mem_cons_self
    have hal : a ∉ l := (List.nodup_cons.mp hl).1
    rw [lsum_remove f hm ha]
    show f a + lsum f l = _
    congr 1
    refine lsum_nodup_eq f (List.nodup_cons.mp hl).2 (List.Pairwise.filter _ hm) fun b => ?_
    rw [List.mem_filter]
    constructor
    · intro hb
      refine ⟨(h b).mp (List.mem_cons_of_mem a hb), ?_⟩
      simp only [bne_iff_ne, ne_eq]; exact fun e => hal (e ▸ hb)
    · rintro ⟨hb, hne⟩
      rcases List.mem_cons.mp ((h b).mpr hb) with e | e
      · simp only [bne_iff_ne, ne_eq] at hne; exact absurd e hne
      · exact e

/-- The divisors of `m` in `[1, m]`, by filtering a range. -/
def divRange (m : Nat) : List Nat := (List.range (m + 1)).filter (fun d => (d != 0) && (m % d == 0))

theorem mem_divRange {m : Nat} (hm : 0 < m) (d : Nat) : d ∈ divRange m ↔ d ∣ m := by
  unfold divRange
  rw [List.mem_filter, List.mem_range]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · rintro ⟨_, _, h⟩; exact Nat.dvd_of_mod_eq_zero h
  · intro h
    have hd : 0 < d := Nat.pos_of_dvd_of_pos h hm
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm h), by omega, Nat.mod_eq_zero_of_dvd h⟩

theorem lsum_filter_range (f : Nat → Int) (p : Nat → Bool) : ∀ k,
    lsum f ((List.range k).filter p) = rsum (fun d => if p d then f d else 0) k
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.filter_append, lsum_append, lsum_filter_range f p k]
    show rsum _ k + lsum f ([k].filter p) = rsum _ k + (if p k then f k else 0)
    congr 1
    by_cases h : p k
    · rw [List.filter_cons, if_pos h, if_pos h]; show f k + 0 = f k; omega
    · rw [List.filter_cons, if_neg h, if_neg h]; rfl

/-- **The divisor sum as a filtered range sum**: `Σ_{d ∣ m} f(d) = Σ_{d=1}^{m} [d ∣ m] f(d)`. -/
theorem dsum_eq_range (f : Nat → Int) {m : Nat} (hm : 0 < m) :
    lsum f (divList m) = zsum (fun d => if m % d = 0 then f d else 0) m := by
  rw [lsum_nodup_eq f (divList_nodup m) (List.Pairwise.filter _ (range_nodup _))
    (fun d => (mem_divList hm d).trans (mem_divRange hm d).symm)]
  rw [lsum_filter_range, rsum_succ_eq]
  rw [show ((0 != 0) && (m % 0 == 0)) = false from rfl, if_neg (by decide), Int.zero_add]
  refine zsum_congr _ fun d h1 _ => ?_
  show (if ((d != 0) && (m % d == 0)) = true then f d else 0) = if m % d = 0 then f d else 0
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, show d ≠ 0 by omega, not_false_eq_true, true_and]

/-! ## The swap -/

/-- `⌊(x+1)/d⌋ = ⌊x/d⌋ + [d ∣ x+1]`. -/
theorem div_succ (x : Nat) {d : Nat} (hd : 0 < d) :
    ((x + 1) / d : Nat) = ((x / d : Nat) : Int) + (if (x + 1) % d = 0 then 1 else 0) := by
  have hx := Nat.div_add_mod x d
  have hr := Nat.mod_lt x hd
  generalize x / d = q at hx ⊢
  generalize x % d = r at hx hr
  subst hx
  by_cases h : r + 1 = d
  · have e : d * q + r + 1 = d * (q + 1) := by rw [Nat.mul_succ, ← h]; omega
    rw [e, Nat.mul_div_cancel_left _ hd, Nat.mul_mod_right, if_pos rfl]; push_cast; rfl
  · have e : d * q + r + 1 = (r + 1) + d * q := by omega
    rw [e, Nat.add_mul_div_left _ _ hd, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      if_neg (by omega)]
    push_cast; omega

theorem swap_step (f : Nat → Int) (x : Nat) : ∀ k, k ≤ x + 1 →
    zsum (fun d => f d * (((x + 1) / d : Nat) : Int)) k =
      zsum (fun d => f d * ((x / d : Nat) : Int)) k + zsum (fun d => if (x + 1) % d = 0 then f d else 0) k
  | 0, _ => rfl
  | k + 1, hk => by
    show zsum _ k + f (k + 1) * (((x + 1) / (k + 1) : Nat) : Int) =
      (zsum _ k + f (k + 1) * ((x / (k + 1) : Nat) : Int)) + (zsum _ k + if (x + 1) % (k + 1) = 0 then f (k + 1) else 0)
    rw [swap_step f x k (by omega), div_succ x (d := k + 1) (by omega)]
    by_cases h : (x + 1) % (k + 1) = 0
    · rw [if_pos h, if_pos h, Int.mul_add, Int.mul_one]; omega
    · rw [if_neg h, if_neg h, Int.add_zero]; omega

/-- **The divisor-sum swap**: `Σ_{m=1}^{x} Σ_{d ∣ m} f(d) = Σ_{d=1}^{x} f(d)⌊x/d⌋`. -/
theorem divisor_swap (f : Nat → Int) : ∀ x,
    zsum (fun m => lsum f (divList m)) x = zsum (fun d => f d * ((x / d : Nat) : Int)) x
  | 0 => rfl
  | x + 1 => by
    show zsum (fun m => lsum f (divList m)) x + lsum f (divList (x + 1)) = _
    rw [divisor_swap f x, dsum_eq_range f (Nat.succ_pos x), swap_step f x (x + 1) (Nat.le_refl _)]
    show _ = (zsum (fun d => f d * ((x / d : Nat) : Int)) x + f (x + 1) * ((x / (x + 1) : Nat) : Int)) + _
    rw [Nat.div_eq_of_lt (Nat.lt_succ_self x)]; push_cast; rw [Int.mul_zero, Int.add_zero]

/-- **The Mertens–Möbius identity**: `Σ_{d=1}^{x} μ(d)⌊x/d⌋ = 1` for `x ≥ 1`. -/
theorem mertens_identity {x : Nat} (hx : 1 ≤ x) : zsum (fun d => muNat d * ((x / d : Nat) : Int)) x = 1 := by
  rw [← divisor_swap]
  rw [zsum_congr (g := fun m => if m = 1 then 1 else 0) x (fun m h1 _ => mobius_inversion (by omega))]
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  clear hx
  induction y with
  | zero => rfl
  | succ y ih => show zsum _ (y + 1) + (if y + 1 + 1 = 1 then 1 else 0) = 1; rw [ih, if_neg (by omega)]; rfl

end TDLean.Factor
