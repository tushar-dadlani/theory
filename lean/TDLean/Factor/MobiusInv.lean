/-
  TDLean.Factor.MobiusInv -- **Möbius inversion** `Σ_{d ∣ N} μ(d) = [N = 1]`.

  The sub-graphs `d ≤ g` of a graph over the first `n` primes are listed coordinate by coordinate
  (`subs e n`: all exponent vectors `v ≤ e` vanishing from `n` on). Since `μ` is a product of INF values,
  the sum factorises: `Σ_{d ≤ g} μ(d) = ∏_{i<n} Σ_{k ≤ gᵢ} val(symOf k)`, and each factor is `1` if `gᵢ = 0`
  and `1 − 1 + 0 + ⋯ = 0` otherwise (`sum_symOf`).

  * `mobius_graph`: `Σ_{v ∈ subs e n} μ(gOf n v) = [e vanishes below n]`.
  * `divList N`: the divisors of `N ≥ 1`, without repetition (`mem_divList`, `divList_nodup`).
  * **`mobius_inversion`**: `Σ_{d ∈ divList N} μ(d) = if N = 1 then 1 else 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Factor.MobiusCore

namespace TDLean.Factor

open TDLean.NumberTheory INF

/-! ## List sums -/

def lsum {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | a :: l => f a + lsum f l

theorem lsum_append {α : Type} (f : α → Int) : ∀ l m : List α, lsum f (l ++ m) = lsum f l + lsum f m
  | [], m => by show lsum f m = 0 + lsum f m; omega
  | a :: l, m => by show f a + lsum f (l ++ m) = (f a + lsum f l) + lsum f m; rw [lsum_append f l m]; omega

theorem lsum_flatMap {α β : Type} (f : β → Int) (g : α → List β) :
    ∀ l : List α, lsum f (l.flatMap g) = lsum (fun a => lsum f (g a)) l
  | [] => rfl
  | a :: l => by
    show lsum f (g a ++ l.flatMap g) = lsum f (g a) + lsum (fun a => lsum f (g a)) l
    rw [lsum_append, lsum_flatMap f g l]

theorem lsum_map {α β : Type} (f : β → Int) (g : α → β) : ∀ l : List α, lsum f (l.map g) = lsum (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by show f (g a) + lsum f (l.map g) = f (g a) + lsum (fun a => f (g a)) l; rw [lsum_map f g l]

theorem lsum_mul_left {α : Type} (c : Int) (f : α → Int) : ∀ l : List α, lsum (fun a => c * f a) l = c * lsum f l
  | [] => by show (0 : Int) = c * 0; rw [Int.mul_zero]
  | a :: l => by show c * f a + lsum (fun a => c * f a) l = c * (f a + lsum f l); rw [lsum_mul_left c f l, Int.mul_add]

theorem lsum_mul_right {α : Type} (c : Int) (f : α → Int) : ∀ l : List α, lsum (fun a => f a * c) l = lsum f l * c
  | [] => by show (0 : Int) = 0 * c; rw [Int.zero_mul]
  | a :: l => by show f a * c + lsum (fun a => f a * c) l = (f a + lsum f l) * c; rw [lsum_mul_right c f l, Int.add_mul]

theorem lsum_congr {α : Type} {f g : α → Int} : ∀ l : List α, (∀ a, a ∈ l → f a = g a) → lsum f l = lsum g l
  | [], _ => rfl
  | a :: l, h => by
    show f a + lsum f l = g a + lsum g l
    rw [h a (List.mem_cons_self), lsum_congr l (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- `Σ_{k ≤ e} val(symOf k) = [e = 0]`. -/
theorem sum_symOf : ∀ e : Nat, lsum (fun k => val (symOf k)) (List.range (e + 1)) = if e = 0 then 1 else 0
  | 0 => rfl
  | e + 1 => by
    rw [List.range_succ, lsum_append]
    rw [sum_symOf e]
    show (if e = 0 then (1 : Int) else 0) + (val (symOf (e + 1)) + 0) = if e + 1 = 0 then 1 else 0
    rw [if_neg (Nat.succ_ne_zero e)]
    cases e with
    | zero => rfl
    | succ k => rw [if_neg (Nat.succ_ne_zero k)]; rfl

/-! ## Sub-graphs -/

/-- `v` with the value `k` at index `n`. -/
def setAt (v : Nat → Nat) (n k : Nat) : Nat → Nat := fun i => if i = n then k else v i

/-- All exponent vectors `v ≤ e` vanishing from `n` on. -/
def subs (e : Nat → Nat) : Nat → List (Nat → Nat)
  | 0 => [fun _ => 0]
  | n + 1 => (subs e n).flatMap (fun v => (List.range (e n + 1)).map (fun k => setAt v n k))

theorem subs_vanish (e : Nat → Nat) : ∀ n v, v ∈ subs e n → ∀ i, n ≤ i → v i = 0
  | 0, v, hv, i, _ => by
    have : v = fun _ => 0 := List.mem_singleton.mp hv
    rw [this]
  | n + 1, v, hv, i, hi => by
    obtain ⟨w, hw, hv'⟩ := List.mem_flatMap.mp hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv'
    show (if i = n then k else w i) = 0
    rw [if_neg (by omega)]; exact subs_vanish e n w hw i (by omega)

theorem subs_le (e : Nat → Nat) : ∀ n v, v ∈ subs e n → ∀ i, v i ≤ e i
  | 0, v, hv, i => by
    have : v = fun _ => 0 := List.mem_singleton.mp hv
    rw [this]; exact Nat.zero_le _
  | n + 1, v, hv, i => by
    obtain ⟨w, hw, hv'⟩ := List.mem_flatMap.mp hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv'
    show (if i = n then k else w i) ≤ e i
    by_cases h : i = n
    · rw [if_pos h, h]; exact Nat.le_of_lt_succ (List.mem_range.mp hk)
    · rw [if_neg h]; exact subs_le e n w hw i

/-- The graph of a vector, over the first `n` primes. -/
def gOf (n : Nat) (v : Nat → Nat) : FactorGraph :=
  FactorGraph.mk ⟨fun i => if i < n then v i else 0, n, fun i h => by
    show (if i < n then v i else 0) = 0; rw [if_neg (by omega)]⟩

theorem exp_gOf (n : Nat) (v : Nat → Nat) (i : Nat) : FactorGraph.exp (gOf n v) i = if i < n then v i else 0 := rfl

theorem gOf_setAt {n : Nat} {v : Nat → Nat} (hv : ∀ i, n ≤ i → v i = 0) (k : Nat) :
    gOf (n + 1) (setAt v n k) = gOf n v * FactorGraph.single n k := FactorGraph.ext fun i => by
  rw [FactorGraph.exp_mul', exp_gOf, exp_gOf, FactorGraph.exp_single]
  show (if i < n + 1 then (if i = n then k else v i) else 0) = (if i < n then v i else 0) + (if i = n then k else 0)
  by_cases h1 : i < n
  · rw [if_pos (by omega), if_neg (by omega), if_pos h1, if_neg (by omega), Nat.add_zero]
  · by_cases h2 : i = n
    · rw [if_pos (by omega), if_pos h2, if_neg h1, if_pos h2, Nat.zero_add]
    · rw [if_neg (by omega), if_neg h1, if_neg h2]

theorem mu_gOf_setAt {n : Nat} {v : Nat → Nat} (hv : ∀ i, n ≤ i → v i = 0) (k : Nat) :
    FactorGraph.mu (gOf (n + 1) (setAt v n k)) = FactorGraph.mu (gOf n v) * val (symOf k) := by
  rw [gOf_setAt hv k, FactorGraph.mu_mul_disjoint (fun i => by
    rw [exp_gOf, FactorGraph.exp_single]
    by_cases h : i < n
    · exact Or.inr (by rw [if_neg (by omega)])
    · exact Or.inl (by rw [if_neg h]))]
  show FactorGraph.mu (gOf n v) * val (FactorGraph.muSym (FactorGraph.single n k)) = _
  rw [FactorGraph.muSym_single]

/-- **Möbius inversion on graphs**: `Σ_{d ≤ g} μ(d) = [g = 1]` over the first `n` primes. -/
theorem mobius_graph (e : Nat → Nat) : ∀ n, lsum (fun v => FactorGraph.mu (gOf n v)) (subs e n) =
    if (∀ i, i < n → e i = 0) then 1 else 0
  | 0 => by
    show FactorGraph.mu (gOf 0 (fun _ => 0)) + 0 = _
    rw [if_pos (fun i h => absurd h (Nat.not_lt_zero i))]
    have : gOf 0 (fun _ => 0) = 1 := FactorGraph.ext fun i => by rw [exp_gOf, if_neg (Nat.not_lt_zero i)]; rfl
    rw [this, FactorGraph.mu_one]; rfl
  | n + 1 => by
    show lsum _ ((subs e n).flatMap _) = _
    rw [lsum_flatMap]
    rw [lsum_congr (g := fun v => FactorGraph.mu (gOf n v) * (if e n = 0 then 1 else 0)) _ (fun v hv => by
      rw [lsum_map]
      rw [lsum_congr (g := fun k => FactorGraph.mu (gOf n v) * val (symOf k)) _ (fun k _ => mu_gOf_setAt (subs_vanish e n v hv) k)]
      rw [lsum_mul_left, sum_symOf])]
    rw [lsum_mul_right, mobius_graph e n]
    by_cases h0 : e n = 0
    · rw [if_pos h0, Int.mul_one]
      by_cases hall : ∀ i, i < n → e i = 0
      · rw [if_pos hall, if_pos (fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact hall i h
          · rw [h]; exact h0)]
      · rw [if_neg hall, if_neg (fun h => hall (fun i hi => h i (Nat.lt_succ_of_lt hi)))]
    · rw [if_neg h0, Int.mul_zero, if_neg (fun h => h0 (h n (Nat.lt_succ_self n)))]

/-! ## Membership and no repetition -/

theorem mem_subs (e : Nat → Nat) : ∀ n (v : Nat → Nat), (∀ i, v i ≤ e i) → (∀ i, n ≤ i → v i = 0) → v ∈ subs e n
  | 0, v, _, hz => by
    have : v = fun _ => 0 := funext fun i => hz i (Nat.zero_le i)
    rw [this]; exact List.mem_singleton.mpr rfl
  | n + 1, v, hle, hz => by
    have hw : (fun i => if i = n then 0 else v i) ∈ subs e n :=
      mem_subs e n _ (fun i => by show (if i = n then 0 else v i) ≤ e i; split; exact Nat.zero_le _; exact hle i)
        (fun i hi => by
          show (if i = n then 0 else v i) = 0
          by_cases h : i = n
          · rw [if_pos h]
          · rw [if_neg h]; exact hz i (by omega))
    refine List.mem_flatMap.mpr ⟨_, hw, List.mem_map.mpr ⟨v n, List.mem_range.mpr (Nat.lt_succ_of_le (hle n)), ?_⟩⟩
    funext i
    show (if i = n then v n else (if i = n then 0 else v i)) = v i
    by_cases h : i = n
    · rw [if_pos h, h]
    · rw [if_neg h, if_neg h]

/-- `[a]` has no repetition (Lean core; Mathlib's `List.nodup_singleton`). -/
private theorem nodup_singleton' {α : Type} (a : α) : [a].Nodup :=
  List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

/-- An injective-on-`l` map keeps `l` without repetition (Mathlib's `List.Nodup.map_on`). -/
private theorem nodup_map_on' {α β : Type} {f : α → β} {l : List α}
    (H : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (h : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (h.imp_of_mem fun ha hb hne heq => hne (H _ ha _ hb heq))

/-- `List.range n` has no repetition (mathlib's `List.nodup_range` uses choice). -/
theorem range_nodup : ∀ n, (List.range n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [List.range_succ]
    refine List.nodup_append.mpr ⟨range_nodup n, nodup_singleton' n, fun x hx y hy hxy => ?_⟩
    have h1 := List.mem_range.mp hx
    have h2 := List.mem_singleton.mp hy
    omega

theorem subs_nodup (e : Nat → Nat) : ∀ n, (subs e n).Nodup
  | 0 => nodup_singleton' _
  | n + 1 => by
    refine List.pairwise_flatMap.mpr ⟨fun v _ => ?_, ?_⟩
    · refine nodup_map_on' (fun k _ k' _ h => ?_) (range_nodup _)
      have := congrFun h n
      simp only [setAt] at this
      exact this
    · refine List.Pairwise.imp_of_mem ?_ (subs_nodup e n)
      intro v w hv hw hne
      intro x hx y hx' hxy
      subst hxy
      refine hne ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k', _, hk⟩ := List.mem_map.mp hx'
      funext i
      by_cases h : n ≤ i
      · rw [subs_vanish e n v hv i h, subs_vanish e n w hw i h]
      · have := congrFun hk i
        simp only [setAt, if_neg (show i ≠ n by omega)] at this
        exact this.symm

/-! ## Divisors of a positive integer -/

open FactorGraph in
theorem ofNat_stage {N : Nat} (hN : 0 < N) : InStage N (ofNat N) := fun i hi => by
  by_cases h : exp (ofNat N) i = 0
  · exact h
  · exfalso
    have hd := ZGraph.prime_dvd_eval (a := ofNat N) (i := i) (by omega)
    rw [eval_ofNat N hN] at hd
    have := Nat.le_of_dvd hN hd
    have := nthPrime_ge i
    omega

/-- **The divisors of `N`**, as the values of its sub-graphs. -/
def divList (N : Nat) : List Nat := (subs (FactorGraph.exp (FactorGraph.ofNat N)) N).map (fun v => FactorGraph.eval (gOf N v))

open FactorGraph in
theorem gOf_extends {N : Nat} {v : Nat → Nat} (hv : v ∈ subs (exp (ofNat N)) N) : Extends (gOf N v) (ofNat N) := fun i => by
  rw [exp_gOf]; split
  · exact subs_le _ N v hv i
  · exact Nat.zero_le _

open FactorGraph in
/-- **`d ∈ divList N ↔ d ∣ N`.** -/
theorem mem_divList {N : Nat} (hN : 0 < N) (d : Nat) : d ∈ divList N ↔ d ∣ N := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    have := (extends_iff_dvd_eval _ _).mp (gOf_extends hv)
    rwa [eval_ofNat N hN] at this
  · intro h
    have hd : 0 < d := Nat.pos_of_dvd_of_pos h hN
    have hx : Extends (ofNat d) (ofNat N) := (extends_iff_dvd_eval _ _).mpr (by rw [eval_ofNat d hd, eval_ofNat N hN]; exact h)
    have hst := ofNat_stage hN
    refine List.mem_map.mpr ⟨fun i => exp (ofNat d) i, mem_subs _ N _ hx (fun i hi => Nat.le_zero.mp (hst i hi ▸ hx i)), ?_⟩
    have : gOf N (fun i => exp (ofNat d) i) = ofNat d := ext fun i => by
      rw [exp_gOf]; split
      · rfl
      · exact (Nat.le_zero.mp (hst i (by omega) ▸ hx i)).symm
    rw [this, eval_ofNat d hd]

open FactorGraph in
/-- The divisors are listed **without repetition**. -/
theorem divList_nodup (N : Nat) : (divList N).Nodup := by
  refine nodup_map_on' (fun v hv w hw h => ?_) (subs_nodup _ N)
  have hg := eval_injective h
  funext i
  by_cases hi : i < N
  · have := congrArg (fun g => exp g i) hg
    simp only [exp_gOf, if_pos hi] at this
    exact this
  · rw [subs_vanish _ N v hv i (by omega), subs_vanish _ N w hw i (by omega)]

open FactorGraph in
/-- **Möbius inversion**: `Σ_{d ∣ N} μ(d) = [N = 1]` for `N ≥ 1`. -/
theorem mobius_inversion {N : Nat} (hN : 0 < N) : lsum muNat (divList N) = if N = 1 then 1 else 0 := by
  unfold divList
  rw [lsum_map]
  rw [lsum_congr (g := fun v => mu (gOf N v)) _ (fun v _ => by
    show mu (ofNat (eval (gOf N v))) = mu (gOf N v); rw [ZGraph.ofNat_eval])]
  rw [mobius_graph]
  have hst := ofNat_stage hN
  by_cases h1 : N = 1
  · rw [if_pos h1, if_pos]
    intro i _
    subst h1
    rw [show ofNat 1 = 1 from eval_injective (by rw [eval_ofNat 1 Nat.one_pos, eval_one])]; rfl
  · rw [if_neg h1, if_neg]
    intro hall
    have : ofNat N = 1 := ext fun i => by
      by_cases hi : i < N
      · exact hall i hi
      · exact hst i (by omega)
    have := eval_ofNat N hN
    rw [‹ofNat N = 1›, eval_one] at this
    exact h1 this.symm

end TDLean.Factor
