import TDLean.Millennium.HeckeC3Place

/-!
# Route C+: the reindexing identities `HeckeC3Place.RouteCComb p r`, choice-free

For a prime `p ≡ 1 (mod 8)` and `r < p` with `r² ≡ −1 (mod p)` (`r' = p − r`), the three finite
identities consumed by `HeckeC3Place.locDigit_of_place`, in every commutative ring `A`:

* **(C1) `wh_pairs`**: an explicit list `Ls` of labels of even length (`Ls`, `Ls_even`, `Ls_mem`) with
  `W_H(a) = Σ_{v ∈ Ls} (a(v) + a(ιv))`, `ι(x, y) = (y, −x)`, for every `σ`-invariant `a`
  (`σ(x, y) = (rx, r'y)`). Write `J(x) = ind(x)·qr(x)` (the transversal of `μ₄`-orbits of quadratic
  residues) and `G(x, t) = Σ_{c ∈ {1, r, −1, r'}} a(x, ct)`. Then
  `W_H = Σ_{x,t} J(x)J(t)G(x, t)` (`wh_eq`, `HeckeC5Orbit.trans1` in `y`), the double sum splits into
  `x < t` (pairs `G(x,t) + G(t,x)`) and `x = t` (`tri`), and by `σ`-invariance
  `a(ct, −x) = a(t, c''x)` with `c ↦ c''` a bijection of `μ₄` exchanging the classes `{1, −1}` and
  `{r, r'}` (`pair1`–`pair3`). So the block of `(x, t)` is the four labels `(x, ct)` when `x < t`
  (its `ι`-images give `G(t, x)`), and the two labels `(x, x)`, `(x, rx)` when `x = t`
  (`block_sum`). Every block has even length.
* **(C2) `axis_transfer`**: `Σ_x ind(x)(x/p)·a(0, −x) = W_π̄(a)`: reindex `x ↦ −x`, then
  `ind_r(−z) = ind_{r'}(r'z)` (`ind_neg`) and `σ`-invariance on the axis, then `z ↦ r'z`.
* **(C3) `ind_chi_sum`**: `Σ_x ind(x)(x/p) = 0`: in `ℤ`, `0 = Σ_x (x/p) = 4·Σ_x ind(x)(x/p)`
  (`trans1`), then cast.

Sums are `rsum`/`lsum` recursions and lists are built by `rlist` (no `Finset`/`Multiset`).
Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Comb

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC4 (rsum rsum_succ rsum_congr rsum_add rsum_mul_left rsum_zero rsum_cast)
open TDLean.Millennium.HeckeC5Split (chi nz qr nz_zero nz_succ chi_zero p_pos rsum_mulc)
open TDLean.Millennium.HeckeC5Orbit (sm ind WH Wpib ind_zero sm_zero trans1 qr_mulmod chi_mulmod
  qr_zero reindex mul_zero_mod)
open TDLean.Millennium.HeckeC5NT
open TDLean.Millennium.HeckeC3Pair (lsum lsum_nil lsum_cons)
open TDLean.Millennium.HeckeC3Place (SigInv RouteCComb)
open TDLean.Millennium.BSD.CF (leg sum_leg)

/-! ## 1. Lists built by recursion -/

section lists

variable {A : Type*} [CommRing A] {α : Type*}

/-- `f 0 ++ f 1 ++ ⋯ ++ f (n−1)`. -/
def rlist (f : ℕ → List α) : ℕ → List α
  | 0 => []
  | n + 1 => rlist f n ++ f n

theorem lsum_append (g : α → A) : ∀ l₁ l₂ : List α, lsum g (l₁ ++ l₂) = lsum g l₁ + lsum g l₂
  | [], l₂ => by rw [List.nil_append, lsum_nil, zero_add]
  | h :: t, l₂ => by rw [List.cons_append, lsum_cons, lsum_cons, lsum_append g t l₂, add_assoc]

theorem lsum_rlist (g : α → A) (f : ℕ → List α) :
    ∀ n, lsum g (rlist f n) = rsum (fun k => lsum g (f k)) n
  | 0 => rfl
  | n + 1 => by
    change lsum g (rlist f n ++ f n) = _
    rw [lsum_append, lsum_rlist g f n, rsum_succ]

theorem length_append' : ∀ l₁ l₂ : List α, (l₁ ++ l₂).length = l₁.length + l₂.length
  | [], l₂ => by rw [List.nil_append, List.length_nil, Nat.zero_add]
  | h :: t, l₂ => by
    rw [List.cons_append, List.length_cons, List.length_cons, length_append' t l₂, Nat.add_right_comm]

theorem rlist_even (f : ℕ → List α) :
    ∀ n, (∀ k, k < n → ∃ j, (f k).length = 2 * j) → ∃ j, (rlist f n).length = 2 * j
  | 0, _ => ⟨0, rfl⟩
  | n + 1, h => by
    obtain ⟨j, hj⟩ := rlist_even f n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    obtain ⟨i, hi⟩ := h n (Nat.lt_succ_self n)
    refine ⟨j + i, ?_⟩
    change (rlist f n ++ f n).length = _
    rw [length_append', hj, hi, Nat.mul_add]

theorem mem_append' {v : α} : ∀ l₁ l₂ : List α, List.Mem v (l₁ ++ l₂) → List.Mem v l₁ ∨ List.Mem v l₂
  | [], _, h => Or.inr h
  | x :: t, l₂, h => by
    change List.Mem v (x :: (t ++ l₂)) at h
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      rcases mem_append' t l₂ h' with e | e
      · exact Or.inl (List.Mem.tail _ e)
      · exact Or.inr e

theorem rlist_mem (P : α → Prop) (f : ℕ → List α) :
    ∀ n, (∀ k, k < n → ∀ v, List.Mem v (f k) → P v) → ∀ v, List.Mem v (rlist f n) → P v
  | 0, _, _, h => nomatch h
  | n + 1, H, v, h => by
    change List.Mem v (rlist f n ++ f n) at h
    rcases mem_append' _ _ h with e | e
    · exact rlist_mem P f n (fun k hk => H k (Nat.lt_succ_of_lt hk)) v e
    · exact H n (Nat.lt_succ_self n) v e

theorem all_nil (P : α → Prop) : ∀ v, List.Mem v ([] : List α) → P v := fun _ h => nomatch h

theorem all_cons (P : α → Prop) {h : α} {t : List α} (hh : P h) (ht : ∀ v, List.Mem v t → P v) :
    ∀ v, List.Mem v (h :: t) → P v := by
  intro v hv
  cases hv with
  | head => exact hh
  | tail _ hv' => exact ht v hv'

/-! ## 2. Splitting a square double sum along the diagonal -/

theorem dsum_succ (G : ℕ → ℕ → A) (n : ℕ) :
    rsum (fun x => rsum (fun t => G x t) (n + 1)) (n + 1)
      = rsum (fun x => rsum (fun t => G x t) n) n + rsum (fun x => G x n) n
        + rsum (fun t => G n t) n + G n n := by
  have e : rsum (fun x => rsum (fun t => G x t) (n + 1)) n
      = rsum (fun x => rsum (fun t => G x t) n + G x n) n := rsum_congr n fun x _ => rsum_succ _ n
  rw [rsum_succ, rsum_succ (fun t => G n t), e, rsum_add]
  ring

/-- `Σ_{x,t<n} F(x,t) = Σ_{x<t} (F(x,t) + F(t,x)) + Σ_x F(x,x)`. -/
theorem tri (F : ℕ → ℕ → A) : ∀ n,
    rsum (fun x => rsum (fun t => F x t) n) n
      = rsum (fun x => rsum (fun t => if x < t then F x t + F t x else if x = t then F x x else 0) n) n
  | 0 => rfl
  | n + 1 => by
    have e1 : rsum (fun x => if x < n then F x n + F n x else if x = n then F x x else 0) n
        = rsum (fun x => F x n + F n x) n := rsum_congr n fun x hx => if_pos hx
    have e2 : rsum (fun t => if n < t then F n t + F t n else if n = t then F n n else 0) n = 0 :=
      (rsum_congr n (h := fun _ => (0 : A)) fun t ht => by
        beta_reduce
        rw [if_neg (show ¬ n < t by omega), if_neg (show n ≠ t by omega)]).trans (rsum_zero n)
    have e3 : (if n < n then F n n + F n n else if n = n then F n n else 0) = F n n := by
      rw [if_neg (Nat.lt_irrefl n), if_pos (rfl : n = n)]
    rw [dsum_succ F n,
      dsum_succ (fun x t => if x < t then F x t + F t x else if x = t then F x x else 0) n, ← tri F n,
      e1, e2, e3, rsum_add]
    ring

end lists

/-! ## 3. The transversal of quadratic-residue orbits -/

section defs

variable (p r : ℕ)

theorem sm_cast {A : Type*} [CommRing A] (v : ℕ) : (sm p v : A) = ((sm p v : ℤ) : A) := by
  unfold HeckeC5Orbit.sm
  by_cases h1 : v = 0
  · rw [if_pos h1, if_pos h1, Int.cast_zero]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : 2 * v < p
    · rw [if_pos h2, if_pos h2, Int.cast_one]
    · rw [if_neg h2, if_neg h2, Int.cast_zero]

theorem qr_cast {A : Type*} [CommRing A] (v : ℕ) : (qr p v : A) = ((qr p v : ℤ) : A) := by
  unfold HeckeC5Split.qr
  by_cases h : leg p (v : ℤ) = 1
  · rw [if_pos h, if_pos h, Int.cast_one]
  · rw [if_neg h, if_neg h, Int.cast_zero]

theorem ind_cast {A : Type*} [CommRing A] (x : ℕ) : (ind p r x : A) = ((ind p r x : ℤ) : A) := by
  unfold HeckeC5Orbit.ind
  rw [sm_cast p x, sm_cast p (r * x % p), Int.cast_mul]

theorem sm01 (v : ℕ) : (sm p v : ℤ) = 0 ∨ (sm p v : ℤ) = 1 := by
  unfold HeckeC5Orbit.sm
  by_cases h1 : v = 0
  · rw [if_pos h1]; exact Or.inl rfl
  · rw [if_neg h1]
    by_cases h2 : 2 * v < p
    · rw [if_pos h2]; exact Or.inr rfl
    · rw [if_neg h2]; exact Or.inl rfl

theorem qr01 (v : ℕ) : (qr p v : ℤ) = 0 ∨ (qr p v : ℤ) = 1 := by
  unfold HeckeC5Split.qr
  by_cases h : leg p (v : ℤ) = 1
  · rw [if_pos h]; exact Or.inr rfl
  · rw [if_neg h]; exact Or.inl rfl

theorem mul01 {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) : a * b = 0 ∨ a * b = 1 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `J(x) = 1`: `x` is the orbit representative (`ind`) and a quadratic residue. -/
def jP (x : ℕ) : Prop := (ind p r x : ℤ) * qr p x = 1

instance (x : ℕ) : Decidable (jP p r x) := inferInstanceAs (Decidable ((ind p r x : ℤ) * qr p x = 1))

/-- `J(x) = ind(x)·qr(x)`. -/
def J {A : Type*} [CommRing A] (x : ℕ) : A := ind p r x * qr p x

theorem J_ite {A : Type*} [CommRing A] (x : ℕ) : (J p r x : A) = if jP p r x then 1 else 0 := by
  have hc : (J p r x : A) = (((ind p r x : ℤ) * qr p x : ℤ) : A) := by
    unfold J; rw [ind_cast (A := A) p r x, qr_cast (A := A) p x, Int.cast_mul]
  rw [hc]
  by_cases hj : jP p r x
  · rw [if_pos hj]; unfold jP at hj; rw [hj, Int.cast_one]
  · rw [if_neg hj]
    rcases mul01 (mul01 (sm01 p x) (sm01 p (r * x % p))) (qr01 p x) with h | h
    · unfold HeckeC5Orbit.ind; rw [h, Int.cast_zero]
    · exact absurd h hj

theorem jP_ne {x : ℕ} (h : jP p r x) : x ≠ 0 ∧ x < p := by
  unfold jP HeckeC5Orbit.ind HeckeC5Orbit.sm at h
  by_cases h1 : x = 0
  · rw [if_pos h1, zero_mul, zero_mul] at h; exact absurd h (by decide)
  · by_cases h2 : 2 * x < p
    · exact ⟨h1, by omega⟩
    · rw [if_neg h1, if_neg h2, zero_mul, zero_mul] at h; exact absurd h (by decide)

/-- `G(x, t) = Σ_{c ∈ μ₄} a(x, c t)`. -/
def G {A : Type*} [CommRing A] (a : ℕ → ℕ → A) (x t : ℕ) : A :=
  a x t + a x (r * t % p) + a x ((p - 1) * t % p) + a x ((p - r) * t % p)

/-- The block of `(x, t)`: four labels `(x, ct)` if `x < t`, two labels `(x, x)`, `(x, rx)` if `x = t`. -/
def block (x t : ℕ) : List (ℕ × ℕ) :=
  if jP p r x ∧ jP p r t ∧ x < t then
    [(x, t), (x, r * t % p), (x, (p - 1) * t % p), (x, (p - r) * t % p)]
  else if jP p r x ∧ x = t then [(x, x), (x, r * x % p)] else []

/-- **The pair list** (one label from each pair `{O, ιO}` of `μ₄`-orbits in `H`). -/
def Ls : List (ℕ × ℕ) := rlist (fun x => rlist (fun t => block p r x t) p) p

/-- The summand `a(v) + a(ιv)`. -/
def Φ {A : Type*} [CommRing A] (a : ℕ → ℕ → A) (v : ℕ × ℕ) : A := a v.1 v.2 + a v.2 ((p - 1) * v.1 % p)

theorem block_even (x t : ℕ) : ∃ j, (block p r x t).length = 2 * j := by
  unfold block
  by_cases c1 : jP p r x ∧ jP p r t ∧ x < t
  · rw [if_pos c1]; exact ⟨2, rfl⟩
  · rw [if_neg c1]
    by_cases c2 : jP p r x ∧ x = t
    · rw [if_pos c2]; exact ⟨1, rfl⟩
    · rw [if_neg c2]; exact ⟨0, rfl⟩

theorem Ls_even : ∃ k, (Ls p r).length = 2 * k :=
  rlist_even _ p fun x _ => rlist_even _ p fun t _ => block_even p r x t

theorem Ls_mem (hp0 : 0 < p) :
    ∀ v, List.Mem v (Ls p r) → v.1 < p ∧ v.2 < p ∧ (v.1 ≠ 0 ∨ v.2 ≠ 0) := by
  refine rlist_mem _ _ p fun x _ => rlist_mem _ _ p fun t ht => ?_
  unfold block
  by_cases c1 : jP p r x ∧ jP p r t ∧ x < t
  · rw [if_pos c1]
    obtain ⟨hx0, hx⟩ := jP_ne p r c1.1
    exact all_cons _ ⟨hx, ht, Or.inl hx0⟩ (all_cons _ ⟨hx, Nat.mod_lt _ hp0, Or.inl hx0⟩
      (all_cons _ ⟨hx, Nat.mod_lt _ hp0, Or.inl hx0⟩ (all_cons _ ⟨hx, Nat.mod_lt _ hp0, Or.inl hx0⟩
        (all_nil _))))
  · rw [if_neg c1]
    by_cases c2 : jP p r x ∧ x = t
    · rw [if_pos c2]
      obtain ⟨hx0, hx⟩ := jP_ne p r c2.1
      exact all_cons _ ⟨hx, hx, Or.inl hx0⟩ (all_cons _ ⟨hx, Nat.mod_lt _ hp0, Or.inl hx0⟩ (all_nil _))
    · rw [if_neg c2]; exact all_nil _

end defs

/-! ## 4. The identities -/

section main

variable {A : Type} [CommRing A] {p r : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hrp : r < p)
  (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1)
include hp h8 hrp hr

section pair

variable {a : ℕ → ℕ → A} (ha : SigInv p r a) {x t : ℕ} (hx : x < p) (ht : t < p) (ht0 : t ≠ 0)
include ha hx ht ht0

/-- `a(rt, −x) = a(t, r'x)`. -/
theorem pair1 : a (r * t % p) ((p - 1) * x % p) = a t ((p - r) * x % p) := by
  have hp0 := p_pos hp
  have h := ha t ((p - r) * x % p) ht (Nat.mod_lt _ hp0) (Or.inl ht0)
  rwa [mm_red hp0 (cg_r'r' hrp hr) x] at h

/-- `a(−t, −x) = a(t, x)`. -/
theorem pair2 : a ((p - 1) * t % p) ((p - 1) * x % p) = a t x := by
  have hp0 := p_pos hp
  have h1 := ha t x ht hx (Or.inl ht0)
  have h2 := ha (r * t % p) ((p - r) * x % p) (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0)
    (Or.inl (mul_mod_ne_zero hp (not_dvd_r hp hr) ht0 ht))
  rw [mm_red hp0 (cg_rr hrp hr) t, mm_red hp0 (cg_r'r' hrp hr) x] at h2
  exact h2.trans h1

/-- `a(r't, −x) = a(t, rx)`. -/
theorem pair3 : a ((p - r) * t % p) ((p - 1) * x % p) = a t (r * x % p) := by
  have hp0 := p_pos hp
  have h := ha ((p - r) * t % p) ((p - 1) * x % p) (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0)
    (Or.inl (mul_mod_ne_zero hp (not_dvd_r hp (r'_sq hrp hr)) ht0 ht))
  rw [mm_red hp0 (cg_rr' hrp hr) t, one_mul_mod ht, mm_red hp0 (cg_r'm1 hrp hr) x] at h
  exact h.symm

end pair

/-- **The block sums**: `Σ_{v ∈ block(x,t)} (a(v) + a(ιv))` is `J(x)J(t)G(x,t) + J(t)J(x)G(t,x)` for
`x < t`, `J(x)J(x)G(x,x)` for `x = t`, and `0` otherwise. -/
theorem block_sum {a : ℕ → ℕ → A} (ha : SigInv p r a) {x t : ℕ} (hx : x < p) (ht : t < p) :
    lsum (Φ p a) (HeckeC3Comb.block p r x t)
      = if x < t then J p r x * (J p r t * G p r a x t) + J p r t * (J p r x * G p r a t x)
        else if x = t then J p r x * (J p r x * G p r a x x) else 0 := by
  rw [J_ite p r x, J_ite p r t]
  unfold block
  by_cases c1 : jP p r x ∧ jP p r t ∧ x < t
  · rw [if_pos c1, if_pos c1.2.2, if_pos c1.1, if_pos c1.2.1]
    have hx0 := (jP_ne p r c1.1).1
    have ht0 := (jP_ne p r c1.2.1).1
    simp only [lsum_cons, lsum_nil, Φ]
    rw [pair1 hp h8 hrp hr ha hx ht ht0, pair2 hp h8 hrp hr ha hx ht ht0, pair3 hp h8 hrp hr ha hx ht ht0]
    unfold G; ring
  · rw [if_neg c1]
    by_cases c2 : jP p r x ∧ x = t
    · obtain ⟨hj, hxt⟩ := c2
      subst hxt
      rw [if_pos ⟨hj, rfl⟩, if_neg (Nat.lt_irrefl x), if_pos (rfl : x = x), if_pos hj]
      have hx0 := (jP_ne p r hj).1
      simp only [lsum_cons, lsum_nil, Φ]
      rw [pair1 hp h8 hrp hr ha hx hx hx0]
      unfold G; ring
    · rw [if_neg c2, lsum_nil]
      by_cases h1 : x < t
      · rw [if_pos h1]
        by_cases jx : jP p r x
        · have jt : ¬ jP p r t := fun jt => c1 ⟨jx, jt, h1⟩
          rw [if_neg jt]; ring
        · rw [if_neg jx]; ring
      · rw [if_neg h1]
        by_cases h2 : x = t
        · subst h2
          have jx : ¬ jP p r x := fun jx => c2 ⟨jx, rfl⟩
          rw [if_pos (rfl : x = x), if_neg jx]; ring
        · rw [if_neg h2]

/-- **`W_H = Σ_{x,t} J(x)J(t)G(x, t)`** (orbit transversal in the second coordinate). -/
theorem wh_eq (a : ℕ → ℕ → A) :
    WH p r a = rsum (fun x => rsum (fun t => J p r x * (J p r t * G p r a x t)) p) p := by
  have lr := leg_r hp h8 hr
  have lr' := leg_r' hp h8 hrp.le hr
  have lm1 := leg_pm1 hp h8
  unfold HeckeC5Orbit.WH
  refine rsum_congr p fun x _ => ?_
  have inner : rsum (fun y => qr p y * a x y) p = rsum (fun t => J p r t * G p r a x t) p := by
    rw [rsum_congr p (h := fun y => nz y * (qr p y * a x y)) (fun y _ => by
        beta_reduce
        rcases Nat.eq_zero_or_pos y with h | h
        · rw [h, qr_zero hp, nz_zero]; ring
        · obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
          rw [nz_succ, one_mul]),
      trans1 hp h8 hrp hr (fun y => qr p y * a x y)]
    refine rsum_congr p fun t _ => ?_
    beta_reduce
    rw [qr_mulmod hp h8 hrp hr lr, qr_mulmod hp h8 hrp hr lm1, qr_mulmod hp h8 hrp hr lr']
    unfold J G; ring
  rw [rsum_congr p (h := fun y => (ind p r x * qr p x) * (qr p y * a x y)) (fun y _ => by ring),
    rsum_mul_left, inner, ← rsum_mul_left]
  rfl

/-- **(C1)** `W_H(a) = Σ_{v ∈ Ls} (a(v) + a(ιv))` for `σ`-invariant `a`. -/
theorem wh_pairs (a : ℕ → ℕ → A) (ha : SigInv p r a) :
    WH p r a = lsum (fun v => a v.1 v.2 + a v.2 ((p - 1) * v.1 % p)) (Ls p r) := by
  change WH p r a = lsum (Φ p a) (Ls p r)
  rw [wh_eq hp h8 hrp hr, tri, Ls, lsum_rlist]
  refine rsum_congr p fun x hx => ?_
  rw [lsum_rlist]
  exact rsum_congr p fun t ht => (block_sum hp h8 hrp hr ha hx ht).symm

/-- `ind_r(−z) = ind_{r'}(r'z)`. -/
theorem ind_neg (z : ℕ) : (ind p r ((p - 1) * z % p) : A) = ind p (p - r) ((p - r) * z % p) := by
  have hp0 := p_pos hp
  unfold HeckeC5Orbit.ind
  rw [mm_red hp0 (cg_rm1 hrp hr) z, mm_red hp0 (cg_r'r' hrp hr) z, mul_comm]

/-- **(C2)** the axis transfer `Σ_x ind(x)(x/p)·a(0, −x) = W_π̄(a)`. -/
theorem axis_transfer (a : ℕ → ℕ → A) (ha : SigInv p r a) :
    rsum (fun x => ind p r x * (chi p x * a 0 ((p - 1) * x % p))) p = Wpib p r a := by
  have hp0 := p_pos hp
  have lr' := leg_r' hp h8 hrp.le hr
  have lm1 := leg_pm1 hp h8
  rw [rsum_congr p (h := fun x => (ind p r x * chi p x) * (fun y => a 0 y) ((p - 1) * x % p))
      (fun x _ => by beta_reduce; ring),
    reindex hp h8 hrp hr (not_dvd_pm1 hp) (cg_m1m1 hrp hr) (fun x => (ind p r x : A) * chi p x)
      (fun y => a 0 y)]
  unfold HeckeC5Orbit.Wpib
  rw [← rsum_mulc hp (not_dvd_r hp (r'_sq hrp hr))
    (fun y => (ind p (p - r) y : A) * (chi p y * a 0 y))]
  refine rsum_congr p fun z hz => ?_
  beta_reduce
  rw [chi_mulmod hp h8 hrp hr lm1, ind_neg hp h8 hrp hr, chi_mulmod hp h8 hrp hr lr']
  by_cases hz0 : z = 0
  · subst hz0; rw [mul_zero_mod]; ring
  · have hs := ha 0 z hp0 hz (Or.inr hz0)
    rw [mul_zero_mod] at hs
    rw [hs]; ring

/-- **(C3)** `Σ_x ind(x)(x/p) = 0`. -/
theorem ind_chi_sum : rsum (fun x => (ind p r x : A) * chi p x) p = 0 := by
  have lr := leg_r hp h8 hr
  have lr' := leg_r' hp h8 hrp.le hr
  have lm1 := leg_pm1 hp h8
  -- in `ℤ`
  have hZ : rsum (fun x => (ind p r x : ℤ) * chi p x) p = 0 := by
    have h4 : rsum (fun x => (nz x : ℤ) * chi p x) p = 4 * rsum (fun x => (ind p r x : ℤ) * chi p x) p := by
      rw [trans1 hp h8 hrp hr (fun x => (chi p x : ℤ)), ← rsum_mul_left]
      refine rsum_congr p fun x _ => ?_
      beta_reduce
      rw [chi_mulmod hp h8 hrp hr lr, chi_mulmod hp h8 hrp hr lm1, chi_mulmod hp h8 hrp hr lr']
      ring
    have h0 : rsum (fun x => (nz x : ℤ) * chi p x) p = 0 := by
      rw [rsum_congr p (h := fun x => (chi p x : ℤ)) (fun x _ => by
          beta_reduce
          rcases Nat.eq_zero_or_pos x with h | h
          · rw [h, chi_zero hp, nz_zero, zero_mul]
          · obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
            rw [nz_succ, one_mul])]
      exact (rsum_cast (R := ℤ) (fun x => leg p (x : ℤ)) p).trans (by rw [sum_leg hp, Int.cast_zero])
    rw [h0] at h4
    omega
  rw [rsum_congr p (h := fun x => (((ind p r x : ℤ) * chi p x : ℤ) : A)) (fun x _ => by
      beta_reduce
      rw [ind_cast (A := A) p r x, Int.cast_mul]; rfl),
    rsum_cast (fun x => (ind p r x : ℤ) * chi p x) p]
  have hS : BSD.CF.sumZ (fun x => (ind p r x : ℤ) * chi p x) p = 0 := by
    have h := rsum_cast (R := ℤ) (fun x => (ind p r x : ℤ) * chi p x) p
    rw [Int.cast_id] at h
    rw [← h]
    exact (rsum_congr p fun x _ => Int.cast_id).trans hZ
  rw [hS, Int.cast_zero]

/-- **`RouteCComb p r`** for every prime `p ≡ 1 (mod 8)` and `r < p` with `r² ≡ −1 (mod p)`. -/
theorem routeCComb : RouteCComb p r := by
  obtain ⟨k, hk⟩ := Ls_even p r
  exact ⟨⟨Ls p r, k, hk, Ls_mem p r (p_pos hp), fun A _ a ha => wh_pairs hp h8 hrp hr a ha⟩,
    fun A _ a ha => axis_transfer hp h8 hrp hr a ha, fun A _ => ind_chi_sum hp h8 hrp hr⟩

end main

/-- `RouteCComb` in the form consumed by `HeckeC3Place.birch_mod32_of_placeAt2`. -/
theorem routeCComb_all {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) :
    ∀ r, r < p → (p : ℤ) ∣ (r : ℤ) ^ 2 + 1 → RouteCComb p r :=
  fun _ hrp hr => routeCComb hp h8 hrp hr

end TDLean.Millennium.HeckeC3Comb

/-! ## Axiom audit -/

/-- info: 'TDLean.Millennium.HeckeC3Comb.tri' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Comb.tri

/-- info: 'TDLean.Millennium.HeckeC3Comb.Ls_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Comb.Ls_mem

/-- info: 'TDLean.Millennium.HeckeC3Comb.wh_pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Comb.wh_pairs

/-- info: 'TDLean.Millennium.HeckeC3Comb.axis_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Comb.axis_transfer

/-- info: 'TDLean.Millennium.HeckeC3Comb.ind_chi_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Comb.ind_chi_sum

/-- info: 'TDLean.Millennium.HeckeC3Comb.routeCComb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Comb.routeCComb

/-- info: 'TDLean.Millennium.HeckeC3Comb.routeCComb_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Comb.routeCComb_all
