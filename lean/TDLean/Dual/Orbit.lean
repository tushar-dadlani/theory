/-
  TDLean.Dual.Orbit -- **Dual boundary emergence, phase A: the multiplicative progression**.

  A group (laws as equations, no commutativity assumed) and an element `p`.
  * `zpow`: integer powers; `zpow_add` (`P01` groundwork).
  * **P01** `zpow_inj`: if `p` has infinite order, `k ↦ pᵏ` is injective on `Int`.
  * **P02** `no_finite_orbit`: if `p` has infinite order, `T x = p·x` has no nonempty finite
    forward-invariant subset. A finite subset is an enumeration `f : Fin m → G`; invariance is given as
    data, a map `σ : Fin m → Fin m` with `f (σ i) = T (f i)` (closure as an operation, not a bare `∈`).
  * **P03** `inv_fwd`, `inv_bwd`, `inv_T`: inversion exchanges the forward path `pⁿ` and the inverse path
    `p⁻ⁿ`, and conjugates `T` into right multiplication by `p⁻¹` (left multiplication when commutative).
  * **P04** `finite_orbit_of_order`: if `pᵏ⁺¹ = 1` the powers `p⁰ … pᵏ` form a finite invariant subset;
    `bool_counterexample` is a concrete group where this happens.
  * **P05** `mul_hom_one`, `left_mul_hom`: a multiplicative map preserves `1`, so `x ↦ p·x` is
    multiplicative only when `p = 1`.

  Pigeonhole is proved here directly (`pigeon`), by a decidable search on `Nat`.
-/

namespace TDLean.Dual

/-- A group, with its laws as equations. -/
structure Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

namespace Grp

variable {G : Type} (g : Grp G)

theorem cancel_left {a x y : G} (h : g.mul a x = g.mul a y) : x = y := by
  have := congrArg (g.mul (g.inv a)) h
  rwa [← g.mul_assoc, ← g.mul_assoc, g.inv_mul, g.one_mul, g.one_mul] at this

theorem cancel_right {a x y : G} (h : g.mul x a = g.mul y a) : x = y := by
  have := congrArg (fun z => g.mul z (g.inv a)) h
  simp only at this
  rwa [g.mul_assoc, g.mul_assoc, g.mul_inv, g.mul_one, g.mul_one] at this

theorem inv_unique {a b : G} (h : g.mul a b = g.one) : g.inv a = b := by
  apply g.cancel_left (a := a); rw [g.mul_inv, h]

theorem inv_inv (a : G) : g.inv (g.inv a) = a := g.inv_unique (g.inv_mul a)

theorem inv_mul_rev (a b : G) : g.inv (g.mul a b) = g.mul (g.inv b) (g.inv a) := by
  apply g.inv_unique
  rw [g.mul_assoc, ← g.mul_assoc b, g.mul_inv, g.one_mul, g.mul_inv]

theorem inv_one : g.inv g.one = g.one := g.inv_unique (g.one_mul _)

/-- Natural powers `pⁿ = p·…·p`. -/
def npow (g : Grp G) (p : G) : Nat → G
  | 0 => g.one
  | n + 1 => g.mul p (npow g p n)

/-- Integer powers. -/
def zpow (g : Grp G) (p : G) : Int → G
  | .ofNat n => g.npow p n
  | .negSucc n => g.inv (g.npow p (n + 1))

theorem npow_succ' (p : G) : ∀ n, g.npow p (n + 1) = g.mul (g.npow p n) p
  | 0 => by simp only [npow]; rw [g.mul_one, g.one_mul]
  | n + 1 => by
    show g.mul p (g.npow p (n + 1)) = g.mul (g.mul p (g.npow p n)) p
    rw [npow_succ' p n, g.mul_assoc]

theorem npow_add (p : G) (m : Nat) : ∀ n, g.npow p (m + n) = g.mul (g.npow p m) (g.npow p n)
  | 0 => by simp only [npow, Nat.add_zero]; rw [g.mul_one]
  | n + 1 => by
    rw [← Nat.add_assoc, npow_succ', npow_add p m n, npow_succ', g.mul_assoc]

theorem npow_comm (p : G) (n : Nat) : g.mul p (g.npow p n) = g.mul (g.npow p n) p := by
  rw [← npow_succ']; rfl

/-- `p` has **infinite order**: no positive power is `1`. -/
def InfOrder (p : G) : Prop := ∀ n : Nat, g.npow p (n + 1) ≠ g.one

/-- Equal natural powers at `i < j` give a positive power equal to `1`. -/
theorem npow_eq_gap {p : G} {i d : Nat} (h : g.npow p i = g.npow p (i + (d + 1))) : g.npow p (d + 1) = g.one := by
  rw [npow_add] at h
  have h' : g.mul (g.npow p i) g.one = g.mul (g.npow p i) (g.npow p (d + 1)) := by rw [g.mul_one]; exact h
  exact (g.cancel_left h').symm

/-- **P01 (natural part)**: infinite order makes `n ↦ pⁿ` injective. -/
theorem npow_inj {p : G} (hp : g.InfOrder p) {i j : Nat} (h : g.npow p i = g.npow p j) : i = j := by
  cases Nat.lt_trichotomy i j with
  | inl hl =>
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    exact absurd (g.npow_eq_gap h) (hp d)
  | inr hr =>
    cases hr with
    | inl he => exact he
    | inr hl =>
      obtain ⟨d, rfl⟩ : ∃ d, i = j + (d + 1) := ⟨i - j - 1, by omega⟩
      exact absurd (g.npow_eq_gap h.symm) (hp d)

/-- `pⁱ = (p⁻¹)ʲ`-type collisions: `pᵃ⁺¹·pᵇ⁺¹ = 1` is impossible at infinite order. -/
theorem npow_mul_ne_one {p : G} (hp : g.InfOrder p) (a b : Nat) :
    g.mul (g.npow p (a + 1)) (g.npow p (b + 1)) ≠ g.one := by
  rw [← npow_add, show a + 1 + (b + 1) = (a + b + 1) + 1 by omega]; exact hp _

/-- **P01**: infinite order makes `k ↦ pᵏ` injective on the integers. -/
theorem zpow_inj {p : G} (hp : g.InfOrder p) {a b : Int} (h : g.zpow p a = g.zpow p b) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (g.npow_inj hp h)
    | negSucc n =>
      -- `pᵐ = (pⁿ⁺¹)⁻¹` gives `pᵐ·pⁿ⁺¹ = 1`
      have h1 : g.mul (g.npow p m) (g.npow p (n + 1)) = g.one := by
        change g.npow p m = g.inv (g.npow p (n + 1)) at h; rw [h, g.inv_mul]
      rw [← npow_add, show m + (n + 1) = (m + n) + 1 by omega] at h1
      exact absurd h1 (hp _)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : g.mul (g.npow p n) (g.npow p (m + 1)) = g.one := by
        change g.inv (g.npow p (m + 1)) = g.npow p n at h; rw [← h, g.inv_mul]
      rw [← npow_add, show n + (m + 1) = (n + m) + 1 by omega] at h1
      exact absurd h1 (hp _)
    | negSucc n =>
      change g.inv (g.npow p (m + 1)) = g.inv (g.npow p (n + 1)) at h
      have h2 := congrArg g.inv h
      rw [g.inv_inv, g.inv_inv] at h2
      have := g.npow_inj hp h2
      exact congrArg Int.negSucc (by omega)

/-! ### P02: no finite invariant subset -/

/-- **Pigeonhole** on `Nat`: `m + 1` values below `m` collide. -/
theorem pigeon : ∀ (m : Nat) (f : Nat → Nat), (∀ n, n ≤ m → f n < m) → ∃ i j, i < j ∧ j ≤ m ∧ f i = f j
  | 0, f, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | m + 1, f, h => by
    -- is the last value `f (m+1)` already taken below?
    have search : ∀ k, (∃ i, i < k ∧ f i = f (m + 1)) ∨ (∀ i, i < k → f i ≠ f (m + 1)) := by
      intro k
      induction k with
      | zero => exact .inr fun i hi => absurd hi (Nat.not_lt_zero _)
      | succ k ih =>
        cases ih with
        | inl hex => obtain ⟨i, hi, he⟩ := hex; exact .inl ⟨i, by omega, he⟩
        | inr hall =>
          cases Nat.decEq (f k) (f (m + 1)) with
          | isTrue he => exact .inl ⟨k, by omega, he⟩
          | isFalse hne =>
            exact .inr fun i hi => by
              cases Nat.lt_or_ge i k with
              | inl hlt => exact hall i hlt
              | inr hge => have : i = k := by omega
                           subst this; exact hne
    cases search (m + 1) with
    | inl hex => obtain ⟨i, hi, he⟩ := hex; exact ⟨i, m + 1, hi, Nat.le_refl _, he⟩
    | inr hall =>
      -- squeeze out the value `v = f (m+1)`: below `m` on `0 … m`, and injective on values `≠ v`
      let v := f (m + 1)
      let f' : Nat → Nat := fun n => if f n < v then f n else f n - 1
      have hf' : ∀ n, n ≤ m → f' n < m := by
        intro n hn
        have h1 := h n (by omega)
        have h2 := hall n (by omega)
        have h3 := h (m + 1) (Nat.le_refl _)
        show (if f n < v then f n else f n - 1) < m
        split <;> omega
      obtain ⟨i, j, hij, hjm, he⟩ := pigeon m f' hf'
      refine ⟨i, j, hij, by omega, ?_⟩
      have hi := hall i (by omega)
      have hj := hall j (by omega)
      change (if f i < v then f i else f i - 1) = (if f j < v then f j else f j - 1) at he
      split at he <;> split at he <;> omega

/-- Left multiplication by `p`. -/
def T (p : G) (x : G) : G := g.mul p x

theorem T_iter (p x : G) : ∀ n, Nat.repeat (g.T p) n x = g.mul (g.npow p n) x
  | 0 => by simp only [Nat.repeat, npow]; rw [g.one_mul]
  | n + 1 => by
    show g.T p (Nat.repeat (g.T p) n x) = _
    rw [T_iter p x n]; unfold T; simp only [npow]; rw [g.mul_assoc]

/-- A **finite forward-invariant subset**: an enumeration and a closure map, as data. -/
structure FinInv (p : G) where
  m : Nat
  f : Fin m → G
  σ : Fin m → Fin m
  closed : ∀ i, f (σ i) = g.T p (f i)

/-- **P02**: at infinite order, `T x = p·x` has no nonempty finite invariant subset. -/
theorem no_finite_orbit {p : G} (hp : g.InfOrder p) (F : g.FinInv p) (i0 : Fin F.m) : False := by
  let orb : Nat → Fin F.m := fun n => Nat.repeat F.σ n i0
  have horb : ∀ n, F.f (orb n) = g.mul (g.npow p n) (F.f i0) := by
    intro n
    rw [← T_iter]
    induction n with
    | zero => rfl
    | succ n ih =>
      show F.f (F.σ (orb n)) = g.T p (Nat.repeat (g.T p) n (F.f i0))
      rw [F.closed, ih]
  obtain ⟨i, j, hij, _, he⟩ := pigeon F.m (fun n => (orb n).val) (fun n _ => (orb n).isLt)
  have he' : orb i = orb j := Fin.ext he
  have h2 := congrArg F.f he'
  rw [horb, horb] at h2
  have h3 := g.cancel_right h2
  exact absurd (g.npow_inj hp h3) (by omega)

/-! ### P03: inversion exchanges the two paths -/

/-- The forward path `a(n) = pⁿ` and the inverse path `b(n) = p⁻ⁿ`. -/
def fwd (p : G) (n : Nat) : G := g.zpow p (Int.ofNat n)
def bwd (p : G) (n : Nat) : G := g.zpow p (-(Int.ofNat n))

theorem npow_inv_zpow (p : G) : ∀ n, g.inv (g.npow p n) = g.zpow p (-(Int.ofNat n))
  | 0 => by simp only [npow]; exact g.inv_one
  | n + 1 => rfl

/-- **P03**: `inv (a n) = b n`. -/
theorem inv_fwd (p : G) (n : Nat) : g.inv (g.fwd p n) = g.bwd p n := g.npow_inv_zpow p n

/-- **P03**: `inv (b n) = a n`. -/
theorem inv_bwd (p : G) (n : Nat) : g.inv (g.bwd p n) = g.fwd p n := by
  rw [← inv_fwd, g.inv_inv]

/-- **P03**, on the operation: inversion conjugates `x ↦ p·x` into `y ↦ y·p⁻¹`. -/
theorem inv_T (p x : G) : g.inv (g.T p x) = g.mul (g.inv x) (g.inv p) := g.inv_mul_rev p x

/-- In a commutative group, into `y ↦ p⁻¹·y`: inversion turns the forward step into the inverse step. -/
theorem inv_T_comm (hc : ∀ a b : G, g.mul a b = g.mul b a) (p x : G) :
    g.inv (g.T p x) = g.T (g.inv p) (g.inv x) := by
  rw [inv_T]; exact hc _ _

/-! ### P04: finite order gives a finite invariant subset -/

/-- **P04**: if `pᵏ⁺¹ = 1`, the powers `p⁰, …, pᵏ` are a finite invariant subset (with `0` in it). -/
def finite_orbit_of_order {p : G} (k : Nat) (hk : g.npow p (k + 1) = g.one) : g.FinInv p where
  m := k + 1
  f := fun i => g.npow p i.val
  σ := fun i => if h : i.val < k then ⟨i.val + 1, by omega⟩ else ⟨0, by omega⟩
  closed := by
    intro i
    show g.npow p (if h : i.val < k then (⟨i.val + 1, by omega⟩ : Fin (k + 1)) else ⟨0, by omega⟩).val = _
    split
    · rfl
    · have : i.val = k := by have := i.isLt; omega
      show g.one = g.mul p (g.npow p i.val)
      rw [this, ← hk]; rfl

/-- The group `ℤ/2` on `Bool` (exclusive or). -/
def boolGrp : Grp Bool where
  mul := xor
  one := false
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

/-- **P04, concretely**: in `ℤ/2`, `p = true` has order 2 and `{false, true}` is invariant under `x ↦ p·x`,
so the hypothesis of P02 cannot be dropped. -/
def bool_counterexample : boolGrp.FinInv true := boolGrp.finite_orbit_of_order 1 rfl

theorem bool_not_inf : ¬ boolGrp.InfOrder true := fun h => h 1 rfl

/-! ### P05: `x ↦ p·x` is not a monoid map -/

/-- **P05**: a multiplicative map of a group preserves `1`. -/
theorem mul_hom_one {φ : G → G} (hφ : ∀ a b, φ (g.mul a b) = g.mul (φ a) (φ b)) : φ g.one = g.one := by
  have h := hφ g.one g.one
  rw [g.one_mul] at h
  have h' : g.mul (φ g.one) g.one = g.mul (φ g.one) (φ g.one) := by rw [g.mul_one]; exact h
  exact (g.cancel_left h').symm

/-- **P05**: `x ↦ p·x` is multiplicative only when `p = 1`. -/
theorem left_mul_hom {p : G} (hT : ∀ a b, g.T p (g.mul a b) = g.mul (g.T p a) (g.T p b)) : p = g.one := by
  have := g.mul_hom_one hT
  unfold T at this; rwa [g.mul_one] at this

end Grp

end TDLean.Dual
