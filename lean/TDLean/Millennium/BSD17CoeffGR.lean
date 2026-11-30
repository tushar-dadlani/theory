import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# BSD (rank 2, `y² = x³ − 17x`): the group ring `ℤ[i][ℤ/p]`, choice-free

Infrastructure for the Gauss-sum proof of the quartic reciprocity step `(17/π)₄ = χ₁₇(π)`.

* `gs17`: hand-rolled finite sums in an additive commutative monoid (mathlib's `Finset.sum`
  leaks `Classical.choice`); `zs17 f = Σ_{t ∈ ℤ/p} f t`, with `zs17_single`, `zs17_swap` and
  `zs17_perm` (invariance under a bijection given with its inverse).
* `GR17 p`: functions `ℤ/p → ℤ[i]` with convolution, a commutative ring (`GR17.commRing`);
  monomials `mono c t = c·e_t` with `mono_mul`, `mono_pow`, `natCast_eq_mono`.
* `frob17_sum`: **Frobenius mod 17** in any commutative ring, `(Σ xᵢ)¹⁷ ≡ Σ xᵢ¹⁷ (mod 17)`,
  from the polynomial identity `(x + y)¹⁷ = x¹⁷ + y¹⁷ + 17·F(x, y)`.
* `gauss_coeff17`: for totally multiplicative `χ₁, χ₂` and a unit `s`, the coefficient of `e_s`
  in `(Σ χ₁(t) e_t)(Σ χ₂(t) e_t)` is `χ₁(s)χ₂(s) J(χ₁, χ₂)`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF

set_option linter.unusedSectionVars false

/-! ## 1. Finite sums -/

/-- `Σ_{i<n} f i`. -/
def gs17 {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ℕ → M
  | 0 => 0
  | n + 1 => gs17 f n + f n

section Sums

variable {M : Type*} [AddCommMonoid M]

theorem gs17_congr {f g : ℕ → M} : ∀ n, (∀ i, i < n → f i = g i) → gs17 f n = gs17 g n
  | 0, _ => rfl
  | n + 1, h => by
    show gs17 f n + f n = gs17 g n + g n
    rw [gs17_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem gs17_add (f g : ℕ → M) : ∀ n, gs17 (fun i => f i + g i) n = gs17 f n + gs17 g n
  | 0 => (add_zero 0).symm
  | n + 1 => by
    show gs17 _ n + (f n + g n) = (gs17 f n + f n) + (gs17 g n + g n)
    rw [gs17_add f g n, add_add_add_comm]

theorem gs17_zero {f : ℕ → M} : ∀ n, (∀ i, i < n → f i = 0) → gs17 f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show gs17 f n + f n = 0
    rw [gs17_zero n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), add_zero]

theorem gs17_one {f : ℕ → M} {i0 : ℕ} : ∀ n, i0 < n → (∀ i, i < n → i ≠ i0 → f i = 0) →
    gs17 f n = f i0
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h0, h => by
    show gs17 f n + f n = f i0
    by_cases e : i0 = n
    · subst e
      rw [gs17_zero i0 (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), zero_add]
    · rw [gs17_one n (by omega) (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne),
        h n (Nat.lt_succ_self n) (Ne.symm e), add_zero]

theorem gs17_swap (F : ℕ → ℕ → M) (m : ℕ) : ∀ n,
    gs17 (fun i => gs17 (fun j => F i j) m) n = gs17 (fun j => gs17 (fun i => F i j) n) m
  | 0 => (gs17_zero m (fun _ _ => rfl)).symm
  | n + 1 => by
    show gs17 _ n + gs17 (fun j => F n j) m = gs17 (fun j => gs17 (fun i => F i j) n + F n j) m
    rw [gs17_swap F m n, gs17_add]

theorem gs17_map {N : Type*} [AddCommMonoid N] (φ : M → N) (h0 : φ 0 = 0)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (f : ℕ → M) :
    ∀ n, φ (gs17 f n) = gs17 (fun i => φ (f i)) n
  | 0 => h0
  | n + 1 => by
    show φ (gs17 f n + f n) = gs17 _ n + φ (f n)
    rw [hadd, gs17_map φ h0 hadd f n]

end Sums

theorem gs17_mul_left {R : Type*} [CommRing R] (c : R) (f : ℕ → R) :
    ∀ n, gs17 (fun i => c * f i) n = c * gs17 f n
  | 0 => (mul_zero c).symm
  | n + 1 => by
    show gs17 _ n + c * f n = c * (gs17 f n + f n)
    rw [gs17_mul_left c f n, mul_add]

theorem gs17_neg {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ n, gs17 (fun i => -f i) n = -gs17 f n
  | 0 => neg_zero.symm
  | n + 1 => by
    show gs17 _ n + -f n = -(gs17 f n + f n)
    rw [gs17_neg f n, neg_add]

theorem gs17_const {R : Type*} [CommRing R] (c : R) : ∀ n, gs17 (fun _ => c) n = (n : R) * c
  | 0 => by show (0 : R) = _; rw [Nat.cast_zero, zero_mul]
  | n + 1 => by
    show gs17 _ n + c = _
    rw [gs17_const c n, Nat.cast_succ]; ring

/-! ## 2. Sums over `ℤ/p` -/

section ZSum

variable {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M]

/-- `Σ_{t ∈ ℤ/p} f t`. -/
def zs17 (f : ZMod p → M) : M := gs17 (fun i => f (i : ZMod p)) p

theorem zs17_congr {f g : ZMod p → M} (h : ∀ t, f t = g t) : zs17 f = zs17 g :=
  gs17_congr p fun i _ => h _

theorem zs17_add (f g : ZMod p → M) : zs17 (fun t => f t + g t) = zs17 f + zs17 g :=
  gs17_add _ _ p

theorem zs17_zero' : zs17 (fun _ : ZMod p => (0 : M)) = 0 := gs17_zero p fun _ _ => rfl

theorem cast_eq_iff17 {i : ℕ} (hi : i < p) (t : ZMod p) : (i : ZMod p) = t ↔ i = t.val := by
  constructor
  · intro h; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  · intro h; rw [h, ZMod.natCast_zmod_val]

/-- `Σ_t [t = t₀] f t = f t₀`. -/
theorem zs17_single (f : ZMod p → M) (t0 : ZMod p) :
    zs17 (fun t => if t = t0 then f t else 0) = f t0 := by
  unfold zs17
  rw [gs17_one (i0 := t0.val) p (ZMod.val_lt t0) fun i hi hne => by
    dsimp only; rw [if_neg (fun h => hne ((cast_eq_iff17 hi t0).mp h))]]
  dsimp only
  rw [ZMod.natCast_zmod_val, if_pos rfl]

theorem zs17_single' (f : ZMod p → M) (t0 : ZMod p) :
    zs17 (fun t => if t0 = t then f t else 0) = f t0 := by
  rw [← zs17_single f t0]
  exact zs17_congr fun t => by
    by_cases h : t = t0
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

theorem zs17_swap (F : ZMod p → ZMod p → M) :
    zs17 (fun s => zs17 (fun t => F s t)) = zs17 (fun t => zs17 (fun s => F s t)) :=
  gs17_swap (fun i j => F (i : ZMod p) (j : ZMod p)) p p

/-- **A sum over `ℤ/p` is invariant under a bijection.** -/
theorem zs17_perm (f : ZMod p → M) (e e' : ZMod p → ZMod p) (h1 : ∀ t, e' (e t) = t)
    (h2 : ∀ u, e (e' u) = u) : zs17 (fun t => f (e t)) = zs17 f := by
  calc zs17 (fun t => f (e t))
      = zs17 (fun t => zs17 (fun u => if u = e t then f u else 0)) :=
        zs17_congr fun t => (zs17_single f (e t)).symm
    _ = zs17 (fun u => zs17 (fun t => if u = e t then f u else 0)) := zs17_swap _
    _ = zs17 (fun u => zs17 (fun t => if t = e' u then f u else 0)) := by
        refine zs17_congr fun u => zs17_congr fun t => ?_
        by_cases h : t = e' u
        · rw [if_pos h, if_pos (by rw [h, h2])]
        · rw [if_neg h, if_neg (fun h' => h (by rw [h', h1]))]
    _ = zs17 f := zs17_congr fun u => zs17_single (fun _ => f u) (e' u)

theorem zs17_map {N : Type*} [AddCommMonoid N] (φ : M → N) (h0 : φ 0 = 0)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (f : ZMod p → M) :
    φ (zs17 f) = zs17 (fun t => φ (f t)) :=
  gs17_map φ h0 hadd _ p

end ZSum

theorem zs17_mul_left {p : ℕ} [NeZero p] {R : Type*} [CommRing R] (c : R) (f : ZMod p → R) :
    zs17 (fun t => c * f t) = c * zs17 f :=
  gs17_mul_left c _ p

theorem zs17_mul_right {p : ℕ} [NeZero p] {R : Type*} [CommRing R] (c : R) (f : ZMod p → R) :
    zs17 (fun t => f t * c) = zs17 f * c := by
  rw [mul_comm, ← zs17_mul_left]; exact zs17_congr fun t => mul_comm _ _

theorem zs17_neg {p : ℕ} [NeZero p] {R : Type*} [CommRing R] (f : ZMod p → R) :
    zs17 (fun t => -f t) = -zs17 f :=
  gs17_neg _ p

theorem zs17_const {p : ℕ} [NeZero p] {R : Type*} [CommRing R] (c : R) :
    zs17 (fun _ : ZMod p => c) = (p : R) * c :=
  gs17_const c p

/-- `Σ_t f t = f 0 + (p − 1) B` when `f t = B` for `t ≠ 0`. -/
theorem zs17_split {p : ℕ} [NeZero p] {R : Type*} [CommRing R] (f : ZMod p → R) (B : R)
    (h : ∀ t, t ≠ 0 → f t = B) : zs17 f = f 0 + ((p : R) - 1) * B := by
  have e : zs17 f = zs17 (fun t => (if t = 0 then f t - B else 0) + B) :=
    zs17_congr fun t => by
      by_cases ht : t = 0
      · rw [if_pos ht]; ring
      · rw [if_neg ht, h t ht]; ring
  rw [e, zs17_add, zs17_single (fun t => f t - B) 0, zs17_const]; ring

/-! ## 3. The group ring `ℤ[i][ℤ/p]` -/

/-- Elements of `ℤ[i][ℤ/p]`, as coefficient functions. -/
@[ext] structure GR17 (p : ℕ) where
  c : ZMod p → GaussianInt

namespace GR17

variable {p : ℕ} [NeZero p]

instance : Zero (GR17 p) := ⟨⟨fun _ => 0⟩⟩
instance : One (GR17 p) := ⟨⟨fun t => if t = 0 then 1 else 0⟩⟩
instance : Add (GR17 p) := ⟨fun x y => ⟨fun t => x.c t + y.c t⟩⟩
instance : Neg (GR17 p) := ⟨fun x => ⟨fun t => -x.c t⟩⟩
instance : Mul (GR17 p) := ⟨fun x y => ⟨fun s => zs17 (fun t => x.c t * y.c (s - t))⟩⟩

theorem ext' {x y : GR17 p} (h : ∀ s, x.c s = y.c s) : x = y := GR17.ext (funext h)

theorem ite_mul17 (P : Prop) [Decidable P] (a b : GaussianInt) :
    (if P then a else 0) * b = if P then a * b else 0 := by
  by_cases h : P
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, zero_mul]

theorem ite_add17 (P : Prop) [Decidable P] (a b : GaussianInt) :
    ((if P then a else 0) + if P then b else 0) = if P then a + b else 0 := by
  by_cases h : P
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

theorem ite_sub17 (P : Prop) [Decidable P] (a b : GaussianInt) :
    ((if P then a else 0) - if P then b else 0) = if P then a - b else 0 := by
  by_cases h : P
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h, sub_zero]

theorem zero_c (t : ZMod p) : (0 : GR17 p).c t = 0 := rfl
theorem one_c (t : ZMod p) : (1 : GR17 p).c t = if t = 0 then 1 else 0 := rfl
theorem add_c (x y : GR17 p) (t : ZMod p) : (x + y).c t = x.c t + y.c t := rfl
theorem neg_c (x : GR17 p) (t : ZMod p) : (-x).c t = -x.c t := rfl
theorem mul_c (x y : GR17 p) (s : ZMod p) :
    (x * y).c s = zs17 (fun t => x.c t * y.c (s - t)) := rfl

theorem mul_comm' (x y : GR17 p) : x * y = y * x := by
  refine ext' fun s => ?_
  rw [mul_c, mul_c, ← zs17_perm (fun t => y.c t * x.c (s - t)) (fun t => s - t) (fun t => s - t)
    (fun t => by ring) (fun t => by ring)]
  exact zs17_congr fun t => by rw [show s - (s - t) = t by ring]; ring

theorem mul_assoc' (x y z : GR17 p) : x * y * z = x * (y * z) := by
  refine ext' fun s => ?_
  rw [mul_c, mul_c]
  calc zs17 (fun t => (x * y).c t * z.c (s - t))
      = zs17 (fun t => zs17 (fun u => x.c u * y.c (t - u) * z.c (s - t))) :=
        zs17_congr fun t => by rw [mul_c, ← zs17_mul_right]
    _ = zs17 (fun u => zs17 (fun t => x.c u * y.c (t - u) * z.c (s - t))) := zs17_swap _
    _ = zs17 (fun u => x.c u * (y * z).c (s - u)) := by
        refine zs17_congr fun u => ?_
        rw [mul_c, ← zs17_mul_left]
        rw [← zs17_perm (fun t => x.c u * y.c (t - u) * z.c (s - t)) (fun v => v + u)
          (fun t => t - u) (fun t => by ring) (fun t => by ring)]
        exact zs17_congr fun v => by
          rw [show v + u - u = v by ring, show s - (v + u) = s - u - v by ring]; ring

theorem one_mul' (x : GR17 p) : 1 * x = x := by
  refine ext' fun s => ?_
  rw [mul_c]
  rw [zs17_congr (g := fun t => if t = 0 then x.c (s - t) else 0) fun t => by
    rw [one_c, ite_mul17, one_mul]]
  rw [zs17_single (fun t => x.c (s - t)) 0, sub_zero]

theorem left_distrib' (x y z : GR17 p) : x * (y + z) = x * y + x * z := by
  refine ext' fun s => ?_
  rw [mul_c, add_c, mul_c, mul_c, ← zs17_add]
  exact zs17_congr fun t => by rw [add_c]; ring

theorem zero_mul' (x : GR17 p) : 0 * x = 0 := by
  refine ext' fun s => ?_
  rw [mul_c, zs17_congr (g := fun _ => 0) fun t => by rw [zero_c, zero_mul], zs17_zero']
  rfl

instance commRing : CommRing (GR17 p) where
  add_assoc x y z := by refine ext' fun t => ?_; exact add_assoc _ _ _
  zero_add x := by refine ext' fun t => ?_; exact zero_add _
  add_zero x := by refine ext' fun t => ?_; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by refine ext' fun t => ?_; exact neg_add_cancel _
  add_comm x y := by refine ext' fun t => ?_; exact add_comm _ _
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one x := by rw [mul_comm', one_mul']
  left_distrib := left_distrib'
  right_distrib x y z := by rw [mul_comm', left_distrib', mul_comm' z, mul_comm' z]
  zero_mul := zero_mul'
  mul_zero x := by rw [mul_comm', zero_mul']
  mul_comm := mul_comm'

theorem sub_c (x y : GR17 p) (t : ZMod p) : (x - y).c t = x.c t - y.c t := by
  rw [sub_eq_add_neg, add_c, neg_c, ← sub_eq_add_neg]

/-- The monomial `c · e_t`. -/
def mono (c : GaussianInt) (t : ZMod p) : GR17 p := ⟨fun s => if s = t then c else 0⟩

theorem mono_c (c : GaussianInt) (t s : ZMod p) : (mono c t).c s = if s = t then c else 0 := rfl

theorem mono_mul (c d : GaussianInt) (s t : ZMod p) : mono c s * mono d t = mono (c * d) (s + t) := by
  refine ext' fun r => ?_
  rw [mul_c]
  rw [zs17_congr (g := fun u => if u = s then c * (mono d t).c (r - u) else 0) fun u => by
    rw [mono_c, ite_mul17]]
  rw [zs17_single (fun u => c * (mono d t).c (r - u)) s, mono_c, mono_c]
  by_cases h : r = s + t
  · rw [if_pos h, if_pos (by rw [h]; ring)]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h']; ring)), mul_zero]

theorem mono_add (c d : GaussianInt) (t : ZMod p) : mono c t + mono d t = mono (c + d) t := by
  refine ext' fun s => ?_; rw [add_c, mono_c, mono_c, mono_c, ite_add17]

theorem mono_sub (c d : GaussianInt) (t : ZMod p) : mono c t - mono d t = mono (c - d) t := by
  refine ext' fun s => ?_; rw [sub_c, mono_c, mono_c, mono_c, ite_sub17]

theorem mono_one : (mono 1 0 : GR17 p) = 1 := rfl

theorem mono_zero (t : ZMod p) : (mono 0 t : GR17 p) = 0 := by
  refine ext' fun s => ?_; rw [mono_c, ite_self]; rfl

theorem mono_pow (c : GaussianInt) (t : ZMod p) : ∀ n : ℕ, mono c t ^ n = mono (c ^ n) ((n : ZMod p) * t)
  | 0 => by rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul]; rfl
  | n + 1 => by
    rw [pow_succ, mono_pow c t n, mono_mul, pow_succ]
    congr 1; push_cast; ring

theorem natCast_eq_mono : ∀ n : ℕ, ((n : ℕ) : GR17 p) = mono (n : GaussianInt) 0
  | 0 => by rw [Nat.cast_zero, Nat.cast_zero, mono_zero]
  | n + 1 => by rw [Nat.cast_succ, natCast_eq_mono n, ← mono_one, mono_add, Nat.cast_succ]

/-- `(c e₀ · x)_s = c x_s`. -/
theorem mono_zero_mul_c (c : GaussianInt) (x : GR17 p) (s : ZMod p) :
    (mono c 0 * x).c s = c * x.c s := by
  rw [mul_c]
  rw [zs17_congr (g := fun u => if u = 0 then c * x.c (s - u) else 0) fun u => by
    rw [mono_c, ite_mul17]]
  rw [zs17_single (fun u => c * x.c (s - u)) 0, sub_zero]

theorem natCast_mul_c (n : ℕ) (x : GR17 p) (s : ZMod p) : ((n : GR17 p) * x).c s = n * x.c s := by
  rw [natCast_eq_mono, mono_zero_mul_c]

/-- Coefficients of a finite sum. -/
theorem gs17_c (f : ℕ → GR17 p) (s : ZMod p) : ∀ n, (gs17 f n).c s = gs17 (fun i => (f i).c s) n
  | 0 => rfl
  | n + 1 => by
    show (gs17 f n + f n).c s = gs17 _ n + (f n).c s
    rw [add_c, gs17_c f s n]

theorem zs17_c (f : ZMod p → GR17 p) (s : ZMod p) : (zs17 f).c s = zs17 (fun t => (f t).c s) :=
  gs17_c _ s p

/-- Every element is `Σ_t x_t e_t`. -/
theorem eq_sum (x : GR17 p) : x = zs17 (fun t => mono (x.c t) t) := by
  refine ext' fun s => ?_
  rw [zs17_c]
  exact (zs17_single' (fun t => x.c t) s).symm

/-- The augmentation `ε(x) = Σ_t x_t`. -/
def eps (x : GR17 p) : GaussianInt := zs17 x.c

/-- `N = Σ_t e_t`. -/
def NN : GR17 p := ⟨fun _ => 1⟩

/-- `N x = ε(x) N`. -/
theorem NN_mul (x : GR17 p) : NN * x = mono (eps x) 0 * NN := by
  refine ext' fun s => ?_
  rw [mul_c, mono_zero_mul_c]
  show zs17 (fun t => 1 * x.c (s - t)) = eps x * 1
  rw [mul_one, eps, ← zs17_perm x.c (fun t => s - t) (fun t => s - t) (fun t => by ring)
    (fun t => by ring)]
  exact zs17_congr fun t => one_mul _

theorem eps_mul (x y : GR17 p) : eps (x * y) = eps x * eps y := by
  unfold eps
  show zs17 (fun s => zs17 (fun t => x.c t * y.c (s - t))) = _
  rw [zs17_swap, ← zs17_mul_right]
  refine zs17_congr fun t => ?_
  rw [← zs17_mul_left]
  exact zs17_perm (fun u => x.c t * y.c u) (fun s => s - t) (fun u => u + t) (fun s => by ring)
    (fun u => by ring)

theorem eps_NN : eps (NN : GR17 p) = p := by
  unfold eps; show zs17 (fun _ => (1 : GaussianInt)) = _; rw [zs17_const, mul_one]

end GR17

/-! ## 4. Frobenius mod 17 -/

/-- `(x + y)¹⁷ = x¹⁷ + y¹⁷ + 17 F(x, y)`. -/
theorem frob17_two {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 17 = x ^ 17 + y ^ 17 + 17 * (x ^ 16 * y + 8 * x ^ 15 * y ^ 2 + 40 * x ^ 14 * y ^ 3
      + 140 * x ^ 13 * y ^ 4 + 364 * x ^ 12 * y ^ 5 + 728 * x ^ 11 * y ^ 6
      + 1144 * x ^ 10 * y ^ 7 + 1430 * x ^ 9 * y ^ 8 + 1430 * x ^ 8 * y ^ 9
      + 1144 * x ^ 7 * y ^ 10 + 728 * x ^ 6 * y ^ 11 + 364 * x ^ 5 * y ^ 12
      + 140 * x ^ 4 * y ^ 13 + 40 * x ^ 3 * y ^ 14 + 8 * x ^ 2 * y ^ 15 + x * y ^ 16) := by
  ring

/-- **Frobenius mod 17**: `(Σ xᵢ)¹⁷ ≡ Σ xᵢ¹⁷ (mod 17)`. -/
theorem frob17_sum {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ n, ∃ z : R, gs17 f n ^ 17 = gs17 (fun i => f i ^ 17) n + 17 * z
  | 0 => ⟨0, by show (0 : R) ^ 17 = 0 + 17 * 0; ring⟩
  | n + 1 => by
    obtain ⟨z, hz⟩ := frob17_sum f n
    refine ⟨z + (gs17 f n ^ 16 * f n + 8 * gs17 f n ^ 15 * f n ^ 2 + 40 * gs17 f n ^ 14 * f n ^ 3
      + 140 * gs17 f n ^ 13 * f n ^ 4 + 364 * gs17 f n ^ 12 * f n ^ 5 + 728 * gs17 f n ^ 11 * f n ^ 6
      + 1144 * gs17 f n ^ 10 * f n ^ 7 + 1430 * gs17 f n ^ 9 * f n ^ 8
      + 1430 * gs17 f n ^ 8 * f n ^ 9 + 1144 * gs17 f n ^ 7 * f n ^ 10
      + 728 * gs17 f n ^ 6 * f n ^ 11 + 364 * gs17 f n ^ 5 * f n ^ 12
      + 140 * gs17 f n ^ 4 * f n ^ 13 + 40 * gs17 f n ^ 3 * f n ^ 14 + 8 * gs17 f n ^ 2 * f n ^ 15
      + gs17 f n * f n ^ 16), ?_⟩
    show (gs17 f n + f n) ^ 17 = (gs17 (fun i => f i ^ 17) n + f n ^ 17) + _
    rw [frob17_two, hz]; ring

/-! ## 5. Products of character sums -/

namespace GR17

variable {p : ℕ} [NeZero p]

/-- **The coefficient of `e_s`, `s` a unit, in `(Σ χ₁(t) e_t)(Σ χ₂(t) e_t)` is
`χ₁(s)χ₂(s) J(χ₁, χ₂)`**, `J(χ₁, χ₂) = Σ_u χ₁(u)χ₂(1 − u)`. -/
theorem gauss_coeff17 (χ₁ χ₂ : ZMod p → GaussianInt) (h1 : ∀ x y, χ₁ (x * y) = χ₁ x * χ₁ y)
    (h2 : ∀ x y, χ₂ (x * y) = χ₂ x * χ₂ y) {s s' : ZMod p} (hs : s * s' = 1) :
    ((⟨χ₁⟩ : GR17 p) * ⟨χ₂⟩).c s = χ₁ s * χ₂ s * zs17 (fun u => χ₁ u * χ₂ (1 - u)) := by
  rw [mul_c, ← zs17_mul_left]
  rw [← zs17_perm (fun t => χ₁ t * χ₂ (s - t)) (fun u => s * u) (fun t => s' * t)
    (fun u => by dsimp only; rw [← mul_assoc, mul_comm s' s, hs, one_mul])
    (fun t => by dsimp only; rw [← mul_assoc, hs, one_mul])]
  refine zs17_congr fun u => ?_
  show χ₁ (s * u) * χ₂ (s - s * u) = _
  rw [show s - s * u = s * (1 - u) by ring, h1, h2]; ring

/-- The coefficient of `e₀`: `Σ_t χ₁(t) χ₂(−t)`. -/
theorem gauss_coeff17_zero (χ₁ χ₂ : ZMod p → GaussianInt)
    (h2 : ∀ x y, χ₂ (x * y) = χ₂ x * χ₂ y) :
    ((⟨χ₁⟩ : GR17 p) * ⟨χ₂⟩).c 0 = χ₂ (-1) * zs17 (fun t => χ₁ t * χ₂ t) := by
  rw [mul_c, ← zs17_mul_left]
  refine zs17_congr fun t => ?_
  show χ₁ t * χ₂ (0 - t) = _
  rw [show (0 : ZMod p) - t = -1 * t by ring, h2]; ring

end GR17

end TDLean.Millennium.BSD.CF
