import TDLean.Millennium.BSDGaussJac
import TDLean.PureReal.PFrob
import Mathlib.Data.ZMod.Basic

/-!
# BSD (rank 2, `y² = x³ − 1681x`): quadratic reciprocity for `41`, choice-free

`χ₄₁ = (·/41)` as an integer-valued function of `n mod 41` (`chi41`, a table), completely
multiplicative (`chi41_mul`), and **`leg_41`**: `(41/p) = χ₄₁(p)` for every prime `p ∉ {2, 41}`.

Proof by the quadratic Gauss sum in the group ring `ℤ[C₄₁]` (`GR41`: functions `ℤ/41 → ℤ` with
cyclic convolution, a mathlib `CommRing`, choice-free; hand-rolled sums `gs41`): `G = Σ_t χ₄₁(t) e_t`
has `G² = C` with `C = 40 e₀ − Σ_{t ≠ 0} e_t` and `C G = 41 G` (two table checks by
`decide +kernel`), so `G^{2m+1} = 41^m G`. Reducing mod `p` (`crP41 p`, the `PureReal.CR` of
`ℤ[C₄₁]` with `x ≡ y ⇔ ∃ z, x − y = p z`), the axiom-free Frobenius `CR.frob` gives
`G^p ≡ Σ_t χ₄₁(t) e_{pt}`, whose coefficient of `e₁` is `χ₄₁(p)` (a table check). Comparing the
coefficients of `e₁`, `41^{(p−1)/2} ≡ χ₄₁(p)`, and Euler's criterion (`euler_leg`) gives
`(41/p) ≡ χ₄₁(p) (mod p)`; both lie in `{−1, 0, 1}`, so they are equal.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.PureReal (CR)

/-! ## 1. The character `χ₄₁` -/

/-- The values `(r/41)` for `r = 0, …, 40`. -/
def chi41L : List ℤ :=
  [0, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1,
    -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1]

/-- `χ₄₁` on residues `0, …, 40`. -/
def chi41r (r : ℕ) : ℤ := chi41L.getD r 0

/-- **`χ₄₁(n) = (n/41)`**, the Legendre symbol mod `41` (`0` at multiples of `41`). -/
def chi41 (n : ℕ) : ℤ := chi41r (n % 41)

/-- The table is the table of squares: `χ₄₁(r) = 1` iff `r ≢ 0` is a square mod `41`. -/
theorem chi41r_sq : ∀ x, x < 41 → x ≠ 0 → chi41r (x * x % 41) = 1 := by decide +kernel

theorem chi41r_nsq : ∀ r, r < 41 → chi41r r = -1 → ∀ x, x < 41 → x * x % 41 ≠ r := by
  decide +kernel

theorem chi41r_mul : ∀ x, x < 41 → ∀ y, y < 41 → chi41r (x * y % 41) = chi41r x * chi41r y := by
  decide +kernel

theorem chi41_mul (a b : ℕ) : chi41 (a * b) = chi41 a * chi41 b := by
  unfold chi41
  rw [Nat.mul_mod]
  exact chi41r_mul _ (Nat.mod_lt a (by decide)) _ (Nat.mod_lt b (by decide))

theorem chi41_one : chi41 1 = 1 := rfl

theorem chi41_mod (n : ℕ) : chi41 (n % 41) = chi41 n := by
  unfold chi41; rw [Nat.mod_mod]

theorem chi41_pow (a : ℕ) : ∀ k, chi41 (a ^ k) = chi41 a ^ k
  | 0 => by rw [pow_zero, pow_zero]; rfl
  | k + 1 => by rw [Nat.pow_succ, chi41_mul, chi41_pow a k, pow_succ]

theorem chi41r_bound : ∀ x, x < 41 → -1 ≤ chi41r x ∧ chi41r x ≤ 1 := by decide +kernel

theorem chi41_bound (n : ℕ) : -1 ≤ chi41 n ∧ chi41 n ≤ 1 :=
  chi41r_bound _ (Nat.mod_lt n (by decide))

theorem chi41r_sq1 : ∀ x, x < 41 → x ≠ 0 → chi41r x * chi41r x = 1 := by decide +kernel

theorem chi41_sq {n : ℕ} (h : n % 41 ≠ 0) : chi41 n * chi41 n = 1 :=
  chi41r_sq1 _ (Nat.mod_lt n (by decide)) h

theorem chi41r_cube : ∀ x, x < 41 → chi41r x ^ 3 = chi41r x := by decide +kernel

theorem chi41_cube (n : ℕ) : chi41 n ^ 3 = chi41 n := chi41r_cube _ (Nat.mod_lt n (by decide))

theorem chi41_pow_odd (n : ℕ) : ∀ k, chi41 n ^ (2 * k + 1) = chi41 n
  | 0 => pow_one _
  | k + 1 => by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, chi41_pow_odd n k,
      ← pow_succ' (chi41 n) 2]
    exact chi41_cube n

/-! ## 2. Finite sums -/

/-- `Σ_{i<n} f i`. -/
def gs41 {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ℕ → M
  | 0 => 0
  | n + 1 => gs41 f n + f n

section Sums

variable {M : Type*} [AddCommMonoid M]

theorem gs41_congr {f g : ℕ → M} : ∀ n, (∀ i, i < n → f i = g i) → gs41 f n = gs41 g n
  | 0, _ => rfl
  | n + 1, h => by
    show gs41 f n + f n = gs41 g n + g n
    rw [gs41_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem gs41_add (f g : ℕ → M) : ∀ n, gs41 (fun i => f i + g i) n = gs41 f n + gs41 g n
  | 0 => (add_zero 0).symm
  | n + 1 => by
    show gs41 _ n + (f n + g n) = (gs41 f n + f n) + (gs41 g n + g n)
    rw [gs41_add f g n, add_add_add_comm]

theorem gs41_zero {f : ℕ → M} : ∀ n, (∀ i, i < n → f i = 0) → gs41 f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show gs41 f n + f n = 0
    rw [gs41_zero n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), add_zero]

theorem gs41_one {f : ℕ → M} {i0 : ℕ} : ∀ n, i0 < n → (∀ i, i < n → i ≠ i0 → f i = 0) →
    gs41 f n = f i0
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h0, h => by
    show gs41 f n + f n = f i0
    by_cases e : i0 = n
    · subst e
      rw [gs41_zero i0 (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), zero_add]
    · rw [gs41_one n (by omega) (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne),
        h n (Nat.lt_succ_self n) (Ne.symm e), add_zero]

theorem gs41_swap (F : ℕ → ℕ → M) (m : ℕ) : ∀ n,
    gs41 (fun i => gs41 (fun j => F i j) m) n = gs41 (fun j => gs41 (fun i => F i j) n) m
  | 0 => (gs41_zero m (fun _ _ => rfl)).symm
  | n + 1 => by
    show gs41 _ n + gs41 (fun j => F n j) m = gs41 (fun j => gs41 (fun i => F i j) n + F n j) m
    rw [gs41_swap F m n, gs41_add]

end Sums

theorem gs41_mul_left (c : ℤ) (f : ℕ → ℤ) : ∀ n, gs41 (fun i => c * f i) n = c * gs41 f n
  | 0 => (mul_zero c).symm
  | n + 1 => by
    show gs41 _ n + c * f n = c * (gs41 f n + f n)
    rw [gs41_mul_left c f n, mul_add]

/-- `Σ_{t ∈ ℤ/41} f t`. -/
def zs41 {M : Type*} [AddCommMonoid M] (f : ZMod 41 → M) : M := gs41 (fun i => f (i : ZMod 41)) 41

section ZSum

variable {M : Type*} [AddCommMonoid M]

theorem zs41_congr {f g : ZMod 41 → M} (h : ∀ t, f t = g t) : zs41 f = zs41 g :=
  gs41_congr 41 fun _ _ => h _

theorem zs41_add (f g : ZMod 41 → M) : zs41 (fun t => f t + g t) = zs41 f + zs41 g :=
  gs41_add _ _ 41

theorem zs41_zero' : zs41 (fun _ : ZMod 41 => (0 : M)) = 0 := gs41_zero 41 fun _ _ => rfl

theorem cast_eq_iff41 {i : ℕ} (hi : i < 41) (t : ZMod 41) : (i : ZMod 41) = t ↔ i = t.val := by
  constructor
  · intro h; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  · intro h; rw [h, ZMod.natCast_zmod_val]

/-- `Σ_t [t = t₀] f t = f t₀`. -/
theorem zs41_single (f : ZMod 41 → M) (t0 : ZMod 41) :
    zs41 (fun t => if t = t0 then f t else 0) = f t0 := by
  unfold zs41
  rw [gs41_one (i0 := t0.val) 41 (ZMod.val_lt t0) fun i hi hne => by
    dsimp only; rw [if_neg (fun h => hne ((cast_eq_iff41 hi t0).mp h))]]
  dsimp only
  rw [ZMod.natCast_zmod_val, if_pos rfl]

theorem zs41_single' (f : ZMod 41 → M) (t0 : ZMod 41) :
    zs41 (fun t => if t0 = t then f t else 0) = f t0 := by
  rw [← zs41_single f t0]
  exact zs41_congr fun t => by
    by_cases h : t = t0
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

theorem zs41_swap (F : ZMod 41 → ZMod 41 → M) :
    zs41 (fun s => zs41 (fun t => F s t)) = zs41 (fun t => zs41 (fun s => F s t)) :=
  gs41_swap (fun i j => F (i : ZMod 41) (j : ZMod 41)) 41 41

/-- **A sum over `ℤ/41` is invariant under a bijection.** -/
theorem zs41_perm (f : ZMod 41 → M) (e e' : ZMod 41 → ZMod 41) (h1 : ∀ t, e' (e t) = t)
    (h2 : ∀ u, e (e' u) = u) : zs41 (fun t => f (e t)) = zs41 f := by
  calc zs41 (fun t => f (e t))
      = zs41 (fun t => zs41 (fun u => if u = e t then f u else 0)) :=
        zs41_congr fun t => (zs41_single f (e t)).symm
    _ = zs41 (fun u => zs41 (fun t => if u = e t then f u else 0)) := zs41_swap _
    _ = zs41 (fun u => zs41 (fun t => if t = e' u then f u else 0)) := by
        refine zs41_congr fun u => zs41_congr fun t => ?_
        by_cases h : t = e' u
        · rw [if_pos h, if_pos (by rw [h, h2])]
        · rw [if_neg h, if_neg (fun h' => h (by rw [h', h1]))]
    _ = zs41 f := zs41_congr fun u => zs41_single (fun _ => f u) (e' u)

end ZSum

theorem zs41_mul_left (c : ℤ) (f : ZMod 41 → ℤ) : zs41 (fun t => c * f t) = c * zs41 f :=
  gs41_mul_left c _ 41

theorem zs41_mul_right (c : ℤ) (f : ZMod 41 → ℤ) : zs41 (fun t => f t * c) = zs41 f * c := by
  rw [mul_comm, ← zs41_mul_left]; exact zs41_congr fun t => mul_comm _ _

/-! ## 3. The group ring `ℤ[C₄₁] = ℤ[ℤ/41]` -/

/-- Elements of `ℤ[ℤ/41]`, as coefficient functions. -/
@[ext] structure GR41 where
  c : ZMod 41 → ℤ

namespace GR41

instance : Zero GR41 := ⟨⟨fun _ => 0⟩⟩
instance : One GR41 := ⟨⟨fun t => if t = 0 then 1 else 0⟩⟩
instance : Add GR41 := ⟨fun x y => ⟨fun t => x.c t + y.c t⟩⟩
instance : Neg GR41 := ⟨fun x => ⟨fun t => -x.c t⟩⟩
/-- Cyclic convolution. -/
instance : Mul GR41 := ⟨fun x y => ⟨fun s => zs41 (fun t => x.c t * y.c (s - t))⟩⟩

theorem ext' {x y : GR41} (h : ∀ s, x.c s = y.c s) : x = y := GR41.ext (funext h)

theorem ite_mul41 (P : Prop) [Decidable P] (a b : ℤ) :
    (if P then a else 0) * b = if P then a * b else 0 := by
  by_cases h : P
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, zero_mul]

theorem ite_add41 (P : Prop) [Decidable P] (a b : ℤ) :
    ((if P then a else 0) + if P then b else 0) = if P then a + b else 0 := by
  by_cases h : P
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

theorem zero_c (t : ZMod 41) : (0 : GR41).c t = 0 := rfl
theorem one_c (t : ZMod 41) : (1 : GR41).c t = if t = 0 then 1 else 0 := rfl
theorem add_c (x y : GR41) (t : ZMod 41) : (x + y).c t = x.c t + y.c t := rfl
theorem neg_c (x : GR41) (t : ZMod 41) : (-x).c t = -x.c t := rfl
theorem mul_c (x y : GR41) (s : ZMod 41) :
    (x * y).c s = zs41 (fun t => x.c t * y.c (s - t)) := rfl

theorem mul_comm' (x y : GR41) : x * y = y * x := by
  refine ext' fun s => ?_
  rw [mul_c, mul_c, ← zs41_perm (fun t => y.c t * x.c (s - t)) (fun t => s - t) (fun t => s - t)
    (fun t => by ring) (fun t => by ring)]
  exact zs41_congr fun t => by rw [show s - (s - t) = t by ring]; ring

theorem mul_assoc' (x y z : GR41) : x * y * z = x * (y * z) := by
  refine ext' fun s => ?_
  rw [mul_c, mul_c]
  calc zs41 (fun t => (x * y).c t * z.c (s - t))
      = zs41 (fun t => zs41 (fun u => x.c u * y.c (t - u) * z.c (s - t))) :=
        zs41_congr fun t => by rw [mul_c, ← zs41_mul_right]
    _ = zs41 (fun u => zs41 (fun t => x.c u * y.c (t - u) * z.c (s - t))) := zs41_swap _
    _ = zs41 (fun u => x.c u * (y * z).c (s - u)) := by
        refine zs41_congr fun u => ?_
        rw [mul_c, ← zs41_mul_left]
        rw [← zs41_perm (fun t => x.c u * y.c (t - u) * z.c (s - t)) (fun v => v + u)
          (fun t => t - u) (fun t => by ring) (fun t => by ring)]
        exact zs41_congr fun v => by
          rw [show v + u - u = v by ring, show s - (v + u) = s - u - v by ring]; ring

theorem one_mul' (x : GR41) : 1 * x = x := by
  refine ext' fun s => ?_
  rw [mul_c]
  rw [zs41_congr (g := fun t => if t = 0 then x.c (s - t) else 0) fun t => by
    rw [one_c, ite_mul41, one_mul]]
  rw [zs41_single (fun t => x.c (s - t)) 0, sub_zero]

theorem left_distrib' (x y z : GR41) : x * (y + z) = x * y + x * z := by
  refine ext' fun s => ?_
  rw [mul_c, add_c, mul_c, mul_c, ← zs41_add]
  exact zs41_congr fun t => by rw [add_c]; ring

theorem zero_mul' (x : GR41) : 0 * x = 0 := by
  refine ext' fun s => ?_
  rw [mul_c, zs41_congr (g := fun _ => 0) fun t => by rw [zero_c, zero_mul], zs41_zero']
  rfl

instance commRing : CommRing GR41 where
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

theorem sub_c (x y : GR41) (t : ZMod 41) : (x - y).c t = x.c t - y.c t := by
  rw [sub_eq_add_neg, add_c, neg_c, ← sub_eq_add_neg]

/-- The monomial `c · e_t`. -/
def mono (c : ℤ) (t : ZMod 41) : GR41 := ⟨fun s => if s = t then c else 0⟩

theorem mono_c (c : ℤ) (t s : ZMod 41) : (mono c t).c s = if s = t then c else 0 := rfl

theorem mono_mul (c d : ℤ) (s t : ZMod 41) : mono c s * mono d t = mono (c * d) (s + t) := by
  refine ext' fun r => ?_
  rw [mul_c]
  rw [zs41_congr (g := fun u => if u = s then c * (mono d t).c (r - u) else 0) fun u => by
    rw [mono_c, ite_mul41]]
  rw [zs41_single (fun u => c * (mono d t).c (r - u)) s, mono_c, mono_c]
  by_cases h : r = s + t
  · rw [if_pos h, if_pos (by rw [h]; ring)]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h']; ring)), mul_zero]

theorem mono_add (c d : ℤ) (t : ZMod 41) : mono c t + mono d t = mono (c + d) t := by
  refine ext' fun s => ?_; rw [add_c, mono_c, mono_c, mono_c, ite_add41]

theorem mono_one : (mono 1 0 : GR41) = 1 := rfl

theorem mono_zero (t : ZMod 41) : (mono 0 t : GR41) = 0 := by
  refine ext' fun s => ?_; rw [mono_c, ite_self]; rfl

theorem mono_pow (c : ℤ) (t : ZMod 41) : ∀ n : ℕ, mono c t ^ n = mono (c ^ n) ((n : ZMod 41) * t)
  | 0 => by rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul]; rfl
  | n + 1 => by
    rw [pow_succ, mono_pow c t n, mono_mul, pow_succ]
    congr 1; push_cast; ring

theorem natCast_eq_mono : ∀ n : ℕ, ((n : ℕ) : GR41) = mono (n : ℤ) 0
  | 0 => by rw [Nat.cast_zero, Nat.cast_zero, mono_zero]
  | n + 1 => by rw [Nat.cast_succ, natCast_eq_mono n, ← mono_one, mono_add, Nat.cast_succ]

/-- `(c e₀ · x)_s = c x_s`. -/
theorem mono_zero_mul_c (c : ℤ) (x : GR41) (s : ZMod 41) :
    (mono c 0 * x).c s = c * x.c s := by
  rw [mul_c]
  rw [zs41_congr (g := fun u => if u = 0 then c * x.c (s - u) else 0) fun u => by
    rw [mono_c, ite_mul41]]
  rw [zs41_single (fun u => c * x.c (s - u)) 0, sub_zero]

theorem natCast_mul_c (n : ℕ) (x : GR41) (s : ZMod 41) : ((n : GR41) * x).c s = n * x.c s := by
  rw [natCast_eq_mono, mono_zero_mul_c]

/-- Coefficients of a finite sum. -/
theorem gs41_c (f : ℕ → GR41) (s : ZMod 41) : ∀ n, (gs41 f n).c s = gs41 (fun i => (f i).c s) n
  | 0 => rfl
  | n + 1 => by
    show (gs41 f n + f n).c s = gs41 _ n + (f n).c s
    rw [add_c, gs41_c f s n]

theorem zs41_c (f : ZMod 41 → GR41) (s : ZMod 41) : (zs41 f).c s = zs41 (fun t => (f t).c s) :=
  gs41_c _ s 41

/-- Every element is `Σ_t x_t e_t`. -/
theorem eq_sum (x : GR41) : x = zs41 (fun t => mono (x.c t) t) := by
  refine ext' fun s => ?_
  rw [zs41_c]
  exact (zs41_single' (fun t => x.c t) s).symm

/-! ## 4. The Gauss sum `G = Σ_t χ₄₁(t) e_t` -/

/-- The quadratic Gauss sum of `ℤ/41`. -/
def G41 : GR41 := ⟨fun t => chi41 t.val⟩

/-- `G² = C`, `C = 41 e₀ − N`. -/
def C41 : GR41 := ⟨fun t => if t = 0 then 40 else -1⟩

theorem G41_c (t : ZMod 41) : G41.c t = chi41 t.val := rfl

/-- `t = (t.val : ZMod 41)`: a statement about all residues reduces to `t = 0, …, 40`. -/
theorem all41 {P : ZMod 41 → Prop} (h : ∀ j : ℕ, j < 41 → P (j : ZMod 41)) (t : ZMod 41) : P t := by
  have := h t.val (ZMod.val_lt t)
  rwa [ZMod.natCast_zmod_val] at this

theorem GG41_tab : ∀ j : ℕ, j < 41 → gs41 (fun i => chi41 ((i : ZMod 41).val) *
    chi41 (((j : ZMod 41) - (i : ZMod 41)).val)) 41 = if (j : ZMod 41) = 0 then 40 else -1 := by
  decide +kernel

theorem CG41_tab : ∀ j : ℕ, j < 41 → gs41 (fun i => (if (i : ZMod 41) = 0 then (40 : ℤ) else -1) *
    chi41 (((j : ZMod 41) - (i : ZMod 41)).val)) 41 = 41 * chi41 ((j : ZMod 41).val) := by
  decide +kernel

/-- **`G² = C`**. -/
theorem GG41 : G41 * G41 = C41 :=
  ext' (all41 fun j hj => GG41_tab j hj)

/-- **`C G = 41 G`**. -/
theorem CG41 : C41 * G41 = mono 41 0 * G41 :=
  ext' (all41 fun j hj => by rw [mono_zero_mul_c]; exact CG41_tab j hj)

/-- **`G^{2m+1} = 41^m G`** in `ℤ[C₄₁]`, exactly. -/
theorem pow_G41 : ∀ m : ℕ, G41 ^ (2 * m + 1) = mono (41 ^ m) 0 * G41
  | 0 => by rw [pow_one, pow_zero, mono_one, one_mul]
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, pow_G41 m, pow_two, GG41,
      mul_assoc, mul_comm G41 C41, CG41, ← mul_assoc, mono_mul, zero_add, pow_succ]

/-- `G(Xʳ) = Σ_t χ₄₁(t) e_{rt}`. -/
def Gm41 (r : ZMod 41) : GR41 := gs41 (fun i => mono (chi41 i) (r * (i : ZMod 41))) 41

theorem Gm41_tab : ∀ r : ℕ, r < 41 → r ≠ 0 →
    gs41 (fun i => if (1 : ZMod 41) = (r : ZMod 41) * (i : ZMod 41) then chi41 i else 0) 41
      = chi41 r := by
  decide +kernel

/-- **The coefficient of `e₁` in `G(Xʳ)` is `χ₄₁(r)`**, for `41 ∤ r`. -/
theorem Gm41_one {r : ℕ} (h : r % 41 ≠ 0) : (Gm41 (r : ZMod 41)).c 1 = chi41 r := by
  unfold Gm41
  rw [gs41_c, ← ZMod.natCast_mod, ← chi41_mod]
  exact Gm41_tab _ (Nat.mod_lt r (by decide)) h

/-! ## 5. Reduction mod `p` and Frobenius -/

/-- **`ℤ[C₄₁] / p`**: congruence `x ≡ y ⇔ ∃ z, x − y = p z`. -/
def crP41 (p : ℕ) : CR GR41 where
  eqv x y := ∃ z, x - y = (p : GR41) * z
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  refl x := ⟨0, by ring⟩
  symm := fun ⟨z, h⟩ => ⟨-z, by linear_combination -h⟩
  trans := fun ⟨z, h⟩ ⟨w, h'⟩ => ⟨z + w, by linear_combination h + h'⟩
  add_resp := fun ⟨z, h⟩ ⟨w, h'⟩ => ⟨z + w, by linear_combination h + h'⟩
  mul_resp := fun {a a' b b'} ⟨z, h⟩ ⟨w, h'⟩ => ⟨z * b + a' * w, by linear_combination b * h + a' * h'⟩
  neg_resp := fun ⟨z, h⟩ => ⟨-z, by linear_combination -h⟩
  add_assoc a b c := ⟨0, by ring⟩
  add_comm a b := ⟨0, by ring⟩
  zero_add a := ⟨0, by ring⟩
  add_neg a := ⟨0, by ring⟩
  mul_assoc a b c := ⟨0, by ring⟩
  mul_comm a b := ⟨0, by ring⟩
  one_mul a := ⟨0, by ring⟩
  mul_add a b c := ⟨0, by ring⟩

theorem nc41 (p : ℕ) : ∀ k : ℕ, (crP41 p).nc k = (k : GR41)
  | 0 => by rw [Nat.cast_zero]; rfl
  | 1 => by rw [Nat.cast_one]; rfl
  | k + 2 => by
    show (crP41 p).nc (k + 1) + 1 = ((k + 2 : ℕ) : GR41)
    rw [nc41 p (k + 1), Nat.cast_succ (k + 1)]

theorem char41 (p : ℕ) : (crP41 p).eqv ((crP41 p).nc p) (crP41 p).zero := by
  rw [nc41]; exact ⟨1, by show (p : GR41) - 0 = p * 1; ring⟩

theorem pw41 (p : ℕ) (x : GR41) : ∀ n, (crP41 p).pw x n = x ^ n
  | 0 => (pow_zero x).symm
  | n + 1 => by
    show (crP41 p).pw x n * x = x ^ (n + 1)
    rw [pw41 p x n, pow_succ]

/-- **Frobenius on finite sums**: `(Σ fᵢ)^p ≡ Σ fᵢ^p (mod p)`. -/
theorem frob_gs41 {p : ℕ} (hp : IsPrime p) (f : ℕ → GR41) : ∀ n,
    (crP41 p).eqv (gs41 f n ^ p) (gs41 (fun i => f i ^ p) n)
  | 0 => by
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.1; omega⟩
    have h0 := CR.pw_zero_succ (crP41 p) k
    rw [pw41, ← hk] at h0
    exact h0
  | n + 1 => by
    have h := CR.frob (crP41 p) hp (char41 p) (gs41 f n) (f n)
    rw [pw41, pw41, pw41] at h
    exact (crP41 p).trans h ((crP41 p).add_resp (frob_gs41 hp f n) ((crP41 p).refl _))

/-- **Frobenius on the Gauss sum**: `G^p ≡ G(X^p) (mod p)` for an odd prime `p`. -/
theorem frob_G41 {p : ℕ} (hp : IsPrime p) (hodd : p % 2 = 1) :
    (crP41 p).eqv (G41 ^ p) (Gm41 (p : ZMod 41)) := by
  have e : G41 = gs41 (fun i => mono (chi41 i) (i : ZMod 41)) 41 := by
    rw [eq_sum G41]
    exact gs41_congr 41 fun i _ => by show mono (G41.c _) _ = _; rw [G41_c, ZMod.val_natCast, chi41_mod]
  rw [e]
  refine (crP41 p).trans (frob_gs41 hp _ 41) ⟨0, ?_⟩
  rw [mul_zero, sub_eq_zero]
  refine gs41_congr 41 fun i _ => ?_
  rw [mono_pow]
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  rw [hk, chi41_pow_odd]

end GR41

open GR41 in
/-- **`41^{(p−1)/2} ≡ χ₄₁(p) (mod p)`** for a prime `p ∉ {2, 41}`. -/
theorem pow41_chi {p : ℕ} (hp : IsPrime p) (hodd : p % 2 = 1) (h41 : p % 41 ≠ 0) :
    Cg p (41 ^ ((p - 1) / 2)) (chi41 p) := by
  obtain ⟨z, hz⟩ := frob_G41 hp hodd
  rw [show p = 2 * ((p - 1) / 2) + 1 by omega, pow_G41, ← show p = 2 * ((p - 1) / 2) + 1 by omega]
    at hz
  have h1 := congrArg (fun x : GR41 => x.c 1) hz
  simp only [sub_c, natCast_mul_c, mono_zero_mul_c, G41_c, Gm41_one h41] at h1
  rw [show ((1 : ZMod 41)).val = 1 from rfl, chi41_one, Int.mul_one] at h1
  exact ⟨z.c 1, h1⟩

/-- **Quadratic reciprocity for `41`**: `(41/p) = (p/41)` for every prime `p ∉ {2, 41}`. -/
theorem leg_41 {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) (h41 : p ≠ 41) : leg p 41 = chi41 p := by
  have h3 : 3 ≤ p := by have := hp.1; omega
  have hodd := prime_odd hp h3
  have hm : p % 41 ≠ 0 := by
    intro h
    rcases hp.2 41 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · exact absurd h' (by decide)
    · exact h41 h'.symm
  have a := pow41_chi hp hodd hm
  have b := euler_leg hp h3 41
  have hd : (p : ℤ) ∣ leg p 41 - chi41 p := by
    obtain ⟨x, hx⟩ := a; obtain ⟨y, hy⟩ := b
    exact ⟨x - y, by linear_combination hx - hy⟩
  have l1 := leg_le hp h3 41
  have l2 := chi41_bound p
  have := small_zero h3 (by omega) (by omega) hd
  omega

end TDLean.Millennium.BSD.CF
