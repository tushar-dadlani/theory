import TDLean.Millennium.BSDQFrob

/-!
# Sextic twists `y² = x³ + D`: the Eisenstein integers `ℤ[ω]`, choice-free

The ring `ℤ[ω]`, `ω² + ω + 1 = 0`, written from scratch (mathlib's `QuadraticAlgebra`, `ZMod`
field lemmas and `MulChar` are avoided), and the group ring `R[ℤ/p]` over any commutative ring:

* `ZW`: pairs `a + bω`, a commutative ring (`ZW.commRing`), conjugation `cjW` (`ω̄ = ω² = −1 − ω`),
  the norm `nW (a + bω) = a² − ab + b²`, `nW_mul`, `mul_cjW` (`z z̄ = N z`);
* **`nW_eq_zero`**, **`zw_mul_eq_zero`**: `ℤ[ω]` is a domain (via `4N = (2a − b)² + 3b²`);
* the six units `uW k = (1 + ω)^k` (`k < 6`), `uW 6 = 0`; **`unit_of_norm_one`**: `N z = 1 ⇒ z = uW k`;
* `WDvd l z` (`z ∈ l ℤ[ω]`), and the reduction `ρ_w(a + bω) = a + bw` modulo `p ∣ w² + w + 1`
  (**`rhoW_mul`**);
* `GRR R p`: functions `ℤ/p → R` with convolution, a commutative ring; monomials, augmentation,
  `N = Σ e_t`, and **`gauss_coeff`**: the `e_s` coefficient of `(Σ χ₁(t)e_t)(Σ χ₂(t)e_t)` is
  `χ₁(s)χ₂(s) J(χ₁, χ₂)` for a unit `s` (the `ℤ[i]`-only `BSD17CoeffGR` made generic).

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-! ## 1. The ring `ℤ[ω]` -/

/-- `a + bω` with `ω² = −1 − ω`. -/
@[ext] structure ZW where
  re : ℤ
  im : ℤ
deriving DecidableEq

namespace ZW

instance : Zero ZW := ⟨⟨0, 0⟩⟩
instance : One ZW := ⟨⟨1, 0⟩⟩
instance : Add ZW := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg ZW := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub ZW := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul ZW :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

theorem re_zero : (0 : ZW).re = 0 := rfl
theorem im_zero : (0 : ZW).im = 0 := rfl
theorem re_one : (1 : ZW).re = 1 := rfl
theorem im_one : (1 : ZW).im = 0 := rfl
theorem re_add (x y : ZW) : (x + y).re = x.re + y.re := rfl
theorem im_add (x y : ZW) : (x + y).im = x.im + y.im := rfl
theorem re_neg (x : ZW) : (-x).re = -x.re := rfl
theorem im_neg (x : ZW) : (-x).im = -x.im := rfl
theorem re_sub (x y : ZW) : (x - y).re = x.re - y.re := rfl
theorem im_sub (x y : ZW) : (x - y).im = x.im - y.im := rfl
theorem re_mul (x y : ZW) : (x * y).re = x.re * y.re - x.im * y.im := rfl
theorem im_mul (x y : ZW) : (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

instance commRing : CommRing ZW where
  add_assoc x y z := ZW.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add x := ZW.ext (Int.zero_add _) (Int.zero_add _)
  add_zero x := ZW.ext (Int.add_zero _) (Int.add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg x y := ZW.ext (Int.sub_eq_add_neg) (Int.sub_eq_add_neg)
  neg_add_cancel x := ZW.ext (Int.add_left_neg _) (Int.add_left_neg _)
  add_comm x y := ZW.ext (Int.add_comm _ _) (Int.add_comm _ _)
  mul_assoc x y z := ZW.ext (by simp only [re_mul, im_mul]; ring) (by simp only [re_mul, im_mul]; ring)
  one_mul x := ZW.ext (by simp only [re_mul, re_one, im_one]; ring)
    (by simp only [im_mul, re_one, im_one]; ring)
  mul_one x := ZW.ext (by simp only [re_mul, re_one, im_one]; ring)
    (by simp only [im_mul, re_one, im_one]; ring)
  left_distrib x y z := ZW.ext (by simp only [re_mul, im_mul, re_add, im_add]; ring)
    (by simp only [re_mul, im_mul, re_add, im_add]; ring)
  right_distrib x y z := ZW.ext (by simp only [re_mul, im_mul, re_add, im_add]; ring)
    (by simp only [re_mul, im_mul, re_add, im_add]; ring)
  zero_mul x := ZW.ext (by simp only [re_mul, re_zero, im_zero]; ring)
    (by simp only [im_mul, re_zero, im_zero]; ring)
  mul_zero x := ZW.ext (by simp only [re_mul, re_zero, im_zero]; ring)
    (by simp only [im_mul, re_zero, im_zero]; ring)
  mul_comm x y := ZW.ext (by simp only [re_mul]; ring) (by simp only [im_mul]; ring)
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n := ZW.ext (by push_cast; rfl) (by show (0 : ℤ) = 0 + 0; rfl)
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := ZW.ext (by show Int.negSucc n = -((n + 1 : ℕ) : ℤ); rfl) rfl

theorem re_natCast (n : ℕ) : (n : ZW).re = n := rfl
theorem im_natCast (n : ℕ) : (n : ZW).im = 0 := rfl
theorem re_intCast (n : ℤ) : (n : ZW).re = n := rfl
theorem im_intCast (n : ℤ) : (n : ZW).im = 0 := rfl

end ZW

open ZW

/-- `ω`. -/
def omW : ZW := ⟨0, 1⟩

theorem omW_sq : omW * omW = -1 - omW := by decide

/-- Conjugation: `conj(a + bω) = (a − b) − bω`. -/
def cjW (z : ZW) : ZW := ⟨z.re - z.im, -z.im⟩

theorem cjW_mul (z w : ZW) : cjW (z * w) = cjW z * cjW w :=
  ZW.ext (by simp only [cjW, re_mul, im_mul]; ring) (by simp only [cjW, re_mul, im_mul]; ring)

theorem cjW_add (z w : ZW) : cjW (z + w) = cjW z + cjW w :=
  ZW.ext (by simp only [cjW, re_add, im_add]; ring) (by simp only [cjW, re_add, im_add]; ring)

theorem cjW_sub (z w : ZW) : cjW (z - w) = cjW z - cjW w :=
  ZW.ext (by simp only [cjW, re_sub, im_sub]; ring) (by simp only [cjW, re_sub, im_sub]; ring)

theorem cjW_cjW (z : ZW) : cjW (cjW z) = z := ZW.ext (by simp only [cjW]; ring) (by simp only [cjW]; ring)

theorem cjW_intCast (n : ℤ) : cjW (n : ZW) = n := ZW.ext (by simp only [cjW, re_intCast, im_intCast]; ring)
  (by simp only [cjW, im_intCast]; ring)

theorem cjW_natCast (n : ℕ) : cjW (n : ZW) = n := ZW.ext (by simp only [cjW, re_natCast, im_natCast]; ring)
  (by simp only [cjW, im_natCast]; ring)

theorem cjW_one : cjW 1 = 1 := rfl

theorem cjW_neg (z : ZW) : cjW (-z) = -cjW z := ZW.ext (by simp only [cjW, re_neg, im_neg]; ring)
  (by simp only [cjW, im_neg])

theorem cjW_pow (z : ZW) : ∀ n : ℕ, cjW (z ^ n) = cjW z ^ n
  | 0 => by rw [pow_zero, pow_zero]; rfl
  | n + 1 => by rw [pow_succ, pow_succ, cjW_mul, cjW_pow z n]

/-- The norm `N(a + bω) = a² − ab + b²`. -/
def nW (z : ZW) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

theorem nW_mul (z w : ZW) : nW (z * w) = nW z * nW w := by
  unfold nW; rw [re_mul, im_mul]; ring

theorem mul_cjW (z : ZW) : z * cjW z = (nW z : ZW) :=
  ZW.ext (by rw [re_mul, re_intCast]; unfold nW cjW; ring) (by rw [im_mul, im_intCast]; unfold cjW; ring)

theorem nW_cjW (z : ZW) : nW (cjW z) = nW z := by unfold nW cjW; ring

theorem four_nW (z : ZW) : 4 * nW z = (2 * z.re - z.im) * (2 * z.re - z.im) + 3 * (z.im * z.im) := by
  unfold nW; ring

theorem nW_nonneg (z : ZW) : 0 ≤ nW z := by
  have h := four_nW z
  have h1 := sq_nonneg' (2 * z.re - z.im)
  have h2 := sq_nonneg' z.im
  omega

theorem int_sq_eq_zero {x : ℤ} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> exact h

/-- **`N z = 0 ⇒ z = 0`.** -/
theorem nW_eq_zero {z : ZW} (h : nW z = 0) : z = 0 := by
  have h4 := four_nW z
  have h1 := sq_nonneg' (2 * z.re - z.im)
  have h2 := sq_nonneg' z.im
  have hb : z.im * z.im = 0 := by omega
  have hb' := int_sq_eq_zero hb
  have ha : (2 * z.re - z.im) * (2 * z.re - z.im) = 0 := by omega
  have ha' := int_sq_eq_zero ha
  exact ZW.ext (by show z.re = 0; omega) hb'

/-- **`ℤ[ω]` is a domain.** -/
theorem zw_mul_eq_zero {z w : ZW} (h : z * w = 0) : z = 0 ∨ w = 0 := by
  have e := congrArg nW h
  rw [nW_mul, show nW 0 = 0 from rfl] at e
  rcases Int.mul_eq_zero.mp e with e | e
  · exact Or.inl (nW_eq_zero e)
  · exact Or.inr (nW_eq_zero e)

theorem zw_cancel {c z w : ZW} (hc : c ≠ 0) (h : c * z = c * w) : z = w := by
  have e : c * (z - w) = 0 := by rw [mul_sub, h, sub_self]
  rcases zw_mul_eq_zero e with e | e
  · exact absurd e hc
  · exact sub_eq_zero.mp e

theorem zw_cancel_int {n : ℤ} (hn : n ≠ 0) {z w : ZW} (h : (n : ZW) * z = n * w) : z = w :=
  zw_cancel (fun e => hn (by have := congrArg ZW.re e; exact this)) h

/-! ## 2. Units -/

/-- `uW k = (1 + ω)^k` for `k < 6`: `1, 1 + ω, ω, −1, −1 − ω, −ω`; `uW 6 = 0`. -/
def uW : ℕ → ZW
  | 0 => ⟨1, 0⟩
  | 1 => ⟨1, 1⟩
  | 2 => ⟨0, 1⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨-1, -1⟩
  | 5 => ⟨0, -1⟩
  | _ => 0

theorem uW_mul : ∀ k, k < 6 → ∀ l, l < 6 → uW ((k + l) % 6) = uW k * uW l := by decide +kernel

theorem uW_six (z : ZW) : uW 6 * z = 0 := by show (0 : ZW) * z = 0; rw [zero_mul]

theorem uW_norm : ∀ k, k < 6 → nW (uW k) = 1 := by decide +kernel

theorem uW_cj : ∀ k, k < 7 → cjW (uW k) = uW ((6 - k) % 6 + 6 * (k / 6)) := by decide +kernel

theorem uW_pow6 : ∀ k, k < 6 → uW k ^ 6 = 1 := by decide +kernel

theorem small_of_sq {x : ℤ} {k : ℤ} (hk : 0 ≤ k) (h : x * x < (k + 1) * (k + 1)) : -k ≤ x ∧ x ≤ k := by
  constructor
  · rcases Int.lt_or_le x (-k) with h' | h'
    · exfalso
      have e1 : k + 1 ≤ -x := by omega
      have := Int.mul_le_mul e1 e1 (by omega) (by omega)
      rw [show -x * -x = x * x by ring] at this
      omega
    · exact h'
  · rcases Int.lt_or_le k x with h' | h'
    · exfalso
      have e1 : k + 1 ≤ x := by omega
      have := Int.mul_le_mul e1 e1 (by omega) (by omega)
      omega
    · exact h'

theorem unit_box : ∀ a b : ℤ, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 → a ^ 2 - a * b + b ^ 2 = 1 →
    ∃ k, k < 6 ∧ (⟨a, b⟩ : ZW) = uW k := by
  intro a b ha1 ha2 hb1 hb2 h
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact absurd h (by decide)
  · exact ⟨5, by decide, rfl⟩
  · exact absurd h (by decide)
  · exact ⟨2, by decide, rfl⟩
  · exact absurd h (by decide)
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩

/-- **`N z = 1 ⇒ z` is one of the six units.** -/
theorem unit_of_norm_one {z : ZW} (h : nW z = 1) : ∃ k, k < 6 ∧ z = uW k := by
  have h4 := four_nW z
  have h1 := sq_nonneg' (2 * z.re - z.im)
  have h2 := sq_nonneg' z.im
  have hb := small_of_sq (k := 1) (by decide) (show z.im * z.im < (1 + 1) * (1 + 1) by omega)
  have hc := small_of_sq (k := 2) (by decide)
    (show (2 * z.re - z.im) * (2 * z.re - z.im) < (2 + 1) * (2 + 1) by omega)
  obtain ⟨k, hk, e⟩ := unit_box z.re z.im (by omega) (by omega) hb.1 hb.2 (by unfold nW at h; exact h)
  exact ⟨k, hk, e⟩

/-! ## 3. Divisibility by a rational integer, and reduction mod a split prime -/

/-- `z ∈ l ℤ[ω]`. -/
def WDvd (l : ℤ) (z : ZW) : Prop := ∃ w : ZW, z = (l : ZW) * w

theorem wdvd_iff {l : ℤ} {z : ZW} : WDvd l z ↔ l ∣ z.re ∧ l ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [re_mul, im_mul, re_intCast, im_intCast]
    exact ⟨⟨w.re, by ring⟩, ⟨w.im, by ring⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ZW.ext ?_ ?_⟩
    · rw [re_mul, re_intCast, im_intCast, ha]; ring
    · rw [im_mul, re_intCast, im_intCast, hb]; ring

theorem wdvd_add {l : ℤ} {z w : ZW} (h1 : WDvd l z) (h2 : WDvd l w) : WDvd l (z + w) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, by rw [ha, hb]; ring⟩

theorem wdvd_sub {l : ℤ} {z w : ZW} (h1 : WDvd l z) (h2 : WDvd l w) : WDvd l (z - w) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a - b, by rw [ha, hb]; ring⟩

theorem wdvd_mul_left {l : ℤ} (c : ZW) {z : ZW} (h : WDvd l z) : WDvd l (c * z) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨c * a, by rw [ha]; ring⟩

theorem wdvd_cj {l : ℤ} {z : ZW} (h : WDvd l z) : WDvd l (cjW z) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨cjW a, by rw [ha, cjW_mul, cjW_intCast]⟩

/-- `ρ_w(a + bω) = a + bw`. -/
def rhoW (w : ℤ) (z : ZW) : ℤ := z.re + z.im * w

theorem rhoW_add (w : ℤ) (z u : ZW) : rhoW w (z + u) = rhoW w z + rhoW w u := by
  unfold rhoW; rw [re_add, im_add]; ring

theorem rhoW_sub (w : ℤ) (z u : ZW) : rhoW w (z - u) = rhoW w z - rhoW w u := by
  unfold rhoW; rw [re_sub, im_sub]; ring

theorem rhoW_intCast (w n : ℤ) : rhoW w (n : ZW) = n := by
  unfold rhoW; rw [re_intCast, im_intCast]; ring

theorem rhoW_natCast (w : ℤ) (n : ℕ) : rhoW w (n : ZW) = n := by
  unfold rhoW; rw [re_natCast, im_natCast]; ring

theorem rhoW_zero (w : ℤ) : rhoW w 0 = 0 := by unfold rhoW; rw [re_zero, im_zero]; ring

/-- **`ρ_w` is multiplicative mod `p`** when `p ∣ w² + w + 1`. -/
theorem rhoW_mul {p w : ℤ} (hw : p ∣ w ^ 2 + w + 1) (z u : ZW) :
    p ∣ rhoW w (z * u) - rhoW w z * rhoW w u := by
  obtain ⟨c, hc⟩ := hw
  refine ⟨-(z.im * u.im * c), ?_⟩
  unfold rhoW; rw [re_mul, im_mul]; linear_combination (-(z.im * u.im)) * hc

theorem rhoW_pow {p w : ℤ} (hw : p ∣ w ^ 2 + w + 1) (z : ZW) :
    ∀ n : ℕ, p ∣ rhoW w (z ^ n) - rhoW w z ^ n
  | 0 => ⟨0, by unfold rhoW; rw [pow_zero, pow_zero, re_one, im_one]; ring⟩
  | n + 1 => by
    obtain ⟨a, ha⟩ := rhoW_pow hw z n
    obtain ⟨b, hb⟩ := rhoW_mul hw (z ^ n) z
    rw [pow_succ, pow_succ]
    exact ⟨b + a * rhoW w z, by linear_combination hb + rhoW w z * ha⟩

theorem rhoW_wdvd {p w : ℤ} {z : ZW} (h : WDvd p z) : p ∣ rhoW w z := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨u.re + u.im * w, ?_⟩
  unfold rhoW; rw [re_mul, im_mul, re_intCast, im_intCast]; ring

/-- `ρ_w(conj z) = ρ_{w'}(z)` with `w' = −1 − w` (the other root). -/
theorem rhoW_cj (w : ℤ) (z : ZW) : rhoW w (cjW z) = rhoW (-1 - w) z := by
  unfold rhoW cjW; ring

/-- The values of `ρ_w` on the units: `1, 1 + w, w, −1, −1 − w, −w`. -/
def zz (w : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1 + w
  | 2 => w
  | 3 => -1
  | 4 => -1 - w
  | 5 => -w
  | _ => 0

theorem rhoW_uW (w : ℤ) : ∀ k, rhoW w (uW k) = zz w k
  | 0 => by unfold rhoW; show (1 : ℤ) + 0 * w = 1; ring
  | 1 => by unfold rhoW; show (1 : ℤ) + 1 * w = 1 + w; ring
  | 2 => by unfold rhoW; show (0 : ℤ) + 1 * w = w; ring
  | 3 => by unfold rhoW; show (-1 : ℤ) + 0 * w = -1; ring
  | 4 => by unfold rhoW; show (-1 : ℤ) + -1 * w = -1 - w; ring
  | 5 => by unfold rhoW; show (0 : ℤ) + -1 * w = -w; ring
  | k + 6 => by unfold rhoW; show (0 : ℤ) + 0 * w = 0; ring

/-- An element divisible by `p` at both reductions `ρ_w`, `ρ_{−1−w}` is in `p ℤ[ω]`, when
`p ∤ 2w + 1`. -/
theorem wdvd_of_rho {p w : ℤ} {z : ZW} (hp : ∀ a b : ℤ, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (h21 : ¬ p ∣ 2 * w + 1) (h1 : p ∣ rhoW w z) (h2 : p ∣ rhoW (-1 - w) z) : WDvd p z := by
  unfold rhoW at h1 h2
  have hd : p ∣ z.im * (2 * w + 1) := by
    obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
    exact ⟨a - b, by linear_combination ha - hb⟩
  have him : p ∣ z.im := (hp _ _ hd).resolve_right h21
  have hre : p ∣ z.re := by
    obtain ⟨a, ha⟩ := h1; obtain ⟨c, hc⟩ := him
    exact ⟨a - c * w, by linear_combination ha - w * hc⟩
  exact wdvd_iff.mpr ⟨hre, him⟩

/-! ## 4. The group ring `R[ℤ/p]` -/

/-- Elements of `R[ℤ/p]`, as coefficient functions. -/
@[ext] structure GRR (R : Type) (p : ℕ) where
  c : ZMod p → R

namespace GRR

variable {R : Type} [CommRing R] {p : ℕ} [NeZero p]

instance : Zero (GRR R p) := ⟨⟨fun _ => 0⟩⟩
instance : One (GRR R p) := ⟨⟨fun t => if t = 0 then 1 else 0⟩⟩
instance : Add (GRR R p) := ⟨fun x y => ⟨fun t => x.c t + y.c t⟩⟩
instance : Neg (GRR R p) := ⟨fun x => ⟨fun t => -x.c t⟩⟩
instance : Mul (GRR R p) := ⟨fun x y => ⟨fun s => zs17 (fun t => x.c t * y.c (s - t))⟩⟩

theorem ext' {x y : GRR R p} (h : ∀ s, x.c s = y.c s) : x = y := GRR.ext (funext h)

theorem ite_mul (P : Prop) [Decidable P] (a b : R) :
    (if P then a else 0) * b = if P then a * b else 0 := by
  by_cases h : P
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, zero_mul]

theorem ite_add (P : Prop) [Decidable P] (a b : R) :
    ((if P then a else 0) + if P then b else 0) = if P then a + b else 0 := by
  by_cases h : P
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

theorem zero_c (t : ZMod p) : (0 : GRR R p).c t = 0 := rfl
theorem one_c (t : ZMod p) : (1 : GRR R p).c t = if t = 0 then 1 else 0 := rfl
theorem add_c (x y : GRR R p) (t : ZMod p) : (x + y).c t = x.c t + y.c t := rfl
theorem neg_c (x : GRR R p) (t : ZMod p) : (-x).c t = -x.c t := rfl
theorem mul_c (x y : GRR R p) (s : ZMod p) :
    (x * y).c s = zs17 (fun t => x.c t * y.c (s - t)) := rfl

theorem mul_comm' (x y : GRR R p) : x * y = y * x := by
  refine ext' fun s => ?_
  rw [mul_c, mul_c, ← zs17_perm (fun t => y.c t * x.c (s - t)) (fun t => s - t) (fun t => s - t)
    (fun t => by ring) (fun t => by ring)]
  exact zs17_congr fun t => by rw [show s - (s - t) = t by ring]; ring

theorem mul_assoc' (x y z : GRR R p) : x * y * z = x * (y * z) := by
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

theorem one_mul' (x : GRR R p) : 1 * x = x := by
  refine ext' fun s => ?_
  rw [mul_c]
  rw [zs17_congr (g := fun t => if t = 0 then x.c (s - t) else 0) fun t => by
    rw [one_c, ite_mul, one_mul]]
  rw [zs17_single (fun t => x.c (s - t)) 0, sub_zero]

theorem left_distrib' (x y z : GRR R p) : x * (y + z) = x * y + x * z := by
  refine ext' fun s => ?_
  rw [mul_c, add_c, mul_c, mul_c, ← zs17_add]
  exact zs17_congr fun t => by rw [add_c]; ring

theorem zero_mul' (x : GRR R p) : 0 * x = 0 := by
  refine ext' fun s => ?_
  rw [mul_c, zs17_congr (g := fun _ => 0) fun t => by rw [zero_c, zero_mul], zs17_zero']
  rfl

instance commRing : CommRing (GRR R p) where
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

theorem sub_c (x y : GRR R p) (t : ZMod p) : (x - y).c t = x.c t - y.c t := by
  rw [sub_eq_add_neg, add_c, neg_c, ← sub_eq_add_neg]

/-- The monomial `c · e_t`. -/
def mono (c : R) (t : ZMod p) : GRR R p := ⟨fun s => if s = t then c else 0⟩

theorem mono_c (c : R) (t s : ZMod p) : (mono c t).c s = if s = t then c else 0 := rfl

theorem mono_mul (c d : R) (s t : ZMod p) : mono c s * mono d t = mono (c * d) (s + t) := by
  refine ext' fun r => ?_
  rw [mul_c]
  rw [zs17_congr (g := fun u => if u = s then c * (mono d t).c (r - u) else 0) fun u => by
    rw [mono_c, ite_mul]]
  rw [zs17_single (fun u => c * (mono d t).c (r - u)) s, mono_c, mono_c]
  by_cases h : r = s + t
  · rw [if_pos h, if_pos (by rw [h]; ring)]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h']; ring)), mul_zero]

theorem mono_add (c d : R) (t : ZMod p) : mono c t + mono d t = mono (c + d) t := by
  refine ext' fun s => ?_; rw [add_c, mono_c, mono_c, mono_c, ite_add]

theorem mono_one : (mono 1 0 : GRR R p) = 1 := rfl

theorem mono_zero (t : ZMod p) : (mono 0 t : GRR R p) = 0 := by
  refine ext' fun s => ?_; rw [mono_c, ite_self]; rfl

theorem mono_pow (c : R) (t : ZMod p) : ∀ n : ℕ, mono c t ^ n = mono (c ^ n) ((n : ZMod p) * t)
  | 0 => by rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul]; rfl
  | n + 1 => by
    rw [pow_succ, mono_pow c t n, mono_mul, pow_succ]
    congr 1; push_cast; ring

theorem natCast_eq_mono : ∀ n : ℕ, ((n : ℕ) : GRR R p) = mono (n : R) 0
  | 0 => by rw [Nat.cast_zero, Nat.cast_zero, mono_zero]
  | n + 1 => by rw [Nat.cast_succ, natCast_eq_mono n, ← mono_one, mono_add, Nat.cast_succ]

theorem mono_zero_mul_c (c : R) (x : GRR R p) (s : ZMod p) :
    (mono c 0 * x).c s = c * x.c s := by
  rw [mul_c]
  rw [zs17_congr (g := fun u => if u = 0 then c * x.c (s - u) else 0) fun u => by
    rw [mono_c, ite_mul]]
  rw [zs17_single (fun u => c * x.c (s - u)) 0, sub_zero]

theorem natCast_mul_c (n : ℕ) (x : GRR R p) (s : ZMod p) : ((n : GRR R p) * x).c s = n * x.c s := by
  rw [natCast_eq_mono, mono_zero_mul_c]

theorem natCast_c (n : ℕ) (s : ZMod p) :
    ((n : GRR R p)).c s = if s = 0 then (n : R) else 0 := by
  rw [natCast_eq_mono, mono_c]

theorem mono_zero_mul (c d : R) : (mono c 0 : GRR R p) * mono d 0 = mono (c * d) 0 := by
  rw [mono_mul, add_zero]

theorem gs17_c (f : ℕ → GRR R p) (s : ZMod p) : ∀ n, (gs17 f n).c s = gs17 (fun i => (f i).c s) n
  | 0 => rfl
  | n + 1 => by
    show (gs17 f n + f n).c s = gs17 _ n + (f n).c s
    rw [add_c, gs17_c f s n]

theorem zs17_c (f : ZMod p → GRR R p) (s : ZMod p) : (zs17 f).c s = zs17 (fun t => (f t).c s) :=
  gs17_c _ s p

/-- Every element is `Σ_t x_t e_t`. -/
theorem eq_sum (x : GRR R p) : x = zs17 (fun t => mono (x.c t) t) := by
  refine ext' fun s => ?_
  rw [zs17_c]
  exact (zs17_single' (fun t => x.c t) s).symm

/-- The augmentation `ε(x) = Σ_t x_t`. -/
def eps (x : GRR R p) : R := zs17 x.c

/-- `N = Σ_t e_t`. -/
def NN : GRR R p := ⟨fun _ => 1⟩

theorem NN_mul (x : GRR R p) : NN * x = mono (eps x) 0 * NN := by
  refine ext' fun s => ?_
  rw [mul_c, mono_zero_mul_c]
  show zs17 (fun t => 1 * x.c (s - t)) = eps x * 1
  rw [mul_one, eps, ← zs17_perm x.c (fun t => s - t) (fun t => s - t) (fun t => by ring)
    (fun t => by ring)]
  exact zs17_congr fun t => one_mul _

theorem eps_mul (x y : GRR R p) : eps (x * y) = eps x * eps y := by
  unfold eps
  show zs17 (fun s => zs17 (fun t => x.c t * y.c (s - t))) = _
  rw [zs17_swap, ← zs17_mul_right]
  refine zs17_congr fun t => ?_
  rw [← zs17_mul_left]
  exact zs17_perm (fun u => x.c t * y.c u) (fun s => s - t) (fun u => u + t) (fun s => by ring)
    (fun u => by ring)

theorem eps_NN : eps (NN : GRR R p) = p := by
  unfold eps; show zs17 (fun _ => (1 : R)) = _; rw [zs17_const, mul_one]

theorem eps_mono (c : R) : eps (mono c 0 : GRR R p) = c := by
  show zs17 (fun t => if t = 0 then c else 0) = c
  exact zs17_single (fun _ => c) 0

theorem NN_NN : (NN : GRR R p) * NN = (p : GRR R p) * NN := by
  rw [NN_mul, eps_NN, natCast_eq_mono]

/-- **The coefficient of `e_s`, `s` a unit, in `(Σ χ₁(t) e_t)(Σ χ₂(t) e_t)` is
`χ₁(s)χ₂(s) J(χ₁, χ₂)`.** -/
theorem gauss_coeff (χ₁ χ₂ : ZMod p → R) (h1 : ∀ x y, χ₁ (x * y) = χ₁ x * χ₁ y)
    (h2 : ∀ x y, χ₂ (x * y) = χ₂ x * χ₂ y) {s s' : ZMod p} (hs : s * s' = 1) :
    ((⟨χ₁⟩ : GRR R p) * ⟨χ₂⟩).c s = χ₁ s * χ₂ s * zs17 (fun u => χ₁ u * χ₂ (1 - u)) := by
  rw [mul_c, ← zs17_mul_left]
  rw [← zs17_perm (fun t => χ₁ t * χ₂ (s - t)) (fun u => s * u) (fun t => s' * t)
    (fun u => by dsimp only; rw [← mul_assoc, mul_comm s' s, hs, one_mul])
    (fun t => by dsimp only; rw [← mul_assoc, hs, one_mul])]
  refine zs17_congr fun u => ?_
  show χ₁ (s * u) * χ₂ (s - s * u) = _
  rw [show s - s * u = s * (1 - u) by ring, h1, h2]; ring

/-- The coefficient of `e₀`: `χ₂(−1) Σ_t χ₁(t) χ₂(t)`. -/
theorem gauss_coeff_zero (χ₁ χ₂ : ZMod p → R)
    (h2 : ∀ x y, χ₂ (x * y) = χ₂ x * χ₂ y) :
    ((⟨χ₁⟩ : GRR R p) * ⟨χ₂⟩).c 0 = χ₂ (-1) * zs17 (fun t => χ₁ t * χ₂ t) := by
  rw [mul_c, ← zs17_mul_left]
  refine zs17_congr fun t => ?_
  show χ₁ t * χ₂ (0 - t) = _
  rw [show (0 : ZMod p) - t = -1 * t by ring, h2]; ring

end GRR

/-- info: 'TDLean.Millennium.BSD.SX.zw_mul_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms zw_mul_eq_zero

/-- info: 'TDLean.Millennium.BSD.SX.unit_of_norm_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms unit_of_norm_one

/-- info: 'TDLean.Millennium.BSD.SX.rhoW_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rhoW_mul

/-- info: 'TDLean.Millennium.BSD.SX.GRR.gauss_coeff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms GRR.gauss_coeff

/-- info: 'TDLean.Millennium.BSD.SX.GRR.commRing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms GRR.commRing

/-- info: 'TDLean.Millennium.BSD.SX.ZW.commRing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZW.commRing

end TDLean.Millennium.BSD.SX
