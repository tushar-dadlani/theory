import TDLean.Millennium.BSDQEps

/-!
# Quartic twists, functional equation I: circle sums in `ℤ[i]` and the 2-adic orbit identities,
choice-free

The dual theta coefficients of `E_D : y² = x³ − Dx` reduce (`BSDQFE2`) to circle sums over
`a² + b² = n` of Gaussian-integer weights. Here:

* `gS n F = Σ_{a²+b²=n} F(a, b) ∈ ℤ[i]` (componentwise `Cx.S41`): additive, `ℤ[i]`-linear, invariant
  under `b ↦ −b`, `(a, b) ↦ (b, a)`, multiplication by `i` (`gS_rotI`), and **`gS_rot2`**:
  `gS (2k) F = gS k (F ∘ (1 + i))` (every point of the circle `2k` is `(1 + i)α`, `N α = k`);
* the 2-adic Gauss sums `Q_{e,a}(k, l) = Σ_{x,y<M₀} P₂(x, y) ζ^{kx+ly}` (`M₀ = 4` or `8`) written as
  `QX + ζ₈ QY` with `QX, QY ∈ ℤ[i]` (`QXz`, `QYz`), and `QY = 0` (`QY_zero`, kernel check);
* the unit-orbit sums `G(β) = Σ_j (iω)^j Q(c iʲβ)`, `H(α) = Σ_j (iω)^j P₂(iʲα)` and the **orbit
  identities** (kernel checks over all residues mod 8 and all parameters):
  `ω G = i ε M₀ H` (`K = 1`, `orbK1`), and for `K = 2`: `G = 0` off `(1 + i)` (`orbK2_odd`),
  `ω (1 + i) W G((1 + i)α) = 8 i ε H(α)` (`orbK2`), `W² = ω`;
* **`orb_main1`**, **`orb_main2`**: for any `Λ` multiplicative in the Gaussian product, the circle sum
  `ω Σ_{Nβ=n} Q(cβ) Λ(β) β` equals `i ε K M₀ Σ_{Nα=n/K} P₂(α) Λ(α) α`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.QG

open TDLean.Constructive TDLean.Constructive.Cx
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QT

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-! ## 1. Circle sums in `ℤ[i]` -/

/-- `Σ_{a² + b² = n} F(a, b)` in `ℤ[i]`. -/
def gS (n : ℕ) (F : ℤ → ℤ → GaussianInt) : GaussianInt :=
  ⟨S41 n (fun a b => (F a b).re), S41 n (fun a b => (F a b).im)⟩

theorem gS_congr (n : ℕ) {F G : ℤ → ℤ → GaussianInt} (h : ∀ a b, F a b = G a b) : gS n F = gS n G := by
  rw [show F = G from funext fun a => funext fun b => h a b]

theorem gS_add (n : ℕ) (F G : ℤ → ℤ → GaussianInt) :
    gS n (fun a b => F a b + G a b) = gS n F + gS n G := by
  unfold gS
  refine Zsqrtd.ext ?_ ?_
  · simp only [Zsqrtd.re_add]; exact S41_add n _ _
  · simp only [Zsqrtd.im_add]; exact S41_add n _ _

theorem S41_neg' (n : ℕ) (f : ℤ → ℤ → ℤ) : S41 n (fun a b => -f a b) = -S41 n f := by
  rw [S41_congr n (g := fun a b => (-1) * f a b) (fun a b => by ring), S41_mul]; ring

theorem gS_mulc (n : ℕ) (z : GaussianInt) (F : ℤ → ℤ → GaussianInt) :
    gS n (fun a b => z * F a b) = z * gS n F := by
  unfold gS
  refine Zsqrtd.ext ?_ ?_
  · simp only [Zsqrtd.re_mul]
    rw [S41_congr n (g := fun a b => z.re * (F a b).re + (-1 * z.im) * (F a b).im) (fun a b => by ring),
      S41_add, S41_mul, S41_mul]
  · simp only [Zsqrtd.im_mul]
    rw [S41_congr n (g := fun a b => z.re * (F a b).im + z.im * (F a b).re) (fun a b => by ring),
      S41_add, S41_mul, S41_mul]

theorem gS_negB (n : ℕ) (F : ℤ → ℤ → GaussianInt) : gS n F = gS n (fun a b => F a (-b)) := by
  unfold gS; rw [S41_negB n (fun a b => (F a b).re), S41_negB n (fun a b => (F a b).im)]

theorem gS_negA (n : ℕ) (F : ℤ → ℤ → GaussianInt) : gS n F = gS n (fun a b => F (-a) b) := by
  unfold gS; rw [S41_negA n (fun a b => (F a b).re), S41_negA n (fun a b => (F a b).im)]

theorem gS_swap (n : ℕ) (F : ℤ → ℤ → GaussianInt) : gS n F = gS n (fun a b => F b a) := by
  unfold gS; rw [S41_swap n (fun a b => (F a b).re), S41_swap n (fun a b => (F a b).im)]

/-- Multiplication by `i`: `(a, b) ↦ (−b, a)`. -/
theorem gS_rotI (n : ℕ) (F : ℤ → ℤ → GaussianInt) : gS n F = gS n (fun a b => F (-b) a) := by
  rw [gS_negA n F, gS_swap n (fun a b => F (-a) b)]

/-- `4 Σ F = Σ (F + F∘i + F∘i² + F∘i³)`. -/
theorem gS_orbit (n : ℕ) (F : ℤ → ℤ → GaussianInt) :
    4 * gS n F = gS n (fun a b => F a b + F (-b) a + F (-a) (-b) + F b (-a)) := by
  have e1 := gS_rotI n F
  have e2 := gS_rotI n (fun a b => F (-b) a)
  have e3 := gS_rotI n (fun a b => F (-a) (-b))
  simp only [neg_neg] at e2 e3
  have h1 : gS n (fun a b => F (-b) a) = gS n F := e1.symm
  have h2 : gS n (fun a b => F (-a) (-b)) = gS n F := (e1.trans e2).symm
  have h3 : gS n (fun a b => F b (-a)) = gS n F := ((e1.trans e2).trans e3).symm
  rw [gS_add, gS_add, gS_add, h1, h2, h3]
  ring

/-! ### The rotation by `1 + i` -/

/-- The weight on the circle `m² + n² = 2k`. -/
abbrev XrQ (f : ℤ → ℤ → ℤ) (k : ℕ) (m n : ℤ) : ℤ :=
  if m * m + n * n = ((2 * k : ℕ) : ℤ) then f m n else 0

theorem rotAQ (f : ℤ → ℤ → ℤ) (k : ℕ) (m n : ℤ) (hm1 : -((2 * k : ℕ) : ℤ) ≤ m)
    (hm2 : m ≤ ((2 * k : ℕ) : ℤ)) (hn1 : -((2 * k : ℕ) : ℤ) ≤ n) (hn2 : n ≤ ((2 * k : ℕ) : ℤ)) :
    XrQ f k m n = zbx41 (fun a => zbx41 (fun b => if a - b = m ∧ a + b = n then XrQ f k m n else 0)
      (2 * k)) (2 * k) := by
  by_cases h : m * m + n * n = ((2 * k : ℕ) : ℤ)
  · have pm := sqpar41 m
    have pn := sqpar41 n
    have hpar : (m + n) % 2 = 0 := by
      generalize m * m = A at *; generalize n * n = B at *; push_cast at h; omega
    exact (pick2_41 _ m n (2 * k) hpar hm1 hm2 hn1 hn2).symm
  · have e : XrQ f k m n = 0 := by unfold XrQ; rw [if_neg h]
    rw [e]
    exact (zbx41_zero fun a _ _ => zbx41_zero fun b _ _ => by
      by_cases hc : a - b = m ∧ a + b = n
      · rw [if_pos hc]
      · rw [if_neg hc]).symm

theorem rotCQ (f : ℤ → ℤ → ℤ) (k : ℕ) (a b : ℤ) :
    zbx41 (fun m => zbx41 (fun n => if a - b = m ∧ a + b = n then XrQ f k m n else 0) (2 * k)) (2 * k) =
      XrQ f k (a - b) (a + b) := by
  by_cases hin : (-((2 * k : ℕ) : ℤ) ≤ a - b ∧ a - b ≤ ((2 * k : ℕ) : ℤ)) ∧
      (-((2 * k : ℕ) : ℤ) ≤ a + b ∧ a + b ≤ ((2 * k : ℕ) : ℤ))
  · rw [zbx41_congr (g := fun m => if m = a - b then XrQ f k m (a + b) else 0) fun m _ _ => by
      beta_reduce
      by_cases hm : m = a - b
      · rw [if_pos hm]
        rw [zbx41_congr (g := fun n => if n = a + b then XrQ f k m n else 0) fun n _ _ => by
          beta_reduce
          by_cases hn : n = a + b
          · rw [if_pos hn, if_pos ⟨hm.symm, hn.symm⟩]
          · rw [if_neg hn, if_neg (fun h => hn h.2.symm)]]
        exact zbx41_pick (fun n => XrQ f k m n) hin.2.1 hin.2.2
      · rw [if_neg hm]
        exact zbx41_zero fun n _ _ => by rw [if_neg (fun h => hm h.1.symm)]]
    exact zbx41_pick (fun m => XrQ f k m (a + b)) hin.1.1 hin.1.2
  · have hX : XrQ f k (a - b) (a + b) = 0 := by
      unfold XrQ
      refine if_neg fun h => ?_
      have h' : (a + b) * (a + b) + (a - b) * (a - b) = ((2 * k : ℕ) : ℤ) := by
        rw [Int.add_comm]; exact h
      by_cases p1 : -((2 * k : ℕ) : ℤ) ≤ a - b
      · by_cases p2 : a - b ≤ ((2 * k : ℕ) : ℤ)
        · by_cases p3 : -((2 * k : ℕ) : ℤ) ≤ a + b
          · by_cases p4 : a + b ≤ ((2 * k : ℕ) : ℤ)
            · exact hin ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
            · exact big41 _ _ _ (Or.inl (Int.not_le.mp p4)) h'
          · exact big41 _ _ _ (Or.inr (Int.not_le.mp p3)) h'
        · exact big41 _ _ _ (Or.inl (Int.not_le.mp p2)) h
      · exact big41 _ _ _ (Or.inr (Int.not_le.mp p1)) h
    rw [hX]
    exact zbx41_zero fun m h1 h2 => zbx41_zero fun n h3 h4 => by
      rw [if_neg (fun h => hin ⟨⟨by rw [h.1]; exact h1, by rw [h.1]; exact h2⟩,
        ⟨by rw [h.2]; exact h3, by rw [h.2]; exact h4⟩⟩)]

/-- **The circle `2k` is `(1 + i)` times the circle `k`**: `Σ_{m²+n²=2k} f(m, n) =
Σ_{a²+b²=k} f(a − b, a + b)`. -/
theorem S41_rot2 (f : ℤ → ℤ → ℤ) (k : ℕ) : S41 (2 * k) f = S41 k (fun a b => f (a - b) (a + b)) := by
  have e0 : S41 (2 * k) f = zbx41 (fun m => zbx41 (fun n => XrQ f k m n) (2 * k)) (2 * k) := rfl
  rw [e0]
  rw [zbx41_congr (g := fun m => zbx41 (fun n => zbx41 (fun a => zbx41 (fun b =>
      if a - b = m ∧ a + b = n then XrQ f k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun m h1 h2 =>
    zbx41_congr fun n h3 h4 => rotAQ f k m n h1 h2 h3 h4]
  rw [zbx41_congr (g := fun m => zbx41 (fun a => zbx41 (fun n => zbx41 (fun b =>
      if a - b = m ∧ a + b = n then XrQ f k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun m _ _ =>
    zbx41_comm (fun n a => zbx41 (fun b => if a - b = m ∧ a + b = n then XrQ f k m n else 0) (2 * k)) _ _]
  rw [zbx41_comm (fun m a => zbx41 (fun n => zbx41 (fun b =>
      if a - b = m ∧ a + b = n then XrQ f k m n else 0) (2 * k)) (2 * k))]
  rw [zbx41_congr (g := fun a => zbx41 (fun m => zbx41 (fun b => zbx41 (fun n =>
      if a - b = m ∧ a + b = n then XrQ f k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun a _ _ =>
    zbx41_congr fun m _ _ => zbx41_comm (fun n b => if a - b = m ∧ a + b = n then XrQ f k m n else 0) _ _]
  rw [zbx41_congr (g := fun a => zbx41 (fun b => zbx41 (fun m => zbx41 (fun n =>
      if a - b = m ∧ a + b = n then XrQ f k m n else 0) (2 * k)) (2 * k)) (2 * k)) fun a _ _ =>
    zbx41_comm (fun m b => zbx41 (fun n => if a - b = m ∧ a + b = n then XrQ f k m n else 0) (2 * k)) _ _]
  rw [zbx41_congr (g := fun a => zbx41 (fun b => if a * a + b * b = (k : ℤ) then f (a - b) (a + b) else 0)
      (2 * k)) fun a _ _ => zbx41_congr fun b _ _ => by
      rw [rotCQ]
      unfold XrQ
      have e : (a - b) * (a - b) + (a + b) * (a + b) = 2 * (a * a + b * b) := by ring
      rw [e]
      by_cases h : a * a + b * b = (k : ℤ)
      · rw [if_pos (by push_cast; omega), if_pos h]
      · rw [if_neg (by push_cast; omega), if_neg h]]
  unfold S41
  have hk : k ≤ 2 * k := by omega
  rw [zbx41_congr (g := fun a => zbx41 (fun b => if a * a + b * b = (k : ℤ) then f (a - b) (a + b) else 0) k)
    fun a _ _ => zbx41_ext hk fun b hb => by
      have := sq_ge41 b (by omega); have := sq_nn41 a
      rw [if_neg (by generalize a * a = A at *; generalize b * b = B at *; omega)]]
  exact zbx41_ext hk fun a ha => zbx41_zero fun b _ _ => by
    have := sq_ge41 a (by omega); have := sq_nn41 b
    rw [if_neg (by generalize a * a = A at *; generalize b * b = B at *; omega)]

theorem gS_rot2 (k : ℕ) (F : ℤ → ℤ → GaussianInt) :
    gS (2 * k) F = gS k (fun a b => F (a - b) (a + b)) := by
  unfold gS; rw [S41_rot2 (fun a b => (F a b).re), S41_rot2 (fun a b => (F a b).im)]

theorem S41_vanish (n : ℕ) {f : ℤ → ℤ → ℤ} (h : ∀ a b, a * a + b * b = (n : ℤ) → f a b = 0) :
    S41 n f = 0 := by
  unfold S41
  exact zbx41_zero fun a _ _ => zbx41_zero fun b _ _ => by
    by_cases hc : a * a + b * b = (n : ℤ)
    · rw [if_pos hc, h a b hc]
    · rw [if_neg hc]

theorem gS_vanish (n : ℕ) {F : ℤ → ℤ → GaussianInt} (h : ∀ a b, a * a + b * b = (n : ℤ) → F a b = 0) :
    gS n F = 0 := by
  unfold gS
  rw [S41_vanish n (fun a b hab => by rw [h a b hab]; rfl),
    S41_vanish n (fun a b hab => by rw [h a b hab]; rfl)]
  rfl

/-- On an odd circle `a + b` is odd. -/
theorem odd_circle {n : ℕ} {a b : ℤ} (h : a * a + b * b = ((2 * n + 1 : ℕ) : ℤ)) : (a + b) % 2 = 1 := by
  have pa := sqpar41 a
  have pb := sqpar41 b
  generalize a * a = A at *; generalize b * b = B at *; push_cast at h; omega

/-! ## 2. The 2-adic Gauss sums as Gaussian integers -/

/-- `Σ_{k<n} f(k)` in `ℤ[i]`. -/
def gIsum (f : ℕ → GaussianInt) : ℕ → GaussianInt
  | 0 => 0
  | n + 1 => gIsum f n + f n

/-- `M₀ = 8` for `e` odd, `4` for `e` even. -/
def M0e (e : ℕ) : ℕ := if e % 2 = 1 then 8 else 4

/-- The point `a + bi`. -/
abbrev gpt (a b : ℤ) : GaussianInt := ⟨a, b⟩

/-- `i ∈ ℤ[i]`. -/
abbrev gI : GaussianInt := ⟨0, 1⟩

/-- `ζ_{M}^j = EX + ζ₈ EY` for `M = 4` (`ζ₄ = i`) and `M = 8` (`ζ₈² = i`): the `ℤ[i]` part. -/
def EXz (M : ℕ) (j : ℤ) : GaussianInt :=
  if M = 4 then iU17 ((j % 8).toNat % 4) else if (j % 8).toNat % 2 = 0 then iU17 ((j % 8).toNat / 2) else 0

/-- The `ζ₈` part. -/
def EYz (M : ℕ) (j : ℤ) : GaussianInt :=
  if M = 4 then 0 else if (j % 8).toNat % 2 = 1 then iU17 ((j % 8).toNat / 2) else 0

/-- The `ℤ[i]` part of the 2-adic Gauss sum `Σ_{x,y<M₀} P₂(x, y) ζ_{M₀}^{kx+ly}`. -/
def QXz (e a : ℕ) (k l : ℤ) : GaussianInt :=
  gIsum (fun x => gIsum (fun y => P2 e a x y * EXz (M0e e) (k * x + l * y)) (M0e e)) (M0e e)

/-- The `ζ₈` part. -/
def QYz (e a : ℕ) (k l : ℤ) : GaussianInt :=
  gIsum (fun x => gIsum (fun y => P2 e a x y * EYz (M0e e) (k * x + l * y)) (M0e e)) (M0e e)

/-- **The `ζ₈` part of every 2-adic Gauss sum vanishes.** -/
theorem QY_zero : ∀ e, e < 4 → ∀ a, a < 2 → ∀ k : ℕ, k < 8 → ∀ l : ℕ, l < 8 → QYz e a k l = 0 := by
  decide +kernel

/-! ## 3. Unit orbits -/

/-- `K = 2` (the self-dual coefficients live on even `n`). -/
def K2b (e a : ℕ) : Bool := (e == 0 && a == 0) || (e == 2 && a == 1)

/-- `ω = ±1`. -/
def omT (w : ℕ) : GaussianInt := if w = 0 then 1 else -1

/-- The root number for `K = 1` in terms of `(e, a, ω, c mod 4)`. -/
def epsT (e a w c : ℕ) : ℤ :=
  let s : ℤ := if c % 4 = 1 then 1 else -1
  if e % 2 = 0 then s * (if w = 0 then 1 else -1)
  else if a = 0 then (if e = 1 then -s else s) else (if e = 1 then s else -s)

/-- The root number for `K = 2` in terms of `(c mod 4, W = Λ(1 + i))`. -/
def eps2T (c : ℕ) (W : GaussianInt) : ℤ := (if c % 4 = 1 then 1 else -1) * (W.re + W.im)

/-! ### Tables of `P₂` and `Q` on residues mod 8 (codes of `iU17`) -/

/-- `P₂(x, y) = iU17 (P2C[(e, a, x, y)])`. -/
def P2C : List ℕ := [4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 4, 4, 4, 3, 4]

/-- `Q(k, l) = s · iU17 (QC[(e, a, k, l)])`, `s = 2` (`e` even) or `8` (`e` odd). -/
def QC : List ℕ := [0, 4, 0, 4, 0, 4, 0, 4, 4, 1, 4, 1, 4, 1, 4, 1, 2, 4, 2, 4, 2, 4, 2, 4, 4, 3, 4, 3, 4, 3, 4, 3, 0, 4, 0, 4, 0, 4, 0, 4, 4, 1, 4, 1, 4, 1, 4, 1, 2, 4, 2, 4, 2, 4, 2, 4, 4, 3, 4, 3, 4, 3, 4, 3, 4, 0, 4, 0, 4, 0, 4, 0, 1, 4, 1, 4, 1, 4, 1, 4, 4, 2, 4, 2, 4, 2, 4, 2, 3, 4, 3, 4, 3, 4, 3, 4, 4, 0, 4, 0, 4, 0, 4, 0, 1, 4, 1, 4, 1, 4, 1, 4, 4, 2, 4, 2, 4, 2, 4, 2, 3, 4, 3, 4, 3, 4, 3, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 4, 4, 4, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 4, 4, 4, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 0, 4, 0, 4, 0, 1, 4, 1, 4, 1, 4, 1, 4, 4, 2, 4, 2, 4, 2, 4, 2, 3, 4, 3, 4, 3, 4, 3, 4, 4, 0, 4, 0, 4, 0, 4, 0, 1, 4, 1, 4, 1, 4, 1, 4, 4, 2, 4, 2, 4, 2, 4, 2, 3, 4, 3, 4, 3, 4, 3, 4, 0, 4, 0, 4, 0, 4, 0, 4, 4, 1, 4, 1, 4, 1, 4, 1, 2, 4, 2, 4, 2, 4, 2, 4, 4, 3, 4, 3, 4, 3, 4, 3, 0, 4, 0, 4, 0, 4, 0, 4, 4, 1, 4, 1, 4, 1, 4, 1, 2, 4, 2, 4, 2, 4, 2, 4, 4, 3, 4, 3, 4, 3, 4, 3, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 4, 4, 4, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 4, 4, 4, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]

/-- The index of `(e, a, x mod 8, y mod 8)`. -/
def tIdx (e a : ℕ) (x y : ℤ) : ℕ := ((e * 2 + a) * 8 + (x % 8).toNat) * 8 + (y % 8).toNat

/-- `P₂` from the table. -/
def P2T (e a : ℕ) (x y : ℤ) : GaussianInt := iU17 (P2C.getD (tIdx e a x y) 4)

/-- `Q` from the table. -/
def QT (e a : ℕ) (k l : ℤ) : GaussianInt :=
  ((if e % 2 = 1 then 8 else 2 : ℤ) : GaussianInt) * iU17 (QC.getD (tIdx e a k l) 4)

theorem P2_tab : ∀ e, e < 4 → ∀ a, a < 2 → ∀ x : ℕ, x < 8 → ∀ y : ℕ, y < 8 → P2 e a x y = P2T e a x y := by
  decide +kernel

theorem QX_tab0 : ∀ a, a < 2 → ∀ k : ℕ, k < 8 → ∀ l : ℕ, l < 8 → QXz 0 a k l = QT 0 a k l := by
  decide +kernel
theorem QX_tab1 : ∀ a, a < 2 → ∀ k : ℕ, k < 8 → ∀ l : ℕ, l < 8 → QXz 1 a k l = QT 1 a k l := by
  decide +kernel
theorem QX_tab2 : ∀ a, a < 2 → ∀ k : ℕ, k < 8 → ∀ l : ℕ, l < 8 → QXz 2 a k l = QT 2 a k l := by
  decide +kernel
theorem QX_tab3 : ∀ a, a < 2 → ∀ k : ℕ, k < 8 → ∀ l : ℕ, l < 8 → QXz 3 a k l = QT 3 a k l := by
  decide +kernel

/-- The orbit sum of the dual weight: `G(β) = Σ_j (iω)^j Q(c iʲβ)`. -/
def Gq (e a : ℕ) (om : GaussianInt) (c x y : ℤ) : GaussianInt :=
  QT e a (c * x) (c * y) + gI * om * QT e a (c * -y) (c * x) - QT e a (c * -x) (c * -y) -
    gI * om * QT e a (c * y) (c * -x)

/-- The orbit sum of the weight: `H(α) = Σ_j (iω)^j P₂(iʲα)`. -/
def Hq (e a : ℕ) (om : GaussianInt) (x y : ℤ) : GaussianInt :=
  P2T e a x y + gI * om * P2T e a (-y) x - P2T e a (-x) (-y) - gI * om * P2T e a y (-x)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
/-- **The orbit identity, `K = 1`**: `ω G = i ε M₀ H` on all residues mod 8. -/
theorem orbK1 : ∀ e, e < 4 → ∀ a, a < 2 → K2b e a = false → ∀ w, w < 2 → ∀ c : ℕ, c < 8 → c % 2 = 1 →
    ∀ x : ℕ, x < 8 → ∀ y : ℕ, y < 8 →
      omT w * Gq e a (omT w) c x y = gI * (epsT e a w c : GaussianInt) * (M0e e : GaussianInt) *
        Hq e a (omT w) x y := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
/-- **The orbit identity, `K = 2`, odd part**: `G(β) = 0` for `β ∉ (1 + i)`. -/
theorem orbK2_odd : ∀ e, e < 4 → ∀ a, a < 2 → K2b e a = true → ∀ cw, cw < 4 → ∀ c : ℕ, c < 8 →
    c % 2 = 1 → ∀ x : ℕ, x < 8 → ∀ y : ℕ, y < 8 → (x + y) % 2 = 1 →
      Gq e a (iU17 cw * iU17 cw) c x y = 0 := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
/-- **The orbit identity, `K = 2`**: `ω (1 + i) W G((1 + i)α) = 8 i ε H(α)`, `W² = ω`. -/
theorem orbK2 : ∀ e, e < 4 → ∀ a, a < 2 → K2b e a = true → ∀ cw, cw < 4 → ∀ c : ℕ, c < 8 →
    c % 2 = 1 → ∀ x : ℕ, x < 8 → ∀ y : ℕ, y < 8 →
      iU17 cw * iU17 cw * (1 + gI) * iU17 cw * Gq e a (iU17 cw * iU17 cw) c ((x : ℤ) - y) ((x : ℤ) + y) =
        8 * gI * (eps2T c (iU17 cw) : GaussianInt) * Hq e a (iU17 cw * iU17 cw) x y := by
  decide +kernel


/-! ## 4. Periodicity -/

theorem gIsum_congr {f g : ℕ → GaussianInt} : ∀ {n : ℕ}, (∀ k, k < n → f k = g k) → gIsum f n = gIsum g n
  | 0, _ => rfl
  | n + 1, h => by
    show gIsum f n + f n = gIsum g n + g n
    rw [gIsum_congr (fun k hk => h k (by omega)), h n (by omega)]

theorem M0e_dvd8 (e : ℕ) {d : ℤ} (h : (8 : ℤ) ∣ d) : (M0e e : ℤ) ∣ d := by
  obtain ⟨t, ht⟩ := h
  unfold M0e
  split
  · exact ⟨t, by rw [ht]; push_cast; ring⟩
  · exact ⟨2 * t, by rw [ht]; push_cast; ring⟩

theorem EXz_cong (e : ℕ) {j j' : ℤ} (h : (M0e e : ℤ) ∣ j - j') : EXz (M0e e) j = EXz (M0e e) j' := by
  unfold M0e at h ⊢
  by_cases he : e % 2 = 1
  · rw [if_pos he] at h ⊢
    have h8 : j % 8 = j' % 8 := by push_cast at h; omega
    unfold EXz; rw [h8]
  · rw [if_neg he] at h ⊢
    have h4 : (j % 8).toNat % 4 = (j' % 8).toNat % 4 := by push_cast at h; omega
    unfold EXz; rw [if_pos rfl, if_pos rfl, h4]

theorem EYz_cong (e : ℕ) {j j' : ℤ} (h : (M0e e : ℤ) ∣ j - j') : EYz (M0e e) j = EYz (M0e e) j' := by
  unfold M0e at h ⊢
  by_cases he : e % 2 = 1
  · rw [if_pos he] at h ⊢
    have h8 : j % 8 = j' % 8 := by push_cast at h; omega
    unfold EYz; rw [h8]
  · rw [if_neg he]
    unfold EYz; rw [if_pos rfl, if_pos rfl]

/-- `Q` is periodic mod `M₀`. -/
theorem QXz_cong (e a : ℕ) {k l k' l' : ℤ} (hk : (M0e e : ℤ) ∣ k - k') (hl : (M0e e : ℤ) ∣ l - l') :
    QXz e a k l = QXz e a k' l' := by
  unfold QXz
  refine gIsum_congr fun x _ => gIsum_congr fun y _ => ?_
  obtain ⟨t, ht⟩ := hk
  obtain ⟨u, hu⟩ := hl
  rw [EXz_cong e (j := k * x + l * y) (j' := k' * x + l' * y)
    ⟨t * x + u * y, by linear_combination (x : ℤ) * ht + (y : ℤ) * hu⟩]

theorem QYz_cong (e a : ℕ) {k l k' l' : ℤ} (hk : (M0e e : ℤ) ∣ k - k') (hl : (M0e e : ℤ) ∣ l - l') :
    QYz e a k l = QYz e a k' l' := by
  unfold QYz
  refine gIsum_congr fun x _ => gIsum_congr fun y _ => ?_
  obtain ⟨t, ht⟩ := hk
  obtain ⟨u, hu⟩ := hl
  rw [EYz_cong e (j := k * x + l * y) (j' := k' * x + l' * y)
    ⟨t * x + u * y, by linear_combination (x : ℤ) * ht + (y : ℤ) * hu⟩]

theorem dvd8_mul {c c' x x' : ℤ} (hc : (8 : ℤ) ∣ c - c') (hx : (8 : ℤ) ∣ x - x') :
    (8 : ℤ) ∣ c * x - c' * x' := by
  obtain ⟨t, ht⟩ := hc
  obtain ⟨u, hu⟩ := hx
  exact ⟨c * u + t * x', by linear_combination c * hu + x' * ht⟩

theorem dvd8_neg {x x' : ℤ} (hx : (8 : ℤ) ∣ x - x') : (8 : ℤ) ∣ -x - -x' := by
  obtain ⟨u, hu⟩ := hx
  exact ⟨-u, by linear_combination -hu⟩

theorem dvd8_md (x : ℤ) : (8 : ℤ) ∣ x - (((x % 8).toNat : ℕ) : ℤ) := by
  have h := Int.emod_add_mul_ediv x 8
  exact ⟨x / 8, by omega⟩

theorem QT_cong (e a : ℕ) {k l k' l' : ℤ} (hk : (8 : ℤ) ∣ k - k') (hl : (8 : ℤ) ∣ l - l') :
    QT e a k l = QT e a k' l' := by
  unfold QT tIdx
  rw [show k % 8 = k' % 8 by omega, show l % 8 = l' % 8 by omega]

theorem P2T_cong (e a : ℕ) {k l k' l' : ℤ} (hk : (8 : ℤ) ∣ k - k') (hl : (8 : ℤ) ∣ l - l') :
    P2T e a k l = P2T e a k' l' := by
  unfold P2T tIdx
  rw [show k % 8 = k' % 8 by omega, show l % 8 = l' % 8 by omega]

theorem QX_eqT {e a : ℕ} (he : e < 4) (ha : a < 2) (k l : ℤ) : QXz e a k l = QT e a k l := by
  have hk8 : (k % 8).toNat < 8 := by omega
  have hl8 : (l % 8).toNat < 8 := by omega
  rw [QXz_cong e a (M0e_dvd8 e (dvd8_md k)) (M0e_dvd8 e (dvd8_md l)),
    QT_cong e a (k' := (((k % 8).toNat : ℕ) : ℤ)) (l' := (((l % 8).toNat : ℕ) : ℤ)) (dvd8_md k) (dvd8_md l)]
  have h0 := QX_tab0 a ha _ hk8 _ hl8
  have h1 := QX_tab1 a ha _ hk8 _ hl8
  have h2 := QX_tab2 a ha _ hk8 _ hl8
  have h3 := QX_tab3 a ha _ hk8 _ hl8
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem P2_eqT {e a : ℕ} (he : e < 4) (ha : a < 2) (x y : ℤ) : P2 e a x y = P2T e a x y := by
  have hx8 : (x % 8).toNat < 8 := by omega
  have hy8 : (y % 8).toNat < 8 := by omega
  rw [P2_per8 e a x y _ _ (dvd8_md x) (dvd8_md y), P2_tab e he a ha _ hx8 _ hy8,
    P2T_cong e a (dvd8_md x) (dvd8_md y)]

theorem Gq_cong (e a : ℕ) (om : GaussianInt) {c c' x x' y y' : ℤ} (hc : (8 : ℤ) ∣ c - c')
    (hx : (8 : ℤ) ∣ x - x') (hy : (8 : ℤ) ∣ y - y') : Gq e a om c x y = Gq e a om c' x' y' := by
  unfold Gq
  rw [QT_cong e a (dvd8_mul hc hx) (dvd8_mul hc hy),
    QT_cong e a (dvd8_mul hc (dvd8_neg hy)) (dvd8_mul hc hx),
    QT_cong e a (dvd8_mul hc (dvd8_neg hx)) (dvd8_mul hc (dvd8_neg hy)),
    QT_cong e a (dvd8_mul hc hy) (dvd8_mul hc (dvd8_neg hx))]

theorem Hq_cong (e a : ℕ) (om : GaussianInt) {x x' y y' : ℤ} (hx : (8 : ℤ) ∣ x - x') (hy : (8 : ℤ) ∣ y - y') :
    Hq e a om x y = Hq e a om x' y' := by
  unfold Hq
  rw [P2T_cong e a hx hy, P2T_cong e a (dvd8_neg hy) hx, P2T_cong e a (dvd8_neg hx) (dvd8_neg hy),
    P2T_cong e a hy (dvd8_neg hx)]

/-! ## 5. The orbit sums of the weights -/

theorem cancel4 {X Y : GaussianInt} (h : 4 * X = 4 * Y) : X = Y := by
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at h1 h2
  refine Zsqrtd.ext ?_ ?_
  · have e1 : (4 : GaussianInt).re = 4 := rfl
    have e2 : (4 : GaussianInt).im = 0 := rfl
    rw [e1, e2] at h1; omega
  · have e1 : (4 : GaussianInt).re = 4 := rfl
    have e2 : (4 : GaussianInt).im = 0 := rfl
    rw [e1, e2] at h2; omega

theorem omW_sq {cw : ℕ} (hcw : cw < 4) : iU17 cw * iU17 cw * (iU17 cw * iU17 cw) = 1 := by
  revert cw; decide +kernel


theorem gpt_I (a b : ℤ) : gpt (-b) a = gI * gpt a b := Zsqrtd.ext (by simp) (by simp)
theorem gpt_M1 (a b : ℤ) : gpt (-a) (-b) = -gpt a b := Zsqrtd.ext (by simp) (by simp)
theorem gpt_MI (a b : ℤ) : gpt b (-a) = -(gI * gpt a b) := Zsqrtd.ext (by simp) (by simp)
theorem gpt_1i (a b : ℤ) : gpt (a - b) (a + b) = (1 + gI) * gpt a b :=
  Zsqrtd.ext (by simp <;> ring) (by simp <;> ring)


section Orb

variable {Λ : ℤ → ℤ → GaussianInt} (hΛ : ∀ x y u v : ℤ, Λ (x * u - y * v) (x * v + y * u) = Λ x y * Λ u v)
include hΛ

theorem lamI (a b : ℤ) : Λ (-b) a = Λ 0 1 * Λ a b := by
  have h := hΛ 0 1 a b
  rwa [show (0 : ℤ) * a - 1 * b = -b by ring, show (0 : ℤ) * b + 1 * a = a by ring] at h

theorem lamM1 (a b : ℤ) : Λ (-a) (-b) = Λ 0 1 * Λ 0 1 * Λ a b := by
  have h := hΛ (-1) 0 a b
  have h1 := hΛ 0 1 0 1
  rw [show (0 : ℤ) * 0 - 1 * 1 = -1 by ring, show (0 : ℤ) * 1 + 1 * 0 = 0 by ring] at h1
  rwa [show (-1 : ℤ) * a - 0 * b = -a by ring, show (-1 : ℤ) * b + 0 * a = -b by ring, h1] at h

theorem lamMI (a b : ℤ) : Λ b (-a) = Λ 0 1 * Λ 0 1 * Λ 0 1 * Λ a b := by
  have h := lamI hΛ (-a) (-b)
  rw [neg_neg, lamM1 hΛ] at h
  rw [h]; ring

theorem lam1i (a b : ℤ) : Λ (a - b) (a + b) = Λ 1 1 * Λ a b := by
  have h := hΛ 1 1 a b
  rwa [show (1 : ℤ) * a - 1 * b = a - b by ring, show (1 : ℤ) * b + 1 * a = a + b by ring] at h


/-- The orbit sum of the dual weight `Q(cβ) Λ(β) β`. -/
theorem orbF {e a : ℕ} (he : e < 4) (ha : a < 2) (c : ℤ) (hω : Λ 0 1 * Λ 0 1 = 1) (x y : ℤ) :
    QXz e a (c * x) (c * y) * Λ x y * gpt x y + QXz e a (c * -y) (c * x) * Λ (-y) x * gpt (-y) x +
      QXz e a (c * -x) (c * -y) * Λ (-x) (-y) * gpt (-x) (-y) + QXz e a (c * y) (c * -x) * Λ y (-x) * gpt y (-x) =
    Λ x y * gpt x y * Gq e a (Λ 0 1) c x y := by
  rw [lamI hΛ, lamM1 hΛ, lamMI hΛ, gpt_I, gpt_M1, gpt_MI]
  simp only [QX_eqT he ha]
  unfold Gq
  linear_combination (-(QT e a (c * -x) (c * -y)) * Λ x y * gpt x y -
    gI * QT e a (c * y) (c * -x) * Λ x y * gpt x y * Λ 0 1) * hω

/-- The orbit sum of the weight `P₂(α) Λ(α) α`. -/
theorem orbP {e a : ℕ} (he : e < 4) (ha : a < 2) (hω : Λ 0 1 * Λ 0 1 = 1) (x y : ℤ) :
    P2 e a x y * Λ x y * gpt x y + P2 e a (-y) x * Λ (-y) x * gpt (-y) x +
      P2 e a (-x) (-y) * Λ (-x) (-y) * gpt (-x) (-y) + P2 e a y (-x) * Λ y (-x) * gpt y (-x) =
    Λ x y * gpt x y * Hq e a (Λ 0 1) x y := by
  rw [lamI hΛ, lamM1 hΛ, lamMI hΛ, gpt_I, gpt_M1, gpt_MI]
  simp only [P2_eqT he ha]
  unfold Hq
  linear_combination (-(P2T e a (-x) (-y)) * Λ x y * gpt x y -
    gI * P2T e a y (-x) * Λ x y * gpt x y * Λ 0 1) * hω

/-- **The circle sum of the dual weight, `K = 1`**: `ω Σ_{Nβ=n} Q(cβ)Λ(β)β = i ε M₀ Σ_{Nα=n} P₂(α)Λ(α)α`. -/
theorem orb_main1 {e a : ℕ} (he : e < 4) (ha : a < 2) (hK : K2b e a = false) {w : ℕ} (hw : w < 2)
    (hω : Λ 0 1 = omT w) {c : ℕ} (hc : c % 2 = 1) (n : ℕ) :
    Λ 0 1 * gS n (fun x y => QXz e a (c * x) (c * y) * Λ x y * gpt x y) =
      gI * (epsT e a w (c % 8) : GaussianInt) * (M0e e : GaussianInt) *
        gS n (fun x y => P2 e a x y * Λ x y * gpt x y) := by
  have hω2 : Λ 0 1 * Λ 0 1 = 1 := by
    rw [hω]; unfold omT; split <;> decide
  refine cancel4 ?_
  rw [show (4 : GaussianInt) * (Λ 0 1 * gS n (fun x y => QXz e a (c * x) (c * y) * Λ x y * gpt x y)) =
      Λ 0 1 * (4 * gS n (fun x y => QXz e a (c * x) (c * y) * Λ x y * gpt x y)) by ring,
    show (4 : GaussianInt) * (gI * (epsT e a w (c % 8) : GaussianInt) * (M0e e : GaussianInt) *
        gS n (fun x y => P2 e a x y * Λ x y * gpt x y)) = gI * (epsT e a w (c % 8) : GaussianInt) *
        (M0e e : GaussianInt) * (4 * gS n (fun x y => P2 e a x y * Λ x y * gpt x y)) by ring,
    gS_orbit, gS_orbit]
  rw [gS_congr n (fun x y => orbF hΛ he ha c hω2 x y), gS_congr n (fun x y => orbP hΛ he ha hω2 x y),
    ← gS_mulc, ← gS_mulc]
  refine gS_congr n fun x y => ?_
  have hc8 : (c % 8 : ℕ) < 8 := Nat.mod_lt _ (by decide)
  have hx8 : (x % 8).toNat < 8 := by omega
  have hy8 : (y % 8).toNat < 8 := by omega
  have hT := orbK1 e he a ha hK w hw (c % 8) hc8 (by omega) _ hx8 _ hy8
  rw [Gq_cong e a (Λ 0 1) (c' := ((c % 8 : ℕ) : ℤ)) (x' := (((x % 8).toNat : ℕ) : ℤ))
      (y' := (((y % 8).toNat : ℕ) : ℤ)) ⟨(c / 8 : ℕ), by push_cast; omega⟩ (dvd8_md x) (dvd8_md y),
    Hq_cong e a (Λ 0 1) (dvd8_md x) (dvd8_md y), hω]
  linear_combination (Λ x y * gpt x y) * hT

end Orb

section Orb2

variable {Λ : ℤ → ℤ → GaussianInt} (hΛ : ∀ x y u v : ℤ, Λ (x * u - y * v) (x * v + y * u) = Λ x y * Λ u v)
include hΛ

/-- **The circle sum of the dual weight, `K = 2`, odd `n`**: it vanishes. -/
theorem orb_main2_odd {e a : ℕ} (he : e < 4) (ha : a < 2) (hK : K2b e a = true) {cw : ℕ} (hcw : cw < 4)
    (hW : Λ 1 1 = iU17 cw) (hω : Λ 0 1 = Λ 1 1 * Λ 1 1) {c : ℕ} (hc : c % 2 = 1) (k : ℕ) :
    gS (2 * k + 1) (fun x y => QXz e a (c * x) (c * y) * Λ x y * gpt x y) = 0 := by
  have hω2 : Λ 0 1 * Λ 0 1 = 1 := by rw [hω, hW]; exact omW_sq hcw
  refine cancel4 ?_
  rw [gS_orbit, gS_congr _ (fun x y => orbF hΛ he ha c hω2 x y), mul_zero]
  refine gS_vanish _ fun x y hxy => ?_
  have hc8 : (c % 8 : ℕ) < 8 := Nat.mod_lt _ (by decide)
  have hx8 : (x % 8).toNat < 8 := by omega
  have hy8 : (y % 8).toNat < 8 := by omega
  have hodd := odd_circle hxy
  have hT := orbK2_odd e he a ha hK cw hcw (c % 8) hc8 (by omega) _ hx8 _ hy8 (by omega)
  rw [Gq_cong e a (Λ 0 1) (c' := ((c % 8 : ℕ) : ℤ)) (x' := (((x % 8).toNat : ℕ) : ℤ))
      (y' := (((y % 8).toNat : ℕ) : ℤ)) ⟨(c / 8 : ℕ), by push_cast; omega⟩ (dvd8_md x) (dvd8_md y),
    hω, hW, hT, mul_zero]

/-- **The circle sum of the dual weight, `K = 2`, even `n = 2k`**:
`ω Σ_{Nβ=2k} Q(cβ)Λ(β)β = 8 i ε Σ_{Nα=k} P₂(α)Λ(α)α`. -/
theorem orb_main2 {e a : ℕ} (he : e < 4) (ha : a < 2) (hK : K2b e a = true) {cw : ℕ} (hcw : cw < 4)
    (hW : Λ 1 1 = iU17 cw) (hω : Λ 0 1 = Λ 1 1 * Λ 1 1) {c : ℕ} (hc : c % 2 = 1) (k : ℕ) :
    Λ 0 1 * gS (2 * k) (fun x y => QXz e a (c * x) (c * y) * Λ x y * gpt x y) =
      8 * gI * (eps2T (c % 8) (iU17 cw) : GaussianInt) * gS k (fun x y => P2 e a x y * Λ x y * gpt x y) := by
  have hω2 : Λ 0 1 * Λ 0 1 = 1 := by rw [hω, hW]; exact omW_sq hcw
  refine cancel4 ?_
  rw [show (4 : GaussianInt) * (Λ 0 1 * gS (2 * k) (fun x y => QXz e a (c * x) (c * y) * Λ x y * gpt x y)) =
      Λ 0 1 * (4 * gS (2 * k) (fun x y => QXz e a (c * x) (c * y) * Λ x y * gpt x y)) by ring,
    show (4 : GaussianInt) * (8 * gI * (eps2T (c % 8) (iU17 cw) : GaussianInt) *
        gS k (fun x y => P2 e a x y * Λ x y * gpt x y)) = 8 * gI * (eps2T (c % 8) (iU17 cw) : GaussianInt) *
        (4 * gS k (fun x y => P2 e a x y * Λ x y * gpt x y)) by ring,
    gS_orbit, gS_orbit]
  rw [gS_congr _ (fun x y => orbF hΛ he ha c hω2 x y), gS_congr k (fun x y => orbP hΛ he ha hω2 x y),
    gS_rot2, ← gS_mulc, ← gS_mulc]
  refine gS_congr k fun x y => ?_
  have hc8 : (c % 8 : ℕ) < 8 := Nat.mod_lt _ (by decide)
  have hx8 : (x % 8).toNat < 8 := by omega
  have hy8 : (y % 8).toNat < 8 := by omega
  have hT := orbK2 e he a ha hK cw hcw (c % 8) hc8 (by omega) _ hx8 _ hy8
  have hxy : (8 : ℤ) ∣ (x - y) - ((((x % 8).toNat : ℕ) : ℤ) - (((y % 8).toNat : ℕ) : ℤ)) := by
    obtain ⟨t, ht⟩ := dvd8_md x
    obtain ⟨u, hu⟩ := dvd8_md y
    exact ⟨t - u, by linear_combination ht - hu⟩
  have hxy' : (8 : ℤ) ∣ (x + y) - ((((x % 8).toNat : ℕ) : ℤ) + (((y % 8).toNat : ℕ) : ℤ)) := by
    obtain ⟨t, ht⟩ := dvd8_md x
    obtain ⟨u, hu⟩ := dvd8_md y
    exact ⟨t + u, by linear_combination ht + hu⟩
  rw [Gq_cong e a (Λ 0 1) (c' := ((c % 8 : ℕ) : ℤ)) ⟨(c / 8 : ℕ), by push_cast; omega⟩ hxy hxy',
    Hq_cong e a (Λ 0 1) (dvd8_md x) (dvd8_md y), lam1i hΛ, gpt_1i, hω, hW]
  linear_combination (Λ x y * gpt x y) * hT

end Orb2

end TDLean.Millennium.BSD.QG

/-- info: 'TDLean.Millennium.BSD.QG.gS_rot2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.gS_rot2

/-- info: 'TDLean.Millennium.BSD.QG.QY_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.QY_zero

/-- info: 'TDLean.Millennium.BSD.QG.orb_main1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.orb_main1

/-- info: 'TDLean.Millennium.BSD.QG.orb_main2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.orb_main2

/-- info: 'TDLean.Millennium.BSD.QG.orb_main2_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.orb_main2_odd
