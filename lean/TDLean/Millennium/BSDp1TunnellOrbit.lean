import TDLean.Millennium.BSDTheta3h1
import TDLean.Millennium.BSDGaussMain

/-!
# The sign-orbit count for Tunnell's square root `c(n)`, choice-free and uniform

`docs/c3prime_scoping.md` §3.1, formalised on honest `ℤ³` counts (no integer square root):

* `repDT d n = #{(x, y, z) ∈ ℤ³ : x² + 2y² + d z² = n}`, written over `ℕ³` with the multiplicities
  `mult x = 1` (`x = 0`), `2` (`x > 0`) of `Th3h.mult`; `AT = repDT 8` (Tunnell's `A`),
  `BT = repDT 32` (Tunnell's `B`), `cTT n = (2B − A)/2` (Tunnell's square root, the `qⁿ`
  coefficient of `η(8z)η(16z)θ(2z)`; it agrees with `Th3h.cT` wherever `isqrtN` is exact, see the
  kernel samples `cTT_samples`).

Results (all for every `n ≡ 1 (mod 8)`, resp. every prime `p ≡ 1 (mod 8)`):

* `repDT_decomp`: the exact orbit identity `R = 8·T₃ − 4·T_{z=0} − 4·T_{y=0} + 2·T_{y=z=0}` for the
  plain `ℕ³` counts (`mult = 2 − [· = 0]`);
* `cTT_eq`: `c(n) = 8·T₃(32) − 4·T₃(8) − 4·#{x² + 32z² = n} + [n = □]` (the `y`-even reindexing
  `#{x² + 2y² = n} = #{x² + 8z² = n}` cancels the remaining binary terms);
* `T3_eight_par`: `T₃(8) = #{x² + 16u² = n} + 2·t` (`y = 2u`, and the swap `u ↔ z`);
* **`cTT_mod8`**: `c(n) ≡ 4·(#{x² + 16u² = n} + #{x² + 32z² = n}) + [n = □] (mod 8)` (counts over `ℕ²`);
* `Q16_prime`: for a prime `p ≡ 1 (mod 8)`, `#{(x, u) ∈ ℕ² : x² + 16u² = p} = 1` (choice-free Fermat
  `CF.fermat_two_sq` and uniqueness `CF.two_sq_unique`);
* **`cTT_mod8_prime`**: for a prime `p ≡ 1 (mod 8)` with `p ≠ x² + 32y²`: `c(p) ≡ 4 (mod 8)`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.TunO

open TDLean.Millennium.BSD
open TDLean.Millennium.BSD.Th3h (sumN mult sumN_zero_of)
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Finite-sum lemmas (hand-rolled `sumN`) -/

theorem sumN_congrT {f g : Nat → Int} : ∀ m, (∀ k, k < m → f k = g k) → sumN f m = sumN g m
  | 0, _ => rfl
  | m + 1, h => by
    show sumN f m + f m = sumN g m + g m
    rw [sumN_congrT m (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem sumN_addT (f g : Nat → Int) : ∀ m, sumN (fun k => f k + g k) m = sumN f m + sumN g m
  | 0 => by show (0 : Int) = 0 + 0; rfl
  | m + 1 => by
    show sumN (fun k => f k + g k) m + (f m + g m) = (sumN f m + f m) + (sumN g m + g m)
    rw [sumN_addT f g m]; ring

theorem sumN_lin2T (a b : Int) (f g : Nat → Int) : ∀ m,
    sumN (fun k => a * f k + b * g k) m = a * sumN f m + b * sumN g m
  | 0 => by show (0 : Int) = a * 0 + b * 0; ring
  | m + 1 => by
    show sumN (fun k => a * f k + b * g k) m + (a * f m + b * g m)
      = a * (sumN f m + f m) + b * (sumN g m + g m)
    rw [sumN_lin2T a b f g m]; ring

theorem sumN_lin4T (a b c e : Int) (f g h k : Nat → Int) : ∀ m,
    sumN (fun x => a * f x + b * g x + c * h x + e * k x) m
      = a * sumN f m + b * sumN g m + c * sumN h m + e * sumN k m
  | 0 => by show (0 : Int) = a * 0 + b * 0 + c * 0 + e * 0; ring
  | m + 1 => by
    show sumN (fun x => a * f x + b * g x + c * h x + e * k x) m + (a * f m + b * g m + c * h m + e * k m)
      = a * (sumN f m + f m) + b * (sumN g m + g m) + c * (sumN h m + h m) + e * (sumN k m + k m)
    rw [sumN_lin4T a b c e f g h k m]; ring

theorem sumN_mulLT (c : Int) (f : Nat → Int) : ∀ m, sumN (fun k => c * f k) m = c * sumN f m
  | 0 => by show (0 : Int) = c * 0; rw [Int.mul_zero]
  | m + 1 => by
    show sumN (fun k => c * f k) m + c * f m = c * (sumN f m + f m)
    rw [sumN_mulLT c f m]; ring

theorem mult_zeroT : mult 0 = 1 := rfl

theorem mult_succT (m : Nat) : mult (m + 1) = 2 := by
  unfold mult; rw [if_neg (Nat.succ_ne_zero m)]

/-- `Σ_{x ≤ m} mult x · F x = 2 Σ_{x ≤ m} F x − F 0`. -/
theorem sumN_multT (F : Nat → Int) : ∀ m, sumN (fun x => mult x * F x) (m + 1) = 2 * sumN F (m + 1) - F 0
  | 0 => by
    show (0 : Int) + mult 0 * F 0 = 2 * (0 + F 0) - F 0
    rw [mult_zeroT]; ring
  | m + 1 => by
    show sumN (fun x => mult x * F x) (m + 1) + mult (m + 1) * F (m + 1)
      = 2 * (sumN F (m + 1) + F (m + 1)) - F 0
    rw [sumN_multT F m, mult_succT]; ring

/-- Extension: terms beyond `m` vanish. -/
theorem sumN_extT (f : Nat → Int) (m : Nat) (h : ∀ k, m ≤ k → f k = 0) : ∀ j, sumN f (m + j) = sumN f m
  | 0 => rfl
  | j + 1 => by
    show sumN f (m + j) + f (m + j) = sumN f m
    rw [sumN_extT f m h j, h (m + j) (Nat.le_add_right m j), Int.add_zero]

/-- Reindexing over the even indices when the odd terms vanish. -/
theorem sumN_evenT (f : Nat → Int) (h : ∀ k, f (2 * k + 1) = 0) :
    ∀ m, sumN f (2 * m) = sumN (fun k => f (2 * k)) m
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    show sumN f (2 * m) + f (2 * m) + f (2 * m + 1) = sumN (fun k => f (2 * k)) m + f (2 * m)
    rw [sumN_evenT f h m, h m, Int.add_zero]

/-- **Symmetric double sums**: `Σ_{u,z<K} g u z = Σ_{u<K} g u u + 2·(Σ_{u<z<K} g u z)`. -/
theorem sumN_symmT (g : Nat → Nat → Int) (hg : ∀ u z, g u z = g z u) : ∀ K,
    sumN (fun u => sumN (g u) K) K
      = sumN (fun u => g u u) K + 2 * sumN (fun k => sumN (fun u => g u k) k) K
  | 0 => by show (0 : Int) = 0 + 2 * 0; rfl
  | K + 1 => by
    show sumN (fun u => sumN (g u) K + g u K) K + (sumN (g K) K + g K K)
      = (sumN (fun u => g u u) K + g K K)
        + 2 * (sumN (fun k => sumN (fun u => g u k) k) K + sumN (fun u => g u K) K)
    rw [sumN_addT, sumN_symmT g hg K,
      sumN_congrT K (fun u _ => hg K u)]
    ring

/-- A sum with exactly one nonzero term, equal to `1`. -/
theorem sumN_oneT (f : Nat → Int) (k₀ : Nat) (h1 : f k₀ = 1) (h0 : ∀ k, k ≠ k₀ → f k = 0) :
    ∀ m, sumN f m = if k₀ < m then 1 else 0
  | 0 => by rw [if_neg (Nat.not_lt_zero k₀)]; rfl
  | m + 1 => by
    show sumN f m + f m = _
    rw [sumN_oneT f k₀ h1 h0 m]
    by_cases hm : m = k₀
    · subst hm
      rw [if_neg (Nat.lt_irrefl m), if_pos (Nat.lt_succ_self m), h1]; rfl
    · rw [h0 m hm]
      by_cases hk : k₀ < m
      · rw [if_pos hk, if_pos (Nat.lt_succ_of_lt hk)]; rfl
      · have hk' : ¬ k₀ < m + 1 := fun h => hk (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (fun e => hm e.symm))
        rw [if_neg hk, if_neg hk']; rfl

theorem sumN_zeroT {f : Nat → Int} (h : ∀ k, f k = 0) (m : Nat) : sumN f m = 0 :=
  sumN_zero_of m (fun k _ => h k)

/-! ## 2. Tunnell's counts over `ℤ³` -/

/-- `[x² + 2y² + d z² = n]`. -/
def ind3 (d n x y z : Nat) : Int := if x * x + 2 * (y * y) + d * (z * z) = n then 1 else 0

/-- **`#{(x, y, z) ∈ ℤ³ : x² + 2y² + d z² = n}`** (each coordinate ranges over `|·| ≤ n`). -/
def repDT (d n : Nat) : Int :=
  sumN (fun x => mult x * sumN (fun y => mult y * sumN (fun z => mult z * ind3 d n x y z) (n + 1))
    (n + 1)) (n + 1)

/-- Tunnell's `A(n) = #{x² + 2y² + 8z² = n}`. -/
def AT (n : Nat) : Int := repDT 8 n

/-- Tunnell's `B(n) = #{x² + 2y² + 32z² = n}`. -/
def BT (n : Nat) : Int := repDT 32 n

/-- **Tunnell's square root `c(n) = (2B(n) − A(n))/2`.** -/
def cTT (n : Nat) : Int := (2 * BT n - AT n) / 2

/-- **The predicted Birch sum `u_n c(n)²`** (`u_n = 1, i, 0, 0` for `n ≡ 1, 3, 5, 7 mod 8`), as `Th3h.predS`
but on the exact counts. -/
def predST (n : Nat) : K41.GI :=
  if n % 8 = 1 then (cTT n * cTT n, 0) else if n % 8 = 3 then (0, cTT n * cTT n) else (0, 0)

/-- Agreement with the square-root-based `Th3h.cT` on samples (kernel). -/
theorem cTT_samples : cTT 1 = 1 ∧ cTT 3 = 2 ∧ cTT 11 = -2 ∧ cTT 17 = -4 ∧ cTT 41 = 0 ∧
    cTT 17 = Th3h.cT 17 ∧ cTT 41 = Th3h.cT 41 := by
  decide +kernel

/-- The plain `ℕ³` count. -/
def T3 (d n : Nat) : Int :=
  sumN (fun x => sumN (fun y => sumN (fun z => ind3 d n x y z) (n + 1)) (n + 1)) (n + 1)

/-- `#{(x, y) ∈ ℕ² : x² + 2y² = n}`. -/
def Tz0 (d n : Nat) : Int := sumN (fun x => sumN (fun y => ind3 d n x y 0) (n + 1)) (n + 1)

/-- `#{(x, z) ∈ ℕ² : x² + d z² = n}`. -/
def Ty0 (d n : Nat) : Int := sumN (fun x => sumN (fun z => ind3 d n x 0 z) (n + 1)) (n + 1)

/-- `#{x ∈ ℕ : x² = n}`. -/
def T00 (d n : Nat) : Int := sumN (fun x => ind3 d n x 0 0) (n + 1)

/-- `#{(x, u) ∈ ℕ² : x² + 16u² = n}`. -/
def Q16 (n : Nat) : Int :=
  sumN (fun x => sumN (fun u => if x * x + 16 * (u * u) = n then 1 else 0) (n + 1)) (n + 1)

/-! ## 3. The orbit identity -/

/-- **Orbit identity** (`mult = 2 − [· = 0]`), when no solution has `x = 0`. -/
theorem repDT_decomp (d n : Nat) (h0 : ∀ y z, ind3 d n 0 y z = 0) :
    repDT d n = 8 * T3 d n - 4 * Tz0 d n - 4 * Ty0 d n + 2 * T00 d n := by
  have hZ : ∀ x y, sumN (fun z => mult z * ind3 d n x y z) (n + 1)
      = 2 * sumN (fun z => ind3 d n x y z) (n + 1) - ind3 d n x y 0 := fun x y => sumN_multT _ n
  have hY : ∀ x, sumN (fun y => mult y * sumN (fun z => mult z * ind3 d n x y z) (n + 1)) (n + 1)
      = 4 * sumN (fun y => sumN (fun z => ind3 d n x y z) (n + 1)) (n + 1)
        + (-2) * sumN (fun y => ind3 d n x y 0) (n + 1)
        + (-2) * sumN (fun z => ind3 d n x 0 z) (n + 1) + 1 * ind3 d n x 0 0 := by
    intro x
    rw [sumN_multT _ n, hZ x 0]
    have e : sumN (fun y => sumN (fun z => mult z * ind3 d n x y z) (n + 1)) (n + 1)
        = 2 * sumN (fun y => sumN (fun z => ind3 d n x y z) (n + 1)) (n + 1)
          + (-1) * sumN (fun y => ind3 d n x y 0) (n + 1) := by
      rw [sumN_congrT (n + 1) (fun y _ => (show sumN (fun z => mult z * ind3 d n x y z) (n + 1)
          = 2 * sumN (fun z => ind3 d n x y z) (n + 1) + (-1) * ind3 d n x y 0 by rw [hZ x y]; ring)),
        sumN_lin2T]
    rw [e]; ring
  have hY0 : sumN (fun y => mult y * sumN (fun z => mult z * ind3 d n 0 y z) (n + 1)) (n + 1) = 0 := by
    refine sumN_zeroT (fun y => ?_) _
    rw [sumN_zeroT (fun z => by rw [h0 y z, Int.mul_zero]) _, Int.mul_zero]
  unfold repDT
  rw [sumN_multT _ n, hY0, sumN_congrT (n + 1) (fun x _ => hY x), sumN_lin4T]
  unfold T3 Tz0 Ty0 T00
  ring

/-! ## 4. Residues mod 8 -/

theorem sq_mod8_tab : ∀ a, a < 8 → ∀ b, b < 8 →
    ((a * a + 2 * (b * b)) % 8 = 1 → b % 2 = 0) ∧ ((a * a + b * b) % 8 = 1 → a % 4 = 0 ∨ b % 4 = 0) := by
  decide

theorem mod8_red (x y : Nat) :
    (x * x + 2 * (y * y)) % 8 = ((x % 8) * (x % 8) + 2 * ((y % 8) * (y % 8))) % 8 ∧
    (x * x + y * y) % 8 = ((x % 8) * (x % 8) + (y % 8) * (y % 8)) % 8 := by
  have hx : x * x % 8 = (x % 8) * (x % 8) % 8 := Nat.mul_mod x x 8
  have hy : y * y % 8 = (y % 8) * (y % 8) % 8 := Nat.mul_mod y y 8
  constructor <;> omega

/-- `x² + 2y² ≡ 1 (mod 8)` forces `y` even. -/
theorem y_even_of (x y : Nat) (h : (x * x + 2 * (y * y)) % 8 = 1) : y % 2 = 0 := by
  have t := (sq_mod8_tab (x % 8) (Nat.mod_lt x (by decide)) (y % 8) (Nat.mod_lt y (by decide))).1
  rw [← (mod8_red x y).1] at t
  have := t h
  omega

/-- `a² + b² ≡ 1 (mod 8)` forces `4 ∣ a` or `4 ∣ b`. -/
theorem four_dvd_of (x y : Nat) (h : (x * x + y * y) % 8 = 1) : x % 4 = 0 ∨ y % 4 = 0 := by
  have t := (sq_mod8_tab (x % 8) (Nat.mod_lt x (by decide)) (y % 8) (Nat.mod_lt y (by decide))).2
  rw [← (mod8_red x y).2] at t
  rcases t h with h1 | h1
  · left; omega
  · right; omega

/-- `x = 0` gives no solution for odd `n` (`d` even). -/
theorem ind3_x0 {d n : Nat} (hd : d % 2 = 0) (hn : n % 2 = 1) (y z : Nat) : ind3 d n 0 y z = 0 := by
  unfold ind3
  rw [if_neg]
  intro h
  obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
  have : 0 * 0 + 2 * (y * y) + 2 * e * (z * z) = 2 * (y * y + e * (z * z)) := by ring
  omega

theorem ind3_z0 (d d' n x y : Nat) : ind3 d n x y 0 = ind3 d' n x y 0 := by
  unfold ind3; simp only [Nat.mul_zero, Nat.add_zero]

/-- **`#{x² + 8z² = n} = #{x² + 2y² = n}`** for `n ≡ 1 (mod 8)` (`y = 2z`). -/
theorem Ty0_eq_Tz0 {n : Nat} (h8 : n % 8 = 1) : Ty0 8 n = Tz0 8 n := by
  unfold Ty0 Tz0
  refine sumN_congrT _ (fun x _ => ?_)
  have hodd : ∀ k, ind3 8 n x (2 * k + 1) 0 = 0 := by
    intro k; unfold ind3; rw [if_neg]; intro h
    have := y_even_of x (2 * k + 1) (by omega)
    omega
  have hbig : ∀ k, n + 1 ≤ k → ind3 8 n x k 0 = 0 := by
    intro k hk; unfold ind3; rw [if_neg]; intro h
    have := Nat.le_mul_self k
    omega
  rw [← sumN_extT _ (n + 1) hbig (n + 1), show n + 1 + (n + 1) = 2 * (n + 1) by ring,
    sumN_evenT _ hodd]
  refine (sumN_congrT _ (fun k _ => ?_))
  unfold ind3
  rw [show x * x + 2 * (0 * 0) + 8 * (k * k) = x * x + 2 * (2 * k * (2 * k)) + 8 * (0 * 0) by ring]

/-- **`c(n) = 8·T₃(32) − 4·T₃(8) − 4·#{x² + 32z² = n} + [n = □]`** for `n ≡ 1 (mod 8)`. -/
theorem cTT_eq {n : Nat} (h8 : n % 8 = 1) :
    cTT n = 8 * T3 32 n - 4 * T3 8 n - 4 * Ty0 32 n + T00 8 n := by
  have hA := repDT_decomp 8 n (ind3_x0 (by decide) (by omega))
  have hB := repDT_decomp 32 n (ind3_x0 (by decide) (by omega))
  have hz : Tz0 32 n = Tz0 8 n := sumN_congrT _ (fun x _ => sumN_congrT _ (fun y _ => ind3_z0 32 8 n x y))
  have h00 : T00 32 n = T00 8 n := sumN_congrT _ (fun x _ => ind3_z0 32 8 n x 0)
  have hy := Ty0_eq_Tz0 h8
  unfold cTT AT BT
  rw [hA, hB, hz, h00, hy]
  omega

/-- **`T₃(8) = #{x² + 16u² = n} + 2t`** for `n ≡ 1 (mod 8)` (`y = 2u`, swap `u ↔ z`). -/
theorem T3_eight_par {n : Nat} (h8 : n % 8 = 1) : ∃ t : Int, T3 8 n = Q16 n + 2 * t := by
  let g : Nat → Nat → Nat → Int := fun x u z => if x * x + 8 * (u * u) + 8 * (z * z) = n then 1 else 0
  have hg : ∀ x u z, g x u z = g x z u := by
    intro x u z
    show (if x * x + 8 * (u * u) + 8 * (z * z) = n then (1 : Int) else 0)
      = if x * x + 8 * (z * z) + 8 * (u * u) = n then 1 else 0
    rw [show x * x + 8 * (u * u) + 8 * (z * z) = x * x + 8 * (z * z) + 8 * (u * u) by ring]
  have hx : ∀ x, sumN (fun y => sumN (fun z => ind3 8 n x y z) (n + 1)) (n + 1)
      = sumN (fun u => sumN (g x u) (n + 1)) (n + 1) := by
    intro x
    have hodd : ∀ k, sumN (fun z => ind3 8 n x (2 * k + 1) z) (n + 1) = 0 := by
      intro k
      refine sumN_zeroT (fun z => ?_) _
      unfold ind3; rw [if_neg]; intro h
      have := y_even_of x (2 * k + 1) (by
        have e : (x * x + 2 * ((2 * k + 1) * (2 * k + 1))) % 8
            = (x * x + 2 * ((2 * k + 1) * (2 * k + 1)) + 8 * (z * z)) % 8 := by omega
        rw [e, h, h8])
      omega
    have hbig : ∀ k, n + 1 ≤ k → sumN (fun z => ind3 8 n x k z) (n + 1) = 0 := by
      intro k hk
      refine sumN_zeroT (fun z => ?_) _
      unfold ind3; rw [if_neg]; intro h
      have := Nat.le_mul_self k
      omega
    rw [← sumN_extT _ (n + 1) hbig (n + 1), show n + 1 + (n + 1) = 2 * (n + 1) by ring,
      sumN_evenT _ hodd]
    refine sumN_congrT _ (fun u _ => sumN_congrT _ (fun z _ => ?_))
    show (if x * x + 2 * (2 * u * (2 * u)) + 8 * (z * z) = n then (1 : Int) else 0) = g x u z
    rw [show x * x + 2 * (2 * u * (2 * u)) + 8 * (z * z) = x * x + 8 * (u * u) + 8 * (z * z) by ring]
  refine ⟨sumN (fun x => sumN (fun k => sumN (fun u => g x u k) k) (n + 1)) (n + 1), ?_⟩
  unfold T3 Q16
  rw [sumN_congrT _ (fun x _ => (hx x).trans (sumN_symmT (g x) (hg x) (n + 1)))]
  rw [← sumN_mulLT, ← sumN_addT]
  refine sumN_congrT _ (fun x _ => ?_)
  congr 1
  refine sumN_congrT _ (fun u _ => ?_)
  show (if x * x + 8 * (u * u) + 8 * (u * u) = n then (1 : Int) else 0) = _
  rw [show x * x + 8 * (u * u) + 8 * (u * u) = x * x + 16 * (u * u) by ring]

/-- **The orbit congruence**: `c(n) ≡ 4·(#{x² + 16u² = n} + #{x² + 32z² = n}) + [n = □] (mod 8)` for
`n ≡ 1 (mod 8)`. -/
theorem cTT_mod8 {n : Nat} (h8 : n % 8 = 1) :
    (cTT n - 4 * (Q16 n + Ty0 32 n) - T00 8 n) % 8 = 0 := by
  obtain ⟨t, ht⟩ := T3_eight_par h8
  rw [cTT_eq h8, ht]
  omega

/-! ## 5. Primes: `#{x² + 16u² = p} = 1` -/

theorem natsq_cast (a : Int) : ((a.natAbs * a.natAbs : Nat) : Int) = a ^ 2 := by
  rw [Int.natAbs_mul_self, sq]

/-- Uniqueness of `p = x² + 16u²` over `ℕ²`. -/
theorem q16_unique {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) {x u x₀ u₀ : Nat} (h : x * x + 16 * (u * u) = p)
    (h₀ : x₀ * x₀ + 16 * (u₀ * u₀) = p) : x = x₀ ∧ u = u₀ := by
  have c1 : (p : Int) = (x : Int) ^ 2 + ((4 * u : Nat) : Int) ^ 2 := by
    rw [← h]; push_cast; ring
  have c2 : (p : Int) = (x₀ : Int) ^ 2 + ((4 * u₀ : Nat) : Int) ^ 2 := by
    rw [← h₀]; push_cast; ring
  rcases CF.two_sq_unique hp c1 c2 with e | e <;> push_cast at e
  · have e' : ((x * x : Nat) : Int) = ((x₀ * x₀ : Nat) : Int) := by
      push_cast; linear_combination e
    have hxx := Nat.mul_self_inj.mp (Int.ofNat.inj e')
    subst hxx
    refine ⟨rfl, Nat.mul_self_inj.mp ?_⟩
    omega
  · exfalso
    have e' : ((x * x : Nat) : Int) = ((16 * (u₀ * u₀) : Nat) : Int) := by
      push_cast; linear_combination e
    have e2 := Int.ofNat.inj e'
    omega

theorem prime_mod8_odd {p : Nat} (h8 : p % 8 = 1) : p % 2 = 1 := by omega

/-- Existence of `p = x² + 16u²` (Fermat, choice-free). -/
theorem q16_exists {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) :
    ∃ x₀ u₀ : Nat, x₀ * x₀ + 16 * (u₀ * u₀) = p := by
  obtain ⟨a, b, hab, -, -, -⟩ := CF.fermat_two_sq hp (by omega)
  have hn : ((a.natAbs * a.natAbs + b.natAbs * b.natAbs : Nat) : Int) = (p : Int) := by
    rw [Nat.cast_add, natsq_cast, natsq_cast, hab]
  have hn' := Int.ofNat.inj hn
  rcases four_dvd_of a.natAbs b.natAbs (by rw [hn', h8]) with h4 | h4
  · refine ⟨b.natAbs, a.natAbs / 4, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, a.natAbs = 4 * k := ⟨a.natAbs / 4, by omega⟩
    rw [hk, show 4 * k / 4 = k by omega]
    rw [hk] at hn'
    rw [← hn']; ring
  · refine ⟨a.natAbs, b.natAbs / 4, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, b.natAbs = 4 * k := ⟨b.natAbs / 4, by omega⟩
    rw [hk, show 4 * k / 4 = k by omega]
    rw [hk] at hn'
    rw [← hn']; ring

/-- **`#{(x, u) ∈ ℕ² : x² + 16u² = p} = 1`** for a prime `p ≡ 1 (mod 8)`. -/
theorem Q16_prime {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) : Q16 p = 1 := by
  obtain ⟨x₀, u₀, h₀⟩ := q16_exists hp h8
  have hx₀ : x₀ < p + 1 := by have := Nat.le_mul_self x₀; omega
  have hu₀ : u₀ < p + 1 := by have := Nat.le_mul_self u₀; omega
  have inner : ∀ x, sumN (fun u => if x * x + 16 * (u * u) = p then (1 : Int) else 0) (p + 1)
      = if x = x₀ then 1 else 0 := by
    intro x
    by_cases hx : x = x₀
    · subst hx
      rw [if_pos rfl, sumN_oneT _ u₀ (by rw [if_pos h₀]) (fun u hu => by
        rw [if_neg]; intro h; exact hu (q16_unique hp (by omega) h h₀).2) (p + 1), if_pos hu₀]
    · rw [if_neg hx]
      refine sumN_zeroT (fun u => ?_) _
      rw [if_neg]; intro h; exact hx (q16_unique hp (by omega) h h₀).1
  unfold Q16
  rw [sumN_congrT _ (fun x _ => inner x), sumN_oneT _ x₀ (if_pos rfl) (fun x hx => if_neg hx) (p + 1),
    if_pos hx₀]

/-- **`c(p) ≡ 4 (mod 8)`** for every prime `p ≡ 1 (mod 8)` with `p ≠ x² + 32y²`. -/
theorem cTT_mod8_prime {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : Nat, p ≠ x ^ 2 + 32 * y ^ 2) : cTT p % 8 = 4 := by
  have hT : Ty0 32 p = 0 := by
    refine sumN_zeroT (fun x => sumN_zeroT (fun z => ?_) _) _
    unfold ind3; rw [if_neg]; intro h
    apply hne x z
    rw [← h, sq, sq]; ring
  have h00 : T00 8 p = 0 := by
    refine sumN_zeroT (fun x => ?_) _
    unfold ind3; rw [if_neg]; intro h
    apply hne x 0
    rw [← h, sq, sq]; ring
  have h := cTT_mod8 h8
  rw [Q16_prime hp h8, hT, h00] at h
  omega

end TDLean.Millennium.BSD.TunO
