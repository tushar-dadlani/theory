/-
  TDLean.Constructive.CxBSD41Four3 -- **BSD rank 2, `y² = x³ − 1681x`: the transform of `χ₄₁(v² + w²)` mod 41 at
  every frequency**, choice-free.

  * **`Cx.fib41_scale`**: scaling the frequency `(k, l) ↦ (ck, cl)` (`c` a unit mod 41, inverse `c'`) permutes the
    fibre sums: `fib_{ck,cl}(t) = fib_{k,l}(c't mod 41)`, since `σ_{ck,cl} = c·σ_{k,l} mod 41`
    (`Cx.sg41_scale`) and `cs ≡ t ⟺ s ≡ c't` (`Cx.unit41_iff`);
  * so the kernel checks along the 43 directions `(1, l)`, `(0, 1)`, `(0, 0)` (`CxBSD41Four2a`–`c`) give
    **`Cx.rh41_all`**: `RhOK41 C41 k l` for all `k, l < 41`, using the table `Cx.inv41_tab` of inverses mod 41 and
    the invariance `χ₄₁(c²(k² + l²)) = χ₄₁(k² + l²)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Four2a
import TDLean.Constructive.CxBSD41Four2b
import TDLean.Constructive.CxBSD41Four2c
import TDLean.Core.Ring

namespace TDLean.Constructive

namespace Cx

/-! ## Scaling the frequency -/

theorem csF41_congr {f g : Nat → Int} : ∀ {N : Nat}, (∀ i, i < N → f i = g i) → chIsum f N = chIsum g N
  | 0, _ => rfl
  | N + 1, h => by
    show chIsum f N + f N = chIsum g N + g N
    rw [csF41_congr (fun i hi => h i (by omega)), h N (by omega)]

theorem sg41_scale (c k l m : Nat) :
    sg41_41 ((c * k) % 41) ((c * l) % 41) m = (c * sg41_41 k l m) % 41 := by
  unfold sg41_41
  rw [Nat.mul_mod_mod]
  generalize m / 41 = A
  generalize m % 41 = B
  have h1 := Nat.div_add_mod (c * k) 41
  have h2 := Nat.div_add_mod (c * l) 41
  generalize (c * k) / 41 = Q1 at h1
  generalize (c * k) % 41 = R1 at h1 ⊢
  generalize (c * l) / 41 = Q2 at h2
  generalize (c * l) % 41 = R2 at h2 ⊢
  have e : c * (31 * k * A + 31 * l * B) = (31 * R1 * A + 31 * R2 * B) + 41 * (31 * Q1 * A + 31 * Q2 * B) := by
    have e0 : c * (31 * k * A + 31 * l * B) = 31 * A * (c * k) + 31 * B * (c * l) := by iring
    rw [e0, ← h1, ← h2]; iring
  rw [e, Nat.add_mul_mod_self_left]

theorem unit41_iff {c ci s t : Nat} (hc : (c * ci) % 41 = 1) (hs : s < 41) (ht : t < 41) :
    ((c * s) % 41 = t) ↔ (s = (ci * t) % 41) := by
  constructor
  · intro h
    rw [← h, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, Nat.mul_comm ci c, hc, Nat.one_mul,
      Nat.mod_eq_of_lt hs]
  · intro h
    rw [h, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, hc, Nat.one_mul, Nat.mod_eq_of_lt ht]

theorem sg41_lt (k l m : Nat) : sg41_41 k l m < 41 := Nat.mod_lt _ (by decide)

/-- **Scaling permutes the fibres.** -/
theorem fib41_scale (q : Nat → Nat → Int) {c ci : Nat} (hc : (c * ci) % 41 = 1) (k l : Nat) {t : Nat} (ht : t < 41) :
    fibZ (wQ41 q) (sg41_41 ((c * k) % 41) ((c * l) % 41)) 1681 t =
      fibZ (wQ41 q) (sg41_41 k l) 1681 ((ci * t) % 41) := by
  unfold fibZ
  refine csF41_congr fun m _ => ?_
  try dsimp only
  rw [sg41_scale]
  have hi := unit41_iff (s := sg41_41 k l m) hc (sg41_lt k l m) ht
  by_cases h : sg41_41 k l m = (ci * t) % 41
  · rw [if_pos (hi.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hi.mp h')), if_neg h]

/-- Transport of the fibre conditions along a scaling. -/
theorem rhok41_scale (q : Nat → Nat → Int) {c ci k l : Nat} (hc : (c * ci) % 41 = 1)
    (h : RhOK41 q k l) (hR : Rh41 k l = Rh41 ((c * k) % 41) ((c * l) % 41)) :
    RhOK41 q ((c * k) % 41) ((c * l) % 41) := by
  have h0 := fib41_scale q hc k l (t := 0) (by decide)
  have h1 := fib41_scale q hc k l (t := 1) (by decide)
  rw [Nat.mul_zero, Nat.zero_mod] at h0
  rw [Nat.mul_one] at h1
  have hpos : ∀ t, t < 41 → 0 < t → 0 < (ci * t) % 41 := by
    intro t ht h0t
    rcases Nat.eq_zero_or_pos ((ci * t) % 41) with e | e
    · have := (unit41_iff (s := (ci * t) % 41) hc (Nat.mod_lt _ (by decide)) ht).mpr rfl
      rw [e, Nat.mul_zero, Nat.zero_mod] at this; omega
    · exact e
  have hci : 0 < ci % 41 := by
    have := hpos 1 (by decide) (by decide); rwa [Nat.mul_one] at this
  refine ⟨fun t ht h0t => ?_, ?_⟩
  · rw [fib41_scale q hc k l ht, h1, h.1 _ (Nat.mod_lt _ (by decide)) (hpos t ht h0t),
      h.1 _ (Nat.mod_lt _ (by decide)) hci]
  · rw [h0, h1, h.1 _ (Nat.mod_lt _ (by decide)) hci, h.2, hR]

/-! ## Tables mod 41 -/

/-- The inverse `k³⁹ mod 41`. -/
def inv41 (k : Nat) : Nat := k ^ 39 % 41

theorem inv41_tab : ∀ k, k < 41 → 0 < k → (k * inv41 k) % 41 = 1 := by decide +kernel

theorem dir41_tab : ∀ k, k < 41 → ∀ l, l < 41 → 0 < k →
    (k * 1) % 41 = k ∧ (k * ((l * inv41 k) % 41)) % 41 = l ∧
      Rh41 1 ((l * inv41 k) % 41) = Rh41 ((k * 1) % 41) ((k * ((l * inv41 k) % 41)) % 41) := by
  decide +kernel

theorem dir41_tab0 : ∀ l, l < 41 → 0 < l →
    (l * 0) % 41 = 0 ∧ (l * 1) % 41 = l ∧ Rh41 0 1 = Rh41 ((l * 0) % 41) ((l * 1) % 41) := by
  decide +kernel

/-- The base directions `(1, l)`. -/
theorem rh41_base : ∀ l, l < 41 → RhOK41 C41 1 l := by
  intro l hl
  match l, hl with
  | 0, _ => exact rh41_d0 | 1, _ => exact rh41_d1 | 2, _ => exact rh41_d2 | 3, _ => exact rh41_d3
  | 4, _ => exact rh41_d4 | 5, _ => exact rh41_d5 | 6, _ => exact rh41_d6 | 7, _ => exact rh41_d7
  | 8, _ => exact rh41_d8 | 9, _ => exact rh41_d9 | 10, _ => exact rh41_d10 | 11, _ => exact rh41_d11
  | 12, _ => exact rh41_d12 | 13, _ => exact rh41_d13 | 14, _ => exact rh41_d14 | 15, _ => exact rh41_d15
  | 16, _ => exact rh41_d16 | 17, _ => exact rh41_d17 | 18, _ => exact rh41_d18 | 19, _ => exact rh41_d19
  | 20, _ => exact rh41_d20 | 21, _ => exact rh41_d21 | 22, _ => exact rh41_d22 | 23, _ => exact rh41_d23
  | 24, _ => exact rh41_d24 | 25, _ => exact rh41_d25 | 26, _ => exact rh41_d26 | 27, _ => exact rh41_d27
  | 28, _ => exact rh41_d28 | 29, _ => exact rh41_d29 | 30, _ => exact rh41_d30 | 31, _ => exact rh41_d31
  | 32, _ => exact rh41_d32 | 33, _ => exact rh41_d33 | 34, _ => exact rh41_d34 | 35, _ => exact rh41_d35
  | 36, _ => exact rh41_d36 | 37, _ => exact rh41_d37 | 38, _ => exact rh41_d38 | 39, _ => exact rh41_d39
  | 40, _ => exact rh41_d40
  | n + 41, h => exact absurd h (by omega)

/-- **The fibre conditions at every frequency** `(k, l)`, `k, l < 41`. -/
theorem rh41_all : ∀ k, k < 41 → ∀ l, l < 41 → RhOK41 C41 k l := by
  intro k hk l hl
  rcases Nat.eq_zero_or_pos k with e | hk0
  · subst e
    rcases Nat.eq_zero_or_pos l with e' | hl0
    · subst e'; exact rh41_d00
    · obtain ⟨a1, a2, a3⟩ := dir41_tab0 l hl hl0
      have h := rhok41_scale C41 (inv41_tab l hl hl0) rh41_d01 a3
      rw [a1, a2] at h; exact h
  · obtain ⟨a1, a2, a3⟩ := dir41_tab k hk l hl hk0
    have h := rhok41_scale C41 (inv41_tab k hk hk0) (rh41_base _ (Nat.mod_lt _ (by decide))) a3
    rw [a1, a2] at h; exact h

end Cx

end TDLean.Constructive
