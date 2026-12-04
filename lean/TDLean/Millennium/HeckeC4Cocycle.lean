import TDLean.Millennium.LemniscateOddTorsion
import Mathlib.Tactic.Abel

/-!
# Hecke C4, part 1: uniqueness of the `E₁*` cocycle on torsion

Piece **C4** of `docs/hecke_scoping.md` §3 (algebraic side), first half. In (K′) of
`docs/hecke_scoping.md` §0, `E` is "the unique odd function on `E_tors ∖ {O}` with
`E(u + v) = E(u) + E(v) + slope(u, v)`". This file proves the uniqueness, abstractly:

* `G` is an additive commutative group (the torsion points, `O = 0`);
* `A` is a torsion-free additive commutative group: `(n + 1) • a = 0 → a = 0`
  (`TorsionFreeAdd`); for a ring this follows from "every `n + 1` is invertible"
  (`torsionFree_of_inv`, e.g. a `LemnField` of characteristic `0`, `torsionFree_lemn`);
* `s : G → G → A` is any function (in the application the chord/tangent slope).

## Formulation of the restricted domain

The cocycle law is assumed **only on the domain where it is stated on the curve**:
`E(u + v) = E(u) + E(v) + s(u, v)` for `u ≠ 0`, `v ≠ 0`, `u + v ≠ 0`, and oddness `E(−u) = −E(u)`
for `u ≠ 0`. The value `E(0)` is arbitrary (never used). Two versions:

* `cocycle_unique_exact` (**no decidability**): if `u` has exact order `n ≥ 2` (`n • u = 0` and
  `k • u ≠ 0` for `1 ≤ k < n`), then `E u = E' u`. Proof: `h = E − E'` satisfies
  `h(k • u) = k • h(u)` for `1 ≤ k < n` (every step `k • u + u` stays inside the domain), and
  `(n − 1) • u = −u`, so oddness gives `n • h(u) = 0`, hence `h(u) = 0`.
* `cocycle_unique` (`[DecidableEq G]`): for every `u ≠ 0` with some `n • u = 0`, `n ≥ 1`.
  Proof: extend `h` by the **convention `h(0) = 0`**
  (`hext w = if w = 0 then 0 else E w − E' w`); the restricted law plus oddness make `hext`
  additive on all pairs (`hext_add`: the case `u + v = 0` is oddness), and an additive map from a
  torsion group to a torsion-free group vanishes (`additive_torsion_zero`).

Also the unrestricted forms: `additive_torsion_zero`, `cocycle_unique_total` (law on all pairs).

**Not proved here:** (K′) itself (the termwise identity `κ(4a/n) = …`, pieces C1–C3), nor the
existence of `E`; this is the algebra that pins `E` down uniquely once it exists.

Choice-free (`[propext, Quot.sound]` or less; see the guards at the end).
-/

namespace TDLean.Millennium.HeckeC4

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]

/-- `A` is torsion-free: `(n + 1) • a = 0 → a = 0`. -/
def TorsionFreeAdd (A : Type*) [AddCommGroup A] : Prop :=
  ∀ (n : ℕ) (a : A), (n + 1) • a = 0 → a = 0

/-- `h(n • u) = n • h(u)` for an additive `h`. -/
theorem additive_nsmul (h : G → A) (hadd : ∀ u v, h (u + v) = h u + h v) (u : G) :
    ∀ n : ℕ, h (n • u) = n • h u
  | 0 => by
    rw [zero_nsmul, zero_nsmul]
    have e := hadd 0 0
    rw [add_zero] at e
    have e2 : h 0 + 0 = h 0 + h 0 := by rw [add_zero]; exact e
    exact (add_left_cancel e2).symm
  | n + 1 => by
    rw [succ_nsmul, succ_nsmul, hadd, additive_nsmul h hadd u n]

/-- **An additive map from a torsion element to a torsion-free group vanishes.** -/
theorem additive_torsion_zero (hA : TorsionFreeAdd A) (h : G → A)
    (hadd : ∀ u v, h (u + v) = h u + h v) (u : G) (n : ℕ) (hn : (n + 1) • u = 0) : h u = 0 := by
  apply hA n
  rw [← additive_nsmul h hadd u (n + 1), hn]
  have e := additive_nsmul h hadd u 0
  rwa [zero_nsmul, zero_nsmul] at e

/-- **Cocycle uniqueness, unrestricted law.** If `E, E'` satisfy
`E(u + v) = E(u) + E(v) + s(u, v)` on all pairs, they agree on every torsion element. -/
theorem cocycle_unique_total (hA : TorsionFreeAdd A) (E E' : G → A) (s : G → G → A)
    (hE : ∀ u v, E (u + v) = E u + E v + s u v) (hE' : ∀ u v, E' (u + v) = E' u + E' v + s u v)
    (u : G) (n : ℕ) (hn : (n + 1) • u = 0) : E u = E' u := by
  have h0 := additive_torsion_zero hA (fun w => E w - E' w) (fun a b => by
    change E (a + b) - E' (a + b) = (E a - E' a) + (E b - E' b)
    rw [hE, hE']; abel) u n hn
  exact sub_eq_zero.mp h0

/-! ## The restricted law (domain `u, v, u + v ≠ 0`) -/

section restricted


/-- The restricted law for the difference `E − E'`. -/
theorem diff_add {E E' : G → A} {s : G → G → A}
    (hE : ∀ u v, u ≠ 0 → v ≠ 0 → u + v ≠ 0 → E (u + v) = E u + E v + s u v)
    (hE' : ∀ u v, u ≠ 0 → v ≠ 0 → u + v ≠ 0 → E' (u + v) = E' u + E' v + s u v)
    (u v : G) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) :
    E (u + v) - E' (u + v) = (E u - E' u) + (E v - E' v) := by
  rw [hE u v hu hv huv, hE' u v hu hv huv]; abel

/-- Along the multiples of `u`, inside the domain: `h(k • u) = k • h(u)` for `1 ≤ k < n`. -/
theorem diff_nsmul_exact {E E' : G → A} {s : G → G → A}
    (hE : ∀ u v, u ≠ 0 → v ≠ 0 → u + v ≠ 0 → E (u + v) = E u + E v + s u v)
    (hE' : ∀ u v, u ≠ 0 → v ≠ 0 → u + v ≠ 0 → E' (u + v) = E' u + E' v + s u v)
    (u : G) (n : ℕ) (hord : ∀ k : ℕ, 1 ≤ k → k < n → k • u ≠ 0) :
    ∀ k : ℕ, k + 1 < n → E ((k + 1) • u) - E' ((k + 1) • u) = (k + 1) • (E u - E' u)
  | 0, _ => by rw [Nat.zero_add, one_nsmul, one_nsmul]
  | k + 1, hk => by
    have hu : u ≠ 0 := by
      have := hord 1 (Nat.le_refl 1) (by omega); rwa [one_nsmul] at this
    rw [succ_nsmul u (k + 1),
      diff_add hE hE' _ _ (hord (k + 1) (by omega) (by omega)) hu
        (by rw [← succ_nsmul]; exact hord (k + 1 + 1) (by omega) hk),
      diff_nsmul_exact hE hE' u n hord k (by omega), succ_nsmul (E u - E' u) (k + 1)]

/-- **Cocycle uniqueness on a point of exact order `n ≥ 2`** (no decidability needed).
`E, E'` odd on `G ∖ {0}`, both satisfying the cocycle law with the same `s` on the domain
`u, v, u + v ≠ 0`; then `E u = E' u`. -/
theorem cocycle_unique_exact (hA : TorsionFreeAdd A) {E E' : G → A} {s : G → G → A}
    (hE : ∀ u v, u ≠ 0 → v ≠ 0 → u + v ≠ 0 → E (u + v) = E u + E v + s u v)
    (hE' : ∀ u v, u ≠ 0 → v ≠ 0 → u + v ≠ 0 → E' (u + v) = E' u + E' v + s u v)
    (oE : ∀ u, u ≠ 0 → E (-u) = -E u) (oE' : ∀ u, u ≠ 0 → E' (-u) = -E' u)
    (u : G) (n : ℕ) (h2 : 2 ≤ n) (hn : n • u = 0)
    (hord : ∀ k : ℕ, 1 ≤ k → k < n → k • u ≠ 0) : E u = E' u := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hu : u ≠ 0 := by
    have := hord 1 (Nat.le_refl 1) (by omega); rwa [one_nsmul] at this
  -- `(m + 1) • u = −u`
  have hneg : (m + 1) • u = -u := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul]; exact hn
  have key := diff_nsmul_exact hE hE' u (m + 2) hord m (by omega)
  rw [hneg, oE u hu, oE' u hu] at key
  apply sub_eq_zero.mp
  apply hA (m + 1)
  rw [succ_nsmul, ← key]; abel

/-- The extension of `E − E'` by the convention `h(0) = 0`. -/
def hext [DecidableEq G] (E E' : G → A) (w : G) : A := if w = 0 then 0 else E w - E' w

/-- **The extension is additive on all pairs**: the restricted law covers `u, v, u + v ≠ 0`,
oddness covers `u + v = 0`, and the convention covers `u = 0` or `v = 0`. -/
theorem hext_add [DecidableEq G] {E E' : G → A} {s : G → G → A}
    (hE : ∀ u v, u ≠ 0 → v ≠ 0 → u + v ≠ 0 → E (u + v) = E u + E v + s u v)
    (hE' : ∀ u v, u ≠ 0 → v ≠ 0 → u + v ≠ 0 → E' (u + v) = E' u + E' v + s u v)
    (oE : ∀ u, u ≠ 0 → E (-u) = -E u) (oE' : ∀ u, u ≠ 0 → E' (-u) = -E' u) (u v : G) :
    hext E E' (u + v) = hext E E' u + hext E E' v := by
  unfold hext
  by_cases hu : u = 0
  · subst hu; rw [zero_add, if_pos rfl, zero_add]
  by_cases hv : v = 0
  · subst hv; rw [add_zero, if_pos rfl, add_zero]
  rw [if_neg hu, if_neg hv]
  by_cases huv : u + v = 0
  · rw [if_pos huv]
    have ev : v = -u := eq_neg_of_add_eq_zero_right huv
    rw [ev, oE u hu, oE' u hu]; abel
  · rw [if_neg huv]; exact diff_add hE hE' u v hu hv huv

set_option linter.unusedDecidableInType false in
/-- **Cocycle uniqueness on torsion** (`[DecidableEq G]`): `E, E'` odd on `G ∖ {0}` with the
same cocycle `s` on the domain `u, v, u + v ≠ 0` agree at every nonzero `u` with
`(n + 1) • u = 0`. -/
theorem cocycle_unique [DecidableEq G] (hA : TorsionFreeAdd A) {E E' : G → A} {s : G → G → A}
    (hE : ∀ u v, u ≠ 0 → v ≠ 0 → u + v ≠ 0 → E (u + v) = E u + E v + s u v)
    (hE' : ∀ u v, u ≠ 0 → v ≠ 0 → u + v ≠ 0 → E' (u + v) = E' u + E' v + s u v)
    (oE : ∀ u, u ≠ 0 → E (-u) = -E u) (oE' : ∀ u, u ≠ 0 → E' (-u) = -E' u)
    (u : G) (hu : u ≠ 0) (n : ℕ) (hn : (n + 1) • u = 0) : E u = E' u := by
  have h0 := additive_torsion_zero hA (hext E E') (hext_add hE hE' oE oE') u n hn
  unfold hext at h0
  rw [if_neg hu] at h0
  exact sub_eq_zero.mp h0

end restricted

/-! ## Torsion-freeness from invertible integers -/

/-- A commutative ring in which every `n + 1` has an inverse is torsion-free. -/
theorem torsionFree_of_inv {F : Type*} [CommRing F]
    (hinv : ∀ n : ℕ, ∃ c : F, ((n : F) + 1) * c = 1) : TorsionFreeAdd F := by
  intro n a h
  obtain ⟨c, hc⟩ := hinv n
  rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  calc a = (((n : F) + 1) * c) * a := by rw [hc, one_mul]
    _ = c * (((n : F) + 1) * a) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- A `LemnField` of characteristic `0` (`n + 1 ≠ 0` for all `n`) is torsion-free. -/
theorem torsionFree_lemn {F : Type*} [CommRing F] (K : LemniscateOddTorsion.LemnField F)
    (hchar : ∀ n : ℕ, ((n : F) + 1) ≠ 0) : TorsionFreeAdd F :=
  torsionFree_of_inv fun n => ⟨K.inv ((n : F) + 1), K.hinv _ (hchar n)⟩

end TDLean.Millennium.HeckeC4

/-- info: 'TDLean.Millennium.HeckeC4.additive_torsion_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC4.additive_torsion_zero
/-- info: 'TDLean.Millennium.HeckeC4.cocycle_unique_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC4.cocycle_unique_total
/-- info: 'TDLean.Millennium.HeckeC4.cocycle_unique_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC4.cocycle_unique_exact
/-- info: 'TDLean.Millennium.HeckeC4.cocycle_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC4.cocycle_unique
/-- info: 'TDLean.Millennium.HeckeC4.torsionFree_lemn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC4.torsionFree_lemn
