import TDLean.Millennium.HeckeC3LocalPC
import TDLean.Millennium.HeckeC3Unram

set_option linter.style.longLine false

/-!
# Route C+: from the unramified half (`HeckeC3Unram.TorAct`) to `HeckeC3LocalPC.LocalWit`

`TorAct.localPC` produces a ring map `φ : A → B` (`2` cancellable, `1 ∉ (1+i)B`) with PC and Res for a
family `w h ∈ A`. `LocalWit` (the input of `pairCong_of_localPC`) asks for a root `t` of `F` in `B`,
values `a x y` with `a·D_h(t) = N_h(t)`, and PC/Res. **`localWit_of_torAct`** connects the two:
`t = φ T`, `a x y = φ (w x y)`, with labels `L = ` the nonzero labels mod `p` and
`ι (x, y) = (y, (p − 1)x mod p)`, exactly the pairing in `LocalWit.pc`.

The algebra-side inputs it needs, all statements **in `A`**:
* `hF`: `F(T) = 0` (coefficients through `gi : ℤ[i] → A`), `hlc`: the leading coefficient a unit;
* `hden`: `D_h(T)` a unit, `hval`: `w h · D_h(T) = N_h(T)` (so `w h = X(h-orbit point)` in `A`);
* `hw`, `hpair`: `w h = 1 + (1+i)y h`, `τ_e (w h) = −i·w (ι h)`, at a residue-fixed `τ_e`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3TorBridge

open TDLean.Millennium.HeckeC3TorsorRoots
open TDLean.Millennium.HeckeC3LocalPC (LocalWit)
open TDLean.TorsorAlg (Fev vsum)

section nat

variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)

theorem gi_map (j : A) (hj : j * j = -1) (hj' : φ j * φ j = -1) (z : GaussianInt) :
    φ (gi j hj z) = gi (φ j) hj' z := by
  rw [gi_apply, gi_apply, φ.map_add, φ.map_mul, rh_int, rh_int]

theorem vsum_map' (g : ℕ → A) : ∀ n, φ (vsum g n) = vsum (fun k => φ (g k)) n
  | 0 => φ.map_zero
  | n + 1 => by
    rw [TDLean.TorsorAlg.vsum_succ, TDLean.TorsorAlg.vsum_succ, φ.map_add, vsum_map' g n]

theorem Fev_map (j : A) (hj : j * j = -1) (hj' : φ j * φ j = -1) (f : ℕ → GaussianInt)
    (lc : GaussianInt) (n : ℕ) (t : A) :
    φ (Fev (gi j hj) f lc n t) = Fev (gi (φ j) hj') f lc n (φ t) := by
  unfold Fev
  rw [φ.map_add, vsum_map', φ.map_mul, φ.map_pow, gi_map φ j hj hj']
  congr 1
  apply TDLean.TorsorAlg.vsum_congr
  intro k _
  rw [φ.map_mul, φ.map_pow, gi_map φ j hj hj']

end nat

/-- valid labels: nonzero pairs mod `p` -/
def Lab (p : ℕ) : Type := {h : ℕ × ℕ // h.1 < p ∧ h.2 < p ∧ (h.1 ≠ 0 ∨ h.2 ≠ 0)}

theorem neg_mod_ne {p x : ℕ} (hx : x < p) (hx0 : x ≠ 0) : (p - 1) * x % p ≠ 0 := by
  intro h
  have h1 : p ∣ p * x - (p - 1) * x := Nat.dvd_sub (Nat.dvd_mul_right p x) (Nat.dvd_of_mod_eq_zero h)
  have e : p * x - (p - 1) * x = (p - (p - 1)) * x := (Nat.sub_mul p (p - 1) x).symm
  have e1 : p - (p - 1) = 1 := by omega
  rw [e, e1, Nat.one_mul] at h1
  exact hx0 (Nat.eq_zero_of_dvd_of_lt h1 hx)

/-- the pairing `ι (x, y) = (y, (p − 1)x mod p)` on valid labels -/
def iota (p : ℕ) (h : Lab p) : Lab p :=
  ⟨(h.1.2, (p - 1) * h.1.1 % p), h.2.2.1, Nat.mod_lt _ (by have := h.2.1; omega), by
    rcases h.2.2.2 with h0 | h0
    · exact Or.inr (neg_mod_ne h.2.1 h0)
    · exact Or.inl h0⟩

/-- **`TorAct` ⟹ `LocalWit`.** -/
theorem localWit_of_torAct {A : Type} [CommRing A] {D : HeckeC3Unram.Pres A} {G : Type} [CommGroup G]
    [DecidableEq G] (M : HeckeC3Unram.TorAct D G) {e : G} (hfix : HeckeC3Unram.RFix D (M.tau e D.T))
    {p r : ℕ} {f : ℕ → GaussianInt} {lc : GaussianInt} {m : ℕ}
    (hF : Fev (gi D.i D.hi) f lc (m + 1) D.T = 0) (hlc : ∃ v, gi D.i D.hi lc * v = 1)
    (w yy : ℕ → ℕ → A)
    (hden : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → ∃ v, Dd D.i D.T p r x y * v = 1)
    (hval : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → w x y * Dd D.i D.T p r x y = Nn D.i D.T p r x y)
    (hw : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → w x y = 1 + (1 + D.i) * yy x y)
    (hpair : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      M.tau e (w x y) = -D.i * w y ((p - 1) * x % p)) :
    Nonempty (LocalWit p r f lc m) := by
  obtain ⟨B, inst, φ, can2, nondeg, hpc, hres⟩ := M.localPC hfix (L := Lab p)
    (fun h => w h.1.1 h.1.2) (fun h => yy h.1.1 h.1.2) (iota p)
    (fun h => hw _ _ h.2.1 h.2.2.1 h.2.2.2) (fun h => hpair _ _ h.2.1 h.2.2.1 h.2.2.2)
  have hi' : φ D.i * φ D.i = -1 := by
    rw [← φ.map_mul, D.hi, HeckeC3Unram.rh_neg, φ.map_one]
  obtain ⟨v, hv⟩ := hlc
  exact ⟨{
    B := B
    inst := inst
    iB := φ D.i
    hi := hi'
    can2 := can2
    nondeg := nondeg
    t := φ D.T
    root := by rw [← Fev_map φ D.i D.hi hi', hF, φ.map_zero]
    lc_can := fun b hb => by
      have h1 : φ (gi D.i D.hi lc) * φ v = 1 := by rw [← φ.map_mul, hv, φ.map_one]
      rw [gi_map φ D.i D.hi hi'] at h1
      linear_combination (φ v) * hb - b * h1
    a := fun x y => φ (w x y)
    den_can := fun x y hx hy hne b hb => by
      obtain ⟨u, hu⟩ := hden x y hx hy hne
      have h1 : φ (Dd D.i D.T p r x y) * φ u = 1 := by rw [← φ.map_mul, hu, φ.map_one]
      rw [Dd_map] at h1
      linear_combination (φ u) * hb - b * h1
    val := fun x y hx hy hne => by
      rw [← Dd_map, ← Nn_map, ← φ.map_mul, hval x y hx hy hne]
    pc := fun x y hx hy hne => hpc ⟨(x, y), hx, hy, hne⟩
    res := fun x y hx hy hne => hres ⟨(x, y), hx, hy, hne⟩ }⟩

end TDLean.Millennium.HeckeC3TorBridge

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3TorBridge.Fev_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3TorBridge.Fev_map

/-- info: 'TDLean.Millennium.HeckeC3TorBridge.localWit_of_torAct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3TorBridge.localWit_of_torAct
