/-
  TDLean.Spectral.CycIndex

  ORACLE: spectral-theory/CycIndex.v

  WHAT IS PROVED. Index arithmetic mod `p` (`1 ≤ p`) on natural numbers: the congruence
  `cgp a z := (p : ℤ) ∣ a - z` (`cgp_refl`, `cgp_mod`, `cgp_step`) and its funnel `cgp_eq`
  (two indices `< p` congruent mod `p` are equal); `madd a b = (a + b) mod p`,
  `msub a b = (a + p - b) mod p`, both `< p` (`madd_lt`, `msub_lt`), congruent to `a + b` and
  (for `b ≤ p`) to `a - b` (`madd_cg`, `msub_cg`); the identities `msub_small`, `msub_invol`,
  `madd_msub_id`, `msub_madd`, `msub_per`, `madd_comm`; and three permutations of
  `seq 0 p = [0, …, p-1]`: rotation `n ↦ madd n c`, reflection `n ↦ msub n i`, and (for `p`
  prime, `p ∤ m`) `x ↦ m x mod p` (`rotation_perm`, `reflect_perm`, `mulmod_perm0`).
  All 17 results ported.

  TRANSCRIPTION. Rocq `seq 0 p` ↦ `List.range' 0 p` (= `List.range p`); `Permutation` ↦
  `List.Perm`; Znumtheory's `prime (Z.of_nat p)` ↦ `Nat.Prime p` (as in `ZmodPStar`, equal by
  `Nat.prime_iff_prime_int`); `Nat.divide` ↦ `∣`. The section hypothesis `1 ≤ p` is taken
  exactly where it is needed (results that hold for every `p` are stated for every `p`).

  MATHLIB IDENTIFICATIONS. Every statement is read in `ZMod p`, which is how the Lean proofs
  go (one funnel, as in Rocq, but through the ring `ZMod p` instead of witnesses):
  * `cgp a z ↔ (a : ZMod p) = (z : ZMod p)` (`cgp_iff`).
  * `madd a b = (a + b : ZMod p).val` (`madd_eq_val`) and, for `b ≤ p`,
    `msub a b = (a - b : ZMod p).val` (`msub_eq_val`): `madd`/`msub` are addition/subtraction
    in `ZMod p` on canonical representatives `ZMod.val`.
  * `rotation_perm`/`reflect_perm` are the bijections `Equiv.addRight c` and `x ↦ n - x` of
    `ZMod p`; `mulmod_perm0` is multiplication by a unit of the field `ZMod p` (through
    `ZmodPStar.cancel_mod`).

  FINDINGS. All statements true and correctly stated; nothing vacuous. `cgp_eq` and the
  `madd`/`msub` congruences hold without `1 ≤ p` (for `p = 0`, `x mod 0 = x` and the funnel
  `cgp_eq` is vacuous). Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`
  (L1).
-/
import TDLean.Spectral.ZmodPStar
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Perm.Subperm

namespace TDLean.Spectral.CycIndex

/-! ## A. the funnel -/

/-- ORACLE: spectral-theory/CycIndex.v : cgp. Congruence mod `p`, transported into `ℤ`. -/
def cgp (p a : ℕ) (z : ℤ) : Prop := (p : ℤ) ∣ (a : ℤ) - z

/-- `cgp` is equality in `ZMod p`. -/
theorem cgp_iff (p a : ℕ) (z : ℤ) : cgp p a z ↔ ((a : ℤ) : ZMod p) = (z : ZMod p) := by
  rw [cgp, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]

/-- ORACLE: spectral-theory/CycIndex.v : cgp_refl. -/
theorem cgp_refl (p a : ℕ) : cgp p a (a : ℤ) := by simp [cgp]

/-- ORACLE: spectral-theory/CycIndex.v : cgp_mod. -/
theorem cgp_mod (p a : ℕ) : cgp p (a % p) (a : ℤ) := by
  rw [cgp_iff, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_mod]

/-- ORACLE: spectral-theory/CycIndex.v : cgp_step. -/
theorem cgp_step (p a : ℕ) (z z' : ℤ) (h : cgp p a z) (h' : (p : ℤ) ∣ z - z') : cgp p a z' := by
  have : (a : ℤ) - z' = ((a : ℤ) - z) + (z - z') := by ring
  rw [cgp, this]; exact dvd_add h h'

/-- ORACLE: spectral-theory/CycIndex.v : cgp_eq. -/
theorem cgp_eq (p a b : ℕ) (ha : a < p) (hb : b < p) (h : (p : ℤ) ∣ (a : ℤ) - b) : a = b := by
  have h' : ((a : ℤ) : ZMod p) = ((b : ℤ) : ZMod p) := (cgp_iff p a b).1 h
  push_cast at h'
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

/-- The funnel in `ZMod p` form. -/
theorem eq_of_cast_eq {p a b : ℕ} (ha : a < p) (hb : b < p) (h : (a : ZMod p) = b) : a = b :=
  cgp_eq p a b ha hb ((cgp_iff p a b).2 (by push_cast; exact h))

/-! ## B. the two index operations -/

/-- ORACLE: spectral-theory/CycIndex.v : madd. -/
def madd (p a b : ℕ) : ℕ := (a + b) % p

/-- ORACLE: spectral-theory/CycIndex.v : msub. Meaningful for `b ≤ p`. -/
def msub (p a b : ℕ) : ℕ := (a + p - b) % p

/-- ORACLE: spectral-theory/CycIndex.v : madd_lt. -/
theorem madd_lt (p : ℕ) (hp : 1 ≤ p) (a b : ℕ) : madd p a b < p := Nat.mod_lt _ (by omega)

/-- ORACLE: spectral-theory/CycIndex.v : msub_lt. -/
theorem msub_lt (p : ℕ) (hp : 1 ≤ p) (a b : ℕ) : msub p a b < p := Nat.mod_lt _ (by omega)

theorem cast_madd (p a b : ℕ) : (madd p a b : ZMod p) = a + b := by
  rw [madd, ZMod.natCast_mod]; push_cast; rfl

theorem cast_msub (p a b : ℕ) (hb : b ≤ p) : (msub p a b : ZMod p) = a - b := by
  rw [msub, ZMod.natCast_mod, Nat.cast_sub (by omega)]; push_cast
  rw [ZMod.natCast_self, add_zero]

/-- ORACLE: spectral-theory/CycIndex.v : madd_cg. -/
theorem madd_cg (p a b : ℕ) : cgp p (madd p a b) ((a : ℤ) + b) := by
  rw [cgp_iff]; push_cast; exact cast_madd p a b

/-- ORACLE: spectral-theory/CycIndex.v : msub_cg. -/
theorem msub_cg (p a b : ℕ) (hb : b ≤ p) : cgp p (msub p a b) ((a : ℤ) - b) := by
  rw [cgp_iff]; push_cast; exact cast_msub p a b hb

/-- `madd` is addition in `ZMod p` on canonical representatives. -/
theorem madd_eq_val (p : ℕ) [NeZero p] (a b : ℕ) : madd p a b = ((a + b : ZMod p)).val := by
  rw [← cast_madd, ZMod.val_natCast, madd, Nat.mod_mod]

/-- `msub` is subtraction in `ZMod p` on canonical representatives (for `b ≤ p`). -/
theorem msub_eq_val (p : ℕ) [NeZero p] (a b : ℕ) (hb : b ≤ p) :
    msub p a b = ((a - b : ZMod p)).val := by
  rw [← cast_msub p a b hb, ZMod.val_natCast, msub, Nat.mod_mod]

/-! ## C. the identities the ring laws need -/

/-- ORACLE: spectral-theory/CycIndex.v : msub_small. -/
theorem msub_small (p : ℕ) (hp : 1 ≤ p) (a : ℕ) (ha : a < p) : msub p a 0 = a :=
  eq_of_cast_eq (msub_lt p hp a 0) ha (by rw [cast_msub p a 0 (by omega)]; simp)

/-- ORACLE: spectral-theory/CycIndex.v : msub_invol. -/
theorem msub_invol (p : ℕ) (hp : 1 ≤ p) (n i : ℕ) (hi : i < p) : msub p n (msub p n i) = i :=
  eq_of_cast_eq (msub_lt p hp _ _) hi (by
    rw [cast_msub p n _ (msub_lt p hp n i).le, cast_msub p n i hi.le]; ring)

/-- ORACLE: spectral-theory/CycIndex.v : madd_msub_id. -/
theorem madd_msub_id (p : ℕ) (hp : 1 ≤ p) (k i : ℕ) (hk : k < p) (hi : i < p) :
    msub p (madd p k i) i = k :=
  eq_of_cast_eq (msub_lt p hp _ _) hk (by rw [cast_msub p _ i hi.le, cast_madd]; ring)

/-- ORACLE: spectral-theory/CycIndex.v : msub_madd. -/
theorem msub_madd (p : ℕ) (hp : 1 ≤ p) (n k i : ℕ) (hi : i < p) (hk : k < p) :
    msub p n (madd p k i) = msub p (msub p n i) k :=
  eq_of_cast_eq (msub_lt p hp _ _) (msub_lt p hp _ _) (by
    rw [cast_msub p n _ (madd_lt p hp k i).le, cast_madd, cast_msub p _ k hk.le,
      cast_msub p n i hi.le]; ring)

/-- ORACLE: spectral-theory/CycIndex.v : msub_per. -/
theorem msub_per (p : ℕ) (hp : 1 ≤ p) (n i : ℕ) (hi : i < p) :
    msub p n i = msub p (n % p) i :=
  eq_of_cast_eq (msub_lt p hp _ _) (msub_lt p hp _ _) (by
    rw [cast_msub p n i hi.le, cast_msub p _ i hi.le, ZMod.natCast_mod])

/-- ORACLE: spectral-theory/CycIndex.v : madd_comm. -/
theorem madd_comm (p a b : ℕ) : madd p a b = madd p b a := by
  rw [madd, madd, Nat.add_comm]

/-! ## D. the three permutations of `seq 0 p` -/

/-- An injective-on-`seq 0 p` self-map into `[0, p)` permutes `seq 0 p`. -/
theorem perm_of_injOn (p : ℕ) (f : ℕ → ℕ) (hlt : ∀ x, x < p → f x < p)
    (hinj : ∀ x y, x < p → y < p → f x = f y → x = y) :
    (List.map f (List.range' 0 p)).Perm (List.range' 0 p) := by
  have hnd : (List.map f (List.range' 0 p)).Nodup :=
    (List.nodup_range' (s := 0) (n := p)).map_on fun x hx y hy h => by
      simp only [List.mem_range'_1] at hx hy
      exact hinj x y (by omega) (by omega) h
  refine (hnd.subperm fun z hz => ?_).perm_of_length_le (by simp)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  simp only [List.mem_range'_1] at hx ⊢
  have := hlt x (by omega)
  omega

/-- ORACLE: spectral-theory/CycIndex.v : rotation_perm. -/
theorem rotation_perm (p : ℕ) (hp : 1 ≤ p) (c : ℕ) :
    (List.map (fun n => madd p n c) (List.range' 0 p)).Perm (List.range' 0 p) :=
  perm_of_injOn p _ (fun x _ => madd_lt p hp x c) fun x y hx hy h =>
    eq_of_cast_eq hx hy (by
      have := congrArg (fun n : ℕ => (n : ZMod p)) h
      simpa only [cast_madd, add_left_inj] using this)

/-- ORACLE: spectral-theory/CycIndex.v : reflect_perm. -/
theorem reflect_perm (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    (List.map (msub p n) (List.range' 0 p)).Perm (List.range' 0 p) :=
  perm_of_injOn p _ (fun x _ => msub_lt p hp n x) fun x y hx hy h =>
    eq_of_cast_eq hx hy (by
      have := congrArg (fun n : ℕ => (n : ZMod p)) h
      simpa only [cast_msub p n x hx.le, cast_msub p n y hy.le, sub_right_inj] using this)

/-- ORACLE: spectral-theory/CycIndex.v : mulmod_perm0. -/
theorem mulmod_perm0 (p : ℕ) (hp1 : 1 ≤ p) (hp : p.Prime) (m : ℕ) (hm : ¬ p ∣ m) :
    (List.map (fun x => (m * x) % p) (List.range' 0 p)).Perm (List.range' 0 p) :=
  perm_of_injOn p _ (fun x _ => Nat.mod_lt _ (by omega)) fun x y hx hy h => by
    have := ZmodPStar.cancel_mod p m x y hp hm h
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- `rotation_perm` in `ZMod p`: rotation is the bijection `Equiv.addRight c`. -/
theorem rotation_eq_addRight (p : ℕ) [NeZero p] (n c : ℕ) :
    madd p n c = (Equiv.addRight (c : ZMod p) (n : ZMod p)).val := by
  rw [madd_eq_val]; rfl

end TDLean.Spectral.CycIndex
