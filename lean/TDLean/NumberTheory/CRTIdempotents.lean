/-
  TDLean.NumberTheory.CRTIdempotents -- the Bezout idempotents of `n = p · q`, without axioms.

  ORACLE: number-systems/BezoutIdempotents.v

  WHAT THE ROCQ FILE PROVES. For coprime `p, q ≥ 2` it builds `e_p = (a · q) mod pq` and
  `e_q = (b · p) mod pq`, with `a` the inverse of `q` mod `p` and `b` that of `p` mod `q`, and
  proves their residues (`e_p ≡ 1, 0`; `e_q ≡ 0, 1`), the sums and products mod `p` and mod `q`
  separately, and that `crt_reconstruct r_p r_q = (r_p e_p + r_q e_q) mod pq` has the residues
  `(r_p, r_q)` (`BEZOUT_IDEMPOTENT_STRUCTURE`).

  TRUSTED IN ROCQ. `Parameter p q`, `Axiom p_at_least_2, q_at_least_2, p_q_coprime`, and --
  the actual content -- `Parameter inv_Np_mod_p, inv_Nq_mod_q` with `Axiom inv_Np_correct,
  inv_Nq_correct` (the modular inverses are assumed, not built). Here `p, q` are variables
  with hypotheses, and the inverses are `(q : ZMod p)⁻¹.val`, proved correct
  (`inv_Np_correct`).

  BEYOND ROCQ. Rocq checks every identity mod `p` and mod `q` only, never mod `n = pq`, and
  never that `e_p` is idempotent. Here, mod `n` itself: `e_p² ≡ e_p`, `e_q² ≡ e_q`,
  `e_p + e_q ≡ 1`, `e_p e_q ≡ 0` (`idempotent_structure_mod_n`), and the reconstruction is the
  unique solution below `n` (`crt_reconstruct_unique`) -- the CRT isomorphism
  `ℤ/pq ≅ ℤ/p × ℤ/q` written with its idempotents.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.NumberTheory.CRTIdempotents

variable {p q : ℕ}

/-- ORACLE: BezoutIdempotents.v : n, verbatim. -/
def n (p q : ℕ) : ℕ := p * q

/-- ORACLE: BezoutIdempotents.v : inv_Np_mod_p -- a `Parameter` there. The inverse of
  `N_p = q` modulo `p`. -/
def invNp (p q : ℕ) : ℕ := ((q : ZMod p)⁻¹).val

/-- ORACLE: BezoutIdempotents.v : inv_Nq_mod_q -- a `Parameter` there. -/
def invNq (p q : ℕ) : ℕ := ((p : ZMod q)⁻¹).val

theorem inv_correct {a b : ℕ} (ha : 2 ≤ a) (hab : Nat.Coprime b a) :
    (((b : ZMod a)⁻¹).val * b) % a = 1 := by
  haveI : NeZero a := ⟨by omega⟩
  have h : (((((b : ZMod a)⁻¹).val * b : ℕ)) : ZMod a) = ((1 : ℕ) : ZMod a) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one, mul_comm,
      ZMod.coe_mul_inv_eq_one b hab]
  rw [ZModChoiceFree.natCast_eq_natCast_iff'] at h
  rw [h, Nat.mod_eq_of_lt (by omega)]

/-- ORACLE: BezoutIdempotents.v : inv_Np_correct -- an `Axiom` there. -/
theorem inv_Np_correct (hp : 2 ≤ p) (hpq : Nat.Coprime p q) : (invNp p q * q) % p = 1 :=
  inv_correct hp hpq.symm

/-- ORACLE: BezoutIdempotents.v : inv_Nq_correct -- an `Axiom` there. -/
theorem inv_Nq_correct (hq : 2 ≤ q) (hpq : Nat.Coprime p q) : (invNq p q * p) % q = 1 :=
  inv_correct hq hpq

/-- ORACLE: BezoutIdempotents.v : e_p, verbatim. -/
def e_p (p q : ℕ) : ℕ := (invNp p q * q) % n p q

/-- ORACLE: BezoutIdempotents.v : e_q, verbatim. -/
def e_q (p q : ℕ) : ℕ := (invNq p q * p) % n p q

/-- ORACLE: BezoutIdempotents.v : crt_reconstruct, verbatim. -/
def crtReconstruct (p q r_p r_q : ℕ) : ℕ := (r_p * e_p p q + r_q * e_q p q) % n p q

theorem e_p_mod_p (hp : 2 ≤ p) (hpq : Nat.Coprime p q) : e_p p q % p = 1 := by
  rw [e_p, n, Nat.mod_mul_right_mod, inv_Np_correct hp hpq]

theorem e_p_mod_q : e_p p q % q = 0 := by
  rw [e_p, n, Nat.mod_mul_left_mod, Nat.mul_mod_left]

theorem e_q_mod_q (hq : 2 ≤ q) (hpq : Nat.Coprime p q) : e_q p q % q = 1 := by
  rw [e_q, n, Nat.mod_mul_left_mod, inv_Nq_correct hq hpq]

theorem e_q_mod_p : e_q p q % p = 0 := by
  rw [e_q, n, Nat.mod_mul_right_mod, Nat.mul_mod_left]

/-- Two residues mod `p` and mod `q` determine the residue mod `pq` (CRT injectivity). -/
theorem mod_n_eq (hpq : Nat.Coprime p q) {a b : ℕ} (h₁ : a % p = b % p) (h₂ : a % q = b % q) :
    a % n p q = b % n p q :=
  (ZModChoiceFree.modEq_and_modEq_iff_modEq_mul hpq).1 ⟨h₁, h₂⟩

/-- ORACLE: BezoutIdempotents.v : BEZOUT_IDEMPOTENT_STRUCTURE. Same nine conjuncts; Rocq's
  rests on five axioms and two parameters, this one on none of them. -/
theorem BEZOUT_IDEMPOTENT_STRUCTURE (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) :
    e_p p q % p = 1 ∧ e_p p q % q = 0 ∧ e_q p q % q = 1 ∧ e_q p q % p = 0 ∧
    (e_p p q + e_q p q) % p = 1 ∧ (e_p p q + e_q p q) % q = 1 ∧
    (e_p p q * e_q p q) % p = 0 ∧ (e_p p q * e_q p q) % q = 0 ∧
    (∀ r_p r_q, r_p < p → r_q < q →
      crtReconstruct p q r_p r_q % p = r_p ∧ crtReconstruct p q r_p r_q % q = r_q) := by
  have a := e_p_mod_p hp hpq
  have b : e_p p q % q = 0 := e_p_mod_q
  have c := e_q_mod_q hq hpq
  have d : e_q p q % p = 0 := e_q_mod_p
  refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, fun r_p r_q h₁ h₂ => ⟨?_, ?_⟩⟩
  · rw [Nat.add_mod, a, d]; exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.add_mod, b, c]; exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mul_mod, d, Nat.mul_zero, Nat.zero_mod]
  · rw [Nat.mul_mod, b, Nat.zero_mul, Nat.zero_mod]
  · rw [crtReconstruct, n, Nat.mod_mul_right_mod, Nat.add_mod, Nat.mul_mod, a, Nat.mul_mod r_q,
      d]; simp [Nat.mod_eq_of_lt h₁]
  · rw [crtReconstruct, n, Nat.mod_mul_left_mod, Nat.add_mod, Nat.mul_mod, b, Nat.mul_mod r_q,
      c]; simp [Nat.mod_eq_of_lt h₂]

/-- Beyond Rocq: the identities hold mod `n = pq`, not just mod `p` and mod `q`. `e_p`, `e_q`
  are complementary orthogonal idempotents of `ℤ/pq`. -/
theorem idempotent_structure_mod_n (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) :
    (e_p p q * e_p p q) % n p q = e_p p q % n p q ∧
    (e_q p q * e_q p q) % n p q = e_q p q % n p q ∧
    (e_p p q + e_q p q) % n p q = 1 % n p q ∧
    (e_p p q * e_q p q) % n p q = 0 % n p q := by
  have a := e_p_mod_p hp hpq
  have b : e_p p q % q = 0 := e_p_mod_q
  have c := e_q_mod_q hq hpq
  have d : e_q p q % p = 0 := e_q_mod_p
  have hp1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hq1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  refine ⟨mod_n_eq hpq ?_ ?_, mod_n_eq hpq ?_ ?_, mod_n_eq hpq ?_ ?_,
    mod_n_eq hpq ?_ ?_⟩ <;>
    simp only [Nat.mul_mod (e_p p q), Nat.mul_mod (e_q p q), Nat.add_mod (e_p p q), a, b, c, d,
      hp1, hq1, Nat.zero_mod, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
      Nat.zero_add]

/-- Beyond Rocq: the reconstruction is the unique `x < pq` with residues `(r_p, r_q)`. -/
theorem crt_reconstruct_unique (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) {r_p r_q x : ℕ}
    (h₁ : r_p < p) (h₂ : r_q < q) (hx : x < n p q)
    (hxp : x % p = r_p) (hxq : x % q = r_q) : x = crtReconstruct p q r_p r_q := by
  obtain ⟨-, -, -, -, -, -, -, -, hr⟩ := BEZOUT_IDEMPOTENT_STRUCTURE hp hq hpq
  obtain ⟨hr₁, hr₂⟩ := hr r_p r_q h₁ h₂
  have h := mod_n_eq hpq (a := x) (b := crtReconstruct p q r_p r_q)
    (by rw [hxp, hr₁]) (by rw [hxq, hr₂])
  rwa [Nat.mod_eq_of_lt hx, crtReconstruct, Nat.mod_mod, ← crtReconstruct] at h

end TDLean.NumberTheory.CRTIdempotents
