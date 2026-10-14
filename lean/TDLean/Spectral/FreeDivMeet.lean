/-
  TDLean.Spectral.FreeDivMeet

  ORACLE: spectral-theory/FreeDivMeet.v

  WHAT IS PROVED. `F = ℕ × ℕ` with componentwise order `fle`, meet `fmeet` (componentwise
  `min`), join `fjoin` (componentwise `max`), addition `fadd`, bottom `fbot`. The Rocq file
  proves the glb/lub/absorption/bottom laws and that there is no top. For distinct positive
  primes `p, q` (Rocq's `Znumtheory.prime` on `Z`, which is `1 < p` plus primality; here
  `Prime p ∧ 0 < p`), `code (a, b) = p ^ a * q ^ b ∈ ℤ` is positive and a monoid hom
  `(F, +, 0) → (ℤ, *, 1)`, and on the two *axis* elements `(a, 0)` and `(0, b)`:
  `gcd (p^a) (q^b) = 1 = code (fmeet (a,0) (0,b))`, `lcm (p^a) (q^b) = p^a q^b =
  code (fjoin (a,0) (0,b))` (`crt_lattice_coincidence`, bundled in `free_div_meet`).

  MATHLIB IDENTIFICATIONS.
  * `fle = (≤)`, `fmeet = (⊓)`, `fjoin = (⊔)`, `fadd = (+)`, `fbot = ⊥` on the product
    lattice `ℕ × ℕ` (`fle_iff`, `fmeet_eq_inf`, `fjoin_eq_sup`, `fadd_eq_add`, `fbot_eq_bot`);
    the Rocq lattice laws are then `inf_le_left`, `le_inf`, `inf_sup_self`, `bot_le`, ….
  * Rocq `rel_prime` = `IsCoprime` on `ℤ`; `rp_*` are `IsCoprime.pow_left/right/pow`.
  * `code` bundled as a monoid hom `codeHom : Multiplicative (ℕ × ℕ) →* ℤ`.
  * The CRT that the file names but never uses is `ZMod.chineseRemainder`:
    `crtEquiv : ZMod (p^a * q^b) ≃+* ZMod (p^a) × ZMod (q^b)`.

  FINDINGS.
  * All Rocq statements are true. But the "CRT coincidence" is only checked on the two axis
    generators `(a, 0)` and `(0, b)`, where `fmeet = (0,0)` and `fjoin = (a,b)` — i.e. it is
    "coprime numbers have gcd 1 and lcm = product"; no CRT is used (only coprimality).
  * The honest general statement is that `code` is a lattice embedding of `ℕ × ℕ` into
    `(ℕ, ∣)`: for ALL `u, v`, `gcd (code u) (code v) = code (u ⊓ v)`,
    `lcm (code u) (code v) = code (u ⊔ v)` and `code u ∣ code v ↔ u ≤ v`
    (`codeN_gcd`, `codeN_lcm`, `codeN_dvd_iff`, `codeN_injective`), proved via
    `Nat.factorization`.
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Int.Basic

namespace TDLean.Spectral.FreeDivMeet

/-! ## 1. The free unbounded lattice `F = ℕ × ℕ` -/

/-- ORACLE: spectral-theory/FreeDivMeet.v : F. -/
abbrev F := ℕ × ℕ

/-- ORACLE: spectral-theory/FreeDivMeet.v : fle. -/
def fle (u v : F) : Prop := u.1 ≤ v.1 ∧ u.2 ≤ v.2
/-- ORACLE: spectral-theory/FreeDivMeet.v : fmeet. -/
def fmeet (u v : F) : F := (min u.1 v.1, min u.2 v.2)
/-- ORACLE: spectral-theory/FreeDivMeet.v : fjoin. -/
def fjoin (u v : F) : F := (max u.1 v.1, max u.2 v.2)
/-- ORACLE: spectral-theory/FreeDivMeet.v : fadd. -/
def fadd (u v : F) : F := (u.1 + v.1, u.2 + v.2)
/-- ORACLE: spectral-theory/FreeDivMeet.v : fbot. -/
def fbot : F := (0, 0)

/-- `fle` is the product order on `ℕ × ℕ`. -/
theorem fle_iff (u v : F) : fle u v ↔ u ≤ v := Iff.rfl
/-- `fmeet` is the lattice infimum of `ℕ × ℕ`. -/
theorem fmeet_eq_inf (u v : F) : fmeet u v = u ⊓ v := rfl
/-- `fjoin` is the lattice supremum of `ℕ × ℕ`. -/
theorem fjoin_eq_sup (u v : F) : fjoin u v = u ⊔ v := rfl
/-- `fadd` is the additive monoid structure of `ℕ × ℕ`. -/
theorem fadd_eq_add (u v : F) : fadd u v = u + v := rfl
/-- `fbot` is the bottom of `ℕ × ℕ`. -/
theorem fbot_eq_bot : fbot = (⊥ : F) := rfl

/-- ORACLE: spectral-theory/FreeDivMeet.v : fmeet_lb_l. -/
theorem fmeet_lb_l (u v : F) : fle (fmeet u v) u := inf_le_left (a := u) (b := v)
/-- ORACLE: spectral-theory/FreeDivMeet.v : fmeet_lb_r. -/
theorem fmeet_lb_r (u v : F) : fle (fmeet u v) v := inf_le_right (a := u) (b := v)
/-- ORACLE: spectral-theory/FreeDivMeet.v : fmeet_glb. -/
theorem fmeet_glb (u v w : F) (h1 : fle w u) (h2 : fle w v) : fle w (fmeet u v) :=
  le_inf (α := F) h1 h2
/-- ORACLE: spectral-theory/FreeDivMeet.v : fjoin_ub_l. -/
theorem fjoin_ub_l (u v : F) : fle u (fjoin u v) := le_sup_left (a := u) (b := v)
/-- ORACLE: spectral-theory/FreeDivMeet.v : fjoin_ub_r. -/
theorem fjoin_ub_r (u v : F) : fle v (fjoin u v) := le_sup_right (a := u) (b := v)
/-- ORACLE: spectral-theory/FreeDivMeet.v : fjoin_lub. -/
theorem fjoin_lub (u v w : F) (h1 : fle u w) (h2 : fle v w) : fle (fjoin u v) w :=
  sup_le (α := F) h1 h2
/-- ORACLE: spectral-theory/FreeDivMeet.v : fabsorb. -/
theorem fabsorb (u v : F) : fmeet u (fjoin u v) = u := inf_sup_self (a := u) (b := v)
/-- ORACLE: spectral-theory/FreeDivMeet.v : fbot_le. -/
theorem fbot_le (u : F) : fle fbot u := bot_le (a := u)

/-- ORACLE: spectral-theory/FreeDivMeet.v : unbounded_above. -/
theorem unbounded_above (u : F) : ∃ v, fle u v ∧ v ≠ u :=
  ⟨(u.1 + 1, u.2), ⟨Nat.le_succ _, le_rfl⟩, fun h => by
    have := congrArg Prod.fst h; simp at this⟩

/-! ## 2. Coprimality of prime powers (`rel_prime` = `IsCoprime` on `ℤ`) -/

/-- ORACLE: spectral-theory/FreeDivMeet.v : rp_r. -/
theorem rp_r (x y : ℤ) (j : ℕ) (h : IsCoprime x y) : IsCoprime x (y ^ j) := h.pow_right
/-- ORACLE: spectral-theory/FreeDivMeet.v : rp_l. -/
theorem rp_l (x y : ℤ) (i : ℕ) (h : IsCoprime x y) : IsCoprime (x ^ i) y := h.pow_left
/-- ORACLE: spectral-theory/FreeDivMeet.v : rp_pow_gen. -/
theorem rp_pow_gen (x y : ℤ) (i j : ℕ) (h : IsCoprime x y) : IsCoprime (x ^ i) (y ^ j) :=
  h.pow

/-! ## 3. The coding and the coincidence on the axes -/

section CRT

variable (p q : ℤ) (hp : Prime p) (hp0 : 0 < p) (hq : Prime q) (hq0 : 0 < q) (hpq : p ≠ q)

include hp hq hq0 hp0 hpq in
/-- ORACLE: spectral-theory/FreeDivMeet.v : pq_coprime. -/
theorem pq_coprime : IsCoprime p q := by
  rw [hp.irreducible.coprime_iff_not_dvd]
  intro hd
  rcases Int.associated_iff.mp (hp.associated_of_dvd hq hd) with h | h
  · exact hpq h
  · linarith

/-- ORACLE: spectral-theory/FreeDivMeet.v : code. `code (a, b) = p ^ a * q ^ b`. -/
def code (u : F) : ℤ := p ^ u.1 * q ^ u.2

include hp0 hq0 in
/-- ORACLE: spectral-theory/FreeDivMeet.v : code_pos. -/
theorem code_pos (u : F) : 0 < code p q u := by unfold code; positivity

/-- ORACLE: spectral-theory/FreeDivMeet.v : code_00. -/
theorem code_00 : code p q (0, 0) = 1 := by simp [code]

/-- ORACLE: spectral-theory/FreeDivMeet.v : code_add. -/
theorem code_add (u v : F) : code p q (fadd u v) = code p q u * code p q v := by
  simp only [code, fadd, pow_add]; ring

/-- `code` bundled as a monoid hom `(ℕ × ℕ, +, 0) → (ℤ, *, 1)`. -/
def codeHom : Multiplicative F →* ℤ where
  toFun u := code p q u.toAdd
  map_one' := code_00 p q
  map_mul' u v := code_add p q u.toAdd v.toAdd

variable (a b : ℕ)

include hp hq hq0 hp0 hpq in
/-- ORACLE: spectral-theory/FreeDivMeet.v : crt_meet. -/
theorem crt_meet : Int.gcd (code p q (a, 0)) (code p q (0, b)) = 1 := by
  simp only [code, pow_zero, mul_one, one_mul]
  exact Int.isCoprime_iff_gcd_eq_one.mp (rp_pow_gen p q a b (pq_coprime p q hp hp0 hq hq0 hpq))

include hp hq hq0 hp0 hpq in
/-- ORACLE: spectral-theory/FreeDivMeet.v : crt_join. -/
theorem crt_join :
    (Int.lcm (code p q (a, 0)) (code p q (0, b)) : ℤ) = code p q (a, 0) * code p q (0, b) := by
  have hg := crt_meet p q hp hp0 hq hq0 hpq a b
  have hpos := mul_pos (code_pos p q hp0 hq0 (a, 0)) (code_pos p q hp0 hq0 (0, b))
  rw [Int.lcm, Nat.Coprime.lcm_eq_mul hg, ← Int.natAbs_mul]
  exact Int.natAbs_of_nonneg hpos.le

/-- ORACLE: spectral-theory/FreeDivMeet.v : fmeet_axes. -/
theorem fmeet_axes : fmeet (a, 0) (0, b) = (0, 0) := by simp [fmeet]
/-- ORACLE: spectral-theory/FreeDivMeet.v : fjoin_axes. -/
theorem fjoin_axes : fjoin (a, 0) (0, b) = (a, b) := by simp [fjoin]
/-- ORACLE: spectral-theory/FreeDivMeet.v : fadd_axes. -/
theorem fadd_axes : fadd (a, 0) (0, b) = (a, b) := by simp [fadd]

include hp hq hq0 hp0 hpq in
/-- ORACLE: spectral-theory/FreeDivMeet.v : crt_lattice_coincidence.
Only the two axis generators `(a,0)`, `(0,b)` are covered; see `codeN_gcd`/`codeN_lcm` for
all pairs. -/
theorem crt_lattice_coincidence :
    (Int.gcd (code p q (a, 0)) (code p q (0, b)) : ℤ) = code p q (fmeet (a, 0) (0, b)) ∧
    (Int.lcm (code p q (a, 0)) (code p q (0, b)) : ℤ) = code p q (fjoin (a, 0) (0, b)) := by
  refine ⟨?_, ?_⟩
  · rw [fmeet_axes, crt_meet p q hp hp0 hq hq0 hpq, code_00]; rfl
  · rw [fjoin_axes, crt_join p q hp hp0 hq hq0 hpq, ← code_add, fadd_axes]

include hp hq hq0 hp0 hpq in
/-- ORACLE: spectral-theory/FreeDivMeet.v : free_div_meet. -/
theorem free_div_meet :
    (∀ u v w : F, fle w u → fle w v → fle w (fmeet u v)) ∧
    (∀ u v w : F, fle u w → fle v w → fle (fjoin u v) w) ∧
    (∀ u v : F, fmeet u (fjoin u v) = u) ∧
    (∀ u : F, ∃ v, fle u v ∧ v ≠ u) ∧
    (Int.gcd (code p q (a, 0)) (code p q (0, b)) : ℤ) = code p q (fmeet (a, 0) (0, b)) ∧
    (Int.lcm (code p q (a, 0)) (code p q (0, b)) : ℤ) = code p q (fjoin (a, 0) (0, b)) :=
  ⟨fmeet_glb, fjoin_lub, fabsorb, unbounded_above,
    crt_lattice_coincidence p q hp hp0 hq hq0 hpq a b⟩

end CRT

/-! ## 4. The honest statements: a lattice embedding into `(ℕ, ∣)`, and the actual CRT -/

section Honest

variable {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)

/-- `code` on `ℕ`: `codeN (a, b) = p ^ a * q ^ b`. -/
def codeN (p q : ℕ) (u : F) : ℕ := p ^ u.1 * q ^ u.2

include hp hq in
theorem codeN_ne_zero (u : F) : codeN p q u ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)

include hp hq in
theorem codeN_factorization (u : F) :
    (codeN p q u).factorization = Finsupp.single p u.1 + Finsupp.single q u.2 := by
  unfold codeN
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization_pow, hq.factorization_pow]

include hpq in
private theorem single_add_apply_p (x y : ℕ) :
    (Finsupp.single p x + Finsupp.single q y) p = x := by
  simp [hpq.symm]

include hpq in
private theorem single_add_apply_q (x y : ℕ) :
    (Finsupp.single p x + Finsupp.single q y) q = y := by
  simp [hpq]

private theorem single_add_apply_other {r : ℕ} (hrp : r ≠ p) (hrq : r ≠ q) (x y : ℕ) :
    (Finsupp.single p x + Finsupp.single q y) r = 0 := by
  simp [hrp.symm, hrq.symm]

include hp hq hpq in
/-- `gcd (code u) (code v) = code (u ⊓ v)` for ALL `u, v` (not just the axes). -/
theorem codeN_gcd (u v : F) : Nat.gcd (codeN p q u) (codeN p q v) = codeN p q (u ⊓ v) := by
  have hu := codeN_ne_zero hp hq u
  have hv := codeN_ne_zero hp hq v
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hu) (codeN_ne_zero hp hq _)
  intro r
  rw [Nat.factorization_gcd hu hv, Finsupp.inf_apply, codeN_factorization hp hq,
    codeN_factorization hp hq, codeN_factorization hp hq]
  by_cases hrp : r = p
  · subst hrp; simp only [single_add_apply_p hpq]; rfl
  by_cases hrq : r = q
  · subst hrq; simp only [single_add_apply_q hpq]; rfl
  simp [single_add_apply_other hrp hrq]

include hp hq hpq in
/-- `lcm (code u) (code v) = code (u ⊔ v)` for ALL `u, v`. -/
theorem codeN_lcm (u v : F) : Nat.lcm (codeN p q u) (codeN p q v) = codeN p q (u ⊔ v) := by
  have hu := codeN_ne_zero hp hq u
  have hv := codeN_ne_zero hp hq v
  apply Nat.eq_of_factorization_eq (Nat.lcm_ne_zero hu hv) (codeN_ne_zero hp hq _)
  intro r
  rw [Nat.factorization_lcm hu hv, Finsupp.sup_apply, codeN_factorization hp hq,
    codeN_factorization hp hq, codeN_factorization hp hq]
  by_cases hrp : r = p
  · subst hrp; simp only [single_add_apply_p hpq]; rfl
  by_cases hrq : r = q
  · subst hrq; simp only [single_add_apply_q hpq]; rfl
  simp [single_add_apply_other hrp hrq]

include hp hq hpq in
/-- `code` is an order embedding of `ℕ × ℕ` into the divisibility order. -/
theorem codeN_dvd_iff (u v : F) : codeN p q u ∣ codeN p q v ↔ u ≤ v := by
  rw [← Nat.factorization_le_iff_dvd (codeN_ne_zero hp hq u) (codeN_ne_zero hp hq v),
    codeN_factorization hp hq, codeN_factorization hp hq]
  constructor
  · intro h
    have h1 := h p
    have h2 := h q
    rw [single_add_apply_p hpq, single_add_apply_p hpq] at h1
    rw [single_add_apply_q hpq, single_add_apply_q hpq] at h2
    exact ⟨h1, h2⟩
  · intro h r
    by_cases hrp : r = p
    · subst hrp; rw [single_add_apply_p hpq, single_add_apply_p hpq]; exact h.1
    by_cases hrq : r = q
    · subst hrq; rw [single_add_apply_q hpq, single_add_apply_q hpq]; exact h.2
    simp [single_add_apply_other hrp hrq]

include hp hq hpq in
theorem codeN_injective : Function.Injective (codeN p q) := fun u v h =>
  le_antisymm ((codeN_dvd_iff hp hq hpq u v).mp (h ▸ dvd_rfl))
    ((codeN_dvd_iff hp hq hpq v u).mp (h ▸ dvd_rfl))

/-- The Chinese remainder theorem the Rocq file names (but never uses), as a ring
isomorphism: `ℤ/(p^a q^b) ≃ ℤ/p^a × ℤ/q^b`. -/
def crtEquiv (a b : ℕ) : ZMod (p ^ a * q ^ b) ≃+* ZMod (p ^ a) × ZMod (q ^ b) :=
  ZMod.chineseRemainder (Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).mpr hpq))

end Honest

end TDLean.Spectral.FreeDivMeet
