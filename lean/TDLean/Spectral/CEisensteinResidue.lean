/-
  TDLean.Spectral.CEisensteinResidue

  ORACLE: spectral-theory/CEisensteinResidue.v

  What the Rocq file proves. In `ℤ[ω]` (`CEisenstein.Eis`), with `econg π a b := π ∣ a − b`,
  `eZ m := m + 0ω` and `epow z n := z · epow z (n − 1)`:
  * `econg_refl`, `econg_mul`, `econg_pow`, `econg_sym`, `econg_trans`: congruence mod `π` is
    a congruence;
  * `cong_int`: if `π ∣ t − ω` then `z ≡ a + b t (mod π)` for `z = a + bω`;
  * `int_dvd_norm`, `int_cong_iff`: if `N(π) = p` (prime) and `π ∣ p`, then for an integer
    `m`, `π ∣ m ↔ p ∣ m`;
  * `norm_om_minus_one`, `norm_omsq_minus_one`, `norm_omsq_minus_om`: the differences of
    `1, ω, ω²` have norm `3`; `not_cong_of_norm3`, `cube_roots_distinct`: so for
    `N(π) = p ≥ 7`, `1, ω, ω²` are pairwise incongruent mod `π`;
  * `cube_diff_factor`: `x³ − 1 = (x − 1)(x − ω)(x − ω²)`;
  * `cube_root_trichotomy`: for irreducible `π`, `x³ ≡ 1` forces `x ≡ 1, ω` or `ω²`;
  * `cubic_symbol_unique`: and (for `N(π) = p ≥ 7`) exactly one of the three.

  mathlib identifications (`toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`).
  * `econg π a b` is equality in the quotient ring `ℤ[ω] ⧸ (π)` (`econg_iff_mk`); the
    congruence lemmas are then `rfl`/`Eq.symm`/`Eq.trans`/`congrArg₂ (· * ·)`/`congrArg (·^n)`.
  * `epow` is `^` (`toQA_epow`), `eZ m` is the cast `(m : ℤ[ω])` (`toQA_eZ`).
  * The residue field, as the header says, is `𝔽_p`: for a prime `p = N(π)` and `π ∣ t − ω`
    there is a ring isomorphism `residueEquiv : ZMod p ≃+* ℤ[ω] ⧸ (π)` sending `m` to the
    class of `m` (`residueEquiv_natCast`), built from `cong_int` (surjectivity of
    `ℤ → ℤ[ω]/(π)`) and `int_cong_iff` (its kernel is `pℤ`).

  Beyond Rocq. The header also announces `efermat` and `cubic_symbol_value`, which this file
  does not prove (they are in `CEisensteinFermat.v`). Here, from the residue field:
  `efermat_beyond`: `π ∤ α → α^{p−1} ≡ 1 (mod π)` and `cubic_symbol_value_beyond`: for
  `3 ∣ p − 1`, `α^{(p−1)/3}` is congruent to exactly one of `1, ω, ω²`.

  Findings. All true as stated, not vacuous. In `int_cong_iff` the hypothesis `π ∣ p` is
  redundant: it follows from `N(π) = p` (`π · π̄ = p`), see `int_cong_iff'`. In
  `cube_roots_distinct` and `not_cong_of_norm3`, `7 ≤ p` can be weakened to `4 ≤ p`, and
  `p` need not be prime (only `p ∤ 3` is used). Axioms: Rocq closed; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinSplit
import TDLean.Spectral.CEisensteinUFD
import TDLean.Spectral.ZmodPStar
import TDLean.Spectral.EuclidPrimes
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic

namespace TDLean.Spectral.CEisensteinResidue

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd edvd_norm edvd_trans eunit econj
  emul_econj)

/-- ORACLE: spectral-theory/CEisensteinResidue.v : econg. `a ≡ b (mod π)`. -/
def econg (π a b : Eis) : Prop := edvd π (esub a b)

/-- ORACLE: spectral-theory/CEisensteinResidue.v : eZ. The rational integer `m`. -/
def eZ (m : ℤ) : Eis := ⟨m, 0⟩

/-- ORACLE: spectral-theory/CEisensteinResidue.v : epow. Powers, `z · z^n`. -/
def epow (z : Eis) : ℕ → Eis
  | 0 => eone
  | n + 1 => emul z (epow z n)

theorem toQA_epow (z : Eis) (n : ℕ) : toQA (epow z n) = toQA z ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [epow, toQA_emul, ih, pow_succ']

theorem toQA_eZ (m : ℤ) : toQA (eZ m) = (m : EisQA) := by
  ext <;> simp [toQA, eZ]

theorem toQA_eq (z : Eis) : toQA z = (z.ea : EisQA) + (z.eb : EisQA) * QuadraticAlgebra.omega := by
  ext <;> simp [toQA]

/-- The ideal `(π)` of `ℤ[ω]`. -/
abbrev piIdeal (π : Eis) : Ideal EisQA := Ideal.span {toQA π}

/-- `econg π a b` is equality in `ℤ[ω] ⧸ (π)`. -/
theorem econg_iff_mk (π a b : Eis) :
    econg π a b ↔ Ideal.Quotient.mk (piIdeal π) (toQA a) = Ideal.Quotient.mk _ (toQA b) := by
  rw [econg, edvd_iff_dvd, toQA_esub, Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-! ## A. congruence is a congruence -/

/-- ORACLE: spectral-theory/CEisensteinResidue.v : econg_refl. -/
theorem econg_refl (π a : Eis) : econg π a a := (econg_iff_mk _ _ _).2 rfl

/-- ORACLE: spectral-theory/CEisensteinResidue.v : econg_mul. -/
theorem econg_mul (π a b c d : Eis) (h1 : econg π a b) (h2 : econg π c d) :
    econg π (emul a c) (emul b d) := by
  rw [econg_iff_mk] at *
  rw [toQA_emul, toQA_emul, map_mul, map_mul, h1, h2]

/-- ORACLE: spectral-theory/CEisensteinResidue.v : econg_pow. -/
theorem econg_pow (π a b : Eis) (n : ℕ) (h : econg π a b) :
    econg π (epow a n) (epow b n) := by
  rw [econg_iff_mk] at *
  rw [toQA_epow, toQA_epow, map_pow, map_pow, h]

/-- ORACLE: spectral-theory/CEisensteinResidue.v : econg_sym. -/
theorem econg_sym (π a b : Eis) (h : econg π a b) : econg π b a := by
  rw [econg_iff_mk] at *; exact h.symm

/-- ORACLE: spectral-theory/CEisensteinResidue.v : econg_trans. -/
theorem econg_trans (π a b c : Eis) (h1 : econg π a b) (h2 : econg π b c) : econg π a c := by
  rw [econg_iff_mk] at *; exact h1.trans h2

/-! ## B. the residue field is `ℤ/p` -/

/-- ORACLE: spectral-theory/CEisensteinResidue.v : cong_int.
If `π ∣ t − ω` then `a + bω ≡ a + bt (mod π)`. -/
theorem cong_int (π : Eis) (t : ℤ) (z : Eis) (h : edvd π (esub (eZ t) eom)) :
    econg π z (eZ (z.ea + z.eb * t)) := by
  rw [econg, edvd_iff_dvd, toQA_esub]
  rw [edvd_iff_dvd, toQA_esub, toQA_eZ, toQA_eom] at h
  have e : toQA z - toQA (eZ (z.ea + z.eb * t)) =
      -(z.eb : EisQA) * ((t : EisQA) - QuadraticAlgebra.omega) := by
    rw [toQA_eq, toQA_eZ]; push_cast; ring
  rw [e]; exact Dvd.dvd.mul_left h _

/-- ORACLE: spectral-theory/CEisensteinResidue.v : int_dvd_norm. -/
theorem int_dvd_norm (π : Eis) (p m : ℤ) (hn : enorm π = p) (h : edvd π (eZ m)) :
    p ∣ m * m := by
  have := edvd_norm _ _ h
  rwa [hn, show CEisenstein.enorm (eZ m) = m * m by simp [CEisenstein.enorm, eZ]] at this

/-- ORACLE: spectral-theory/CEisensteinResidue.v : int_cong_iff.
For `N(π) = p` prime with `π ∣ p`: `π ∣ m ↔ p ∣ m` for every integer `m`. -/
theorem int_cong_iff (π : Eis) (p m : ℤ) (hp : PrimeFactorizationN.ZPrime p)
    (hn : enorm π = p) (hdvd : edvd π (eZ p)) : edvd π (eZ m) ↔ p ∣ m := by
  constructor
  · intro h
    rcases hp.1.dvd_or_dvd (int_dvd_norm π p m hn h) with h' | h' <;> exact h'
  · rintro ⟨c, rfl⟩
    refine edvd_trans _ _ _ hdvd ((edvd_iff_dvd _ _).2 ⟨(c : EisQA), ?_⟩)
    rw [toQA_eZ, toQA_eZ]; push_cast; ring

/-- `π ∣ N(π)` always (`π · π̄ = N(π)`). -/
theorem edvd_norm_self (π : Eis) : edvd π (eZ (enorm π)) := ⟨econj π, (emul_econj π).symm⟩

/-- `int_cong_iff` without the redundant hypothesis `π ∣ p`. -/
theorem int_cong_iff' (π : Eis) (p m : ℤ) (hp : PrimeFactorizationN.ZPrime p)
    (hn : enorm π = p) : edvd π (eZ m) ↔ p ∣ m :=
  int_cong_iff π p m hp hn (hn ▸ edvd_norm_self π)

/-! ## C. the three cube roots are distinct mod `π` -/

/-- ORACLE: spectral-theory/CEisensteinResidue.v : norm_om_minus_one. -/
theorem norm_om_minus_one : enorm (esub eom eone) = 3 := by decide

/-- ORACLE: spectral-theory/CEisensteinResidue.v : norm_omsq_minus_one. -/
theorem norm_omsq_minus_one : enorm (esub (emul eom eom) eone) = 3 := by decide

/-- ORACLE: spectral-theory/CEisensteinResidue.v : norm_omsq_minus_om. -/
theorem norm_omsq_minus_om : enorm (esub (emul eom eom) eom) = 3 := by decide

/-- ORACLE: spectral-theory/CEisensteinResidue.v : not_cong_of_norm3.
(Holds for `4 ≤ p`; `7 ≤ p` is the Rocq hypothesis.) -/
theorem not_cong_of_norm3 (π : Eis) (p : ℤ) (d : Eis) (hn : enorm π = p) (hp : 7 ≤ p)
    (hd : enorm d = 3) : ¬ edvd π d := by
  intro h
  have := edvd_norm _ _ h
  rw [hn, hd] at this
  have := Int.le_of_dvd (by norm_num) this
  omega

/-- ORACLE: spectral-theory/CEisensteinResidue.v : cube_roots_distinct. -/
theorem cube_roots_distinct (π : Eis) (p : ℤ) (hn : enorm π = p) (hp : 7 ≤ p) :
    ¬ econg π eom eone ∧ ¬ econg π (emul eom eom) eone ∧ ¬ econg π (emul eom eom) eom :=
  ⟨not_cong_of_norm3 π p _ hn hp norm_om_minus_one,
    not_cong_of_norm3 π p _ hn hp norm_omsq_minus_one,
    not_cong_of_norm3 π p _ hn hp norm_omsq_minus_om⟩

/-! ## D. a cube root of unity mod `π` is `1`, `ω` or `ω²` -/

/-- ORACLE: spectral-theory/CEisensteinResidue.v : cube_diff_factor. -/
theorem cube_diff_factor (x : Eis) :
    esub (epow x 3) eone = emul (esub x eone) (emul (esub x eom) (esub x (emul eom eom))) := by
  ext <;> simp [epow, esub, eadd, eopp, emul, eom, eone] <;> ring

/-- ORACLE: spectral-theory/CEisensteinResidue.v : cube_root_trichotomy. -/
theorem cube_root_trichotomy (π x : Eis) (hirr : eirred π) (hc : econg π (epow x 3) eone) :
    econg π x eone ∨ econg π x eom ∨ econg π x (emul eom eom) := by
  unfold econg at hc
  rw [cube_diff_factor] at hc
  rcases irred_prime π _ _ hirr hc with h1 | h23
  · exact Or.inl h1
  · rcases irred_prime π _ _ hirr h23 with h2 | h3
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

/-! ## E. the symbol is well defined -/

/-- ORACLE: spectral-theory/CEisensteinResidue.v : cubic_symbol_unique. -/
theorem cubic_symbol_unique (π : Eis) (p : ℤ) (x : Eis) (hirr : eirred π) (hn : enorm π = p)
    (hp : 7 ≤ p) (hc : econg π (epow x 3) eone) :
    (econg π x eone ∧ ¬ econg π x eom ∧ ¬ econg π x (emul eom eom)) ∨
      (econg π x eom ∧ ¬ econg π x eone ∧ ¬ econg π x (emul eom eom)) ∨
      (econg π x (emul eom eom) ∧ ¬ econg π x eone ∧ ¬ econg π x eom) := by
  obtain ⟨D1, D2, D3⟩ := cube_roots_distinct π p hn hp
  rcases cube_root_trichotomy π x hirr hc with H | H | H
  · exact Or.inl ⟨H, fun h => D1 (econg_trans _ _ _ _ (econg_sym _ _ _ h) H),
      fun h => D2 (econg_trans _ _ _ _ (econg_sym _ _ _ h) H)⟩
  · exact Or.inr (Or.inl ⟨H, fun h => D1 (econg_trans _ _ _ _ (econg_sym _ _ _ H) h),
      fun h => D3 (econg_trans _ _ _ _ (econg_sym _ _ _ h) H)⟩)
  · exact Or.inr (Or.inr ⟨H, fun h => D2 (econg_trans _ _ _ _ (econg_sym _ _ _ H) h),
      fun h => D3 (econg_trans _ _ _ _ (econg_sym _ _ _ H) h)⟩)

/-! ## mathlib form: the residue field `ℤ[ω] ⧸ (π) ≃+* 𝔽_p` -/

/-- `ℤ → ℤ[ω] ⧸ (π)`. -/
noncomputable def intToResidue (π : Eis) : ℤ →+* EisQA ⧸ piIdeal π :=
  (Ideal.Quotient.mk (piIdeal π)).comp (Int.castRingHom EisQA)

theorem intToResidue_surjective (π : Eis) (t : ℤ) (h : edvd π (esub (eZ t) eom)) :
    Function.Surjective (intToResidue π) := by
  intro y
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨(toQA.symm q).ea + (toQA.symm q).eb * t, ?_⟩
  have := (econg_iff_mk _ _ _).1 (cong_int π t (toQA.symm q) h)
  rw [RingEquiv.apply_symm_apply, toQA_eZ] at this
  simp [intToResidue, this]

theorem ker_intToResidue (π : Eis) (p : ℕ) (hp : p.Prime) (hn : enorm π = p) :
    RingHom.ker (intToResidue π) = Ideal.span {(p : ℤ)} := by
  ext m
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, ← int_cong_iff' π p m
    ((EuclidPrimes.zprime_natCast_iff p).2 hp) hn, edvd_iff_dvd, toQA_eZ,
    ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  rfl

/-- The residue field at a split prime: `ZMod p ≃+* ℤ[ω] ⧸ (π)` for `N(π) = p` prime and
`π ∣ t − ω`. -/
noncomputable def residueEquiv (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hn : enorm π = p)
    (h : edvd π (esub (eZ t) eom)) : ZMod p ≃+* EisQA ⧸ piIdeal π :=
  (Int.quotientSpanNatEquivZMod p).symm.trans
    ((Ideal.quotEquivOfEq (ker_intToResidue π p hp hn)).symm.trans
      (RingHom.quotientKerEquivOfSurjective (intToResidue_surjective π t h)))

theorem residueEquiv_intCast (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hn : enorm π = p)
    (h : edvd π (esub (eZ t) eom)) (m : ℤ) :
    residueEquiv π p t hp hn h (m : ZMod p) = Ideal.Quotient.mk _ (m : EisQA) := by
  simp [residueEquiv, intToResidue]

theorem residueEquiv_natCast (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hn : enorm π = p)
    (h : edvd π (esub (eZ t) eom)) (m : ℕ) :
    residueEquiv π p t hp hn h (m : ZMod p) = Ideal.Quotient.mk _ (m : EisQA) := by
  simp [residueEquiv, intToResidue]

/-! ## Beyond Rocq: Fermat and the cubic residue symbol -/

/-- `π ∤ α → α^{p−1} ≡ 1 (mod π)` (`N(π) = p` prime, `π ∣ t − ω`). -/
theorem efermat_beyond (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hn : enorm π = p)
    (h : edvd π (esub (eZ t) eom)) (α : Eis) (hα : ¬ edvd π α) :
    econg π (epow α (p - 1)) eone := by
  haveI := Fact.mk hp
  set e := residueEquiv π p t hp hn h
  rw [econg_iff_mk, toQA_epow, map_pow, toQA_eone, map_one]
  have hne : e.symm (Ideal.Quotient.mk _ (toQA α)) ≠ 0 := by
    intro h0
    apply hα
    rw [edvd_iff_dvd, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    simpa using h0
  have := ZMod.pow_card_sub_one_eq_one hne
  rw [← map_pow, RingEquiv.symm_apply_eq, map_one] at this
  exact this

/-- The cubic residue symbol is defined: for `3 ∣ p − 1`, `π ∤ α`, `α^{(p−1)/3}` is congruent
to exactly one of `1, ω, ω²` mod `π`. -/
theorem cubic_symbol_value_beyond (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hd : 3 ∣ p - 1)
    (hn : enorm π = p) (h : edvd π (esub (eZ t) eom)) (α : Eis) (hα : ¬ edvd π α) :
    let x := epow α ((p - 1) / 3)
    (econg π x eone ∧ ¬ econg π x eom ∧ ¬ econg π x (emul eom eom)) ∨
      (econg π x eom ∧ ¬ econg π x eone ∧ ¬ econg π x (emul eom eom)) ∨
      (econg π x (emul eom eom) ∧ ¬ econg π x eone ∧ ¬ econg π x eom) := by
  intro x
  have hirr : eirred π := by
    rw [eirred_iff_irreducible]
    apply CEisensteinUnits.irreducible_of_norm_prime
    rw [← enorm_eq_norm, hn]; exact Nat.prime_iff_prime_int.1 hp
  refine cubic_symbol_unique π p x hirr hn
    (by exact_mod_cast CEisensteinSplit.seven_le p hp hd) ?_
  have hf := efermat_beyond π p t hp hn h α hα
  rw [econg_iff_mk] at hf ⊢
  rw [toQA_epow, toQA_epow, ← pow_mul, Nat.div_mul_cancel hd]
  rwa [toQA_epow] at hf

end TDLean.Spectral.CEisensteinResidue
