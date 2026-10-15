/-
  TDLean.Spectral.CEisensteinInertFermat

  ORACLE: spectral-theory/CEisensteinInertFermat.v

  WHAT IS PROVED. All 22 Rocq results and the definitions `eterm`, `dqe`. In `ℤ[ω]`
  (`CEisenstein.Eis`), for a rational prime `q ≡ 2 (mod 3)` (inert):
  * the binomial theorem `(a+b)^n = Σ_{k ≤ n} C(n,k) a^k b^{n−k}` (`ebinom`, with the Pascal
    steps `eterm_zero/_first/_split` and the run-sum lemmas `Esum_app'/_seq_cons/_seq_snoc`);
  * the freshman's dream `(a+b)^q ≡ a^q + b^q (mod q)` (`freshman_eis`, `q` any prime);
  * Fermat in `ℤ`: `q ∣ a^q − a` (`Zfermat`), and `ω^q = ω²` (`epow_om_q`);
  * **the Frobenius is conjugation**: `z^q ≡ z̄ (mod q)` (`epow_q_conj`);
  * **Fermat modulo the inert prime**: `q ∤ z ⇒ z^{q²−1} ≡ 1 (mod q)` (`inert_fermat`), via
    `z^{q+1} ≡ z̄ z = N(z)` and Fermat on the integer `N(z)`, `q ∤ N(z)` (`q_ndvd_norm`).

  MATHLIB IDENTIFICATIONS (through `CEisenstein.toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`).
  `econg π a b` is equality in `ℤ[ω] ⧸ (π)` (`CEisensteinResidue.econg_iff_mk`). `ebinom` is
  mathlib's `add_pow`; `freshman_eis` is `add_pow_prime_eq'`; `Zfermat` is `ZMod.pow_card`.
  Beyond Rocq, in the quotient ring `ℤ[ω] ⧸ (q)`: `frob_mk_eq_star` (`x^q = star x`, mathlib's
  conjugation on `QuadraticAlgebra`) and `inert_fermat_mk` (`x^{q²−1} = 1` for `x ∉ (q)`).

  FINDINGS. All true as stated, none vacuous. The section hypothesis `5 ≤ q` (`Hq5`) is used by
  no result (Rocq drops it), so everything holds for `q = 2` as well. `eZ_dvd_iff`,
  `Zpow_cong'` and `econj_dvd` need none of the section hypotheses; `freshman_eis`, `dqe_spec`,
  `Zfermat`, `eZ_fermat` need only `q` prime; `epow_om_q` only `q ≡ 2 (mod 3)`. Rocq's
  `prime (Z.of_nat q)` is `q.Prime`; `seq 0 n` is `List.range' 0 n`; `a ^ Q` (`Z.pow`, `Q ≥ 0`)
  is the `ℕ`-power `a ^ q`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZmodPStar
import TDLean.Spectral.BitDensity
import TDLean.Spectral.CEisensteinInert
import TDLean.Spectral.CEisensteinCubicSupp
import TDLean.Spectral.CEisensteinNormJ
import TDLean.Spectral.CEisensteinBinomial
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

namespace TDLean.Spectral.CEisensteinInertFermat

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinSum
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd econj emul_econj toQA_econj)
open TDLean.Spectral.BitDensity (binomial binomial_eq_choose)
open TDLean.Spectral.CEisensteinBinomial (list_range_sum)

/-- `econg π a b` as divisibility in `ℤ[ω] = QuadraticAlgebra ℤ (-1) (-1)`. -/
theorem econg_iff_dvd (π a b : Eis) : econg π a b ↔ toQA π ∣ toQA a - toQA b := by
  rw [econg, edvd_iff_dvd, toQA_esub]

/-- The freshman's dream in any commutative ring: `q ∣ (x+y)^q − (x^q + y^q)`. -/
theorem natCast_dvd_add_pow_sub {R : Type*} [CommRing R] {q : ℕ} (hq : q.Prime) (x y : R) :
    (q : R) ∣ (x + y) ^ q - (x ^ q + y ^ q) := by
  rw [add_pow_prime_eq' hq x y, add_sub_cancel_left]
  exact dvd_mul_right _ _

/-! ## A. sums over consecutive runs -/

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : econj_invol'. -/
theorem econj_invol' (z : Eis) : econj (econj z) = z := CEisensteinCyc.econj_invol z

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : econg_add'. -/
theorem econg_add' (d a b c e : Eis) (h1 : econg d a b) (h2 : econg d c e) :
    econg d (eadd a c) (eadd b e) := by
  rw [econg_iff_dvd] at *
  rw [toQA_eadd, toQA_eadd]
  convert dvd_add h1 h2 using 1; ring

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : Esum_app'. -/
theorem Esum_app' (f : ℕ → Eis) (l1 l2 : List ℕ) :
    Esum f (l1 ++ l2) = eadd (Esum f l1) (Esum f l2) := CEisensteinBinomial.Esum_app f l1 l2

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : Esum_seq_cons. -/
theorem Esum_seq_cons (F : ℕ → Eis) (m : ℕ) :
    Esum F (List.range' 0 (m + 1)) = eadd (F 0) (Esum (fun j => F (j + 1)) (List.range' 0 m)) := by
  apply toQA_injective
  rw [toQA_eadd, toQA_Esum, toQA_Esum, list_range_sum, list_range_sum, Finset.sum_range_succ',
    add_comm]

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : Esum_seq_snoc. -/
theorem Esum_seq_snoc (F : ℕ → Eis) (m : ℕ) :
    Esum F (List.range' 0 (m + 1)) = eadd (Esum F (List.range' 0 m)) (F m) := by
  apply toQA_injective
  rw [toQA_eadd, toQA_Esum, toQA_Esum, list_range_sum, list_range_sum, Finset.sum_range_succ]

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : eZ_nat_add. -/
theorem eZ_nat_add (a b : ℕ) : eZ ((a + b : ℕ) : ℤ) = eadd (eZ (a : ℤ)) (eZ (b : ℤ)) := by
  rw [CEisensteinNormJ.eZ_add, Nat.cast_add]

/-! ## B. the binomial theorem in `ℤ[ω]` -/

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : eterm. `C(m,k) a^k b^{m−k}`. -/
def eterm (a b : Eis) (m k : ℕ) : Eis :=
  emul (eZ (binomial m k : ℤ)) (emul (epow a k) (epow b (m - k)))

theorem toQA_eterm (a b : Eis) (m k : ℕ) :
    toQA (eterm a b m k) = (m.choose k : EisQA) * (toQA a ^ k * toQA b ^ (m - k)) := by
  rw [eterm, toQA_emul, toQA_emul, toQA_eZ, toQA_epow, toQA_epow, binomial_eq_choose,
    Int.cast_natCast]

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : eterm_zero. -/
theorem eterm_zero (a b : Eis) (n j : ℕ) (hj : n < j) : eterm a b n j = ezero := by
  apply toQA_injective
  rw [toQA_eterm, toQA_ezero, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_mul]

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : eterm_first. -/
theorem eterm_first (a b : Eis) (n : ℕ) : eterm a b (n + 1) 0 = emul b (eterm a b n 0) := by
  apply toQA_injective
  rw [toQA_emul, toQA_eterm, toQA_eterm]
  simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, pow_succ]
  ring

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : eterm_split. Pascal's rule. -/
theorem eterm_split (a b : Eis) (n j : ℕ) (hj : j ≤ n) :
    eterm a b (n + 1) (j + 1) = eadd (emul a (eterm a b n j)) (emul b (eterm a b n (j + 1))) := by
  apply toQA_injective
  rw [toQA_eadd, toQA_emul, toQA_emul, toQA_eterm, toQA_eterm, toQA_eterm,
    Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
  rcases hj.lt_or_eq with h | rfl
  · obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - (j + 1), by omega⟩
    rw [show j + 1 + d - j = d + 1 by omega, show j + 1 + d - (j + 1) = d by omega]
    ring
  · rw [Nat.choose_succ_self, Nat.sub_self]; push_cast; ring

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : ebinom.
**The binomial theorem in `ℤ[ω]`** (mathlib's `add_pow`, transported along `toQA`). -/
theorem ebinom (a b : Eis) (n : ℕ) :
    epow (eadd a b) n = Esum (eterm a b n) (List.range' 0 (n + 1)) := by
  apply toQA_injective
  rw [toQA_epow, toQA_eadd, toQA_Esum, list_range_sum, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toQA_eterm]; ring

/-! ## C. the freshman's dream in `ℤ[ω]` -/

section Inert

variable {q : ℕ}

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : q_irred.
`q ≡ 2 (mod 3)` prime is irreducible in `ℤ[ω]` (`CEisensteinInert.eisenstein_inert`). -/
theorem q_irred (hq : q.Prime) (hq2 : q % 3 = 2) : eirred (eZ (q : ℤ)) :=
  CEisensteinInert.eisenstein_inert q hq hq2

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : eZ_dvd_iff.
`Q ∣ m` in `ℤ[ω]` iff in `ℤ` (true for every integer `Q`). -/
theorem eZ_dvd_iff (Q m : ℤ) : edvd (eZ Q) (eZ m) ↔ Q ∣ m := by
  constructor
  · rintro ⟨w, hw⟩
    have h := congrArg Eis.ea hw
    simp only [eZ, emul, zero_mul, sub_zero] at h
    exact ⟨w.ea, h⟩
  · rintro ⟨c, rfl⟩
    refine ⟨eZ c, ?_⟩
    ext <;> simp [eZ, emul]

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : dqe. `C(q,k) / q`. -/
def dqe (q k : ℕ) : ℕ := binomial q k / q

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : dqe_spec. -/
theorem dqe_spec (hq : q.Prime) (k : ℕ) (hk : 0 < k ∧ k < q) :
    binomial q k = q * dqe q k := by
  obtain ⟨c, hc⟩ := CEisensteinBinomial.prime_dvd_binom q hq k hk
  rw [dqe, hc, Nat.mul_div_cancel_left _ hq.pos]

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : freshman_eis.
`(a+b)^q ≡ a^q + b^q (mod q)` in `ℤ[ω]`, for every prime `q` (mathlib `add_pow_prime_eq'`). -/
theorem freshman_eis (hq : q.Prime) (a b : Eis) :
    edvd (eZ (q : ℤ)) (esub (epow (eadd a b) q) (eadd (epow a q) (epow b q))) := by
  rw [edvd_iff_dvd, toQA_esub, toQA_eZ, toQA_epow, toQA_eadd, toQA_eadd, toQA_epow, toQA_epow,
    Int.cast_natCast]
  exact natCast_dvd_add_pow_sub hq _ _

/-! ## D. Fermat in `ℤ`, and the Frobenius is conjugation -/

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : Zpow_cong'. (No hypothesis needed.) -/
theorem Zpow_cong' (Q x y : ℤ) (n : ℕ) (h : Q ∣ x - y) : Q ∣ x ^ n - y ^ n :=
  h.trans (sub_dvd_pow_sub_pow x y n)

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : Zfermat.
Fermat's little theorem `q ∣ a^q − a` (mathlib `ZMod.pow_card`). -/
theorem Zfermat (hq : q.Prime) (a : ℤ) : (q : ℤ) ∣ a ^ q - a := by
  haveI := Fact.mk hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : eZ_fermat. -/
theorem eZ_fermat (hq : q.Prime) (m : ℤ) : econg (eZ (q : ℤ)) (eZ (m ^ q)) (eZ m) := by
  rw [econg, ← eZ_sub, eZ_dvd_iff]; exact Zfermat hq m

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : epow_om_q. `ω^q = ω²` for `q ≡ 2 (3)`. -/
theorem epow_om_q (hq2 : q % 3 = 2) : epow eom q = emul eom eom := by
  rw [CEisensteinCubicSupp.epow_om_mod3, hq2]; decide

/-- `econj z = a + b ω²`. -/
theorem econj_eq (z : Eis) : econj z = eadd (eZ z.ea) (emul (eZ z.eb) (emul eom eom)) := by
  ext <;> simp [econj, eZ, eadd, emul, eom]
  ring

/-- `q ∣ a^q − a` cast into `ℤ[ω]`. -/
theorem natCast_dvd_intCast_pow_sub (hq : q.Prime) (a : ℤ) :
    (q : EisQA) ∣ (a : EisQA) ^ q - a := by
  obtain ⟨k, hk⟩ := Zfermat hq a
  exact ⟨k, by rw [← Int.cast_pow, ← Int.cast_sub, hk]; push_cast; ring⟩

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : epow_q_conj.
**The Frobenius is conjugation**: `z^q ≡ z̄ (mod q)` for an inert prime `q`. -/
theorem epow_q_conj (hq : q.Prime) (hq2 : q % 3 = 2) (z : Eis) :
    econg (eZ (q : ℤ)) (epow z q) (econj z) := by
  have hω : (QuadraticAlgebra.omega : EisQA) ^ q =
      QuadraticAlgebra.omega * QuadraticAlgebra.omega := by
    have := congrArg toQA (epow_om_q hq2)
    rwa [toQA_epow, toQA_emul, toQA_eom] at this
  rw [econg_iff_dvd, toQA_epow, econj_eq, toQA_eadd, toQA_emul, toQA_emul, toQA_eZ, toQA_eZ,
    toQA_eZ, toQA_eom, toQA_eq, Int.cast_natCast]
  set A : EisQA := (z.ea : EisQA)
  set B : EisQA := (z.eb : EisQA)
  set ω : EisQA := QuadraticAlgebra.omega
  have h1 := natCast_dvd_add_pow_sub hq A (B * ω)
  have h2 := natCast_dvd_intCast_pow_sub hq z.ea
  have h3 := natCast_dvd_intCast_pow_sub hq z.eb
  have e : (A + B * ω) ^ q - (A + B * (ω * ω)) =
      ((A + B * ω) ^ q - (A ^ q + (B * ω) ^ q)) + (A ^ q - A) + (B ^ q - B) * ω ^ q := by
    rw [mul_pow, hω]; ring
  rw [e]
  exact dvd_add (dvd_add h1 h2) (dvd_mul_of_dvd_left h3 _)

/-- `epow_q_conj` in mathlib's language: in `ℤ[ω] ⧸ (q)`, `x^q = star x`. -/
theorem frob_mk_eq_star (hq : q.Prime) (hq2 : q % 3 = 2) (x : EisQA) :
    Ideal.Quotient.mk (Ideal.span {(q : EisQA)}) (x ^ q) =
      Ideal.Quotient.mk (Ideal.span {(q : EisQA)}) (star x) := by
  have h := (econg_iff_mk _ _ _).1 (epow_q_conj hq hq2 (toQA.symm x))
  rwa [toQA_epow, toQA_econj, RingEquiv.apply_symm_apply, piIdeal, toQA_eZ,
    Int.cast_natCast] at h

/-! ## E. Fermat modulo the inert prime -/

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : econj_dvd. (No hypothesis needed.) -/
theorem econj_dvd (Q : ℤ) (z : Eis) (h : edvd (eZ Q) (econj z)) : edvd (eZ Q) z := by
  obtain ⟨w, hw⟩ := h
  refine ⟨econj w, ?_⟩
  rw [← econj_invol' z, hw, CEisensteinNormJ.econj_mul]
  congr 1; ext <;> simp [econj, eZ]

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : q_ndvd_norm. -/
theorem q_ndvd_norm (hq : q.Prime) (hq2 : q % 3 = 2) (z : Eis) (hz : ¬ edvd (eZ (q : ℤ)) z) :
    ¬ ((q : ℤ) ∣ enorm z) := by
  intro hd
  have hdd : edvd (eZ (q : ℤ)) (emul z (econj z)) := by
    rw [emul_econj]; exact (eZ_dvd_iff _ _).2 hd
  rcases irred_prime _ z (econj z) (q_irred hq hq2) hdd with h | h
  · exact hz h
  · exact hz (econj_dvd _ z h)

/-- ORACLE: spectral-theory/CEisensteinInertFermat.v : inert_fermat.
**Fermat modulo an inert prime**: `q ∤ z ⇒ z^{q²−1} ≡ 1 (mod q)`. -/
theorem inert_fermat (hq : q.Prime) (hq2 : q % 3 = 2) (z : Eis) (hz : ¬ edvd (eZ (q : ℤ)) z) :
    econg (eZ (q : ℤ)) (epow z (q * q - 1)) eone := by
  haveI := Fact.mk hq
  have hfrob := (econg_iff_mk _ _ _).1 (epow_q_conj hq hq2 z)
  rw [toQA_epow, toQA_econj] at hfrob
  have hN : toQA z * star (toQA z) = ((enorm z : ℤ) : EisQA) := by
    rw [← toQA_econj, ← toQA_emul, emul_econj, ← toQA_eZ]; rfl
  have hnd := q_ndvd_norm hq hq2 z hz
  have hF : (q : ℤ) ∣ enorm z ^ (q - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one, sub_self]
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hF' : (((q : ℤ) : EisQA)) ∣ ((enorm z ^ (q - 1) - 1 : ℤ) : EisQA) :=
    map_dvd (Int.castRingHom EisQA) hF
  rw [econg_iff_mk, toQA_epow, toQA_eone, map_pow, map_one]
  set mk := Ideal.Quotient.mk (piIdeal (eZ (q : ℤ)))
  have e2 : q * q - 1 = (q + 1) * (q - 1) := by
    have := hq.two_le
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
    rw [show r + 2 - 1 = r + 1 by omega]; ring_nf; omega
  rw [e2, pow_mul, pow_succ, ← map_pow, hfrob, ← map_mul, mul_comm, hN, ← map_pow,
    ← Int.cast_pow]
  refine (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)).trans (map_one mk)
  rw [toQA_eZ]; push_cast at hF' ⊢; exact hF'

/-- `inert_fermat` in mathlib's language: every `x ∉ (q)` satisfies `x^{q²−1} = 1` in
`ℤ[ω] ⧸ (q)`. -/
theorem inert_fermat_mk (hq : q.Prime) (hq2 : q % 3 = 2) (x : EisQA)
    (hx : x ∉ Ideal.span {(q : EisQA)}) :
    Ideal.Quotient.mk (Ideal.span {(q : EisQA)}) x ^ (q * q - 1) = 1 := by
  have hz : ¬ edvd (eZ (q : ℤ)) (toQA.symm x) := by
    rw [edvd_iff_dvd, toQA_eZ, RingEquiv.apply_symm_apply, Int.cast_natCast,
      ← Ideal.mem_span_singleton]
    exact hx
  have h := (econg_iff_mk _ _ _).1 (inert_fermat hq hq2 _ hz)
  rwa [toQA_epow, toQA_eone, RingEquiv.apply_symm_apply, piIdeal, toQA_eZ, Int.cast_natCast,
    map_pow, map_one] at h

end Inert

end TDLean.Spectral.CEisensteinInertFermat
