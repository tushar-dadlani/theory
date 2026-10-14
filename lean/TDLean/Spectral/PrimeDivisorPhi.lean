/-
  TDLean.Spectral.PrimeDivisorPhi

  ORACLE: spectral-theory/PrimeDivisorPhi.v

  WHAT IS PROVED. The primitivity lemma for cyclotomic values: if a prime `q` divides
  `Φₙ(a)` and `q ∤ n`, then `q ∤ a^d − 1` for every proper divisor `d` of `n`
  (`phi_primitive`), i.e. `a` has multiplicative order exactly `n` modulo `q`. Rocq's proof is
  the double-root argument over `ℤ` (`q` divides two distinct factors of `Xⁿ − 1`, hence the
  derivative `n aⁿ⁻¹`), with helpers `eval_fold_in` (`Φ_e(a)` divides the product over a list
  containing `e`), `prime_dvd_fold` (a prime dividing that product divides a factor),
  `prime_not_dvd_pow`, `q_dvd_deriv_Xn1`. All 5 Rocq results are ported, for the Rocq
  coefficient-list polynomials (`IntPoly.poly`, `Cyclotomic.Phi`, `CyclotomicProd.Dprod`,
  `IntPolyDeriv.pderiv`), by the Rocq route.

  MATHLIB IDENTIFICATIONS. `Phi n` is `Polynomial.cyclotomic n ℤ` (`Cyclotomic.toPoly_Phi`).
  The lemma is mathlib's `Polynomial.isRoot_cyclotomic_iff` over `ZMod q` (which needs
  `NeZero (n : ZMod q)`, i.e. `q ∤ n`): `isPrimitiveRoot_of_dvd_cyclotomic` gives
  `IsPrimitiveRoot (a : ZMod q) n`, hence `orderOf (a : ZMod q) = n`
  (`orderOf_eq_of_dvd_cyclotomic`), and `phi_primitive_mathlib` rederives the Rocq conclusion
  from it.

  FINDINGS. True as stated. Two Rocq hypotheses are redundant: `q ∤ a` (if `q ∣ a` then
  `Φₙ(a) ≡ Φₙ(0) = ±1` mod `q`, or `n = 0` where `Φ₀ = 1`) and `1 ≤ n` (`Φ₀ = 1` has no prime
  divisor); the mathlib forms drop both. Rocq's `prime q` on `ℤ` (`1 < q` and only trivial
  divisors) is rendered `Prime q`, which is weaker (allows `q < 0`), so the Lean statements
  are at least as strong. The task note "totient facts at prime divisors" does not describe
  this file: it concerns orders mod `q`, not `φ`. Rocq "axiom-free"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CyclotomicProd
import TDLean.Spectral.IntPolyDeriv
import TDLean.Spectral.IntPolyDerivResp
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.ZMod.Basic

namespace TDLean.Spectral.PrimeDivisorPhi

open TDLean.Spectral.IntPoly (poly eval pmul Xn1 eval_mul eval_Xn1)
open TDLean.Spectral.Cyclotomic (Phi properdivs)
open TDLean.Spectral.CyclotomicProd (Dprod cyclotomic_prod_Z in_properdivs_iff)
open TDLean.Spectral.IntPolyDeriv (pderiv pderiv_mul_eval peval_pderiv_Xn1)
open TDLean.Spectral.IntPolyDerivResp (pderiv_resp_eval)

/-- ORACLE: spectral-theory/PrimeDivisorPhi.v : eval_fold_in.
    `Φ_e(a)` divides `∏_{d ∈ l} Φ_d(a)` when `e ∈ l`. -/
theorem eval_fold_in (a : ℤ) (e : ℕ) (l : List ℕ) (he : e ∈ l) :
    eval (Phi e) a ∣ eval (l.foldr (fun d acc => pmul (Phi d) acc) [1]) a := by
  induction l with
  | nil => simp at he
  | cons d l ih =>
    simp only [List.foldr_cons, eval_mul]
    rcases List.mem_cons.1 he with rfl | h
    · exact dvd_mul_right _ _
    · exact (ih h).trans (dvd_mul_left _ _)

/-- ORACLE: spectral-theory/PrimeDivisorPhi.v : prime_dvd_fold.
    A prime dividing `∏_{d ∈ l} Φ_d(a)` divides some factor. -/
theorem prime_dvd_fold (q a : ℤ) (l : List ℕ) (hq : Prime q)
    (hd : q ∣ eval (l.foldr (fun d acc => pmul (Phi d) acc) [1]) a) :
    ∃ e ∈ l, q ∣ eval (Phi e) a := by
  induction l with
  | nil =>
    exfalso; simp [eval] at hd; exact hq.not_unit (isUnit_of_dvd_one hd)
  | cons d l ih =>
    simp only [List.foldr_cons, eval_mul] at hd
    rcases hq.dvd_or_dvd hd with h | h
    · exact ⟨d, by simp, h⟩
    · obtain ⟨e, he, hqe⟩ := ih h
      exact ⟨e, by simp [he], hqe⟩

/-- ORACLE: spectral-theory/PrimeDivisorPhi.v : prime_not_dvd_pow.
    `q ∤ a ⇒ q ∤ aᵐ` for a prime `q`. -/
theorem prime_not_dvd_pow (q a : ℤ) (m : ℕ) (hq : Prime q) (hqa : ¬ q ∣ a) : ¬ q ∣ a ^ m :=
  fun h => hqa (hq.dvd_of_dvd_pow h)

/-- ORACLE: spectral-theory/PrimeDivisorPhi.v : q_dvd_deriv_Xn1.
    If `q` divides `Φ_e(a)` for a proper divisor `e` of `n` and `Φₙ(a)`, then `q` divides
    `(Xⁿ − 1)'(a)`. -/
theorem q_dvd_deriv_Xn1 (q a : ℤ) (n e : ℕ) (hn : 1 ≤ n) (he : e ∈ properdivs n)
    (hqE : q ∣ eval (Phi e) a) (hqN : q ∣ eval (Phi n) a) :
    q ∣ eval (pderiv (Xn1 n)) a := by
  have hfac : ∀ x, eval (Xn1 n) x = eval (pmul (Phi n) (Dprod n)) x := fun x => by
    rw [eval_mul]; exact cyclotomic_prod_Z n hn x
  rw [pderiv_resp_eval _ _ hfac a, pderiv_mul_eval]
  refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_left hqN _)
  exact hqE.trans (eval_fold_in a e (properdivs n) he)

/-- ORACLE: spectral-theory/PrimeDivisorPhi.v : phi_primitive.
    **The primitivity lemma.** If a prime `q` divides `Φₙ(a)`, `q ∤ a`, `q ∤ n`, `n ≥ 1`, then
    `q ∤ a^d − 1` for every `d ∣ n` with `d < n`. Rocq's double-root proof. -/
theorem phi_primitive (q a : ℤ) (n : ℕ) (hq : Prime q) (hqa : ¬ q ∣ a) (hn : 1 ≤ n)
    (hqN : q ∣ eval (Phi n) a) (hqn : ¬ q ∣ (n : ℤ)) (d : ℕ) (hd : d ∣ n) (hdlt : d < n) :
    ¬ q ∣ a ^ d - 1 := by
  intro hcon
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · rw [zero_dvd_iff] at hd; omega
    · exact h
  have hqXd : q ∣ eval (Phi d) a * eval (Dprod d) a := by
    rw [← cyclotomic_prod_Z d hd1 a, eval_Xn1]; exact hcon
  have hE : ∃ e ∈ properdivs n, q ∣ eval (Phi e) a := by
    rcases hq.dvd_or_dvd hqXd with h | h
    · exact ⟨d, (in_properdivs_iff n d).2 ⟨hd, hd1, hdlt⟩, h⟩
    · obtain ⟨e, hein, hqe⟩ := prime_dvd_fold q a (properdivs d) hq h
      obtain ⟨hed, he1, hedlt⟩ := (in_properdivs_iff d e).1 hein
      exact ⟨e, (in_properdivs_iff n e).2 ⟨hed.trans hd, he1, by omega⟩, hqe⟩
  obtain ⟨e, hein, hqe⟩ := hE
  have hder := q_dvd_deriv_Xn1 q a n e hn hein hqe hqN
  rw [peval_pderiv_Xn1] at hder
  rcases hq.dvd_or_dvd hder with h | h
  · exact hqn h
  · exact prime_not_dvd_pow q a (n - 1) hq hqa h

/-! ## mathlib form: `a` is a primitive `n`-th root of unity mod `q` -/

open Polynomial

/-- `Φₙ(a)` read in `ZMod q` is `cyclotomic n (ZMod q)` evaluated at `a`. -/
theorem cast_eval_Phi (q : ℕ) (n : ℕ) (a : ℤ) :
    ((eval (Phi n) a : ℤ) : ZMod q) = (cyclotomic n (ZMod q)).eval (a : ZMod q) := by
  rw [IntPoly.eval_eq_toPoly, Cyclotomic.toPoly_Phi, ← map_cyclotomic_int n (ZMod q),
    eval_intCast_map, Int.cast_id]
  simp

/-- Beyond Rocq (mathlib route, no `q ∤ a`, no `n ≥ 1`): if a prime `q` divides `Φₙ(a)` and
    `q ∤ n`, then `a mod q` is a primitive `n`-th root of unity (`isRoot_cyclotomic_iff`). -/
theorem isPrimitiveRoot_of_dvd_cyclotomic (q : ℕ) [Fact q.Prime] (n : ℕ) (a : ℤ)
    (hqN : (q : ℤ) ∣ (cyclotomic n ℤ).eval a) (hqn : ¬ q ∣ n) :
    IsPrimitiveRoot (a : ZMod q) n := by
  haveI : NeZero (n : ZMod q) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  rw [← isRoot_cyclotomic_iff, IsRoot.def, ← map_cyclotomic_int n (ZMod q),
    eval_intCast_map, Int.cast_id]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hqN
  simpa [Polynomial.eval₂_at_intCast] using hqN

/-- `orderOf (a : ZMod q) = n` under the same hypotheses. -/
theorem orderOf_eq_of_dvd_cyclotomic (q : ℕ) [Fact q.Prime] (n : ℕ) (a : ℤ)
    (hqN : (q : ℤ) ∣ (cyclotomic n ℤ).eval a) (hqn : ¬ q ∣ n) :
    orderOf (a : ZMod q) = n :=
  (isPrimitiveRoot_of_dvd_cyclotomic q n a hqN hqn).eq_orderOf.symm

/-- The Rocq conclusion from the mathlib route, with `q ∤ a` and `1 ≤ n` dropped: for a prime
    `q` (any sign) with `q ∣ Φₙ(a)` and `q ∤ n`, `q ∤ a^d − 1` for every proper divisor `d`. -/
theorem phi_primitive_mathlib (q a : ℤ) (n : ℕ) (hq : Prime q)
    (hqN : q ∣ eval (Phi n) a) (hqn : ¬ q ∣ (n : ℤ)) (d : ℕ) (hd : d ∣ n) (hdlt : d < n) :
    ¬ q ∣ a ^ d - 1 := by
  set p := q.natAbs
  haveI : Fact p.Prime := ⟨Int.prime_iff_natAbs_prime.1 hq⟩
  have hdvd : ∀ x : ℤ, q ∣ x ↔ (x : ZMod p) = 0 := fun x => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd, Int.natCast_natAbs, abs_dvd]
  have hpN : (p : ℤ) ∣ (cyclotomic n ℤ).eval a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hdvd]
    rwa [IntPoly.eval_eq_toPoly, Cyclotomic.toPoly_Phi] at hqN
  have hpn : ¬ p ∣ n := fun h => hqn (by
    rw [hdvd, Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact h)
  have hprim := isPrimitiveRoot_of_dvd_cyclotomic p n a hpN hpn
  intro hcon
  rw [hdvd] at hcon
  push_cast at hcon
  have h1 : (a : ZMod p) ^ d = 1 := sub_eq_zero.1 hcon
  have := hprim.dvd_of_pow_eq_one d h1
  exact absurd (Nat.le_of_dvd (by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · rw [zero_dvd_iff] at hd; omega
    · exact h) this) (by omega)

end TDLean.Spectral.PrimeDivisorPhi
