/-
  TDLean.Spectral.QPolyGcd

  ORACLE: spectral-theory/QPolyGcd.v

  WHAT IS PROVED. The extended Euclidean algorithm in `ℚ[X]` on the coefficient lists of
  `TDLean.Spectral.QPoly`: `qeuclid fuel f g = (h, u, v)` with `u·f + v·g = h`, `h ∣ f`,
  `h ∣ g` whenever `qdeg g < fuel` (`qeuclid_spec`). All nine Rocq results: divisibility
  `qdivides` (an evaluation-level cofactor) is reflexive, `[1]` divides everything, everything
  divides a polynomial evaluating to `0`, and it passes through `f = q·g + r`; evaluation of
  an all-zero list and of `qnorm p`; `qdegle_length`; `qeuclid_spec`.

  MATHLIB IDENTIFICATION (with `QPoly.toPoly : List ℚ → ℚ[X]`).
  * `qdivides_iff_dvd : qdivides p q ↔ toPoly p ∣ toPoly q` (ℚ is infinite, so agreement at
    every rational point is equality in `ℚ[X]`, `Polynomial.funext`);
  * `qeuclid_associated_gcd`: the `h` of `qeuclid` is associated to
    `EuclideanDomain.gcd (toPoly f) (toPoly g)` (it is a common divisor, and the gcd divides
    the Bézout combination `u·f + v·g = h`), so it equals mathlib's `gcd` up to a nonzero
    rational factor. Each division step is `QPolyDiv.qdivmod_eq_divmod`, i.e. mathlib's `/`,
    `%` in `ℚ[X]`.
  * `qeuclid_isUnit_of_isCoprime`: for coprime `f, g` the `h` is a nonzero constant — the
    Rocq header's stated use ("a Bézout identity `u·f + v·g = 1` after scaling").

  FINDINGS. All nine true as stated, none vacuous. Rocq does not prove that `h` is a *greatest*
  common divisor; that is `qeuclid_associated_gcd` here. Lean: `[propext, Classical.choice,
  Quot.sound]` (Rocq: closed).
-/
import TDLean.Spectral.QPolyDiv
import TDLean.Spectral.QPolyDeg

namespace TDLean.Spectral.QPolyGcd

open scoped Polynomial
open TDLean.Spectral.QPoly TDLean.Spectral.QPolyDiv TDLean.Spectral.QPolyDeg

/-- Rocq `qdivides`: divisibility witnessed at every rational point. -/
def qdivides (p q : qpoly) : Prop := ∃ r : qpoly, ∀ x, qeval q x = qeval p x * qeval r x

/-- ORACLE: spectral-theory/QPolyGcd.v : qdivides_refl. -/
theorem qdivides_refl (p : qpoly) : qdivides p p := ⟨[1], fun x => by simp [qeval]⟩

/-- ORACLE: spectral-theory/QPolyGcd.v : qdivides_one. -/
theorem qdivides_one (p : qpoly) : qdivides [1] p := ⟨p, fun x => by simp [qeval]⟩

/-- ORACLE: spectral-theory/QPolyGcd.v : qdivides_zero. -/
theorem qdivides_zero (p g : qpoly) (h : ∀ x, qeval g x = 0) : qdivides p g :=
  ⟨[], fun x => by simp [h, qeval]⟩

/-- ORACLE: spectral-theory/QPolyGcd.v : qdivides_lincomb. -/
theorem qdivides_lincomb (h g r q f : qpoly) (hg : qdivides h g) (hr : qdivides h r)
    (hf : ∀ x, qeval f x = qeval q x * qeval g x + qeval r x) : qdivides h f := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hr
  exact ⟨qadd (qmul q a) b, fun x => by rw [hf, ha, hb, qeval_add, qeval_mul]; ring⟩

/-- ORACLE: spectral-theory/QPolyGcd.v : qeval_all_zero. -/
theorem qeval_all_zero (p : qpoly) (h : ∀ i, qcoeff p i = 0) (x : ℚ) : qeval p x = 0 := by
  have : toPoly p = 0 := by ext i; rw [← qcoeff_eq_coeff, h]; simp
  rw [qeval_eq_eval, this, Polynomial.eval_zero]

/-- ORACLE: spectral-theory/QPolyGcd.v : qeval_qnorm. -/
theorem qeval_qnorm (p : qpoly) (x : ℚ) : qeval (qnorm p) x = qeval p x := by
  rw [qeval_eq_eval, qeval_eq_eval, toPoly_qnorm]

/-- ORACLE: spectral-theory/QPolyGcd.v : qeval_qnorm_nil. -/
theorem qeval_qnorm_nil (g : qpoly) (h : qnorm g = []) (x : ℚ) : qeval g x = 0 := by
  rw [← qeval_qnorm, h]; rfl

/-- ORACLE: spectral-theory/QPolyGcd.v : qdegle_length. -/
theorem qdegle_length (f : qpoly) : qdegle f f.length := by
  intro i hi
  simp [qcoeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : f.length ≤ i)]

/-- Rocq `qeuclid`: extended Euclid, returning `(h, u, v)` as `((h, u), v)`. -/
def qeuclid : ℕ → qpoly → qpoly → (qpoly × qpoly) × qpoly
  | 0, f, _ => ((f, [1]), [])
  | fl + 1, f, g =>
    match qnorm g with
    | [] => ((f, [1]), [])
    | [c] => (([1], []), [c⁻¹])
    | _ =>
      let qr := qdivmod f.length f g (qdeg g) (qlead g)
      let e := qeuclid fl g qr.2
      ((e.1.1, e.2), qsub e.1.2 (qmul e.2 qr.1))

/-- ORACLE: spectral-theory/QPolyGcd.v : qeuclid_spec. -/
theorem qeuclid_spec (fuel : ℕ) (f g : qpoly) (hlt : qdeg g < fuel) :
    (∀ x, qeval (qeuclid fuel f g).1.2 x * qeval f x + qeval (qeuclid fuel f g).2 x * qeval g x
        = qeval (qeuclid fuel f g).1.1 x) ∧
      qdivides (qeuclid fuel f g).1.1 f ∧ qdivides (qeuclid fuel f g).1.1 g := by
  induction fuel generalizing f g with
  | zero => omega
  | succ fl ih =>
    rcases Eg : qnorm g with _ | ⟨c, _ | ⟨a, l⟩⟩
    · simp only [qeuclid, Eg]
      refine ⟨fun x => ?_, qdivides_refl f, qdivides_zero f g (qeval_qnorm_nil g Eg)⟩
      simp [qeval]
    · simp only [qeuclid, Eg]
      have hgc : ∀ x, qeval g x = c := fun x => by rw [← qeval_qnorm, Eg]; simp [qeval]
      have hc : c ≠ 0 := by
        have := qnorm_top_nz g (by rw [Eg]; simp)
        rw [Eg] at this; simpa using this
      refine ⟨fun x => ?_, qdivides_one f, qdivides_one g⟩
      simp [qeval, hgc, hc]
    · have hgnn : qnorm g ≠ [] := by rw [Eg]; simp
      have hqd1 : 1 ≤ qdeg g := by simp [qdeg, Eg]
      have hlead : qlead g ≠ 0 := qlead_nonzero g hgnn
      obtain ⟨hfqr, hrdeg, -⟩ := qdivmod_spec g (qdeg g) (qlead g) hqd1 hlead rfl
        (qdegle_above g) f.length f (qdegle_length f)
      set q := (qdivmod f.length f g (qdeg g) (qlead g)).1
      set r := (qdivmod f.length f g (qdeg g) (qlead g)).2
      have hrfl : qdeg r < fl := by have := qdegle_qdeg r _ hrdeg; omega
      obtain ⟨hbez, hhg, hhr⟩ := ih g r hrfl
      simp only [qeuclid, Eg]
      refine ⟨fun x => ?_, qdivides_lincomb _ g r q f hhg hhr hfqr, hhg⟩
      rw [qeval_sub, qeval_mul, hfqr x, ← hbez x]; ring

/-! ## The bridge to `ℚ[X]` -/

theorem qdivides_iff_dvd (p q : qpoly) : qdivides p q ↔ toPoly p ∣ toPoly q := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨toPoly r, Polynomial.funext fun x => ?_⟩
    rw [Polynomial.eval_mul, ← qeval_eq_eval, ← qeval_eq_eval, ← qeval_eq_eval, hr]
  · rintro ⟨s, hs⟩
    obtain ⟨r, rfl⟩ := toPoly_surjective s
    exact ⟨r, fun x => by rw [qeval_eq_eval, qeval_eq_eval, qeval_eq_eval, hs,
      Polynomial.eval_mul]⟩

/-- The `h` of `qeuclid` is associated to mathlib's `EuclideanDomain.gcd` in `ℚ[X]`. -/
theorem qeuclid_associated_gcd (fuel : ℕ) (f g : qpoly) (hlt : qdeg g < fuel) :
    Associated (toPoly (qeuclid fuel f g).1.1)
      (EuclideanDomain.gcd (toPoly f) (toPoly g)) := by
  obtain ⟨hbez, hf, hg⟩ := qeuclid_spec fuel f g hlt
  rw [qdivides_iff_dvd] at hf hg
  have hb : toPoly (qeuclid fuel f g).1.2 * toPoly f + toPoly (qeuclid fuel f g).2 * toPoly g
      = toPoly (qeuclid fuel f g).1.1 := by
    apply Polynomial.funext; intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, ← qeval_eq_eval]; exact hbez x
  refine associated_of_dvd_dvd (EuclideanDomain.dvd_gcd hf hg) ?_
  rw [← hb]
  exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)

/-- For coprime `f`, `g` the `h` of `qeuclid` is a unit (a nonzero constant), so scaling gives
a Bézout identity `u·f + v·g = 1`. -/
theorem qeuclid_isUnit_of_isCoprime (fuel : ℕ) (f g : qpoly) (hlt : qdeg g < fuel)
    (hcop : IsCoprime (toPoly f) (toPoly g)) : IsUnit (toPoly (qeuclid fuel f g).1.1) := by
  obtain ⟨-, hf, hg⟩ := qeuclid_spec fuel f g hlt
  rw [qdivides_iff_dvd] at hf hg
  exact hcop.isUnit_of_dvd' hf hg

end TDLean.Spectral.QPolyGcd
