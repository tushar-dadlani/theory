/-
  TDLean.Spectral.QPolyDiv

  ORACLE: spectral-theory/QPolyDiv.v

  WHAT IS PROVED. Euclidean division in `ℚ[X]`, on the coefficient lists of
  `TDLean.Spectral.QPoly`, by the Rocq algorithm `qdivmod n f g d cl` (`n` a degree bound for
  `f`, `d` the degree and `cl ≠ 0` the leading coefficient of `g`). All seven Rocq results:
  the degree-bound helpers (`qdegle_nil`, `_mono`, `_add`, `_scale`, `qcoeff_monom_hi`,
  `qdegle_monom`) and `qdivmod_spec`: `f = q·g + r` pointwise, `deg r < d`, `deg q ≤ n - d`.

  MATHLIB IDENTIFICATION (with `QPoly.toPoly : List ℚ → ℚ[X]`). `qdivmod_eq_divmod`: under
  the hypotheses of `qdivmod_spec`, the algorithm computes mathlib's Euclidean-domain
  quotient and remainder, `toPoly q = toPoly f / toPoly g`, `toPoly r = toPoly f % toPoly g`
  (uniqueness via `Polynomial.mod_eq_of_dvd_sub`, `Polynomial.mod_eq_self_iff`,
  `EuclideanDomain.div_add_mod`).

  FINDINGS. All seven true as stated; none vacuous. Lean: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.QPoly
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.CharZero.Infinite

namespace TDLean.Spectral.QPolyDiv

open scoped Polynomial
open TDLean.Spectral.QPoly

/-- ORACLE: spectral-theory/QPolyDiv.v : qdegle_nil. -/
theorem qdegle_nil (n : ℕ) : qdegle [] n := fun _ _ => qcoeff_nil _

/-- ORACLE: spectral-theory/QPolyDiv.v : qdegle_mono. -/
theorem qdegle_mono (p : qpoly) (a b : ℕ) (h : qdegle p a) (hab : a ≤ b) : qdegle p b :=
  fun i hi => h i (by omega)

/-- ORACLE: spectral-theory/QPolyDiv.v : qdegle_add. -/
theorem qdegle_add (p q : qpoly) (n : ℕ) (hp : qdegle p n) (hq : qdegle q n) :
    qdegle (qadd p q) n := fun i hi => by rw [qcoeff_add, hp i hi, hq i hi, add_zero]

/-- ORACLE: spectral-theory/QPolyDiv.v : qdegle_scale. -/
theorem qdegle_scale (c : ℚ) (p : qpoly) (n : ℕ) (hp : qdegle p n) :
    qdegle (qscale c p) n := fun i hi => by rw [qcoeff_scale, hp i hi, mul_zero]

/-- ORACLE: spectral-theory/QPolyDiv.v : qcoeff_monom_hi. -/
theorem qcoeff_monom_hi (k i : ℕ) (h : k < i) : qcoeff (qmonom k) i = 0 := by
  induction k generalizing i with
  | zero =>
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp [qmonom]
  | succ k ih =>
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [qmonom, qcoeff_cons_succ]; exact ih i (by omega)

/-- ORACLE: spectral-theory/QPolyDiv.v : qdegle_monom. -/
theorem qdegle_monom (k : ℕ) : qdegle (qmonom k) k := fun i hi => qcoeff_monom_hi k i hi

/-- Rocq `qdivmod`: long division, cancelling the coefficient at `n` at each step. -/
def qdivmod : ℕ → qpoly → qpoly → ℕ → ℚ → qpoly × qpoly
  | 0, f, _, _, _ => ([], f)
  | m + 1, f, g, d, cl =>
    if d ≤ m + 1 then
      let c := qcoeff f (m + 1) * cl⁻¹
      let f' := qsub f (qscale c (qshiftk (m + 1 - d) g))
      let qr := qdivmod m f' g d cl
      (qadd qr.1 (qscale c (qmonom (m + 1 - d))), qr.2)
    else ([], f)

/-- ORACLE: spectral-theory/QPolyDiv.v : qdivmod_spec. -/
theorem qdivmod_spec (g : qpoly) (d : ℕ) (cl : ℚ) (hd : 1 ≤ d) (hcl : cl ≠ 0)
    (hlead : qcoeff g d = cl) (hdeg : qdegle g d) (n : ℕ) (f : qpoly) (hf : qdegle f n) :
    (∀ x, qeval f x = qeval (qdivmod n f g d cl).1 x * qeval g x
        + qeval (qdivmod n f g d cl).2 x) ∧
      qdegle (qdivmod n f g d cl).2 (d - 1) ∧ qdegle (qdivmod n f g d cl).1 (n - d) := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun x => by simp [qdivmod, qeval], fun i hi => hf i (by omega), qdegle_nil _⟩
  | succ n ih =>
    by_cases hdn : d ≤ n + 1
    · set c := qcoeff f (n + 1) * cl⁻¹ with hc
      set f' := qsub f (qscale c (qshiftk (n + 1 - d) g)) with hf'def
      have hccl : c * cl = qcoeff f (n + 1) := by rw [hc, mul_assoc, inv_mul_cancel₀ hcl, mul_one]
      have hf' : qdegle f' n := by
        intro i hi
        rw [hf'def, qcoeff_sub, qcoeff_scale, qcoeff_shiftk]
        rw [if_neg (by omega)]
        by_cases hie : i = n + 1
        · subst hie
          rw [show n + 1 - (n + 1 - d) = d by omega, hlead, hccl, sub_self]
        · rw [hf i (by omega), hdeg _ (by omega), mul_zero, sub_zero]
      obtain ⟨hev, hr, hq⟩ := ih f' hf'
      simp only [qdivmod, if_pos hdn]
      refine ⟨fun x => ?_, hr, ?_⟩
      · rw [qeval_add, qeval_scale, qeval_monom]
        have hfx : qeval f x = qeval f' x + c * (x ^ (n + 1 - d) * qeval g x) := by
          rw [hf'def, qeval_sub, qeval_scale, qeval_shiftk]; ring
        rw [hfx, hev x]; ring
      · apply qdegle_add
        · exact qdegle_mono _ _ _ hq (by omega)
        · exact qdegle_scale _ _ _ (qdegle_mono _ _ _ (qdegle_monom _) (by omega))
    · simp only [qdivmod, if_neg hdn]
      refine ⟨fun x => by simp [qeval], fun i hi => hf i (by omega), qdegle_nil _⟩

/-- The algorithm computes mathlib's quotient and remainder in the Euclidean domain `ℚ[X]`. -/
theorem qdivmod_eq_divmod (g : qpoly) (d : ℕ) (cl : ℚ) (hd : 1 ≤ d) (hcl : cl ≠ 0)
    (hlead : qcoeff g d = cl) (hdeg : qdegle g d) (n : ℕ) (f : qpoly) (hf : qdegle f n) :
    toPoly (qdivmod n f g d cl).1 = toPoly f / toPoly g ∧
      toPoly (qdivmod n f g d cl).2 = toPoly f % toPoly g := by
  obtain ⟨hev, hr, -⟩ := qdivmod_spec g d cl hd hcl hlead hdeg n f hf
  set q := toPoly (qdivmod n f g d cl).1
  set r := toPoly (qdivmod n f g d cl).2
  have hfe : toPoly f = q * toPoly g + r := by
    apply Polynomial.funext; intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, q, r, ← qeval_eq_eval]; exact hev x
  have hgd : (toPoly g).natDegree = d := by
    apply le_antisymm ((qdegle_iff g d).1 hdeg)
    apply Polynomial.le_natDegree_of_ne_zero; rw [← qcoeff_eq_coeff, hlead]; exact hcl
  have hg0 : toPoly g ≠ 0 := by
    intro h; rw [h] at hgd; simp at hgd; omega
  have hrdeg : r.degree < (toPoly g).degree := by
    have : r.natDegree ≤ d - 1 := (qdegle_iff _ _).1 hr
    rw [Polynomial.degree_eq_natDegree hg0]
    exact lt_of_le_of_lt (Polynomial.degree_le_natDegree)
      (by exact_mod_cast (show r.natDegree < (toPoly g).natDegree by omega))
  have hmod : toPoly f % toPoly g = r := by
    rw [Polynomial.mod_eq_of_dvd_sub (p₂ := r) ⟨q, by rw [hfe]; ring⟩,
      (Polynomial.mod_eq_self_iff hg0).2 hrdeg]
  refine ⟨?_, hmod.symm⟩
  have h1 := EuclideanDomain.div_add_mod (toPoly f) (toPoly g)
  rw [hmod] at h1
  have : toPoly g * (toPoly f / toPoly g) = toPoly g * q := by
    rw [mul_comm (toPoly g) q]; exact add_right_cancel (h1.trans hfe)
  exact (mul_left_cancel₀ hg0 this).symm

end TDLean.Spectral.QPolyDiv
