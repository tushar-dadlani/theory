import TDLean.Audit.BridgeBSDp5Cover

/-!
# `E_p`: heights of sums, doubles and 2-torsion translates of points (classical)

The integer height bounds of `Millennium/BSDp5Desc3` read on points (`H R = max(|a|, d²)` of the
chosen reduced triple):

* `add_H`: `H(R + S) ≤ K_S · H(R)²` (`x(R) ≠ x(S)`);
* `dbl_H`: `H(R)⁴ ≤ 4 H(2R)` and `p ∤ a(2R)` when `p ∤ a(R)` and `y(R) ≠ 0`;
* `good_translate`: every point with `y ≠ 0` has a 2-torsion translate with `p ∤ a`.

Classical.
-/

namespace TDLean.Audit.BridgeBSDp5

open WeierstrassCurve WeierstrassCurve.Affine
open TDLean.Millennium.BSD.CF800 (Tr800 Eqv800 XE800 ht800 eG800)
open TDLean.Millennium.BSD.CFp5
open TDLean.Audit.BridgeBSDpRank (Ep)
open TDLean.Factor.EuclidLoop (IsPrime)

variable {p : ℕ}

/-- The constant of `ht_xSP` for the triple of `S`. -/
noncomputable def Kc (p : ℕ) (S : Pt p) : ℕ :=
  ((tr S).a.natAbs + p ^ 2 * (tr S).d.natAbs ^ 2) * ((tr S).d.natAbs ^ 2 + (tr S).a.natAbs) +
    2 * p * (tr S).b.natAbs * (tr S).d.natAbs + ((tr S).d.natAbs ^ 2 + (tr S).a.natAbs) ^ 2

theorem some_x_eq {x y x' y' : ℚ} {h : (Ep p).toAffine.Nonsingular x y}
    {h' : (Ep p).toAffine.Nonsingular x' y'} (e : Point.some x y h = Point.some x' y' h') :
    x = x' ∧ y = y' := by
  simpa only [Point.some.injEq] using e

/-- **`H(R + S) ≤ K_S H(R)²`.** -/
theorem add_H (hp1 : 1 ≤ p) {x y x₂ y₂ x₃ y₃ : ℚ} (h : (Ep p).toAffine.Nonsingular x y)
    (h₂ : (Ep p).toAffine.Nonsingular x₂ y₂) (h₃ : (Ep p).toAffine.Nonsingular x₃ y₃)
    (hx : x ≠ x₂) (e : Point.some x y h + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ h₃) :
    H (Point.some x₃ y₃ h₃) ≤ Kc p (Point.some x₂ y₂ h₂) * H (Point.some x y h) ^ 2 := by
  obtain ⟨y₃', h₃', e'⟩ := add_x h h₂ hx
  have hx3 := (some_x_eq (e.symm.trans e')).1
  obtain ⟨ht, hT⟩ := tr_spec h
  obtain ⟨hs, hS⟩ := tr_spec h₂
  obtain ⟨ht2, hT2⟩ := tr_spec h₃
  obtain ⟨hX, hE⟩ := add_trip (p := p) hT hS ht.1.2 hs.1.2 hx hx3 hT2.1 ht2.1.2
  exact ht_xSP hp1 ht.1 ht2 hX hE (by unfold Kc; omega) (by unfold Kc; omega)

/-- **`H(R)⁴ ≤ 4 H(2R)`** and `p ∤ a(2R)`, when `p ∤ a(R)` and `y(R) ≠ 0`. -/
theorem dbl_H (hp : IsPrime p) (hodd : p % 2 = 1) {x y x₃ y₃ : ℚ}
    (h : (Ep p).toAffine.Nonsingular x y) (hy : y ≠ 0) (hpa : ¬ (p : ℤ) ∣ (tr (Point.some x y h)).a)
    (h₃ : (Ep p).toAffine.Nonsingular x₃ y₃)
    (e : Point.some x y h + Point.some x y h = Point.some x₃ y₃ h₃) :
    H (Point.some x y h) ^ 4 ≤ 4 * H (Point.some x₃ y₃ h₃) ∧
      ¬ (p : ℤ) ∣ (tr (Point.some x₃ y₃ h₃)).a := by
  obtain ⟨y₃', h₃', e'⟩ := dbl_x h hy
  have hx3 := (some_x_eq (e.symm.trans e')).1
  obtain ⟨ht, hT⟩ := tr_spec h
  obtain ⟨ht2, hT2⟩ := tr_spec h₃
  have hX := dbl_trip (p := p) hT ht.1.2 hy hx3 hT2.1 ht2.1.2
  have hb : (tr (Point.some x y h)).b ≠ 0 := by
    intro h0; apply hy; rw [hT.2, h0]; simp
  exact dbl_lowP hp hodd ht hb hpa ht2 hX

/-- `p ∤ a(R)` forces `y(R) ≠ 0`. -/
theorem y_ne_of_pa (hp : 0 < p) {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y)
    (hpa : ¬ (p : ℤ) ∣ (tr (Point.some x y h)).a) : y ≠ 0 := by
  intro hy0
  apply hpa
  obtain ⟨ht, hT⟩ := tr_spec h
  set t := tr (Point.some x y h)
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast ht.1.2
  have e := eqn_of_ns h
  have hxd : (t.a : ℚ) = x * (t.d : ℚ) ^ 2 := by rw [hT.1]; field_simp
  rw [hy0] at e
  have : x * (x - p) * (x + p) = 0 := by linear_combination -e
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h1 | h1
    · refine ⟨0, ?_⟩
      have : (t.a : ℚ) = 0 := by rw [hxd, h1]; ring
      rw [mul_zero]; exact_mod_cast this
    · refine ⟨t.d ^ 2, ?_⟩
      have : (t.a : ℚ) = p * (t.d : ℚ) ^ 2 := by rw [hxd]; linear_combination (t.d : ℚ) ^ 2 * h1
      exact_mod_cast this
  · refine ⟨-t.d ^ 2, ?_⟩
    have : (t.a : ℚ) = p * (-(t.d : ℚ) ^ 2) := by rw [hxd]; linear_combination (t.d : ℚ) ^ 2 * h1
    exact_mod_cast this

theorem T_some (hp : 0 < p) (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ∃ e : ℚ, ∃ he : (Ep p).toAffine.Nonsingular e 0, T hp k = Point.some e 0 he ∧
      OnT (tPP p k) e 0 := by
  rcases hk with rfl | rfl | rfl
  · exact ⟨0, _, rfl, by simp [OnT, tPP]⟩
  · exact ⟨p, _, rfl, by simp [OnT, tPP]⟩
  · exact ⟨-p, _, rfl, by simp [OnT, tPP]⟩

/-- **A 2-torsion translate with `p ∤ a`.** -/
theorem good_translate (hp : IsPrime p) (hodd : p % 2 = 1) {x y : ℚ}
    (h : (Ep p).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ j, j < 4 ∧ ∃ x' y' h', Point.some x y h + T (p := p) (by have := hp.1; omega) j =
      Point.some x' y' h' ∧ ¬ (p : ℤ) ∣ (tr (Point.some x' y' h')).a := by
  have hp0 : 0 < p := by have := hp.1; omega
  obtain ⟨ht, hT⟩ := tr_spec h
  by_cases hpa : (p : ℤ) ∣ (tr (Point.some x y h)).a
  · obtain ⟨k, hk, hall⟩ := tstarP hp hodd ht (by intro h0; apply hy; rw [hT.2, h0]; simp) hpa
    obtain ⟨e, he, eT, hoe⟩ := T_some hp0 k hk
    have hxe : x ≠ e := by
      rintro rfl
      apply hy
      have e1 := eqn_of_ns h
      have e2 := eqn_of_ns he
      have : y ^ 2 = 0 := by rw [e1]; linear_combination -e2
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    obtain ⟨y₃, h₃, e₃⟩ := add_x h he hxe
    refine ⟨k, by omega, _, y₃, h₃, by rw [eT, e₃], ?_⟩
    obtain ⟨ht2, hT2⟩ := tr_spec h₃
    obtain ⟨hX, -⟩ := add_trip (p := p) hT hoe ht.1.2 (by rcases hk with rfl | rfl | rfl <;> simp [tPP])
      hxe rfl hT2.1 ht2.1.2
    exact hall _ ht2 hX
  · exact ⟨0, by omega, x, y, h, by simp [T], hpa⟩

end TDLean.Audit.BridgeBSDp5
