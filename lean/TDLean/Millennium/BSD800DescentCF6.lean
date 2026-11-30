import TDLean.Millennium.BSD800DescentCF5

/-!
# `y² = x³ − 25x`: every rational point descends to the small points, choice-free

**`desc800`**: every reduced integer triple `R = (a, b, d)` (a rational point `(a/d², b/d³)` of
`E : y² = x³ − 25x` in lowest terms) carries a finite descent certificate `Desc800 R`: it is
2-torsion, or one of the four small points `x ∈ {−4, 25/4, 45, −5/9}`, or, after a 2-torsion
translate `R₀ ≅ R + Tₖ` given by the explicit formula `trT800 k`, either `x(R₀) = x(S₁)`, or
`R₀ + S₁` is 2-torsion, or `R₀` (resp. `R₀ + S₁`, by `addS1_800`) is twice (`dbl800`) a reduced
point `R''` of smaller height which itself has a certificate. This is the integer content of
`E(ℚ) = ℤP ⊕ E[2]` (rank `1`); the group law enters only through the explicit formulas.

**`algebraic800`** bundles it with the height chain of `P = (−4, 6)`: `P` is reduced with `5 ∤ a`,
and doubling such a point keeps `5 ∤ a`, `y ≠ 0` and raises the height, so `P` has infinite order.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CF800

/-- **A descent certificate for a rational point of `y² = x³ − 25x`.** -/
inductive Desc800 : Tr800 → Prop
  | tors {t : Tr800} : t.b = 0 → Desc800 t
  | small {t : Tr800} : ht800 t ≤ 157 →
      ((t.a = -4 ∧ t.d = 1) ∨ (t.a = 25 ∧ t.d = 2) ∨ (t.a = 45 ∧ t.d = 1) ∨
        (t.a = -5 ∧ t.d = 3)) → Desc800 t
  | onS1 {t R0 : Tr800} {k : ℕ} : k < 4 → Red800 R0 → Eqv800 R0 (trT800 k t) →
      eG800 25 2 R0 = 0 → Desc800 t
  | torsS1 {t R0 : Tr800} {k : ℕ} : k < 4 → Red800 R0 → Eqv800 R0 (trT800 k t) →
      eG800 25 2 R0 ≠ 0 → (addS1_800 R0).b = 0 → Desc800 t
  | half {t R0 R'' : Tr800} {k : ℕ} : k < 4 → Red800 R0 → Eqv800 R0 (trT800 k t) →
      Red800 R'' → ht800 R'' < ht800 t → HalfOf800 R0 R'' → Desc800 R'' → Desc800 t
  | halfS1 {t R0 R'' : Tr800} {k : ℕ} : k < 4 → Red800 R0 → Eqv800 R0 (trT800 k t) →
      eG800 25 2 R0 ≠ 0 → Red800 R'' → ht800 R'' < ht800 t →
      HalfOf800 (addS1_800 R0) R'' → Desc800 R'' → Desc800 t

/-- **Every reduced point of `y² = x³ − 25x` descends to the small points.** -/
theorem desc800 : ∀ t : Tr800, Red800 t → Desc800 t := by
  have key : ∀ n : ℕ, ∀ t : Tr800, Red800 t → ht800 t = n → Desc800 t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t h hn
      by_cases hb : t.b = 0
      · exact Desc800.tors hb
      rcases Nat.lt_or_ge (ht800 t) 158 with hs | hs
      · exact Desc800.small (by omega) (small800 h (by omega) hb)
      obtain ⟨k, hk, R0, h0, -, e0, hc⟩ := step800 h hb hs
      rcases hc with ⟨R'', h'', -, hlt, hh⟩ | hE | ⟨hE, hbQ⟩ | ⟨hE, R'', h'', -, hlt, hh⟩
      · exact Desc800.half hk h0 e0 h'' hlt hh (ih _ (hn ▸ hlt) R'' h'' rfl)
      · exact Desc800.onS1 hk h0 e0 hE
      · exact Desc800.torsS1 hk h0 e0 hE hbQ
      · exact Desc800.halfS1 hk h0 e0 hE h'' hlt hh (ih _ (hn ▸ hlt) R'' h'' rfl)
  intro t h
  exact key _ t h rfl

/-- **The algebraic side of rank-1 BSD for `y² = x³ − 25x`, choice-free.** -/
theorem algebraic800 :
    (∀ t : Tr800, Red800 t → Desc800 t) ∧
    (Red800 P800 ∧ P800.b ≠ 0 ∧ ¬ (5 : ℤ) ∣ P800.a ∧ ht800 P800 = 4) ∧
    (∀ t : Tr800, Red800 t → t.b ≠ 0 → ¬ (5 : ℤ) ∣ t.a → 4 ≤ ht800 t →
      ∃ t', Red800 t' ∧ t'.b ≠ 0 ∧ ¬ (5 : ℤ) ∣ t'.a ∧ ht800 t + 1 ≤ ht800 t' ∧
        Eqv800 t' (dbl800 t)) :=
  ⟨desc800, P800_red, fun _ h hb h5 h4 => grow800 h hb h5 h4⟩

end TDLean.Millennium.BSD.CF800
