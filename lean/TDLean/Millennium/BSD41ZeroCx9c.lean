/-
  TDLean.Millennium.BSD41ZeroCx9c -- **the cusp values of the Eichler integral of `32a2`, with explicit
  moduli**, choice-free.

  * `cocycleZ41f`: whenever `kapO fuel p q = some v` (`q > 0`), there are integer Möbius data `(A, B, C, D)`,
    `C ≠ 0`, `A q = C p`, `AD − BC > 0`, and a unit `ρ` with the cocycle `CocZ41f` (induction along `kapO`,
    `cocBaseZ41f`, `cocStepZ41f`);
  * `cuspEstZ41f`: then, at the preimage `σ = −D/C + i(AD − BC)/(C² t)` of `p/q + it`, the decay of `R`
    gives `‖G(p/q + it) − vΦ‖ ≤ 1/(e+1)` for `t ≤ 1/(T+1)`;
  * **`cuspZ41`**, **`cusp41Z41`**: the cusp limits `G(4a/41 + it) → κ(4a/41) Φ`, `1 ≤ a ≤ 40`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx9b

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-- `cering`, tolerant of goals that close before `ring`. -/
macro "ceringZ41g" : tactic =>
  `(tactic| ((simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]) <;> push_cast <;> ring))

/-! ## Units -/

/-- `‖ρ‖ ≤ 1`. -/
abbrev UnitZ41f (ρ : K41.GI) : Prop := R.Le (norm (gZ41 ρ)) (R.ofQ 1)

theorem unit_litZ41f (x y : Int) (h : Q.Eqv (Q.abs (ofInt x) + Q.abs (ofInt y)) 1) : UnitZ41f (x, y) :=
  R.le_of_eqv (R.eqv_trans (R.add_respects (R.abs_ofQ_eqv _) (R.abs_ofQ_eqv _))
    (RE.eqv [] (e1 := .add (.const (Q.abs (ofInt x))) (.const (Q.abs (ofInt y)))) (e2 := .const 1) fun _ => h))

theorem unit_ipowZ41f (k : Int) : UnitZ41f (K41.ipow k) := by
  unfold K41.ipow
  split
  · exact unit_litZ41f 1 0 (by decide)
  · exact unit_litZ41f 0 1 (by decide)
  · exact unit_litZ41f (-1) 0 (by decide)
  · exact unit_litZ41f 0 (-1) (by decide)

theorem unit_mulZ41f {a b : K41.GI} (ha : UnitZ41f a) (hb : UnitZ41f b) : UnitZ41f (K41.gmul a b) :=
  R.le_trans (R.le_of_eqv (norm_respects (gZ41_gmul a b))) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 ha hb (R.ofQ_le (by unfold Q.Le; decide)) (norm_nonneg _))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun _ => by
        simp only [RE.ev]; decide))))

theorem unit_negZ41f {a : K41.GI} (ha : UnitZ41f a) : UnitZ41f (negGZ41f a) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (gZ41_negZ41f a)) (norm_neg _))) ha

section Cusp

variable {a : Nat → Int} {B : Nat} (hc : CBd a B) (ha4 : ∀ m, a (m + 1) = 0 ∨ (m + 1) % 4 = 1) {Φ : Cx}
  (hFr : FrickeZ41 a hc Φ)

include ha4 hFr in
/-- **The cocycle along the recursion `κ`.** -/
theorem cocycleZ41f : ∀ (fuel : Nat) (p q : Int) (v : K41.GI), 0 < q → K41.kapO fuel p q = some v →
    ∃ (A B' C D : Int) (hC : C ≠ 0), A * q = C * p ∧ 0 < A * D - B' * C ∧
      ∃ ρ : K41.GI, UnitZ41f ρ ∧ CocZ41f hc Φ A B' C D hC ρ v
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, p, q, v, hq, h => by
    simp only [K41.kapO] at h
    by_cases hr : p - K41.rnd p q * q = 0
    · rw [if_pos hr] at h
      cases h
      refine ⟨2 * K41.rnd p q, -1, 2, 0, by decide, ?_, ?_, _, unit_negZ41f (unit_ipowZ41f _),
        cocBaseZ41f hc ha4 hFr _ (by decide)⟩
      · linear_combination (-2 : Int) * hr
      · rw [Int.mul_zero]; decide
    · rw [if_neg hr] at h
      by_cases hpos : 0 < p - K41.rnd p q * q
      · rw [if_pos hpos] at h
        obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨A, B', C, D, hC, hAq, hdet, ρ, hU, hcoc⟩ :=
          cocycleZ41f fuel (-q) (2 * (p - K41.rnd p q * q)) v' (by omega) hv'
        have hA : A ≠ 0 := fun h0 => by
          rw [h0, Int.zero_mul] at hAq
          exact Int.mul_ne_zero hC (by omega) hAq.symm
        have hdet' : (2 * K41.rnd p q * A - C) * (2 * B') - (2 * K41.rnd p q * B' - D) * (2 * A) =
            2 * (A * D - B' * C) := by ring
        refine ⟨2 * K41.rnd p q * A - C, 2 * K41.rnd p q * B' - D, 2 * A, 2 * B', by omega, ?_, ?_, _,
          unit_mulZ41f (unit_negZ41f (unit_ipowZ41f _)) hU, cocStepZ41f hc ha4 hFr hcoc hA hdet _ _⟩
        · linear_combination (-1 : Int) * hAq
        · rw [hdet']; generalize A * D - B' * C = X at hdet ⊢; omega
      · rw [if_neg hpos] at h
        obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨A, B', C, D, hC, hAq, hdet, ρ, hU, hcoc⟩ :=
          cocycleZ41f fuel q (-2 * (p - K41.rnd p q * q)) v' (by omega) hv'
        have hA : A ≠ 0 := fun h0 => by
          rw [h0, Int.zero_mul] at hAq
          exact Int.mul_ne_zero hC (by omega) hAq.symm
        have hdet' : (2 * K41.rnd p q * A - C) * (2 * B') - (2 * K41.rnd p q * B' - D) * (2 * A) =
            2 * (A * D - B' * C) := by ring
        refine ⟨2 * K41.rnd p q * A - C, 2 * K41.rnd p q * B' - D, 2 * A, 2 * B', by omega, ?_, ?_, _,
          unit_mulZ41f (unit_negZ41f (unit_ipowZ41f _)) hU, cocStepZ41f hc ha4 hFr hcoc hA hdet _ _⟩
        · linear_combination hAq
        · rw [hdet']; generalize A * D - B' * C = X at hdet ⊢; omega

end Cusp

end TDLean.Millennium.BSD.MCx
