/-
  TDLean.Constructive.CxThreeIter -- **W410: iterating the three-circles step along the chain**.

  For a `Cx.TChain` whose bound is `Φ_i = phiZ ε λ (⌊d_i/5⌋ + 1)` with the gaps `d_i = gaps D i`:
  if `α₀ + ε ≤ 2^{β−D}`, `λ + ε ≤ 2^β`, `D ≤ β` and `d_J ≥ 14`, then
  * `Cx.TChain.α_bits`: `α_i + ε ≤ 2^{β−d_i}` for `i ≤ J+1`;
  * **`Cx.TChain.S_bits`**: `S_J ≤ (J+1)·2^{β−d_{J+1}}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThreeBits
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem gapN_le (d : Nat) : gapN d ≤ d := by unfold gapN; omega

theorem gaps_anti (D : Nat) : ∀ {i k : Nat}, i ≤ k → gaps D k ≤ gaps D i := by
  intro i k h
  induction k with
  | zero => rw [show i = 0 by omega]
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with h' | h'
    · exact Nat.le_trans (gapN_le _) (ih (by omega))
    · rw [show i = k + 1 by omega]

namespace TChain

variable (T : TChain)

section
variable {ε : Q} (hε0 : Q.Le 0 ε) (hε1 : Q.Le ε 1) {lam : R} (hl0 : R.Le (R.ofQ 0) lam) {β D J : Nat}
  (hΦ : ∀ i α, T.Φ i α = phiZ ε lam (gaps D i / 5 + 1) α)
  (hlam : R.Le (lam + R.ofQ ε) (R.ofQ (mq (2 ^ β)))) (hDβ : D ≤ β) (hJ : 14 ≤ gaps D J)
  {a0 : R} (h0 : R.Le (R.ofQ 0) a0) (ha0 : R.Le (a0 + R.ofQ ε) (R.ofQ (mq (2 ^ (β - D)))))

include hε0 hε1 hl0 hΦ hlam hDβ hJ h0 ha0 in
theorem α_bits : ∀ i, i ≤ J + 1 → R.Le (T.α a0 i + R.ofQ ε) (R.ofQ (mq (2 ^ (β - gaps D i))))
  | 0, _ => ha0
  | i + 1, hi => by
    have ih := α_bits i (by omega)
    have hgi : 14 ≤ gaps D i := Nat.le_trans hJ (gaps_anti D (show i ≤ J by omega))
    have hgβ : gaps D i ≤ β := Nat.le_trans (gaps_anti D (Nat.zero_le i)) hDβ
    have h3 : 3 * (gaps D i / 5 + 1) ≤ β := by omega
    have st := phi_step hε0 hε1 hl0 (T.α_nonneg h0 i) hlam ih hgβ hgi h3
    show R.Le (R.ofQ 2 * T.Φ i (T.α a0 i) + R.ofQ ε) _
    rw [hΦ]; exact st

include hε0 hε1 hl0 hΦ hlam hDβ hJ h0 ha0 in
theorem Φ_bits (i : Nat) (hi : i ≤ J) : R.Le (T.Φ i (T.α a0 i)) (R.ofQ (mq (2 ^ (β - gaps D (i + 1))))) := by
  have h := T.α_bits hε0 hε1 hl0 hΦ hlam hDβ hJ h0 ha0 (i + 1) (by omega)
  have hp := T.hΦ i _ (T.α_nonneg h0 i)
  refine R.le_trans ?_ h
  show R.Le (T.Φ i (T.α a0 i)) (R.ofQ 2 * T.Φ i (T.α a0 i) + R.ofQ ε)
  refine R.le_trans (R.le_of_eqv (RE.eqv [T.Φ i (T.α a0 i)] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.const 0)) (.const 0)) fun v => by qr2)) ?_
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) hp) (R.ofQ_le hε0)) (R.le_of_eqv ?_)
  exact RE.eqv [T.Φ i (T.α a0 i)] (e1 := .add (.add (.var 0) (.var 0)) (.const ε))
    (e2 := .add (.mul (.const 2) (.var 0)) (.const ε)) fun v => by
      simp only [RE.ev]; generalize v 0 = y
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl]; push_cast; iring

include hε0 hε1 hl0 hΦ hlam hDβ hJ h0 ha0 in
/-- **`S_J ≤ (J+1)·2^{β−d_{J+1}}`.** -/
theorem S_bits : ∀ i, i ≤ J → R.Le (T.S a0 i) (R.ofQ (mq ((i + 1) * 2 ^ (β - gaps D (J + 1)))))
  | 0, _ => R.le_trans (T.Φ_bits hε0 hε1 hl0 hΦ hlam hDβ hJ h0 ha0 0 (Nat.zero_le _))
      (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide)
          (show β - gaps D (0 + 1) ≤ β - gaps D (J + 1) by have := gaps_anti D (show 0 + 1 ≤ J + 1 by omega); omega)
        omega))))
  | i + 1, hi => by
    have ih := S_bits i (by omega)
    have hp := T.Φ_bits hε0 hε1 hl0 hΦ hlam hDβ hJ h0 ha0 (i + 1) hi
    have hmono : 2 ^ (β - gaps D (i + 1 + 1)) ≤ 2 ^ (β - gaps D (J + 1)) :=
      Nat.pow_le_pow_right (by decide) (by have := gaps_anti D (show i + 1 + 1 ≤ J + 1 by omega); omega)
    show R.Le (T.S a0 i + T.Φ (i + 1) (T.α a0 (i + 1))) _
    refine R.le_trans (R.add_le_add ih (R.le_trans hp (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hmono))))) (R.le_of_eqv ?_)
    refine RE.eqv [] (e1 := .add (.const (mq ((i + 1) * 2 ^ (β - gaps D (J + 1))))) (.const (mq (2 ^ (β - gaps D (J + 1))))))
      (e2 := .const (mq ((i + 1 + 1) * 2 ^ (β - gaps D (J + 1))))) fun _ => ?_
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring

end

end TChain

end Cx

end TDLean.Constructive
