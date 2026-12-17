/-
  TDLean.Constructive.CxThreeBits -- **W409: the arithmetic of the three-circles chain**.

  With `λ + ε ≤ 2^β`, `ε ≤ 1`, track gaps `d_i` (`α_i + 1 ≤ 2^{β−d_i}`) and choose `n₀(i) = ⌊d_i/5⌋ + 1`:
  * `Cx.phi_step`: one step gives `2Φ(α) + 1 ≤ 2^{β−d′}`, `d′ = ⌊3d/5⌋ − 8` (and `Φ(α) ≤ 2^{β−d′}`);
  * `Cx.gap_rec`: `5^i d_i ≥ 3^i d₀ − 115·5^i` — the gap shrinks only geometrically, so after `J` steps
    `α_J ≪ λ^{1−(3/5)^J}`: a fixed power saving in `λ ≈ log T`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThreeZeta
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The gap recursion `d′ = ⌊3d/5⌋ − 8`. -/
def gapN (d : Nat) : Nat := 3 * d / 5 - 8

/-- The gaps `d_i`. -/
def gaps (D : Nat) : Nat → Nat
  | 0 => D
  | i + 1 => gapN (gaps D i)

theorem gap_step (d : Nat) : 3 * d ≤ 5 * gapN d + 44 := by unfold gapN; omega

/-- **`5^i d_i + 115·5^i ≥ 3^i d₀`.** -/
theorem gap_rec (D : Nat) : ∀ i, 3 ^ i * D ≤ 5 ^ i * gaps D i + 115 * 5 ^ i
  | 0 => by show 3 ^ 0 * D ≤ 5 ^ 0 * D + 115 * 5 ^ 0; rw [Nat.pow_zero, Nat.pow_zero]; omega
  | i + 1 => by
    have ih := gap_rec D i
    have hs := gap_step (gaps D i)
    show 3 ^ (i + 1) * D ≤ 5 ^ (i + 1) * gapN (gaps D i) + 115 * 5 ^ (i + 1)
    have h5 : 5 ^ (i + 1) = 5 ^ i * 5 := Nat.pow_succ 5 i
    have h3 : 3 ^ (i + 1) = 3 ^ i * 3 := Nat.pow_succ 3 i
    rw [h5, h3]
    have a1 : 3 * (3 ^ i * D) ≤ 3 * (5 ^ i * gaps D i + 115 * 5 ^ i) := Nat.mul_le_mul_left 3 ih
    have a2 : 5 ^ i * (3 * gaps D i) ≤ 5 ^ i * (5 * gapN (gaps D i) + 44) := Nat.mul_le_mul_left _ hs
    have e1 : 3 ^ i * 3 * D = 3 * (3 ^ i * D) := by iring
    have e2 : 3 * (5 ^ i * gaps D i + 115 * 5 ^ i) = 5 ^ i * (3 * gaps D i) + 345 * 5 ^ i := by iring
    have e3 : 5 ^ i * (5 * gapN (gaps D i) + 44) = 5 ^ i * 5 * gapN (gaps D i) + 44 * 5 ^ i := by iring
    have e4 : 115 * (5 ^ i * 5) = 575 * 5 ^ i := by iring
    rw [e1, e4]; rw [e2] at a1; rw [e3] at a2
    omega

/-! ### One step in powers of two -/

theorem pw_two_add (a b : Nat) : R.Eqv (R.ofQ (mq (2 ^ (a + b)))) (R.ofQ (mq (2 ^ a)) * R.ofQ (mq (2 ^ b))) :=
  RE.eqv [] (e1 := .const (mq (2 ^ (a + b)))) (e2 := .mul (.const (mq (2 ^ a))) (.const (mq (2 ^ b)))) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; rw [Nat.pow_add]; push_cast; iring

theorem pw4_eq : ∀ n, R.Eqv (R.pw (R.ofQ 4) n) (R.ofQ (mq (2 ^ (2 * n))))
  | 0 => RE.eqv [] (e1 := .const 1) (e2 := .const (mq (2 ^ (2 * 0)))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide
  | n + 1 => R.eqv_trans (R.mul_respects (pw4_eq n) (R.eqv_refl _)) (RE.eqv []
      (e1 := .mul (.const (mq (2 ^ (2 * n)))) (.const 4)) (e2 := .const (mq (2 ^ (2 * (n + 1))))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (4 : Q).num = 4 from rfl,
          show (4 : Q).den = 1 from rfl]; rw [show 2 * (n + 1) = 2 * n + 2 by iring, Nat.pow_add]; push_cast; iring)

/-- `8^{−n}·2^{3n} = 1`. -/
theorem pw8_mul : ∀ n, R.Eqv (R.pw (R.ofQ (invSucc 7)) n * R.ofQ (mq (2 ^ (3 * n)))) (R.ofQ 1)
  | 0 => RE.eqv [] (e1 := .mul (.const 1) (.const (mq (2 ^ (3 * 0))))) (e2 := .const 1) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide
  | n + 1 => by
    have ih := pw8_mul n
    refine R.eqv_trans ?_ ih
    show R.Eqv (R.pw (R.ofQ (invSucc 7)) n * R.ofQ (invSucc 7) * R.ofQ (mq (2 ^ (3 * (n + 1))))) _
    refine R.eqv_trans (RE.eqv [R.pw (R.ofQ (invSucc 7)) n] (e1 := .mul (.mul (.var 0) (.const (invSucc 7)))
      (.const (mq (2 ^ (3 * (n + 1)))))) (e2 := .mul (.var 0) (.const (mq (2 ^ (3 * n))))) fun v => by
        simp only [RE.ev]; generalize v 0 = y
        unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]
        rw [show 3 * (n + 1) = 3 * n + 3 by iring, Nat.pow_add]; push_cast; iring) (R.eqv_refl _)

/-- `2^β·8^{−n} = 2^{β−3n}` for `3n ≤ β`. -/
theorem pw8_shift {β n : Nat} (h : 3 * n ≤ β) :
    R.Eqv (R.ofQ (mq (2 ^ β)) * R.pw (R.ofQ (invSucc 7)) n) (R.ofQ (mq (2 ^ (β - 3 * n)))) := by
  have e : 2 ^ β = 2 ^ (β - 3 * n) * 2 ^ (3 * n) := by rw [← Nat.pow_add]; congr 1; omega
  have h8 := pw8_mul n
  refine R.eqv_trans (R.mul_respects (R.eqv_trans (R.ofQ_eqv (show Q.Eqv (mq (2 ^ β)) (mq (2 ^ (β - 3 * n)) * mq (2 ^ (3 * n)))
    by unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; rw [e]; push_cast; iring)) (RE.eqv []
      (e1 := .const (mq (2 ^ (β - 3 * n)) * mq (2 ^ (3 * n)))) (e2 := .mul (.const (mq (2 ^ (β - 3 * n))))
        (.const (mq (2 ^ (3 * n))))) fun _ => Q.eqv_refl _)) (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [R.ofQ (mq (2 ^ (β - 3 * n))), R.ofQ (mq (2 ^ (3 * n))), R.pw (R.ofQ (invSucc 7)) n]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 2) (.var 1))) fun v => by qr2) ?_
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) h8) (RE.eqv [R.ofQ (mq (2 ^ (β - 3 * n)))]
    (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2)

/-- The Nat core of one step: `2·2^{e₁} + 2·2^{e₂} + 3 ≤ 2^{β − d′}`. -/
theorem nat_step3 {β d : Nat} (hdβ : d ≤ β) (hd : 14 ≤ d) (h3 : 3 * (d / 5 + 1) ≤ β) :
    2 * 2 ^ (β - d + 2 + 2 * (d / 5 + 1)) + 2 * 2 ^ (β + 3 - 3 * (d / 5 + 1)) + 3 ≤ 2 ^ (β - gapN d) := by
  have e1 : β - d + 2 + 2 * (d / 5 + 1) + 1 + 2 ≤ β - gapN d - 1 := by unfold gapN; omega
  have e2 : β + 3 - 3 * (d / 5 + 1) + 1 + 2 ≤ β - gapN d - 1 := by unfold gapN; omega
  have hb : 2 ≤ β - gapN d - 1 := by unfold gapN; omega
  have p1 := Nat.pow_le_pow_right (show 0 < 2 by decide) e1
  have p2 := Nat.pow_le_pow_right (show 0 < 2 by decide) e2
  have p3 := Nat.pow_le_pow_right (show 0 < 2 by decide) hb
  have q : 2 ^ (β - gapN d) = 2 * 2 ^ (β - gapN d - 1) := by
    rw [← Nat.pow_succ']; congr 1; unfold gapN; omega
  rw [Nat.pow_add, Nat.pow_add] at p1 p2
  rw [q]; simp at p1 p2 p3; omega

/-- **One step**: `α + ε ≤ 2^{β−d}`, `λ + ε ≤ 2^β`, `n₀ = ⌊d/5⌋ + 1` give `2Φ(α) + ε ≤ 2^{β − d′}`. -/
theorem phi_step {ε : Q} (hε0 : Q.Le 0 ε) (hε1 : Q.Le ε 1) {lam α : R} (hl0 : R.Le (R.ofQ 0) lam)
    (hα0 : R.Le (R.ofQ 0) α) {β d : Nat} (hlam : R.Le (lam + R.ofQ ε) (R.ofQ (mq (2 ^ β))))
    (hα : R.Le (α + R.ofQ ε) (R.ofQ (mq (2 ^ (β - d))))) (hdβ : d ≤ β) (hd : 14 ≤ d) (h3 : 3 * (d / 5 + 1) ≤ β) :
    R.Le (R.ofQ 2 * phiZ ε lam (d / 5 + 1) α + R.ofQ ε) (R.ofQ (mq (2 ^ (β - gapN d)))) := by
  have hε := R.ofQ_le hε0
  have hp4 : R.Le (R.ofQ 0) (R.pw (R.ofQ 4) (d / 5 + 1)) := R.pw_nonneg (R.ofQ_le (by decide)) _
  have hp8 : R.Le (R.ofQ 0) (R.pw (R.ofQ (invSucc 7)) (d / 5 + 1)) := R.pw_nonneg (R.ofQ_le (invSucc_nonneg 7)) _
  have t1 : R.Le (R.ofQ (mq 4) * (α + R.ofQ ε) * R.pw (R.ofQ 4) (d / 5 + 1))
      (R.ofQ (mq (2 ^ (β - d + 2 + 2 * (d / 5 + 1))))) := by
    refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hα) hp4) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))
      (R.le_of_eqv (pw4_eq _))) (R.le_of_eqv ?_)
    refine RE.eqv [] (e1 := .mul (.mul (.const (mq 4)) (.const (mq (2 ^ (β - d))))) (.const (mq (2 ^ (2 * (d / 5 + 1))))))
      (e2 := .const (mq (2 ^ (β - d + 2 + 2 * (d / 5 + 1))))) fun _ => ?_
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]
    rw [Nat.pow_add, Nat.pow_add]; push_cast; iring
  have t2 : R.Le (R.ofQ 2 * (R.ofQ (mq 4) * (lam + R.ofQ ε) * R.pw (R.ofQ (invSucc 7)) (d / 5 + 1)))
      (R.ofQ (mq (2 ^ (β + 3 - 3 * (d / 5 + 1))))) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) (R.mul_le_mul_nonneg (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) hlam) hp8)) ?_
    have sh := pw8_shift h3
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (2 ^ β)), R.pw (R.ofQ (invSucc 7)) (d / 5 + 1)]
      (e1 := .mul (.const 2) (.mul (.mul (.const (mq 4)) (.var 0)) (.var 1)))
      (e2 := .mul (.const (mq 8)) (.mul (.var 0) (.var 1))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; push_cast; iring)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv sh)) (R.le_of_eqv ?_)
    refine RE.eqv [] (e1 := .mul (.const (mq 8)) (.const (mq (2 ^ (β - 3 * (d / 5 + 1))))))
      (e2 := .const (mq (2 ^ (β + 3 - 3 * (d / 5 + 1))))) fun _ => ?_
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]
    rw [show β + 3 - 3 * (d / 5 + 1) = (β - 3 * (d / 5 + 1)) + 3 by omega, Nat.pow_add]; push_cast; iring
  -- `2Φ + ε ≤ 2·2^{e₁} + 2·2^{e₂} + 3 ≤ 2^{β − d′}`
  have hN := nat_step3 hdβ hd h3
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (by decide)) (R.add_le_add (R.add_le_add t1 t2)
    (R.ofQ_le hε1))) (R.ofQ_le hε1)) (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hN))))
  refine RE.eqv [] (e1 := .add (.mul (.const 2) (.add (.add (.const (mq (2 ^ (β - d + 2 + 2 * (d / 5 + 1)))))
      (.const (mq (2 ^ (β + 3 - 3 * (d / 5 + 1)))))) (.const 1))) (.const 1))
    (e2 := .const (mq (2 * 2 ^ (β - d + 2 + 2 * (d / 5 + 1)) + 2 * 2 ^ (β + 3 - 3 * (d / 5 + 1)) + 3))) fun _ => ?_
  simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

end Cx

end TDLean.Constructive
