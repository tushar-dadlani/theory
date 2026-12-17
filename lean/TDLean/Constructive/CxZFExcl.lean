/-
  TDLean.Constructive.CxZFExcl -- **W294d: exclusion at a point of the box, and the size of the root sum**.

  * `Cx.excl_at`: if `‖1 + (a − 1)η(a)‖ ≤ e` (`= ‖(a − 1)ζ(a)‖`) with `4e² < ℓ²`, `ℓ = 1/(2j′+6)`, then
    `Re a ≤ 1 + 1/(j′+1)`; points left of `Re = 1/2` need no model (split on a reading of `Re a`).
  * `Cx.wsum_norm_le`: `‖Σ 1/(x − z)‖ ≤ (#roots)·2m` when every `m²|x − z|² ≥ 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFZone
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **Exclusion from the value of `G`**, for a point in the strip. -/
theorem excl_G {j S j' : Nat} {a : Cx} (hs : ZStrip j a) (hS : R.Le (norm a) (R.ofQ (mq S)))
    (hak : R.Le (R.ofQ (invSucc 0)) (norm (a + -ofR (R.ofQ 1)))) {e : Q}
    (hG : R.Le (norm (ofR (R.ofQ 1) + (a + -ofR (R.ofQ 1)) * eta j S a hs hS)) (R.ofQ e)) (he : Q.Le 0 e)
    (hc : Q.Lt (mq 4 * (e * e)) (invSucc (2 * (j' + 2) + 2 - 1) * invSucc (2 * (j' + 2) + 2 - 1))) :
    R.Le a.re (R.ofQ 1 + R.ofQ (invSucc j')) := by
  refine root_excl (Z := zetaC j S a hs hS ⟨0, hak⟩) hak (fun h => eqv_symm (zeta_eqv_zetaC h hs hS ⟨0, hak⟩)) ?_ he hc
  exact R.le_of_eqv_of_le (norm_respects (eqv_trans (ge_alg _ _ _) (add_respects (mul_inv _ ⟨0, hak⟩) (eqv_refl _)))) hG

/-- **Exclusion at a point of the box**: either `Re a ≤ 3/5`, or `a` is in the strip and the model decides. -/
theorem excl_at {j' S : Nat} {a : Cx} (hS : R.Le (norm a) (R.ofQ (mq S)))
    (hak : R.Le (R.ofQ (invSucc 0)) (norm (a + -ofR (R.ofQ 1)))) {e : Q}
    (hG : ∀ hs : ZStrip 1 a, R.Le (norm (ofR (R.ofQ 1) + (a + -ofR (R.ofQ 1)) * eta 1 S a hs hS)) (R.ofQ e))
    (he : Q.Le 0 e)
    (hc : Q.Lt (mq 4 * (e * e)) (invSucc (2 * (j' + 2) + 2 - 1) * invSucc (2 * (j' + 2) + 2 - 1))) :
    R.Le a.re (R.ofQ 1 + R.ofQ (invSucc j')) := by
  cases (inferInstance : Decidable (Q.Le (a.re.seq 100) ⟨3, 5, by decide⟩)) with
  | isTrue h =>
    have a1 := abs_seq_le a.re 100
    have t : R.Le a.re (R.ofQ (a.re.seq 100) + R.ofQ (invSucc 100)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [a.re, R.ofQ (a.re.seq 100)] (e1 := .var 0)
        (e2 := .add (.var 1) (.neg (.add (.var 1) (.neg (.var 0))))) fun v => by qrc))
        (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' (-(R.ofQ (a.re.seq 100) + -a.re)))
          (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) a1)))
    refine R.le_trans t (R.le_trans (R.add_le_add (R.ofQ_le h) (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const ⟨3, 5, by decide⟩) (.const (invSucc 100))) (e2 := .const (⟨3, 5, by decide⟩ + invSucc 100))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + invSucc j'))
        (e2 := .add (.const 1) (.const (invSucc j'))) fun _ => Q.eqv_refl _)))))
    exact Q.le_trans (by decide : Q.Le (⟨3, 5, by decide⟩ + invSucc 100) 1)
      (Q.le_trans (Q.le_of_eqv (by decide : Q.Eqv 1 (1 + 0))) (Q.add_le_add (Q.le_refl _) (invSucc_nonneg j')))
  | isFalse h =>
    have h' := Q.le_of_lt (Q.lt_of_not_le h)
    have a1 := abs_seq_le a.re 100
    have hs : ZStrip 1 a := by
      show R.Le (R.ofQ (invSucc 1)) a.re
      refine R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le (invSucc 1) (⟨3, 5, by decide⟩ + -invSucc 100))
        (Q.add_le_add h' (Q.le_refl _)))) (R.le_trans (R.le_of_eqv (RE.eqv [a.re]
          (e1 := .const (a.re.seq 100 + -invSucc 100))
          (e2 := .add (.var 0) (.add (.add (.const (a.re.seq 100)) (.neg (.var 0))) (.neg (.const (invSucc 100)))))
          fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add (R.le_trans (R.le_abs_self' _) a1)
            (R.le_refl _))) (R.le_of_eqv (RE.eqv [a.re] (e1 := .add (.var 0) (.add (.const (invSucc 100))
              (.neg (.const (invSucc 100))))) (e2 := .var 0) fun v => by qrc))))
    exact excl_G hs hS hak (hG hs) he hc

/-- `m²|d|² ≥ 1` gives `‖d‖ ≥ 1/m`. -/
theorem norm_ge_of_dsq {m : Nat} {d : Cx} (hm : 1 ≤ m) (h : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq 0 0 d)) :
    R.Le (R.ofQ (invSucc (m - 1))) (norm d) := by
  have hn := R.le_of_le_of_eqv (mm_inv h hm) (dsq_normSq _)
  refine R.le_of_sq_ge_q (by simp only [invSucc]; decide) (norm_nonneg _) (R.le_trans ?_ (R.le_trans hn (normSq_le_norm_sq _)))
  refine R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc (m - 1))) (.const (invSucc (m - 1))))
    (e2 := .const (invSucc (m * m - 1))) fun v => ?_)
  have h1 : m - 1 + 1 = m := by omega
  have h2 : m * m - 1 + 1 = m * m := by have : 1 ≤ m * m := Nat.mul_pos (by omega) (by omega); omega
  simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; rw [h1, h2]; push_cast; iring

theorem qinv_invSucc (k : Nat) : Q.Eqv (Q.inv (invSucc k) (by simp only [invSucc]; decide)) (mq (k + 1)) := by
  unfold Q.Eqv Q.inv invSucc mq ofInt; simp

/-- **`‖Σ 1/(x − z)‖ ≤ (#roots)·2m`.** -/
theorem wsum_norm_le {m : Nat} (hm : 1 ≤ m) {x : Cx} : ∀ (zs : List Cx),
    (∀ z, z ∈ zs → R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq 0 0 (x + -z))) →
    R.Le (norm (wsumL zs m x)) (R.ofQ (mq zs.length * (mq 2 * mq m)))
  | [], _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.ofQ_le
      (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))))
  | z :: zs, hsep => by
    have ih := wsum_norm_le hm zs (fun w hw => hsep w (List.Mem.tail _ hw))
    have hz := hsep z (List.Mem.head _)
    have one := norm_invW_le (wkn_mul hz) (δ := invSucc (m - 1)) (by simp only [invSucc]; decide) (norm_ge_of_dsq hm hz)
    have hm1 : m - 1 + 1 = m := by omega
    have e1 : Q.Eqv (mq 2 * Q.inv (invSucc (m - 1)) (by simp only [invSucc]; decide)) (mq 2 * mq m) :=
      Q.mul_respects (Q.eqv_refl _) (by have := qinv_invSucc (m - 1); rw [hm1] at this; exact this)
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans one (R.le_of_eqv (R.ofQ_eqv e1))) ih)
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 2 * mq m)) (.const (mq zs.length * (mq 2 * mq m))))
        (e2 := .const (mq (z :: zs).length * (mq 2 * mq m))) fun v => ?_)))
    simp only [RE.ev, List.length_cons]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring

end Cx

end TDLean.Constructive
