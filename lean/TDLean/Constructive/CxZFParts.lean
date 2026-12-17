/-
  TDLean.Constructive.CxZFParts -- **W294a: the parts for instantiating Landau at a zero**.

  * `(s − 1)ζ_E(s) = 1 + (s − 1)η(s)` on the strip (`Cx.G_eq_E`): the model's left side is `G`.
  * **`‖G‖ ≥ ℓ/2`** when `‖s − 1‖ ≥ 1` and `‖ζ(s)‖ ≥ ℓ` (`Cx.G_low`), through `|·|²` and a square-root
    comparison (`R.le_of_sq_ge_q`).
  * **The root cases** (`Cx.root_case`): a root `z` of the model (in `u = s − c`) is either inside the box,
    then left of the line `Re = 1 + 1/(2M)` (root exclusion), or at distance `≥ 5/2` from the point; in both
    cases `(2M)²|u − z|² ≥ 1`. The split is on a rational reading of `‖z‖`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLandau
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ge_alg (x I e : Cx) : Eqv (x * (I + e)) (x * I + x * e) :=
  ⟨RE.eqv [(x).re, (x).im, (I).re, (I).im, (e).re, (e).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3) (.var 5))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      fun v => by qrc,
    RE.eqv [(x).re, (x).im, (I).re, (I).im, (e).re, (e).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4)))))
      (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      fun v => by qrc⟩

/-- **`(s − 1)ζ_E(s) = 1 + (s − 1)η(s)`.** -/
theorem G_eq_E {j S N0 K j' : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart0 (s + -ofR (R.ofQ 1))) (hD : DBound (fun m => emterm s (N0 + 1 + m)) K j') :
    Eqv ((s + -ofR (R.ofQ 1)) * zetaE N0 s a hD) (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_symm (zetaE_eqv_zetaC hs hS a hD)))
    (eqv_trans (ge_alg _ _ _) (add_respects (mul_inv _ a) (eqv_refl _)))

/-- `q² ≤ x²`, `x ≥ 0`, `q > 0` give `q ≤ x`. -/
theorem R.le_of_sq_ge_q {x : R} {q : Q} (hq : 0 < q.num) (hx : R.Le (R.ofQ 0) x)
    (h : R.Le (R.ofQ q * R.ofQ q) (x * x)) : R.Le (R.ofQ q) x := by
  have hq0 : Q.Le 0 q := by
    unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  refine R.le_of_le_imp fun hxq => ?_
  -- `q² ≤ x² ≤ q x`, so `q (q − x) ≤ 0`
  have h1 : R.Le (R.ofQ q * R.ofQ q) (R.ofQ q * x) := R.le_trans h (R.mul_le_mul_nonneg hxq hx)
  have h2 : R.Le (R.ofQ q * (R.ofQ q + -x)) (R.ofQ 0) :=
    R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.const q) (.add (.const q) (.neg (.var 0))))
      (e2 := .add (.mul (.const q) (.const q)) (.neg (.mul (.const q) (.var 0)))) fun v => by qrc))
      (R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_of_eqv (RE.eqv [x]
        (e1 := .add (.mul (.const q) (.var 0)) (.neg (.mul (.const q) (.var 0)))) (e2 := .const 0) fun v => by qrc)))
  have h3 : R.Le (R.ofQ q + -x) (R.ofQ 0) := by
    have t := R.mul_le_mul_left' (R.ofQ_le (qinv_nonneg hq)) h2
    refine R.le_of_eqv_of_le (RE.eqv [x] (e1 := .add (.const q) (.neg (.var 0)))
      (e2 := .mul (.const (Q.inv q hq)) (.mul (.const q) (.add (.const q) (.neg (.var 0))))) fun v => ?_)
      (R.le_of_le_of_eqv t (RE.eqv [] (e1 := .mul (.const (Q.inv q hq)) (.const 0)) (e2 := .const 0) fun v => by qrc))
    simp only [RE.ev]; exact qinv_cancel hq _
  exact R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .const q) (e2 := .add (.add (.const q) (.neg (.var 0))) (.var 0))
    fun v => by qrc)) (R.le_trans (R.add_le_add h3 (R.le_refl x)) (R.le_of_eqv (RE.eqv [x]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qrc)))

/-- **`‖x y‖ ≥ ℓ/2`** for `‖x‖ ≥ 1`, `‖y‖ ≥ ℓ`. -/
theorem G_low {x y : Cx} {l : Q} (hl : 0 < l.num) (hx : R.Le (R.ofQ 1) (norm x)) (hy : R.Le (R.ofQ l) (norm y)) :
    R.Le (R.ofQ (l * invSucc 1)) (norm (x * y)) := by
  have hl0 : Q.Le 0 l := by
    unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq 2) * normSq x) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1))
      fun _ => show Q.Eqv 1 (1 * 1) by decide)) (rmul_le2 hx hx (norm_nonneg _) (R.ofQ_le (by decide)))) (norm_sq_le_two x)
  have h2 : R.Le (R.ofQ l * R.ofQ l) (R.ofQ (mq 2) * normSq y) :=
    R.le_trans (rmul_le2 hy hy (norm_nonneg _) (R.ofQ_le hl0)) (norm_sq_le_two y)
  have k := rmul_le2 h1 h2 (R.mul_nonneg (R.ofQ_le (by decide)) (normSq_nonneg x)) (R.mul_nonneg (R.ofQ_le hl0) (R.ofQ_le hl0))
  have hpos : 0 < (l * invSucc 1).num := by
    simp only [mul_num, invSucc]; push_cast; omega
  refine R.le_of_sq_ge_q hpos (norm_nonneg _) (R.le_trans ?_ (normSq_le_norm_sq _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (l * invSucc 1)) (.const (l * invSucc 1)))
    (e2 := .mul (.const (invSucc 3)) (.mul (.const 1) (.mul (.const l) (.const l)))) fun v => by qrc; try simp))
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 3) k) (R.le_of_eqv (R.eqv_trans (RE.eqv [normSq x, normSq y]
      (e1 := .mul (.const (invSucc 3)) (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 1))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qrc; try simp) (R.eqv_symm (normSq_mul x y)))))

theorem cu_alg (c u z : Cx) : Eqv ((c + u) + -(c + z)) (u + -z) :=
  ⟨RE.eqv [(c).re, (c).im, (u).re, (u).im, (z).re, (z).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 0) (.var 4)))))
      (e2 := (.add (.var 2) (.neg (.var 4))))
      fun v => by qrc,
    RE.eqv [(c).re, (c).im, (u).re, (u).im, (z).re, (z).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 1) (.var 5)))))
      (e2 := (.add (.var 3) (.neg (.var 5))))
      fun v => by qrc⟩

abbrev qR39 : Q := ⟨39, 10, by decide⟩
abbrev qR13 : Q := ⟨13, 10, by decide⟩
abbrev qR52 : Q := ⟨5, 2, by decide⟩

/-- **The two cases for a root `z`** of the model, seen from the point `c + u`. -/
theorem root_case {c u z : Cx} {Mm : Nat}
    (hin : R.Le (norm z) (R.ofQ (mq 4)) → R.Le (c + z).re (R.ofQ (1 + invSucc (2 * Mm + 1))))
    (hσ : R.Le (R.ofQ (1 + invSucc Mm)) (c + u).re) (hu : R.Le (norm u) (R.ofQ qR13)) :
    R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((2 * Mm + 2) * (2 * Mm + 2))) * dsq 0 0 (u + -z)) ∧
      (R.Le (R.ofQ 0) (u + -z).re ∨ R.Le (R.ofQ qR52) (norm (u + -z))) := by
  have hre : R.Eqv ((c + u) + -(c + z)).re (u + -z).re := (cu_alg c u z).1
  have hn := norm_nonneg (u + -z)
  have hdsq : R.Eqv (dsq 0 0 (u + -z)) ((u + -z).re * (u + -z).re + (u + -z).im * (u + -z).im) :=
    RE.eqv [(u + -z).re, (u + -z).im] (e1 := .add (.mul (.add (.var 0) (.neg (.const 0))) (.add (.var 0) (.neg (.const 0))))
      (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0)))))
      (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qrc
  cases (inferInstance : Decidable (Q.Le ((norm z).seq 100) qR39)) with
  | isTrue hs =>
    have hz4 : R.Le (norm z) (R.ofQ (mq 4)) := by
      have a := abs_seq_le (norm z) 100
      have t : R.Le (norm z) (R.ofQ ((norm z).seq 100) + R.ofQ (invSucc 100)) :=
        R.le_trans (R.le_of_eqv (RE.eqv [norm z, R.ofQ ((norm z).seq 100)] (e1 := .var 0)
          (e2 := .add (.var 1) (.neg (.add (.var 1) (.neg (.var 0))))) fun v => by qrc))
          (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' (-(R.ofQ ((norm z).seq 100) + -norm z)))
            (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) a)))
      exact R.le_trans t (R.le_trans (R.add_le_add (R.ofQ_le hs) (R.le_refl _)) (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .add (.const qR39) (.const (invSucc 100))) (e2 := .const (qR39 + invSucc 100))
        fun _ => Q.eqv_refl _) (R.ofQ_le (by decide))))
    have hl := hin hz4
    -- `Re(u − z) ≥ 1/(2M)`
    have hgap : R.Le (R.ofQ (invSucc (2 * Mm + 1))) (u + -z).re := by
      refine R.le_of_le_of_eqv ?_ hre
      show R.Le _ ((c + u).re + -(c + z).re)
      refine R.le_trans ?_ (R.add_le_add hσ (R.neg_le_neg hl))
      refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc (2 * Mm + 1)))
        (e2 := .add (.const (1 + invSucc Mm)) (.neg (.const (1 + invSucc (2 * Mm + 1))))) fun v => ?_) (R.le_refl _)
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
    have hg0 : R.Le (R.ofQ 0) (u + -z).re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hgap
    refine ⟨?_, Or.inl hg0⟩
    have hsq := rmul_le2 hgap hgap hg0 (R.ofQ_le (invSucc_nonneg _))
    refine R.le_trans ?_ (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans hsq (R.le_of_le_of_eqv (R.le_trans
      (R.le_of_eqv (RE.eqv [(u + -z).re * (u + -z).re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
      (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))) (R.eqv_symm hdsq))))
    refine R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0))
      (e2 := .mul (.const (mq ((2 * Mm + 2) * (2 * Mm + 2)))) (.mul (.const (invSucc (2 * Mm + 1))) (.const (invSucc (2 * Mm + 1)))))
      fun v => ?_)
    simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
  | isFalse hs =>
    have hs' := Q.le_of_lt (Q.lt_of_not_le hs)
    have hz : R.Le (R.ofQ (qR39 + -invSucc 100)) (norm z) := by
      have a := abs_seq_le (norm z) 100
      refine R.le_trans (R.ofQ_le (Q.add_le_add hs' (Q.le_refl _))) (R.le_trans (R.le_of_eqv (RE.eqv [norm z]
        (e1 := .const ((norm z).seq 100 + -invSucc 100))
        (e2 := .add (.var 0) (.add (.add (.const ((norm z).seq 100)) (.neg (.var 0))) (.neg (.const (invSucc 100)))))
        fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add (R.le_trans (R.le_abs_self' _) a)
          (R.le_refl _))) (R.le_of_eqv (RE.eqv [norm z] (e1 := .add (.var 0) (.add (.const (invSucc 100))
            (.neg (.const (invSucc 100))))) (e2 := .var 0) fun v => by qrc))))
    -- `‖u − z‖ ≥ ‖z‖ − ‖u‖ ≥ 5/2`
    have hf : R.Le (R.ofQ qR52) (norm (u + -z)) := by
      have t := R.le_trans hz (R.le_trans (norm_split_le z u) (R.add_le_add hu (R.le_of_eqv (norm_sub_comm z u))))
      refine R.le_trans ?_ (R.le_trans (R.add_le_add t (R.le_refl (-R.ofQ qR13)))
        (R.le_of_eqv (RE.eqv [norm (u + -z)] (e1 := .add (.add (.const qR13) (.var 0))
          (.neg (.const qR13))) (e2 := .var 0) fun v => by qrc)))
      exact R.le_trans (R.ofQ_le (by decide : Q.Le qR52 ((qR39 + -invSucc 100) + -qR13)))
        (R.le_of_eqv (RE.eqv [] (e1 := .const ((qR39 + -invSucc 100) + -qR13))
          (e2 := .add (.const (qR39 + -invSucc 100)) (.neg (.const qR13))) fun _ => Q.eqv_refl _))
    refine ⟨?_, Or.inr hf⟩
    have hns := R.le_trans (R.le_trans (rmul_le2 hf hf hn (R.ofQ_le (by decide))) (norm_sq_le_two _))
      (R.mul_le_mul_ofQ (ofInt_nonneg 2) (R.le_of_eqv (R.eqv_symm (dsq_normSq _))))
    -- `(5/2)² ≤ 2 dsq`, so `dsq ≥ 1`, and `(2M)² ≥ 1`
    have hd1 : R.Le (R.ofQ 1) (dsq 0 0 (u + -z)) := by
      have t := R.mul_le_mul_ofQ (by decide : Q.Le 0 (invSucc 1)) hns
      refine R.le_trans (R.ofQ_le (by decide : Q.Le 1 (invSucc 1 * (qR52 * qR52))))
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 * (qR52 * qR52)))
          (e2 := .mul (.const (invSucc 1)) (.mul (.const qR52) (.const qR52))) fun _ => Q.eqv_refl _))
          (R.le_trans t (R.le_of_eqv (RE.eqv [dsq 0 0 (u + -z)] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0)))
            (e2 := .var 0) fun v => by qrc; try simp))))
    have hMM : Q.Le 1 (mq ((2 * Mm + 2) * (2 * Mm + 2))) := by
      unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast
      have : 1 ≤ (2 * Mm + 2) * (2 * Mm + 2) := Nat.mul_pos (by omega) (by omega)
      have h := Int.ofNat_le.mpr this; push_cast at h; omega
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .mul (.const 1) (.const 1))
      fun _ => show Q.Eqv (invSucc 0) (1 * 1) by decide)) (rmul_le2 (R.ofQ_le hMM) hd1 (R.ofQ_le (ofInt_nonneg _))
        (R.ofQ_le (by decide)))

end Cx

end TDLean.Constructive
