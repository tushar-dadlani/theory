/-
  TDLean.Constructive.CxEllPer -- **integrals of `1`-periodic functions over a period**: shift and
  reflection invariance (route C, C3-4, generic piece), choice-free.

  For `g` uniformly continuous on `[−2, 2]`, respecting equality, with `g(x + 1) = g(x)`:
  * **`Cx.per_shift`**: `∫₀¹ g(x + q) dx = ∫₀¹ g` for rational `0 < q < 1` (split `[q, 1 + q]` at `1`,
    shift `[1, 1 + q]` back by `1`; `Cx.intI_shift`, `Cx.intI_split`, `Cx.intI_endpoints`);
  * **`Cx.per_refl`**: `∫₀¹ g(−x) dx = ∫₀¹ g` (`Cx.intI_refl` onto `[−1, 0]`, then shift by `1`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLine
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem per_qa0 : Q.Le (Q.abs 0) (mq 2) := by unfold Q.Le; decide
theorem per_qa1 : Q.Le (Q.abs 1) (mq 2) := by unfold Q.Le; decide
theorem per_qam1 : Q.Le (Q.abs (-1)) (mq 2) := by unfold Q.Le; decide

theorem per_qabs {q : Q} (h0 : Q.Le 0 q) (h1 : Q.Le q 2) : Q.Le (Q.abs q) (mq 2) := by
  unfold Q.Le at h0 h1 ⊢; unfold Q.abs mq ofInt
  simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl] at h0 h1 ⊢
  have : 0 ≤ q.num := by omega
  simp only [Int.natAbs_of_nonneg this]
  push_cast
  omega

theorem per_c01 {c q : Q} (hc0 : Q.Le 0 c) (hc1 : Q.Le c 1) (hq0 : Q.Le 0 q) (hq1 : Q.Le q 1) :
    Q.Le (Q.abs (c + q)) (mq 2) :=
  per_qabs (Q.add_nonneg hc0 hq0) (Q.le_trans (Q.add_le_add hc1 hq1) (by unfold Q.Le; decide))

theorem per_lt1 {q : Q} (hq0 : Q.Lt 0 q) : Q.Lt 1 (1 + q) := by
  unfold Q.Lt at hq0 ⊢
  simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hq0 ⊢
  push_cast at hq0 ⊢
  omega

theorem per_e0q (q : Q) : Q.Eqv (0 + q) q := by
  unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  first | iring | (push_cast; iring)

theorem per_eq1 (q : Q) : Q.Eqv (q + 1) (1 + q) := by
  unfold Q.Eqv; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  first | iring | (push_cast; iring)

theorem per_q01 : Q.Le (0 : Q) 0 := by unfold Q.Le; decide
theorem per_q11 : Q.Le (0 : Q) 1 := by unfold Q.Le; decide
theorem per_q1 : Q.Le (1 : Q) 1 := by unfold Q.Le; decide
theorem per_e01 : Q.Eqv (0 + 1 : Q) 1 := by unfold Q.Eqv; decide
theorem per_em1 : Q.Eqv (0 - 1 : Q) (-1) := by unfold Q.Eqv; decide
theorem per_e00 : Q.Eqv (0 - 0 : Q) 0 := by unfold Q.Eqv; decide
theorem per_em10 : Q.Eqv (-1 + 1 : Q) 0 := by unfold Q.Eqv; decide
theorem per_a01 : Q.Le (Q.abs (0 - 1 : Q)) (mq 2) := by unfold Q.Le; decide
theorem per_a00 : Q.Le (Q.abs (0 - 0 : Q)) (mq 2) := by unfold Q.Le; decide
theorem per_am1 : Q.Le (Q.abs (-1 + 1 : Q)) (mq 2) := by unfold Q.Le; decide
theorem per_a0p : Q.Le (Q.abs (0 + 1 : Q)) (mq 2) := by unfold Q.Le; decide

section
variable {g : R → Cx} {ω : Nat → Nat} (hg : UCI g 2 ω) (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y))
  (hper : ∀ x, Eqv (g (x + R.ofQ 1)) (g x))

include hge hper in
/-- **Shift invariance over a period**: `∫₀¹ g(x + q) dx = ∫₀¹ g` for `0 < q < 1`. -/
theorem per_shift {q : Q} (hq0 : Q.Lt 0 q) (hq1 : Q.Lt q 1) {ω' : Nat → Nat}
    (hg' : UCI (fun x => g (x + R.ofQ q)) 2 ω') :
    Eqv (intI (fun x => g (x + R.ofQ q)) hg' per_qa0 per_qa1) (intI g hg per_qa0 per_qa1) := by
  have hq0' : Q.Le 0 q := Q.le_of_lt hq0
  have hq1' : Q.Le q 1 := Q.le_of_lt hq1
  have aq : Q.Le (Q.abs q) (mq 2) := per_qabs hq0' (Q.le_trans hq1' (by unfold Q.Le; decide))
  have a0q : Q.Le (Q.abs (0 + q)) (mq 2) := per_c01 per_q01 per_q11 hq0' hq1'
  have a1q : Q.Le (Q.abs (1 + q)) (mq 2) := per_c01 per_q11 per_q1 hq0' hq1'
  have aq1 : Q.Le (Q.abs (q + 1)) (mq 2) := per_c01 hq0' hq1' per_q11 per_q1
  have a01 : Q.Le (Q.abs (0 + 1)) (mq 2) := per_a0p
  -- ∫₀¹ g(x+q) = ∫_q^{1+q} g
  have s1 := intI_shift q hg hg' hge per_qa0 per_qa1 a0q a1q
  have e1 : Eqv (intI g hg a0q a1q) (intI g hg aq a1q) :=
    intI_endpoints hg hg hge (per_e0q q) (Q.eqv_refl _) a0q a1q aq a1q
  -- split at 1
  have lt1 : Q.Lt q 1 := hq1
  have lt2 : Q.Lt 1 (1 + q) := per_lt1 hq0
  have s2 := intI_split hg hge (a := q) (b := 1 + q) (c := 1) aq per_qa1 a1q lt1 lt2
  -- ∫_1^{1+q} g = ∫_0^q g(x+1) = ∫_0^q g
  have hg1 : UCI (fun x => g (x + R.ofQ 1)) 2 ω := fun k x y hx hy hxy =>
    R.le_of_eqv_of_le (norm_respects (add_respects (hper x) (neg_respects (hper y))))
      (hg k x y hx hy hxy)
  have s3 := intI_shift 1 hg hg1 hge per_qa0 aq a01 aq1
  have e3 : Eqv (intI g hg a01 aq1) (intI g hg per_qa1 a1q) :=
    intI_endpoints hg hg hge per_e01 (per_eq1 q) a01 aq1 per_qa1 a1q
  have e4 : Eqv (intI (fun x => g (x + R.ofQ 1)) hg1 per_qa0 aq) (intI g hg per_qa0 aq) :=
    intI_congr hg1 hg per_qa0 aq per_qa0 aq hper
  -- ∫_0^q g + ∫_q^1 g = ∫_0^1 g
  have s5 := intI_split hg hge (a := 0) (b := 1) (c := q) per_qa0 aq per_qa1 hq0 hq1
  refine eqv_trans s1 (eqv_trans e1 (eqv_trans s2 (eqv_trans (add_respects (eqv_refl _)
    (eqv_trans (eqv_symm e3) (eqv_trans (eqv_symm s3) e4))) (eqv_trans (add_comm _ _) (eqv_symm s5)))))

include hge hper in
/-- **Reflection invariance over a period**: `∫₀¹ g(−x) dx = ∫₀¹ g`. -/
theorem per_refl {ω' : Nat → Nat} (hg' : UCI (fun x => g (R.ofQ 0 + -x)) 2 ω') :
    Eqv (intI (fun x => g (R.ofQ 0 + -x)) hg' per_qa0 per_qa1) (intI g hg per_qa0 per_qa1) := by
  have s1 := intI_refl 0 hg hg' hge (a := 0) (b := 1) per_q11 per_qa0 per_qa1 per_a01 per_a00
  have e1 : Eqv (intI g hg per_a01 per_a00) (intI g hg per_qam1 per_qa0) :=
    intI_endpoints hg hg hge per_em1 per_e00 per_a01 per_a00 per_qam1 per_qa0
  have hg1 : UCI (fun x => g (x + R.ofQ 1)) 2 ω := fun k x y hx hy hxy =>
    R.le_of_eqv_of_le (norm_respects (add_respects (hper x) (neg_respects (hper y))))
      (hg k x y hx hy hxy)
  have s2 := intI_shift 1 hg hg1 hge per_qam1 per_qa0 per_am1 per_a0p
  have e2 : Eqv (intI g hg per_am1 per_a0p) (intI g hg per_qa0 per_qa1) :=
    intI_endpoints hg hg hge per_em10 per_e01 per_am1 per_a0p per_qa0 per_qa1
  have e3 : Eqv (intI (fun x => g (x + R.ofQ 1)) hg1 per_qam1 per_qa0) (intI g hg per_qam1 per_qa0) :=
    intI_congr hg1 hg per_qam1 per_qa0 per_qam1 per_qa0 hper
  exact eqv_trans s1 (eqv_trans e1 (eqv_trans (eqv_symm e3) (eqv_trans s2 e2)))

end

end Cx

end TDLean.Constructive
