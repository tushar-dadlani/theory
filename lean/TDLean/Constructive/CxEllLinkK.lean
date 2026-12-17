/-
  TDLean.Constructive.CxEllLinkK -- **C3-4, the analytic link, part 6: every row integral vanishes**
  (step C5, the recursion), choice-free.

  Write `α_n = A_n(1/2)` (`Cx.AZ n`: `α_n = 0`, for every rate and every modulus).
  * **symmetry** `α_n = α_{−n−1}` (`Cx.lnkA_sym`): C3 gives `A_n(1/2) = A_{−n−1}(−1/2)` and C4 gives
    `A_{−n−1}(−1/2) = A_{−n−1}(1/2)`;
  * **recursion** `α_n = c_n α_{n+1}` (`Cx.lnkA_rec`): C2 at `y = −1/2` and C4;
  * `c_{−1} = −1` (`Cx.lnkC_m1`), so `α_{−1} = −α_0 = −α_{−1}`: **`α_0 = 0`**, then downwards
    `α_{−m} = 0`, and by symmetry **`α_n = 0` for every `n`** (`Cx.AZ_all`);
  * by C1 the same holds on every row `0 < y < 1` (`Cx.lnkA_zero`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllLinkJ
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The rows `±1/2` -/

theorem lnk_sP : StripOK 1 (invSucc 1) (invSucc 1) :=
  strip_pos (Q.le_refl _) (by unfold Q.Le; decide)

theorem lnk_sN : StripOK 1 (-invSucc 1) (-invSucc 1) :=
  strip_neg (by unfold Q.Le; decide) (Q.le_refl _)

theorem lnk_sP' : StripOK 1 (-invSucc 1 + 1) (-invSucc 1 + 1) :=
  strip_pos (by unfold Q.Le; decide) (by unfold Q.Le; decide)

theorem lnk_aP : Q.Le (Q.abs (invSucc 1)) (mq 1) := by unfold Q.Le; decide
theorem lnk_aN : Q.Le (Q.abs (-invSucc 1)) (mq 1) := by unfold Q.Le; decide
theorem lnk_aP' : Q.Le (Q.abs (-invSucc 1 + 1)) (mq 1) := by unfold Q.Le; decide

/-- Row integrals do not depend on the rate. -/
theorem lnkA_rate (n : Int) {k k' : Nat} {y : Q} {h : StripOK k y y} {h' : StripOK k' y y} {ω ω' : Nat → Nat}
    (g : UCI (lnkRw n k y h) 2 ω) (g' : UCI (lnkRw n k' y h') 2 ω') :
    Eqv (intI _ g per_qa0 per_qa1) (intI _ g' per_qa0 per_qa1) :=
  intI_congr g g' _ _ _ _ fun _ => lnkG_congr n (eqv_refl _) _ _

/-- **Symmetry `α_n = α_{−n−1}`.** -/
theorem lnkA_sym (n : Int) {k k' : Nat} {h : StripOK k (invSucc 1) (invSucc 1)}
    {h' : StripOK k' (invSucc 1) (invSucc 1)} {ω ω' : Nat → Nat}
    (g : UCI (lnkRw n k (invSucc 1) h) 2 ω) (g' : UCI (lnkRw (-n - 1) k' (invSucc 1) h') 2 ω') :
    Eqv (intI _ g per_qa0 per_qa1) (intI _ g' per_qa0 per_qa1) := by
  obtain ⟨ω1, g1⟩ := lnkRw_uci n lnk_sP lnk_aP
  obtain ⟨ω2, g2⟩ := lnkRw_uci (-n - 1) lnk_sP lnk_aP
  obtain ⟨ω3, g3⟩ := lnkRw_uci (-n - 1) lnk_sN lnk_aN
  refine eqv_trans (lnkA_rate n g g1) (eqv_trans (eqv_symm (lnkA_neg n lnk_sP lnk_sN g3 g1)) ?_)
  exact eqv_trans (eqv_symm (lnkA_cross (-n - 1) lnk_sP lnk_sN g2 g3)) (lnkA_rate _ g2 g')

theorem lnk_rptP (u : R) : Eqv (rpt (-invSucc 1 + 1) u) (rpt (invSucc 1) u) :=
  ⟨R.eqv_refl _, R.ofQ_eqv (by unfold Q.Eqv; decide)⟩

/-- **Recursion `α_n = c_n α_{n+1}`.** -/
theorem lnkA_rec (n : Int) {k k' : Nat} {h : StripOK k (invSucc 1) (invSucc 1)}
    {h' : StripOK k' (invSucc 1) (invSucc 1)} {ω ω' : Nat → Nat}
    (g : UCI (lnkRw n k (invSucc 1) h) 2 ω) (g' : UCI (lnkRw (n + 1) k' (invSucc 1) h') 2 ω') :
    Eqv (intI _ g per_qa0 per_qa1) (lnkC n * intI _ g' per_qa0 per_qa1) := by
  obtain ⟨ω1, g1⟩ := lnkRw_uci n lnk_sP' lnk_aP'
  obtain ⟨ω2, g2⟩ := lnkRw_uci (n + 1) lnk_sN lnk_aN
  obtain ⟨ω3, g3⟩ := lnkRw_uci (n + 1) lnk_sP lnk_aP
  have e1 : Eqv (intI _ g per_qa0 per_qa1) (intI _ g1 per_qa0 per_qa1) :=
    intI_congr g g1 _ _ _ _ fun u => lnkG_congr n (eqv_symm (lnk_rptP u)) _ _
  refine eqv_trans e1 (eqv_trans (lnkA_addI n lnk_sN lnk_sP' g1 g2) (mul_respects (eqv_refl _) ?_))
  exact eqv_trans (eqv_symm (lnkA_cross (n + 1) lnk_sP lnk_sN g3 g2)) (lnkA_rate _ g3 g')

/-! ## `c_{−1} = −1` -/

theorem lnk_gq_pi : Eqv (gq (R.ofQ (invSucc 3)) (-4)) (ofR (R.exp R.pi)) :=
  ofR_respects' (R.exp_respects (RE.eqv [R.pi] (e1 := .neg (.mul (.mul (.var 0) (.const (ofInt (-4)))) (.const (invSucc 3))))
    (e2 := .var 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den, mul_num, mul_den, ofInt, invSucc]; push_cast; iring))

theorem lnk_ph_mpi : Eqv (ellPh 1 (cI * ofR R.pi)) (ofR (R.exp (-R.pi))) := by
  refine eqv_trans (exp_respects ?_) (exp_ofR _)
  refine eqv_trans (mul_respects ofZ_one (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [ofR R.pi] (e1 := .mul (.const 1) (.mul .ci (.mul .ci (.var 0))))
    (e2 := .neg (.var 0)) (fun v => by cering) (fun v => by cering)) ?_
  exact ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrell⟩

/-- **`c_{−1} = −1`.** -/
theorem lnkC_m1 : Eqv (lnkC (-1)) (-ofR (R.ofQ 1)) := by
  show Eqv (-(gq (R.ofQ (invSucc 3)) (-4) * ellPh 1 (cI * ofR R.pi))) _
  refine neg_respects (eqv_trans (mul_respects lnk_gq_pi lnk_ph_mpi) (eqv_trans (eqv_symm (ofR_mul' _ _))
    (ofR_respects' ?_)))
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) R.exp_zero)
  exact RE.eqv [R.pi] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrell

/-! ## All row integrals vanish -/

/-- **`α_n = 0`**, for every rate and modulus. -/
def AZ (n : Int) : Prop :=
  ∀ (k : Nat) (h : StripOK k (invSucc 1) (invSucc 1)) (ω : Nat → Nat) (g : UCI (lnkRw n k (invSucc 1) h) 2 ω),
    Eqv (intI _ g per_qa0 per_qa1) (ofR (R.ofQ 0))

theorem AZ_congr {n m : Int} (e : n = m) (h : AZ n) : AZ m := by subst e; exact h

theorem AZ_sym {n m : Int} (e : -n - 1 = m) (h : AZ m) : AZ n := by
  subst e
  intro k hk ω g
  obtain ⟨ω1, g1⟩ := lnkRw_uci (-n - 1) lnk_sP lnk_aP
  exact eqv_trans (lnkA_sym n g g1) (h _ _ _ g1)

theorem AZ_rec {n m : Int} (e : n + 1 = m) (h : AZ m) : AZ n := by
  subst e
  intro k hk ω g
  obtain ⟨ω1, g1⟩ := lnkRw_uci (n + 1) lnk_sP lnk_aP
  exact eqv_trans (lnkA_rec n g g1) (eqv_trans (mul_respects (eqv_refl _) (h _ _ _ g1)) (mul_zero_eqv _))

/-- **`α_0 = 0`**: `α_{−1} = α_0` and `α_{−1} = c_{−1}α_0 = −α_0`. -/
theorem AZ_zero : AZ 0 := by
  intro k hk ω g
  obtain ⟨ω0, g0⟩ := lnkRw_uci 0 lnk_sP lnk_aP
  obtain ⟨ω1, g1⟩ := lnkRw_uci (-1) lnk_sP lnk_aP
  have s : Eqv (intI _ g1 per_qa0 per_qa1) (intI _ g0 per_qa0 per_qa1) := lnkA_sym (-1) g1 g0
  have r : Eqv (intI _ g1 per_qa0 per_qa1) (lnkC (-1) * intI _ g0 per_qa0 per_qa1) := lnkA_rec (-1) g1 g0
  have z : Eqv (intI _ g0 per_qa0 per_qa1) (-intI _ g0 per_qa0 per_qa1) :=
    eqv_trans (eqv_symm s) (eqv_trans r (eqv_trans (mul_respects lnkC_m1 (eqv_refl _))
      (CE.eqv [intI _ g0 per_qa0 per_qa1] (e1 := .mul (.neg (.const 1)) (.var 0)) (e2 := .neg (.var 0))
        (fun v => by cering) (fun v => by cering))))
  exact eqv_trans (lnkA_rate 0 g g0) (bz_zero_of_neg z)

theorem AZ_negs : ∀ m : Nat, AZ (-(m : Int))
  | 0 => AZ_congr (by decide) AZ_zero
  | m + 1 => AZ_rec (show -((m + 1 : Nat) : Int) + 1 = -(m : Int) by push_cast; iring) (AZ_negs m)

theorem lnk_int_np (n : Int) (h : n ≤ 0) : -((n.natAbs : Nat) : Int) = n := by omega

theorem lnk_int_pp (n : Int) (h : ¬ n ≤ 0) : -(((n + 1).natAbs : Nat) : Int) = -n - 1 := by omega

/-- **Every `α_n` vanishes.** -/
theorem AZ_all (n : Int) : AZ n := by
  by_cases h : n ≤ 0
  · exact AZ_congr (lnk_int_np n h) (AZ_negs n.natAbs)
  · exact AZ_sym rfl (AZ_congr (lnk_int_pp n h) (AZ_negs (n + 1).natAbs))

theorem lnk_q_den {y : Q} (hy0 : Q.Lt 0 y) : Q.Le (invSucc y.den) y := by
  unfold Q.Lt at hy0; unfold Q.Le invSucc
  simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hy0 ⊢
  have h1 : 1 ≤ y.num := by omega
  have key := Int.mul_le_mul_of_nonneg_right h1 (show (0 : Int) ≤ (y.den : Int) + 1 by omega)
  push_cast; omega

theorem lnk_q_den2 {y : Q} (hy1 : Q.Lt y 1) : Q.Le (y + ofInt (-1)) (-invSucc y.den) := by
  unfold Q.Lt at hy1; unfold Q.Le invSucc
  simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, add_num, add_den, neg_num, neg_den,
    ofInt] at hy1 ⊢
  have h1 : y.num - y.den ≤ -1 := by omega
  have key := Int.mul_le_mul_of_nonneg_right h1 (show (0 : Int) ≤ (y.den : Int) + 1 by omega)
  push_cast; iring_nf; iring_nf at key; omega

theorem lnk_q_abs01 {y : Q} (hy0 : Q.Lt 0 y) (hy1 : Q.Lt y 1) : Q.Le (Q.abs y) (mq 1) := by
  unfold Q.Lt at hy0 hy1; unfold Q.Le Q.abs mq ofInt
  simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl] at hy0 hy1 ⊢
  omega

theorem lnk_q_halfden (y : Q) : Q.Le (invSucc y.den) (invSucc 1) := invSucc_anti (by have := y.den_pos; omega)

theorem lnk_q_halfm (y : Q) : Q.Le (invSucc 1 + ofInt (-1)) (-invSucc y.den) := by
  have := y.den_pos
  unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den, ofInt]; push_cast; omega

/-- **C5 (coefficients): every row integral `A_n(y)`, `0 < y < 1`, vanishes.** -/
theorem lnkA_zero (n : Int) {k : Nat} {y : Q} (h : StripOK k y y) (hy0 : Q.Lt 0 y) (hy1 : Q.Lt y 1)
    {ω : Nat → Nat} (g : UCI (lnkRw n k y h) 2 ω) : Eqv (intI _ g per_qa0 per_qa1) (ofR (R.ofQ 0)) := by
  have ay := lnk_q_abs01 hy0 hy1
  by_cases h1 : Q.Le y (invSucc 1)
  · by_cases h2 : Q.Le (invSucc 1) y
    · obtain ⟨ω1, g1⟩ := lnkRw_uci n lnk_sP lnk_aP
      have e : Q.Eqv y (invSucc 1) := by unfold Q.Le at h1 h2; unfold Q.Eqv; omega
      exact eqv_trans (intI_congr g g1 _ _ _ _ fun u => lnkG_congr n
        (show Eqv (rpt y u) (rpt (invSucc 1) u) from ⟨R.eqv_refl _, R.ofQ_eqv e⟩) _ _) (AZ_all n _ _ _ g1)
    · have hlt : Q.Lt y (invSucc 1) := by unfold Q.Le at h2; unfold Q.Lt; omega
      have hs : StripOK y.den y (invSucc 1) := strip_pos (lnk_q_den hy0) (lnk_q_halfm y)
      obtain ⟨ω1, g1⟩ := lnkRw_uci n (strip_lo (Q.le_of_lt hlt) hs) ay
      obtain ⟨ω2, g2⟩ := lnkRw_uci n (strip_hi (Q.le_of_lt hlt) hs) lnk_aP
      exact eqv_trans (lnkA_rate n g g1) (eqv_trans (lnkA_const n hlt hs ay lnk_aP g1 g2) (AZ_all n _ _ _ g2))
  · have hlt : Q.Lt (invSucc 1) y := by unfold Q.Le at h1; unfold Q.Lt; omega
    have hs : StripOK y.den (invSucc 1) y := strip_pos (lnk_q_halfden y) (lnk_q_den2 hy1)
    obtain ⟨ω1, g1⟩ := lnkRw_uci n (strip_lo (Q.le_of_lt hlt) hs) lnk_aP
    obtain ⟨ω2, g2⟩ := lnkRw_uci n (strip_hi (Q.le_of_lt hlt) hs) ay
    exact eqv_trans (lnkA_rate n g g2) (eqv_trans (eqv_symm (lnkA_const n hlt hs lnk_aP ay g1 g2)) (AZ_all n _ _ _ g1))

end Cx

end TDLean.Constructive
