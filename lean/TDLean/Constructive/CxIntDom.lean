/-
  TDLean.Constructive.CxIntDom -- **dominated bounds for integrals**: `‖∫ h‖ ≤ Re ∫ g` when
  `‖h‖ ≤ Re g` pointwise, for interval integrals (`Cx.intI_dom`), half-line integrals
  (`Cx.HInt_dom`) and series limits (`Cx.dLim_dom`). The real core (`R.integral_dom2`) compares
  Riemann sums on a common fine grid.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBeta
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem R.abs_le_sub_add (I S : R) : R.Le (R.abs I) (R.abs (I + -S) + R.abs S) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [I, S] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring))) (R.abs_add_le _ _)

theorem R.le_add_abs_sub (I S : R) : R.Le S (I + R.abs (I + -S)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [I, S] (e1 := .var 1)
    (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qring))
    (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))))

theorem R.sumR_abs2 {x y z : Nat → R} : ∀ {n : Nat},
    (∀ i, i ≤ n → R.Le (R.abs (x i) + R.abs (y i)) (z i)) →
    R.Le (R.abs (R.sumR x n) + R.abs (R.sumR y n)) (R.sumR z n)
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    have ih := R.sumR_abs2 (n := n) fun i hi => h i (Nat.le_succ_of_le hi)
    have hl := h (n + 1) (Nat.le_refl _)
    refine R.le_trans (R.add_le_add (R.abs_add_le _ _) (R.abs_add_le _ _)) (R.le_trans
      (R.le_of_eqv ?_) (R.add_le_add ih hl))
    exact RE.eqv [R.abs (R.sumR x n), R.abs (x (n + 1)), R.abs (R.sumR y n), R.abs (y (n + 1))]
      (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qring

theorem R.RS_dom2 {f1 f2 g : R → R} {a b : Q} (hab : Q.Le a b) (N : Nat)
    (hB : ∀ i, i ≤ N → R.Le (R.abs (f1 (R.ofQ (R.pt a b N i))) + R.abs (f2 (R.ofQ (R.pt a b N i))))
      (g (R.ofQ (R.pt a b N i)))) :
    R.Le (R.abs (R.RS f1 a b N) + R.abs (R.RS f2 a b N)) (R.RS g a b N) := by
  have hs : Q.Le 0 (R.step a b N) := step_nonneg hab N
  refine R.sumR_abs2 fun i hi => ?_
  have e : ∀ c : R, R.Eqv (R.abs (c * R.ofQ (R.step a b N))) (R.abs c * R.ofQ (R.step a b N)) :=
    fun c => R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _)
      (R.abs_of_nonneg (R.ofQ_le hs)))
  refine R.le_trans (R.add_le_add (R.le_of_eqv (e _)) (R.le_of_eqv (e _))) (R.le_trans
    (R.le_of_eqv (RE.eqv [R.abs (f1 (R.ofQ (R.pt a b N i))), R.abs (f2 (R.ofQ (R.pt a b N i))),
      R.ofQ (R.step a b N)] (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.add (.var 0) (.var 1)) (.var 2)) fun v => by qring))
    (R.mul_le_mul_nonneg (hB i hi) (R.ofQ_le hs)))

theorem three_err (i c : Nat) {A : Q} (hA : Q.Le A (ofInt (c : Int))) :
    Q.Le (invSucc i * A + invSucc i * A + invSucc i * A) (ofInt ((3 * c : Nat) : Int) * invSucc i) := by
  have h := Q.mul_le_mul_left' (invSucc_nonneg i) hA
  refine Q.le_trans (Q.add_le_add (Q.add_le_add h h) h) (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- **Dominated bound**: `|∫ f₁| + |∫ f₂| ≤ ∫ g` for `|f₁| + |f₂| ≤ g` and `a ≤ b`. -/
theorem R.integral_dom2 {f1 f2 g : R → R} {M : Nat} {ω1 ω2 ω3 : Nat → Nat} (h1 : R.UCOn f1 M ω1)
    (h2 : R.UCOn f2 M ω2) (h3 : R.UCOn g M ω3) {p q : Q} (hp : Q.Le (Q.abs p) (mq M))
    (hq : Q.Le (Q.abs q) (mq M)) (hpq : Q.Le p q)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (R.abs (f1 y) + R.abs (f2 y)) (g y)) :
    R.Le (R.abs (R.integral h1 hp hq) + R.abs (R.integral h2 hp hq)) (R.integral h3 hp hq) := by
  refine R.le_of_le_add_small (c := 3 * ceilQ (Q.abs (q - p))) fun i => ?_
  have hN : ceilQ (Q.abs (q - p)) * (ω1 (2 * i + 1) + ω2 (2 * i + 1) + ω3 (2 * i + 1) + 1) ≤
      ceilQ (Q.abs (q - p)) * (ω1 (2 * i + 1) + ω2 (2 * i + 1) + ω3 (2 * i + 1) + 1) + 1 :=
    Nat.le_succ _
  have m := mesh_le p q hN
  generalize ceilQ (Q.abs (q - p)) * (ω1 (2 * i + 1) + ω2 (2 * i + 1) + ω3 (2 * i + 1) + 1) = N
    at m
  have s1 := R.integral_spec h1 hp hq i N (Q.le_trans m (invSucc_anti (show ω1 (2 * i + 1) ≤
    ω1 (2 * i + 1) + ω2 (2 * i + 1) + ω3 (2 * i + 1) by omega)))
  have s2 := R.integral_spec h2 hp hq i N (Q.le_trans m (invSucc_anti (show ω2 (2 * i + 1) ≤
    ω1 (2 * i + 1) + ω2 (2 * i + 1) + ω3 (2 * i + 1) by omega)))
  have s3 := R.integral_spec h3 hp hq i N (Q.le_trans m (invSucc_anti (show ω3 (2 * i + 1) ≤
    ω1 (2 * i + 1) + ω2 (2 * i + 1) + ω3 (2 * i + 1) by omega)))
  have hR := R.RS_dom2 (f1 := f1) (f2 := f2) (g := g) hpq N fun j hj =>
    hB _ (R.abs_ofQ_le (pt_le hp hq (by omega)))
  have t := three_err i (ceilQ (Q.abs (q - p))) (Q.le_ceil (Q.abs (q - p)))
  have a1 := R.abs_le_sub_add (R.integral h1 hp hq) (R.RS f1 p q N)
  have a2 := R.abs_le_sub_add (R.integral h2 hp hq) (R.RS f2 p q N)
  have a3 := R.le_add_abs_sub (R.integral h3 hp hq) (R.RS g p q N)
  generalize R.integral h1 hp hq = I1 at s1 a1 ⊢
  generalize R.integral h2 hp hq = I2 at s2 a2 ⊢
  generalize R.integral h3 hp hq = I3 at s3 a3 ⊢
  generalize R.RS f1 p q N = S1 at s1 a1 hR
  generalize R.RS f2 p q N = S2 at s2 a2 hR
  generalize R.RS g p q N = S3 at s3 a3 hR
  generalize invSucc i * Q.abs (q - p) = E at s1 s2 s3 t
  refine R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv
    [R.abs (I1 + -S1), R.abs S1, R.abs (I2 + -S2), R.abs S2]
    (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
    (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qring))
    (R.le_trans (R.add_le_add (R.add_le_add s1 s2) (R.le_trans hR a3)) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [I3, R.abs (I3 + -S3)]
    (e1 := .add (.add (.const E) (.const E)) (.add (.var 0) (.var 1)))
    (e2 := .add (.var 0) (.add (.add (.const E) (.const E)) (.var 1))) fun v => by try qring))
    (R.add_le_add (R.le_refl _) (R.le_trans (R.add_le_add (R.le_refl _) s3) ?_))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const E) (.const E)) (.const E))
    (e2 := .const (E + E + E)) fun v => Q.eqv_refl _)) (R.ofQ_le t)

namespace Cx

/-- **`‖∫ₐᵇ h‖ ≤ Re ∫ₐᵇ g`** for `‖h‖ ≤ Re g` on `[−M, M]` and `a ≤ b`. -/
theorem intI_dom {h g : R → Cx} {M : Nat} {ω ω' : Nat → Nat} (hh : UCI h M ω) (hg : UCI g M ω')
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (norm (h y)) (g y).re) :
    R.Le (norm (intI h hh ha hb)) (intI g hg ha hb).re :=
  R.integral_dom2 (reUCI hh) (imUCI hh) (reUCI hg) ha hb hab hB

theorem dsum_dom {f g : Nat → Cx} (h : ∀ n, R.Le (norm (f n)) (g n).re) :
    ∀ N, R.Le (norm (dsum f N)) (dsum g N).re
  | 0 => h 0
  | N + 1 => R.le_trans (norm_add_le _ _) (R.add_le_add (dsum_dom h N) (h _))

/-- **`‖Σ f‖ ≤ Re Σ g`** from the partial sums. -/
theorem dLim_dom {f g : Nat → Cx} {K j K' j' : Nat} (hf : DBound f K j) (hg : DBound g K' j')
    (h : ∀ N, R.Le (norm (dsum f N)) (dsum g N).re) : R.Le (norm (dLim f hf)) (dLim g hg).re := by
  refine R.le_of_le_add_small (c := 4) fun k => ?_
  have e1 := dLim_spec hf k (dμ K j k + dμ K' j' k) (Nat.le_add_right _ _)
  have e2 := dLim_spec hg k (dμ K j k + dμ K' j' k) (Nat.le_add_left _ _)
  have hN := h (dμ K j k + dμ K' j' k)
  generalize dμ K j k + dμ K' j' k = N at e1 e2 hN
  generalize dLim f hf = A at e1 ⊢
  generalize dLim g hg = B at e2 ⊢
  generalize dsum f N = F at e1 hN
  generalize dsum g N = G at e2 hN
  have n1 : R.Le (norm A) (norm (F + -A) + norm F) :=
    R.le_trans (R.le_of_eqv (norm_respects (show Eqv A (-(F + -A) + F) from
      ⟨RE.eqv [A.re, F.re] (e1 := .var 0) (e2 := .add (.neg (.add (.var 1) (.neg (.var 0)))) (.var 1))
        fun v => by qring,
       RE.eqv [A.im, F.im] (e1 := .var 0) (e2 := .add (.neg (.add (.var 1) (.neg (.var 0)))) (.var 1))
        fun v => by qring⟩))) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv (norm_neg _))
          (R.le_refl _)))
  have n2 : R.Le G.re (B.re + norm (G + -B)) :=
    R.le_trans (R.le_add_abs_sub B.re G.re) (R.add_le_add (R.le_refl _) (R.le_trans
      (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [B.re, G.re] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qring)) (R.abs_neg_eqv _)))
        (abs_re_le _)))
  refine R.le_trans n1 (R.le_trans (R.add_le_add e1 (R.le_trans hN n2)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [B.re, norm (G + -B)]
    (e1 := .add (.const (invSucc k + invSucc k)) (.add (.var 0) (.var 1)))
    (e2 := .add (.var 0) (.add (.const (invSucc k + invSucc k)) (.var 1))) fun v => by qring))
    (R.add_le_add (R.le_refl _) (R.le_trans (R.add_le_add (R.le_refl _) e2) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.const (invSucc k + invSucc k)))
    (e2 := .const (ofInt ((4 : Nat) : Int) * invSucc k)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]
      first | iring | (push_cast; iring)

/-- **`‖∫_0^∞ h‖ ≤ Re ∫_0^∞ g`** for `‖h(u)‖ ≤ Re g(u)` on `u ≥ 0`. -/
theorem HInt_dom {h g : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC h ω)
    (hD : RDecay h K) (hU' : LocUC g ω') (hD' : RDecay g K')
    (hB : ∀ u, R.Le (R.ofQ 0) u → R.Le (norm (h u)) (g u).re) :
    R.Le (norm (HInt h hU hD)) (HInt g hU' hD').re := by
  refine dLim_dom _ _ (dsum_dom fun n => ?_)
  exact intI_dom (pc_uc hU (argR_abs n)) (pc_uc hU' (argR_abs n)) q_abs0 q_abs1
    (by unfold Q.Le; decide) fun τ _ => hB _ (R.le_trans (R.ofQ_le (ofInt_nonneg n)) (argR_ge n τ))

end Cx

end TDLean.Constructive
