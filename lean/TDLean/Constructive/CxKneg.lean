/-
  TDLean.Constructive.CxKneg -- **D29 (Selberg): the negative side**.

  `H` is even (`HT_even`), so a θ-term at `−x` is the θ-term at `x` with `θ ↦ −θ` and `y ↦ −y` (`Cx.Hline_neg`).
  With `θ_{ab} = 2log b − 2log a` antisymmetric and `c_{ab}` symmetric, swapping the double sum gives
  **`K_y(−x) = K_{−y}(x)`** for the mollified kernel (`Cx.Kmol_negM`): the negative side is the positive side at
  height `−y`, and everything in W517–W528 holds there with `cos(−y) = cos y`, `|sin(−y)| = |sin y|`.
  Integrals over `[−X, 0]` reflect onto `[0, X]` (`Cx.intI_negside`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBlkK
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem θab_anti (a b : Nat) : R.Eqv (-θab a b) (θab b a) :=
  RE.eqv [R.lnat a, R.lnat b] (e1 := .neg (.add (.add (.var 1) (.var 1)) (.neg (.add (.var 0) (.var 0)))))
    (e2 := .add (.add (.var 0) (.var 0)) (.neg (.add (.var 1) (.var 1)))) fun _ => by simp only [RE.ev]; qeqA

theorem cMol_symm (β : Nat → R) (a b : Nat) : R.Eqv (cMol β a b) (cMol β b a) := by
  refine R.mul_respects (RE.eqv [β a, β b] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun _ => by
    simp only [RE.ev]; qeqA) (R.exp_respects ?_)
  exact RE.eqv [R.lnat a, R.lnat b] (e1 := .neg (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))))
    (e2 := .neg (.mul (.const (invSucc 1)) (.add (.var 1) (.var 0)))) fun _ => by simp only [RE.ev]; qeqA

/-- **`∫_{−X}^0 g = ∫_0^X g(−x)`.** -/
theorem intI_negside {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y))
    {X : Nat} (hX : X ≤ M) :
    Eqv (intI g hg (negmq_abs_le' hX) (zero_abs_le M))
      (intI (fun x => g (R.ofQ 0 + -x)) (uci_refl0 hg) (zero_abs_le M) (mq_abs_le' hX)) := by
  have q1 : Q.Eqv (0 - mq X) (-(mq X)) := by
    unfold Q.Eqv; show (0 + -mq X).num * ((-(mq X)).den : Int) = (-(mq X)).num * ((0 + -mq X).den : Int)
    simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  have q2 : Q.Eqv (0 - 0) (0 : Q) := by
    unfold Q.Eqv; show (0 + -0 : Q).num * ((0 : Q).den : Int) = (0 : Q).num * ((0 + -0 : Q).den : Int)
    simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; try iring
  have ha' : Q.Le (Q.abs (0 - mq X)) (mq M) := Q.le_trans (Q.le_of_eqv (Q.abs_respects q1)) (negmq_abs_le' hX)
  have hb' : Q.Le (Q.abs (0 - 0)) (mq M) := Q.le_trans (Q.le_of_eqv (Q.abs_respects q2)) (zero_abs_le M)
  exact eqv_symm (eqv_trans (intI_refl0 hg hge (ofInt_nonneg X) (zero_abs_le M) (mq_abs_le' hX) ha' hb')
    (intI_endpoints hg hg hge q1 q2 ha' hb' _ _))

section Kn
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)

include hy hm hA hy1 in
/-- **A θ-term at `−x`.** -/
theorem Hline_neg (yq : Q) (hyq : Q.Le (Q.abs (-yq)) y1) (θ x : R) (hx : R.Le (R.abs (x + θ)) (R.ofQ (mq A'))) :
    Eqv (Hline A hy0 hcos yq θ (-x)) (Hline A hy0 hcos (-yq) (-θ) x) := by
  have hre : R.Le (R.abs (x + -(-θ))) (R.ofQ (mq A')) := R.le_of_eqv_of_le (R.abs_respects (RE.eqv [x, θ]
    (e1 := .add (.var 0) (.neg (.neg (.var 1)))) (e2 := .add (.var 0) (.var 1)) fun _ => by simp only [RE.ev]; qeqA)) hx
  have him : R.Le (R.abs (R.ofQ (-yq))) (R.ofQ y1) := R.le_of_eqv_of_le (R.abs_ofQ_eqv _) (R.ofQ_le hyq)
  have hE := HT_even A hy0 hcos hy hm hA hy1 (u := ⟨x + -(-θ), R.ofQ (-yq)⟩) hre him
  refine eqv_trans (HT_resp A hy0 hcos ?_) hE
  exact ⟨RE.eqv [x, θ] (e1 := .add (.neg (.var 0)) (.neg (.var 1))) (e2 := .neg (.add (.var 0) (.neg (.neg (.var 1)))))
      fun _ => by simp only [RE.ev]; qeqA,
    RE.eqv [] (e1 := .const yq) (e2 := .neg (.const (-yq))) fun _ => by simp only [RE.ev]; qeqA⟩

include hy hm hA hy1 in
theorem Kmol_neg (yq : Q) (hyq : Q.Le (Q.abs (-yq)) y1) (c θ : Nat → Nat → R) (N : Nat) (x : R)
    (hx : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (x + θ a b)) (R.ofQ (mq A'))) :
    Eqv (Kmol A hy0 hcos yq c θ N (-x)) (Kmol A hy0 hcos (-yq) c (fun a b => -θ a b) N x) :=
  dsum_congr_le N fun a ha => dsum_congr_le N fun b hb => mul_respects (eqv_refl _)
    (Hline_neg A hy0 hcos hy hm hA hy1 yq hyq (θ a b) x (hx a b ha hb))

/-- **Swapping the double sum.** -/
theorem Kmol_swap (yq : Q) (c c' θ θ' : Nat → Nat → R) (N : Nat) (hc : ∀ a b, R.Eqv (c' a b) (c b a))
    (hθ : ∀ a b, R.Eqv (θ' a b) (θ b a)) (x : R) :
    Eqv (Kmol A hy0 hcos yq c' θ' N x) (Kmol A hy0 hcos yq c θ N x) := by
  refine eqv_trans (dsum_congr_le N fun a _ => dsum_congr_le N fun b _ => mul_respects (ofR_respects' (hc a b))
    (HT_resp A hy0 hcos (show Eqv (⟨x + -θ' a b, R.ofQ yq⟩ : Cx) ⟨x + -θ b a, R.ofQ yq⟩ from
      ⟨R.add_respects (R.eqv_refl _) (R.neg_respects (hθ a b)), R.eqv_refl _⟩))) ?_
  exact dsum_swap (fun a b => ofR (c b a) * Hline A hy0 hcos yq (θ b a) x) N N

include hy hm hA hy1 in
/-- **`K_y(−x) = K_{−y}(x)`** for the mollified kernel. -/
theorem Kmol_negM (yq : Q) (hyq : Q.Le (Q.abs (-yq)) y1) (β : Nat → R) (N : Nat) (x : R)
    (hx : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (x + θab a b)) (R.ofQ (mq A'))) :
    Eqv (Kmol A hy0 hcos yq (cMol β) (fun a b => θab a b) N (-x)) (Kmol A hy0 hcos (-yq) (cMol β) (fun a b => θab a b) N x) :=
  eqv_trans (Kmol_neg A hy0 hcos hy hm hA hy1 yq hyq _ _ N x hx)
    (Kmol_swap A hy0 hcos (-yq) _ _ _ _ N (fun a b => cMol_symm β a b) (fun a b => θab_anti a b) x)

end Kn

end Cx

end TDLean.Constructive
