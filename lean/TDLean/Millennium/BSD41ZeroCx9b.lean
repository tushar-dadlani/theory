/-
  TDLean.Millennium.BSD41ZeroCx9b -- **the cocycle step** (continuation of `BSD41ZeroCx9`), choice-free.

  * `stepAlgZ41f`: for `m = X/Y` and `m′ = (2kX − Y)/(2X)`, `−i m′ = 1/(2(−i m)) − k i`;
  * `coreZ41f`: hence `G(m′) = iᵏ(Φ − G(m))` (shift rule and Fricke rule);
  * `cocBaseZ41f`, `cocStepZ41f`: the cocycle `CocZ41f` for `(2k, −1, 2, 0)` and its propagation.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx9

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-- `cering`, tolerant of goals that close before `ring`. -/
macro "ceringZ41f" : tactic =>
  `(tactic| ((simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]) <;> push_cast <;> ring))

/-! ## Gaussian integers -/

/-- `−v`. -/
def negGZ41f (v : K41.GI) : K41.GI := (-v.1, -v.2)

theorem gZ41_negZ41f (v : K41.GI) : Eqv (gZ41 (negGZ41f v)) (-(gZ41 v)) :=
  ⟨RE.eqv [] (e1 := .const (ofInt (-v.1))) (e2 := .neg (.const (ofInt v.1))) fun w => by
      simp only [RE.ev]; unfold Q.Eqv ofInt; (simp only [neg_num, neg_den]) <;> push_cast <;> ring,
   RE.eqv [] (e1 := .const (ofInt (-v.2))) (e2 := .neg (.const (ofInt v.2))) fun w => by
      simp only [RE.ev]; unfold Q.Eqv ofInt; (simp only [neg_num, neg_den]) <;> push_cast <;> ring⟩

theorem gZ41_omZ41f (v : K41.GI) : Eqv (gZ41 (1 - v.1, -v.2)) (ofR (R.ofQ 1) + -(gZ41 v)) :=
  ⟨RE.eqv [] (e1 := .const (ofInt (1 - v.1))) (e2 := .add (.const 1) (.neg (.const (ofInt v.1)))) fun w => by
      simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den, neg_num, neg_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast <;> ring,
   RE.eqv [] (e1 := .const (ofInt (-v.2))) (e2 := .add (.const 0) (.neg (.const (ofInt v.2)))) fun w => by
      simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast <;> ring⟩

/-! ## The algebra of one step -/

theorem stepAlgZ41f (J : Nat) (k : Int) {u m' X Y P Q : Cx} (hu : DZ41 J u) (huX : Eqv u (-(I * (X * Q))))
    (hXP : Eqv (X * P) (ofR (R.ofQ 1))) (hYQ : Eqv (Y * Q) (ofR (R.ofQ 1)))
    (hm : Eqv m' ((ofR (R.ofQ (ofInt (2 * k))) * X + -Y) * (ofR (R.ofQ (invSucc 1)) * P))) :
    Eqv (wZ41f m') (ivZ41 J u + -(ofR (R.ofQ (ofInt k)) * I)) := by
  have h1 : Eqv (clZ41 J u * (I * (Y * P))) (ofR (R.ofQ 1)) := by
    refine eqv_trans (mul_respects (eqv_trans (clZ41_fix hu) huX) (eqv_refl _)) (eqv_trans ?_
      (eqv_trans (mul_respects hXP hYQ) (one_mul_eqv _)))
    exact CE.eqv [X, Q, Y, P] (e1 := .mul (.neg (.mul .ci (.mul (.var 0) (.var 1)))) (.mul .ci (.mul (.var 2) (.var 3))))
      (e2 := .mul (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))) (fun v => by ceringZ41f) (fun v => by ceringZ41f)
  have hiv : Eqv (ivZ41 J u) (ofR (R.ofQ (invSucc 1)) * (I * (Y * P))) :=
    mul_respects (eqv_refl _) (invUniqZ41f _ h1)
  refine eqv_trans (wZ_eqvZ41f m') (eqv_trans (neg_respects (mul_respects (eqv_refl _) hm)) ?_)
  refine eqv_trans ?_ (add_respects (eqv_symm hiv) (eqv_refl _))
  have e1 : Eqv (-(I * ((ofR (R.ofQ (ofInt (2 * k))) * X + -Y) * (ofR (R.ofQ (invSucc 1)) * P))))
      (-((I * (ofR (R.ofQ (ofInt (2 * k))) * ofR (R.ofQ (invSucc 1)))) * (X * P)) +
        ofR (R.ofQ (invSucc 1)) * (I * (Y * P))) :=
    CE.eqv [X, Y, P] (e1 := .neg (.mul .ci (.mul (.add (.mul (.const (ofInt (2 * k))) (.var 0)) (.neg (.var 1)))
        (.mul (.const (invSucc 1)) (.var 2)))))
      (e2 := .add (.neg (.mul (.mul .ci (.mul (.const (ofInt (2 * k))) (.const (invSucc 1)))) (.mul (.var 0) (.var 2))))
        (.mul (.const (invSucc 1)) (.mul .ci (.mul (.var 1) (.var 2))))) (fun v => by ceringZ41f) (fun v => by ceringZ41f)
  refine eqv_trans e1 (eqv_trans (add_respects (neg_respects (mul_respects (eqv_refl _) hXP)) (eqv_refl _)) ?_)
  exact CE.eqv [Y * P] (e1 := .add (.neg (.mul (.mul .ci (.mul (.const (ofInt (2 * k))) (.const (invSucc 1))))
      (.const 1))) (.mul (.const (invSucc 1)) (.mul .ci (.var 0))))
    (e2 := .add (.mul (.const (invSucc 1)) (.mul .ci (.var 0))) (.neg (.mul (.const (ofInt k)) .ci)))
    (fun v => by ceringZ41f) (fun v => by ceringZ41f)

section Coc

variable {a : Nat → Int} {B : Nat} (hc : CBd a B) (ha4 : ∀ m, a (m + 1) = 0 ∨ (m + 1) % 4 = 1) {Φ : Cx}
  (hFr : FrickeZ41 a hc Φ)

include ha4 hFr in
/-- **One step of the recursion**: `G(m′) = iᵏ(Φ − G(m))` when `−i m′ = 1/(2(−i m)) − k i`. -/
theorem coreZ41f (u m' : Cx) (J k1 : Nat) (k : Int) (hu : DZ41 J u)
    (he : Eqv (wZ41f m') (ivZ41 J u + -(ofR (R.ofQ (ofInt k)) * I)))
    (hk1 : R.Le (R.ofQ (invSucc k1)) m'.im) :
    Eqv (RZ41 a hc k1 (wZ41f m')) (gZ41 (K41.ipow k) * (Φ + -RZ41 a hc J u)) := by
  have hre : R.Eqv (wZ41f m').re (ivZ41 J u).re :=
    R.eqv_trans he.1 (RE.eqv [(ivZ41 J u).re]
      (e1 := .add (.var 0) (.neg (.add (.mul (.const (ofInt k)) (.const 0)) (.neg (.mul (.const 0) (.const 1))))))
      (e2 := .var 0) fun v => by qrc)
  have hk1' : DZ41 k1 (ivZ41 J u) := R.le_trans hk1 (R.le_of_eqv hre)
  have F := hFr u J k1 hu hk1'
  refine eqv_trans (RZ41_respects a hc k1 he) (eqv_trans (RZ41_shiftInt hc ha4 k k1 (ivZ41 J u))
    (mul_respects (eqv_refl _) ?_))
  refine eqv_trans ?_ (add_respects F (eqv_refl _))
  exact CE.eqv [RZ41 a hc k1 (ivZ41 J u), RZ41 a hc J u] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (fun v => by ceringZ41f) (fun v => by ceringZ41f)

/-- **The cocycle** for the Möbius data `(A, B, C, D)`, unit `ρ` and value `v`. -/
def CocZ41f (Φ : Cx) (A B C D : Int) (hC : C ≠ 0) (ρ v : K41.GI) : Prop :=
  ∀ (σ : Cx) (j k1 k2 : Nat), R.Le (R.ofQ (invSucc j)) σ.im →
    R.Le (R.ofQ (invSucc k1)) (mobZ41f A B C D hC j σ).im → R.Le (R.ofQ (invSucc k2)) σ.im →
    Eqv (RZ41 a hc k1 (wZ41f (mobZ41f A B C D hC j σ))) (gZ41 ρ * RZ41 a hc k2 (wZ41f σ) + gZ41 v * Φ)

include ha4 hFr in
/-- **The base**: `G(k − 1/(2σ)) = −iᵏ G(σ) + iᵏ Φ`. -/
theorem cocBaseZ41f (k : Int) (h2 : (2 : Int) ≠ 0) :
    CocZ41f hc Φ (2 * k) (-1) 2 0 h2 (negGZ41f (K41.ipow k)) (K41.ipow k) := by
  intro σ j k1 k2 hσ hk1 hk2
  have hfix := zc_fixZ41f hσ
  have apS : Apart0 (zcZ41f j σ) := ⟨j, R.le_trans (zc_imZ41f j σ) (R.le_trans (R.le_abs_self' _) (abs_im_le _))⟩
  have hSP := mul_inv (zcZ41f j σ) apS
  have hY : Eqv ((ofZ 2 * zcZ41f j σ + ofZ 0) * (ofR (R.ofQ (invSucc 1)) * inv (zcZ41f j σ) apS)) (ofR (R.ofQ 1)) :=
    eqv_trans (CE.eqv [zcZ41f j σ, inv (zcZ41f j σ) apS]
      (e1 := .mul (.add (.mul (.const (ofInt 2)) (.var 0)) (.const (ofInt 0))) (.mul (.const (invSucc 1)) (.var 1)))
      (e2 := .mul (.var 0) (.var 1)) (fun v => by ceringZ41f) (fun v => by ceringZ41f)) hSP
  have hm : Eqv (mobZ41f (2 * k) (-1) 2 0 h2 j σ) ((ofR (R.ofQ (ofInt (2 * k))) * zcZ41f j σ + -(ofR (R.ofQ 1))) *
      (ofR (R.ofQ (invSucc 1)) * inv (zcZ41f j σ) apS)) :=
    mul_respects (CE.eqv [zcZ41f j σ] (e1 := .add (.mul (.const (ofInt (2 * k))) (.var 0)) (.const (ofInt (-1))))
      (e2 := .add (.mul (.const (ofInt (2 * k))) (.var 0)) (.neg (.const 1))) (fun v => by ceringZ41f)
      (fun v => by ceringZ41f)) (invUniqZ41f _ hY)
  have huX : Eqv (wZ41f σ) (-(I * (zcZ41f j σ * ofR (R.ofQ 1)))) :=
    eqv_trans (wZ_eqvZ41f σ) (neg_respects (mul_respects (eqv_refl _) (eqv_trans (eqv_symm hfix)
      (eqv_symm (mul_one_eqv _)))))
  have he := stepAlgZ41f j k (u := wZ41f σ) hσ huX hSP (mul_one_eqv _) hm
  refine eqv_trans (coreZ41f hc ha4 hFr _ _ j k1 k hσ he hk1) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects
    (RZ41_indep hc (w := wZ41f σ) hσ hk2)))) ?_
  refine eqv_symm (eqv_trans (add_respects (mul_respects (gZ41_negZ41f _) (eqv_refl _)) (eqv_refl _)) ?_)
  exact CE.eqv [gZ41 (K41.ipow k), RZ41 a hc k2 (wZ41f σ), Φ]
    (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.var 0) (.add (.var 2) (.neg (.var 1)))) (fun v => by ceringZ41f) (fun v => by ceringZ41f)

include ha4 hFr in
/-- **The step**: the cocycle for `(A, B, C, D)` gives it for `(2kA − C, 2kB − D, 2A, 2B)`. -/
theorem cocStepZ41f {A B C D : Int} {hC : C ≠ 0} {ρ v : K41.GI} (hcoc : CocZ41f hc Φ A B C D hC ρ v)
    (hA : A ≠ 0) (hdet : 0 < A * D - B * C) (k : Int) (hC' : 2 * A ≠ 0) :
    CocZ41f hc Φ (2 * k * A - C) (2 * k * B - D) (2 * A) (2 * B) hC'
      (K41.gmul (negGZ41f (K41.ipow k)) ρ) (K41.gmul (K41.ipow k) (1 - v.1, -v.2)) := by
  intro σ j k1 k2 hσ hk1 hk2
  have apX : Apart0 (ofZ A * zcZ41f j σ + ofZ B) := ⟨j, apLinZ41f A B hA _ (zc_imZ41f j σ)⟩

  have hXP := mul_inv _ apX
  have hYQ := mul_inv (ofZ C * zcZ41f j σ + ofZ D) ⟨j, apLinZ41f C D hC _ (zc_imZ41f j σ)⟩
  have hm0 := mob_imZ41f A B C D hC j σ hσ hdet
  have hY : Eqv ((ofZ (2 * A) * zcZ41f j σ + ofZ (2 * B)) * (ofR (R.ofQ (invSucc 1)) *
      inv (ofZ A * zcZ41f j σ + ofZ B) apX)) (ofR (R.ofQ 1)) :=
    eqv_trans (CE.eqv [zcZ41f j σ, inv (ofZ A * zcZ41f j σ + ofZ B) apX]
      (e1 := .mul (.add (.mul (.const (ofInt (2 * A))) (.var 0)) (.const (ofInt (2 * B)))) (.mul (.const (invSucc 1)) (.var 1)))
      (e2 := .mul (.add (.mul (.const (ofInt A)) (.var 0)) (.const (ofInt B))) (.var 1))
      (fun v => by ceringZ41f) (fun v => by ceringZ41f)) hXP
  have hm : Eqv (mobZ41f (2 * k * A - C) (2 * k * B - D) (2 * A) (2 * B) hC' j σ)
      ((ofR (R.ofQ (ofInt (2 * k))) * (ofZ A * zcZ41f j σ + ofZ B) + -(ofZ C * zcZ41f j σ + ofZ D)) *
        (ofR (R.ofQ (invSucc 1)) * inv (ofZ A * zcZ41f j σ + ofZ B) apX)) :=
    mul_respects (CE.eqv [zcZ41f j σ]
      (e1 := .add (.mul (.const (ofInt (2 * k * A - C))) (.var 0)) (.const (ofInt (2 * k * B - D))))
      (e2 := .add (.mul (.const (ofInt (2 * k))) (.add (.mul (.const (ofInt A)) (.var 0)) (.const (ofInt B))))
        (.neg (.add (.mul (.const (ofInt C)) (.var 0)) (.const (ofInt D)))))
      (fun v => by ceringZ41f) (fun v => by ceringZ41f)) (invUniqZ41f _ hY)
  have huX : Eqv (wZ41f (mobZ41f A B C D hC j σ))
      (-(I * ((ofZ A * zcZ41f j σ + ofZ B) * inv (ofZ C * zcZ41f j σ + ofZ D) ⟨j, apLinZ41f C D hC _ (zc_imZ41f j σ)⟩))) :=
    wZ_eqvZ41f _
  have he := stepAlgZ41f (jmZ41f C D j σ) k (u := wZ41f (mobZ41f A B C D hC j σ)) hm0 huX hXP hYQ hm
  refine eqv_trans (coreZ41f hc ha4 hFr (wZ41f (mobZ41f A B C D hC j σ)) _ (jmZ41f C D j σ) k1 k hm0 he hk1) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects
    (hcoc σ j _ k2 hσ hm0 hk2)))) ?_
  refine eqv_symm (eqv_trans (add_respects (mul_respects (eqv_trans (gZ41_gmul _ _)
    (mul_respects (gZ41_negZ41f _) (eqv_refl _))) (eqv_refl _)) (mul_respects (eqv_trans (gZ41_gmul _ _)
      (mul_respects (eqv_refl _) (gZ41_omZ41f v))) (eqv_refl _))) ?_)
  exact CE.eqv [gZ41 (K41.ipow k), gZ41 ρ, gZ41 v, RZ41 a hc k2 (wZ41f σ), Φ]
    (e1 := .add (.mul (.mul (.neg (.var 0)) (.var 1)) (.var 3)) (.mul (.mul (.var 0) (.add (.const 1) (.neg (.var 2)))) (.var 4)))
    (e2 := .mul (.var 0) (.add (.var 4) (.neg (.add (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 4))))))
    (fun v => by ceringZ41f) (fun v => by ceringZ41f)

end Coc

end TDLean.Millennium.BSD.MCx
