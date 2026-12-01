/-
  TDLean.Millennium.BSD41ZeroCx9d -- **the cusp limits with explicit moduli**, choice-free.

  * `cocNegZ41f`: the cocycle is unchanged by `(A, B, C, D) ↦ (−A, −B, −C, −D)`, so `C > 0` may be assumed;
  * `mob_sigZ41f`: the point `σ = −D/c + i(AD − Bc)/(c² t)` is mapped to `A/c + it`;
  * `cuspEstZ41f`: `‖G(A/c + it) − vΦ‖ = ‖ρ G(σ)‖ ≤ 16B/(Y+1)² ≤ 1/(e+1)` for `t ≤ 1/(c²(Y+1)+1)`,
    `Y = 16B(e+1)`;
  * **`cuspZ41`**: for `kapO fuel p (n+1) = some v`: `‖G(p/(n+1) + it) − vΦ‖ ≤ 1/(e+1)` for small `t`;
  * **`cusp41Z41`**: the forty cusps `4a/41`, values `κ(4a/41)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx9c

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-- `cering`, tolerant of goals that close before `ring`. -/
macro "ceringZ41h" : tactic =>
  `(tactic| ((simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]) <;> push_cast <;> ring))

/-! ## Changing the sign of the Möbius data -/

theorem mobNegZ41f (A B C D : Int) (hC : C ≠ 0) (hC' : -C ≠ 0) (j : Nat) (σ : Cx) :
    Eqv (mobZ41f (-A) (-B) (-C) (-D) hC' j σ) (mobZ41f A B C D hC j σ) := by
  have hYQ := mul_inv (ofZ C * zcZ41f j σ + ofZ D) ⟨j, apLinZ41f C D hC _ (zc_imZ41f j σ)⟩
  have h1 : Eqv ((ofZ (-C) * zcZ41f j σ + ofZ (-D)) *
      -(inv (ofZ C * zcZ41f j σ + ofZ D) ⟨j, apLinZ41f C D hC _ (zc_imZ41f j σ)⟩)) (ofR (R.ofQ 1)) :=
    eqv_trans (CE.eqv [zcZ41f j σ, inv (ofZ C * zcZ41f j σ + ofZ D) ⟨j, apLinZ41f C D hC _ (zc_imZ41f j σ)⟩]
      (e1 := .mul (.add (.mul (.const (ofInt (-C))) (.var 0)) (.const (ofInt (-D)))) (.neg (.var 1)))
      (e2 := .mul (.add (.mul (.const (ofInt C)) (.var 0)) (.const (ofInt D))) (.var 1))
      (fun v => by ceringZ41h) (fun v => by ceringZ41h)) hYQ
  refine eqv_trans (mul_respects (eqv_refl _) (invUniqZ41f _ h1)) ?_
  exact CE.eqv [zcZ41f j σ, inv (ofZ C * zcZ41f j σ + ofZ D) ⟨j, apLinZ41f C D hC _ (zc_imZ41f j σ)⟩]
    (e1 := .mul (.add (.mul (.const (ofInt (-A))) (.var 0)) (.const (ofInt (-B)))) (.neg (.var 1)))
    (e2 := .mul (.add (.mul (.const (ofInt A)) (.var 0)) (.const (ofInt B))) (.var 1))
    (fun v => by ceringZ41h) (fun v => by ceringZ41h)

theorem cocNegZ41f {a : Nat → Int} {B : Nat} (hc : CBd a B) {Φ : Cx} {A B' C D : Int} {hC : C ≠ 0}
    {ρ v : K41.GI} (hcoc : CocZ41f hc Φ A B' C D hC ρ v) (hC' : -C ≠ 0) :
    CocZ41f hc Φ (-A) (-B') (-C) (-D) hC' ρ v := fun σ j k1 k2 hσ hk1 hk2 => by
  have e := mobNegZ41f A B' C D hC hC' j σ
  exact eqv_trans (RZ41_respects a hc k1 (wZ_respectsZ41f e)) (hcoc σ j k1 k2 hσ (R.le_trans hk1 (R.le_of_eqv e.2)) hk2)

/-! ## The preimage of `A/c + it` -/

theorem invHighZ41f {t V : R} (hTV : R.Eqv (t * V) (R.ofQ 1)) (hV0 : R.Le (R.ofQ 0) V) {T : Nat}
    (ht : R.Le t (R.ofQ (invSucc T))) : R.Le (R.ofQ (mq (T + 1))) V := by
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .const (mq (T + 1)))
    (e2 := .mul (.const (mq (T + 1))) (.const 1)) fun v => by qrc) (R.mul_respects (R.eqv_refl _) (R.eqv_symm hTV))))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg ht hV0)) (R.le_of_eqv ?_))
  exact RE.eqv [V] (e1 := .mul (.const (mq (T + 1))) (.mul (.const (invSucc T)) (.var 0))) (e2 := .var 0)
    fun v => by simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
      invSucc]; push_cast; ring

/-- `−D/c`. -/
abbrev s1Z41f (D : Int) (c : Nat) (hc0 : 0 < c) : Q := ⟨-D, c, hc0⟩
/-- `(AD − Bc)/c²`. -/
abbrev s2Z41f (A B D : Int) (c : Nat) (hc0 : 0 < c) : Q := ⟨A * D - B * c, c * c, Nat.mul_pos hc0 hc0⟩

/-- The preimage `σ = −D/c + i(AD − Bc)V/c²` (`V = 1/t`). -/
abbrev sigZ41f (A B D : Int) (c : Nat) (hc0 : 0 < c) (V : R) : Cx :=
  ofR (R.ofQ (s1Z41f D c hc0)) + I * (ofR (R.ofQ (s2Z41f A B D c hc0)) * ofR V)

theorem sig_imZ41f (A B D : Int) (c : Nat) (hc0 : 0 < c) (V : R) :
    R.Eqv (sigZ41f A B D c hc0 V).im (R.ofQ (s2Z41f A B D c hc0) * V) :=
  RE.eqv [V] (e1 := .add (.const 0) (.add (.mul (.const 0) (.add (.mul (.const (s2Z41f A B D c hc0)) (.const 0))
      (.mul (.const 0) (.var 0)))) (.mul (.const 1) (.add (.mul (.const (s2Z41f A B D c hc0)) (.var 0))
        (.neg (.mul (.const 0) (.const 0)))))))
    (e2 := .mul (.const (s2Z41f A B D c hc0)) (.var 0)) fun v => by qrc

/-- **`mob σ = A/c + it`.** -/
theorem mob_sigZ41f (A B D : Int) {c : Nat} (hc0 : 0 < c) (hC : (c : Int) ≠ 0) {t V : R}
    (hTV : R.Eqv (t * V) (R.ofQ 1)) (j : Nat) (hσ : R.Le (R.ofQ (invSucc j)) (sigZ41f A B D c hc0 V).im) :
    Eqv (mobZ41f A B c D hC j (sigZ41f A B D c hc0 V)) (ofR (R.ofQ ⟨A, c, hc0⟩) + I * ofR t) := by
  have hfix := zc_fixZ41f hσ
  have hYQ := mul_inv (ofZ (c : Int) * zcZ41f j (sigZ41f A B D c hc0 V) + ofZ D)
    ⟨j, apLinZ41f c D hC _ (zc_imZ41f j _)⟩
  have hTV' : Eqv (ofR t * ofR V) (ofR (R.ofQ 1)) := eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' hTV)
  have hX : Eqv (ofZ A * sigZ41f A B D c hc0 V + ofZ B)
      ((ofR (R.ofQ ⟨A, c, hc0⟩) + I * ofR t) * (ofZ (c : Int) * sigZ41f A B D c hc0 V + ofZ D) +
        ofR (R.ofQ ⟨A * D - B * c, c, hc0⟩) * (ofR t * ofR V + -(ofR (R.ofQ 1)))) :=
    CE.eqv [ofR t, ofR V]
      (e1 := .add (.mul (.const (ofInt A)) (.add (.const (s1Z41f D c hc0)) (.mul .ci (.mul (.const (s2Z41f A B D c hc0))
        (.var 1))))) (.const (ofInt B)))
      (e2 := .add (.mul (.add (.const ⟨A, c, hc0⟩) (.mul .ci (.var 0))) (.add (.mul (.const (ofInt (c : Int)))
        (.add (.const (s1Z41f D c hc0)) (.mul .ci (.mul (.const (s2Z41f A B D c hc0)) (.var 1))))) (.const (ofInt D))))
        (.mul (.const ⟨A * D - B * c, c, hc0⟩) (.add (.mul (.var 0) (.var 1)) (.neg (.const 1)))))
      (fun v => by ceringZ41h) (fun v => by ceringZ41h)
  set Q0 := inv (ofZ (c : Int) * zcZ41f j (sigZ41f A B D c hc0 V) + ofZ D) ⟨j, apLinZ41f c D hC _ (zc_imZ41f j _)⟩
  set zt := ofR (R.ofQ ⟨A, c, hc0⟩) + I * ofR t
  have hY : Eqv (ofZ (c : Int) * sigZ41f A B D c hc0 V + ofZ D) (ofZ (c : Int) * zcZ41f j (sigZ41f A B D c hc0 V) + ofZ D) :=
    add_respects (mul_respects (eqv_refl _) (eqv_symm hfix)) (eqv_refl _)
  show Eqv ((ofZ A * zcZ41f j (sigZ41f A B D c hc0 V) + ofZ B) * Q0) zt
  refine eqv_trans (mul_respects (eqv_trans (add_respects (mul_respects (eqv_refl _) hfix) (eqv_refl _))
    (eqv_trans hX (add_respects (mul_respects (eqv_refl _) hY) (mul_respects (eqv_refl _)
      (add_respects hTV' (eqv_refl _)))))) (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [zt, ofZ (c : Int) * zcZ41f j (sigZ41f A B D c hc0 V) + ofZ D, Q0]
    (e1 := .mul (.add (.mul (.var 0) (.var 1)) (.mul (.const ⟨A * D - B * c, c, hc0⟩) (.add (.const 1) (.neg (.const 1)))))
      (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) (fun v => by ceringZ41h) (fun v => by ceringZ41h)) ?_
  exact eqv_trans (mul_respects (eqv_refl _) hYQ) (mul_one_eqv _)

/-! ## The estimate -/

theorem zt_imZ41f (x : Q) (t : R) : R.Eqv (ofR (R.ofQ x) + I * ofR t).im t :=
  RE.eqv [t] (e1 := .add (.const 0) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))) (e2 := .var 0)
    fun v => by qrc

theorem hfinZ41f (B e : Nat) :
    Q.Le (1 * (mq (16 * B) * (invSucc (16 * B * (e + 1)) * invSucc (16 * B * (e + 1))))) (invSucc e) := by
  have h1 : 16 * B * (e + 1) ≤ (16 * B * (e + 1) + 1) * (16 * B * (e + 1) + 1) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_self _)
  unfold Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  have h2 : ((16 * B * (e + 1) : Nat) : Int) ≤ (((16 * B * (e + 1) + 1) * (16 * B * (e + 1) + 1) : Nat) : Int) :=
    Int.ofNat_le.2 h1
  push_cast at h2 ⊢
  generalize (B : Int) = b at h2 ⊢
  generalize (e : Int) = f at h2 ⊢
  have e1 : 1 * (16 * b * 1) * (f + 1) = 16 * b * (f + 1) := by ring
  have e2 : 1 * (1 * (1 * ((16 * b * (f + 1) + 1) * (16 * b * (f + 1) + 1)))) =
      (16 * b * (f + 1) + 1) * (16 * b * (f + 1) + 1) := by ring
  rw [e1, e2]; exact h2

theorem hqZ41f (c Y : Nat) (hc0 : 0 < c) :
    Q.Le (mq (Y + 1)) ((⟨1, c * c, Nat.mul_pos hc0 hc0⟩ : Q) * mq (c * c * (Y + 1) + 1)) := by
  unfold Q.Le mq ofInt
  simp only [mul_num, mul_den]
  have h : ((Y + 1) * (c * c) : Nat) ≤ (c * c * (Y + 1) + 1 : Nat) := by
    rw [Nat.mul_comm]; exact Nat.le_succ _
  have h2 := Int.ofNat_le.2 h
  push_cast at h2 ⊢
  have e1 : ((Y : Int) + 1) * ((c : Int) * c * 1) = ((Y : Int) + 1) * ((c : Int) * c) := by ring
  have e2 : 1 * ((c : Int) * c * ((Y : Int) + 1) + 1) * 1 = (c : Int) * c * ((Y : Int) + 1) + 1 := by ring
  rw [e1, e2]; exact h2

theorem hxqZ41f {A p : Int} {c n : Nat} (hc0 : 0 < c) (hx : A * ((n : Int) + 1) = (c : Int) * p) :
    Q.Eqv (-(ofInt p * invSucc n)) (-(⟨A, c, hc0⟩ : Q)) := by
  unfold Q.Eqv ofInt invSucc
  simp only [neg_num, neg_den, mul_num, mul_den]
  push_cast
  linear_combination hx

theorem one_le_mqZ41f (N : Nat) : Q.Le (invSucc 0) (mq (N + 1)) := by
  unfold Q.Le invSucc mq ofInt; show (1 : Int) * 1 ≤ ((N + 1 : Nat) : Int) * ((0 + 1 : Nat) : Int); push_cast; omega

/-- **The cusp estimate** for Möbius data with `C = c > 0`. -/
theorem cuspEstZ41f {a : Nat → Int} {B : Nat} (hc : CBd a B) {Φ : Cx} {A B' C D : Int} {c : Nat}
    (hcC : C = c) (hc0 : 0 < c) {hC : C ≠ 0} {ρ v : K41.GI} (hcoc : CocZ41f hc Φ A B' C D hC ρ v)
    (hU : UnitZ41f ρ) (hdet : 0 < A * D - B' * C) {p : Int} {n : Nat} (hx : A * ((n : Int) + 1) = C * p)
    (e : Nat) : ∃ T : Nat, ∀ (t : R) (k : Nat), R.Le (R.ofQ (invSucc k)) t → R.Le t (R.ofQ (invSucc T)) →
      R.Le (norm (RZ41 a hc k ⟨t, R.ofQ (-(ofInt p * invSucc n))⟩ + -(gZ41 v * Φ))) (R.ofQ (invSucc e)) := by
  subst hcC
  refine ⟨c * c * (16 * B * (e + 1) + 1), fun t k hk ht => ?_⟩
  have tpb := R.posBound_of_ge k hk
  have hTV := R.mul_inv t tpb
  have hV0 := R.inv_nonneg t tpb
  have hV := invHighZ41f hTV hV0 ht
  generalize R.inv t tpb = V at hTV hV0 hV
  have hs2 : Q.Le ⟨1, c * c, Nat.mul_pos hc0 hc0⟩ (s2Z41f A B' D c hc0) := by
    unfold Q.Le
    show 1 * ((c * c : Nat) : Int) ≤ (A * D - B' * c) * ((c * c : Nat) : Int)
    exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  have hs2' : Q.Le 0 ⟨1, c * c, Nat.mul_pos hc0 hc0⟩ := by
    unfold Q.Le; show (0 : Int) * ((c * c : Nat) : Int) ≤ 1 * 1; rw [Int.zero_mul]; decide
  have hIm : R.Le (R.ofQ (mq (16 * B * (e + 1) + 1))) (sigZ41f A B' D c hc0 V).im :=
    R.le_trans (R.ofQ_le (hqZ41f c _ hc0)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))
      (R.le_trans (rmul_le2 (R.ofQ_le hs2) hV (R.ofQ_le (Q.le_trans hs2' hs2)) (R.ofQ_le (ofInt_nonneg _)))
        (R.le_of_eqv (R.eqv_symm (sig_imZ41f A B' D c hc0 V)))))
  have hσ0 : R.Le (R.ofQ (invSucc 0)) (sigZ41f A B' D c hc0 V).im :=
    R.le_trans (R.ofQ_le (one_le_mqZ41f _)) hIm
  have hmob := mob_sigZ41f A B' D hc0 hC hTV 0 hσ0
  have hk1 : R.Le (R.ofQ (invSucc k)) (mobZ41f A B' c D hC 0 (sigZ41f A B' D c hc0 V)).im :=
    R.le_trans hk (R.le_of_eqv (R.eqv_symm (R.eqv_trans hmob.2 (zt_imZ41f _ t))))
  have H := hcoc _ 0 k 0 hσ0 hk1 hσ0
  have htw : Eqv (⟨t, R.ofQ (-(ofInt p * invSucc n))⟩ : Cx) (wZ41f (ofR (R.ofQ ⟨A, c, hc0⟩) + I * ofR t)) :=
    ⟨R.eqv_symm (zt_imZ41f _ t), R.eqv_trans (RE.eqv [] (e1 := .const (-(ofInt p * invSucc n)))
      (e2 := .const (-(⟨A, c, hc0⟩ : Q))) fun _ => hxqZ41f hc0 hx) (RE.eqv [t] (e1 := .const (-(⟨A, c, hc0⟩ : Q)))
        (e2 := .neg (.add (.const ⟨A, c, hc0⟩) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))))
        fun v => by qrc)⟩
  have hR := eqv_trans (RZ41_respects a hc k (eqv_trans htw (wZ_respectsZ41f (eqv_symm hmob)))) H
  have hD := RZ41_decay hc (16 * B * (e + 1)) 0 (wZ41f (sigZ41f A B' D c hc0 V)) hIm
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects hR (eqv_refl _))
    (CE.eqv [gZ41 ρ, RZ41 a hc 0 (wZ41f (sigZ41f A B' D c hc0 V)), gZ41 v, Φ]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (.neg (.mul (.var 2) (.var 3))))
      (e2 := .mul (.var 0) (.var 1)) (fun v => by ceringZ41h) (fun v => by ceringZ41h))))
    (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hU hD (R.ofQ_le (by unfold Q.Le; decide)) (norm_nonneg _))
      (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (hfinZ41f B e)))))

section Cusp

variable {a : Nat → Int} {B : Nat} (hc : CBd a B) (ha4 : ∀ m, a (m + 1) = 0 ∨ (m + 1) % 4 = 1) {Φ : Cx}
  (hFr : FrickeZ41 a hc Φ)

include ha4 hFr in
/-- **The cusp limit `G(p/(n+1) + it) → vΦ`** whenever `kapO fuel p (n+1) = some v`, with an explicit modulus. -/
theorem cuspZ41 {fuel : Nat} {p : Int} {n : Nat} {v : K41.GI} (h : K41.kapO fuel p ((n : Int) + 1) = some v)
    (e : Nat) : ∃ T : Nat, ∀ (t : R) (k : Nat), R.Le (R.ofQ (invSucc k)) t → R.Le t (R.ofQ (invSucc T)) →
      R.Le (norm (RZ41 a hc k ⟨t, R.ofQ (-(ofInt p * invSucc n))⟩ + -(gZ41 v * Φ))) (R.ofQ (invSucc e)) := by
  obtain ⟨A, B', C, D, hC, hAq, hdet, ρ, hU, hcoc⟩ := cocycleZ41f hc ha4 hFr fuel p _ v (by omega) h
  by_cases hCp : 0 < C
  · exact cuspEstZ41f hc (Int.toNat_of_nonneg (Int.le_of_lt hCp)).symm (by omega) hcoc hU hdet hAq e
  · have hneg : 0 < -C := by omega
    have hdet' : (-A) * (-D) - (-B') * (-C) = A * D - B' * C := by ring
    refine cuspEstZ41f hc (C := -C) (Int.toNat_of_nonneg (Int.le_of_lt hneg)).symm (by omega)
      (cocNegZ41f hc hcoc (by omega)) hU (by rw [hdet']; exact hdet) ?_ e
    rw [Int.neg_mul, Int.neg_mul, hAq]

/-- The fuel `43` suffices at the forty cusps `4a/41`, and the values are `κ(4a/41)`. -/
theorem kap41_someZ41f : ∀ a0 : Nat, a0 < 41 → 1 ≤ a0 →
    K41.kapO 43 ((4 * a0 : Nat) : Int) (((40 : Nat) : Int) + 1) = some (K41.kappa a0 41) := by
  decide +kernel

include ha4 hFr in
/-- **The forty cusp limits** `G(4a/41 + it) → κ(4a/41) Φ`, `1 ≤ a ≤ 40`, with explicit moduli. -/
theorem cusp41Z41 (a0 : Nat) (ha : 1 ≤ a0 ∧ a0 ≤ 40) (e : Nat) :
    ∃ T : Nat, ∀ (t : R) (k : Nat), R.Le (R.ofQ (invSucc k)) t → R.Le t (R.ofQ (invSucc T)) →
      R.Le (norm (RZ41 a hc k ⟨t, R.ofQ (-(mq (4 * a0) * invSucc 40))⟩ + -(gZ41 (K41.kappa a0 41) * Φ)))
        (R.ofQ (invSucc e)) :=
  cuspZ41 hc ha4 hFr (kap41_someZ41f a0 (by omega) ha.1) e

end Cusp

end TDLean.Millennium.BSD.MCx
