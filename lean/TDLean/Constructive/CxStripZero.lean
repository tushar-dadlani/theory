/-
  TDLean.Constructive.CxStripZero -- **H2b (Hardy): vanishing spreads up a vertical segment**.

  If `F` is holomorphic (with the data of `Cx.taylor_rep`) on a set containing the Taylor discs of index `m` around
  every point `a + it`, `|t| ≤ |b|`, and `F` vanishes at the real points `a + 1/(M+1)`, then **`F(a + ib) = 0`**
  (`Cx.vert_zero`): by `Cx.seg_zero` at `a`, then at `a + ib/K`, `a + 2ib/K`, …, each centre within half a radius of
  the previous one, so the previous disc supplies the points `z + 1/(M+1)` the next step needs.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSegZero

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ds_db2 {z0 : Cx} {m : Nat} {w : Cx} (h : DS z0 m w) : DB z0 m w :=
  R.le_trans h (R.ofQ_le (by unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega))

section Vert
variable {S : Cx → Prop} {F F' : Cx → Cx} {m : Nat} {ωF ωu : Nat → Nat} {BF BF' : Nat}
  (hF : HasDerivOnD S (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, S w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, S w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, S z → S w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))

include hF hFe hF'e hBF hBF' hFuc in
/-- `seg_zero` at a centre whose Taylor disc lies in `S`. -/
theorem seg_zero_in {z0 : Cx} (hsub : ∀ w, DB z0 m w → S w) {M0 : Nat}
    (hvan : ∀ M, M0 ≤ M → Eqv (F (z0 + ofR (R.ofQ (invSucc M)))) (ofR (R.ofQ 0)))
    {z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) : Eqv (F z) (ofR (R.ofQ 0)) :=
  seg_zero (fun k a h ha hah hh => hF k a h (hsub _ ha) (hsub _ hah) hh) hFe hF'e (fun w hw => hBF w (hsub w hw))
    (fun w hw => hBF' w (hsub w hw)) (fun k a b ha hb hab => hFuc k a b (hsub a (ds_db2 ha)) (hsub b (ds_db2 hb)) hab)
    (fun w hw => hBF w (hsub w (ds_db2 hw))) hvan hz

/-- The centres `a + i·b·k/(K+1)`. -/
abbrev zcV (a b : R) (K k : Nat) : Cx := ⟨a, b * R.ofQ (mq k * invSucc K)⟩

theorem zcV_step_norm (a b : R) (K k M : Nat) :
    R.Eqv (norm (zcV a b K (k + 1) + ofR (R.ofQ (invSucc M)) + -zcV a b K k))
      (R.abs (R.ofQ (invSucc M)) + R.abs (b * R.ofQ (invSucc K))) :=
  R.add_respects (R.abs_respects (RE.eqv [a] (e1 := .add (.add (.var 0) (.const (invSucc M))) (.neg (.var 0)))
      (e2 := .const (invSucc M)) fun v => by simp only [RE.ev]; qeq))
    (R.abs_respects (RE.eqv [b] (e1 := .add (.add (.mul (.var 0) (.const (mq (k + 1) * invSucc K))) (.const 0))
      (.neg (.mul (.var 0) (.const (mq k * invSucc K))))) (e2 := .mul (.var 0) (.const (invSucc K))) fun v => by simp only [RE.ev]; qeq))

include hF hFe hF'e hBF hBF' hFuc in
/-- **Vanishing climbs a vertical segment.** -/
theorem vert_zero_disc (a b : R) (K : Nat)
    (hK : R.Le (R.abs b * R.ofQ (invSucc K)) (R.ofQ (invSucc (8 * m + 7))))
    (hsub : ∀ k, k ≤ K + 1 → ∀ w, DB (zcV a b K k) m w → S w) {M0 : Nat}
    (hreal : ∀ M, M0 ≤ M → Eqv (F ⟨a + R.ofQ (invSucc M), R.ofQ 0⟩) (ofR (R.ofQ 0))) :
    ∀ k, k ≤ K + 1 → ∀ w, R.Le (norm (w + -zcV a b K k)) (R.ofQ (invSucc (4 * m + 3))) → Eqv (F w) (ofR (R.ofQ 0)) := by
  intro k
  induction k with
  | zero =>
    intro _ w hw
    refine seg_zero_in hF hFe hF'e hBF hBF' hFuc (hsub 0 (Nat.zero_le _)) (M0 := M0) (fun M hM => ?_) hw
    have e : Eqv (zcV a b K 0 + ofR (R.ofQ (invSucc M))) ⟨a + R.ofQ (invSucc M), R.ofQ 0⟩ :=
      ⟨R.eqv_refl _, RE.eqv [b] (e1 := .add (.mul (.var 0) (.const (mq 0 * invSucc K))) (.const 0))
        (e2 := .const 0) fun v => by simp only [RE.ev]; qeq⟩
    exact eqv_trans (hFe e) (hreal M hM)
  | succ k ih =>
    intro hk w hw
    refine seg_zero_in hF hFe hF'e hBF hBF' hFuc (hsub (k + 1) hk) (M0 := 8 * m + 7) (fun M hM => ?_) hw
    refine ih (by omega) _ (R.le_trans (R.le_of_eqv (zcV_step_norm a b K k M)) (R.le_trans (R.add_le_add
      (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _))
        (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))))) hK)))
      (R.le_trans (R.add_le_add (R.ofQ_le (invSucc_anti hM)) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc (8 * m + 7))) (.const (invSucc (8 * m + 7)))) (e2 := .const (invSucc (4 * m + 3)))
        fun v => by simp only [RE.ev]; qeq)))))

include hF hFe hF'e hBF hBF' hFuc in
/-- **`F(a + ib) = 0`.** -/
theorem vert_zero (a b : R) (K : Nat)
    (hK : R.Le (R.abs b * R.ofQ (invSucc K)) (R.ofQ (invSucc (8 * m + 7))))
    (hsub : ∀ k, k ≤ K + 1 → ∀ w, DB (zcV a b K k) m w → S w) {M0 : Nat}
    (hreal : ∀ M, M0 ≤ M → Eqv (F ⟨a + R.ofQ (invSucc M), R.ofQ 0⟩) (ofR (R.ofQ 0))) :
    Eqv (F ⟨a, b⟩) (ofR (R.ofQ 0)) :=
  vert_zero_disc hF hFe hF'e hBF hBF' hFuc a b K hK hsub hreal (K + 1) (Nat.le_refl _) _
    (R.le_trans (R.le_of_eqv (norm_zero_eqv ⟨RE.eqv [a] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; qeq, RE.eqv [b] (e1 := .add (.var 0) (.neg (.mul (.var 0) (.const (mq (K + 1) * invSucc K)))))
      (e2 := .const 0) fun v => by simp only [RE.ev]; qeq⟩)) (R.ofQ_le (invSucc_nonneg _)))

end Vert

end Cx

end TDLean.Constructive
