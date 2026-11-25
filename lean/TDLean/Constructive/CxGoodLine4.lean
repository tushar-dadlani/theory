/-
  TDLean.Constructive.CxGoodLine4 -- **W1377: stretched entire functions and good lines for entire data** (move 21,
  explicit formula, step E6d-i: good heights, generic, at any scale).

  UNCONDITIONAL. The good lines of `Cx.holo_logd_line` (W1376) live in a window of radius `≈ 1/70` around the
  centre (the Taylor disc of index `3`, rescaled by `1/64`); a horizontal edge of the explicit-formula contour crosses
  the whole critical strip. So stretch first:
  * `Cx.affDL`: the chain rule for `v ↦ F(z₀ + cv)` with `‖c‖ ≤ L`, modulus `k ↦ L(ω(L(k+1)) + 1)`;
  * **`Cx.Ent.aff`**: entire data for `u ↦ F(z₀ + Lu)` from entire data for `F` (bounds on `‖u‖ ≤ S` from the
    bounds of `F` on `‖w‖ ≤ S₀ + LS`);
  * **`Cx.ent_logd_line`**: for entire data `F` and any centre `z₀` with `‖F(z₀)‖ ≥ 1/(z+1)`, in the coordinate
    `s = z₀ + L·x/64`, `∃ i ≤ B` such that on the line `Im x = y₀ + i/(S+1)` (window `‖x‖ ≤ 9/10`)
    `|F(s)| ≥ 1/A` and `‖(L/64)·F′(s)/F(s)‖ ≤ 2(32 + q) + q`, with `B`, `A`, `q` explicit in `z`, the bound of `F` on
    `‖w‖ ≤ ‖z₀‖ + 2L + 1` and `S`. With `L` large the window covers any bounded horizontal segment at one height.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGoodLine3
import TDLean.Constructive.CxEntire

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem qscale (L n : Nat) : Q.Le (mq L * invSucc (L * (n + 1))) (invSucc n) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  rw [Int.mul_one, Int.one_mul, Int.one_mul]; exact Int.le_add_one (Int.le_refl _)

theorem qscale' (L n : Nat) : Q.Le (invSucc (L * (n + 1)) * mq L) (invSucc n) :=
  Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _)) (qscale L n)

/-- **The chain rule for `v ↦ F(z₀ + cv)`**, `‖c‖ ≤ L`. -/
theorem affDL {E : Cx → Prop} (hEe : ∀ {a b : Cx}, Eqv a b → E a → E b) (z0 c : Cx) {L : Nat}
    (hc : R.Le (norm c) (R.ofQ (mq L))) {F G : Cx → Cx} {ω : Nat → Nat}
    (hF : HasDerivOnD E (fun w _ => F w) (fun w _ => G w) ω) (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) :
    HasDerivOnD (fun v => E (z0 + c * v)) (fun v _ => F (z0 + c * v)) (fun v _ => c * G (z0 + c * v))
      (fun k => L * (ω (L * (k + 1)) + 1)) := by
  intro k z h hz hzh hh
  have ea : Eqv (z0 + c * (z + h)) ((z0 + c * z) + c * h) :=
    CE.eqv [z0, c, z, h] (e1 := .add (.var 0) (.mul (.var 1) (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 1) (.var 3))) (fun v => by cering)
      (fun v => by cering)
  have hE : E ((z0 + c * z) + c * h) := hEe ea hzh
  have hch : R.Le (norm (c * h)) (R.ofQ (mq L) * norm h) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg hc (norm_nonneg h))
  have hh' : R.Le (norm (c * h)) (R.ofQ (invSucc (ω (L * (k + 1))))) :=
    R.le_trans hch (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hh)
      (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (qscale L _))))
  have d := hF (L * (k + 1)) (z0 + c * z) (c * h) hz hE hh'
  have eg : Eqv (c * G (z0 + c * z) * h) (G (z0 + c * z) * (c * h)) :=
    CE.eqv [c, G (z0 + c * z), h] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe ea) (eqv_refl _)) (neg_respects eg)))
    (R.le_trans d (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hch) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm h] (e1 := .mul (.const (invSucc (L * (k + 1)))) (.mul (.const (mq L)) (.var 0)))
    (e2 := .mul (.const (invSucc (L * (k + 1)) * mq L)) (.var 0)) fun v => by qringc))
    (R.mul_le_mul_nonneg (R.ofQ_le (qscale' L k)) (norm_nonneg h))

theorem norm_ofR_mqL (L : Nat) : R.Le (norm (ofR (R.ofQ (mq L)))) (R.ofQ (mq L)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))

theorem ball_aff {z0 : Cx} {S0 : Nat} (h0 : R.Le (norm z0) (R.ofQ (mq S0))) (L : Nat) {S : Nat} {u : Cx}
    (hu : Ball S u) : Ball (S0 + L * S) (z0 + ofR (R.ofQ (mq L)) * u) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h0 (R.le_trans (norm_mul_le _ _)
    (R.le_trans (R.mul_le_mul_nonneg (norm_ofR_mqL L) (norm_nonneg u)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hu))))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq S0)) (.mul (.const (mq L)) (.const (mq S))))
      (e2 := .const (mq (S0 + L * S))) fun v => by simp only [RE.ev]; qeq)))

namespace Ent

variable {F F' : Cx → Cx}

/-- **Entire data for the stretched function `u ↦ F(z₀ + Lu)`.** -/
def aff (E : Ent F F') (z0 : Cx) {S0 : Nat} (h0 : R.Le (norm z0) (R.ofQ (mq S0))) (L : Nat) :
    Ent (fun u => F (z0 + ofR (R.ofQ (mq L)) * u)) (fun u => ofR (R.ofQ (mq L)) * F' (z0 + ofR (R.ofQ (mq L)) * u)) where
  ω S := fun k => L * (E.ω (S0 + L * S) (L * (k + 1)) + 1)
  B S := E.B (S0 + L * S)
  B' S := L * E.B' (S0 + L * S)
  der S := by
    have h := hasDerivOnD_mono (D := fun v => Ball (S0 + L * S) (z0 + ofR (R.ofQ (mq L)) * v))
      (fun u hu => ball_aff h0 L hu)
      (affDL (E := Ball (S0 + L * S)) (fun e ha => Ball_respects _ e ha) z0 _ (norm_ofR_mqL L) (E.der _) E.eF)
    exact h
  bF S u hu := E.bF _ _ (ball_aff h0 L hu)
  bF' S u hu := R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (norm_ofR_mqL L) (norm_nonneg _))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (E.bF' _ _ (ball_aff h0 L hu)))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq L)) (.const (mq (E.B' (S0 + L * S)))))
        (e2 := .const (mq (L * E.B' (S0 + L * S)))) fun v => by simp only [RE.ev]; qeq))))
  eF e := E.eF (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e))
  eF' e := mul_respects (eqv_refl _) (E.eF' (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e)))

end Ent

theorem bump_le (B : Nat) : Q.Le (mq B) (mq (B + 1)) := by
  unfold Q.Le mq ofInt; simp only; push_cast; omega

theorem ball0 : Ball 0 (ofR (R.ofQ 0)) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (by unfold Q.Le mq ofInt; decide))

theorem zr0 (z0 : Cx) (c : Cx) : Eqv (z0 + c * ofR (R.ofQ 0)) z0 := zr_zero z0 c

set_option maxHeartbeats 2000000 in
/-- **A good line for entire data at any scale.** For `F` entire and a centre `z₀` with `‖F(z₀)‖ ≥ 1/(z+1)`, put
`F̃(u) = F(z₀ + Lu)`; one of `B + 1` heights carries `|F̃(x/64)| ≥ 1/A` and `‖F̃′/F̃(x/64)/64‖ ≤ 2(32 + q) + q` along
the whole window `‖x‖ ≤ 9/10`. -/
theorem ent_logd_line {F F' : Cx → Cx} (E : Ent F F') (z0 : Cx) {S0 : Nat} (h0 : R.Le (norm z0) (R.ofQ (mq S0))) (L : Nat)
    {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (norm (F z0))) (S : Nat) (y0 : Q) :
    ∃ i, i ≤ hbB z ((E.aff z0 h0 L).B (0 + 1) + 1) ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (y0 + mq i * invSucc S)) →
      R.Le (norm x) (R.ofQ q910 * R.ofQ 1) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      R.Le (R.ofQ (invSucc (hbA (4 * S + 3) z ((E.aff z0 h0 L).B (0 + 1) + 1) 3 - 1)))
        (norm (hGv (fun u => F (z0 + ofR (R.ofQ (mq L)) * u)) (ofR (R.ofQ 0)) 3 x)) ∧
      ∀ a : Apart0 (hGv (fun u => F (z0 + ofR (R.ofQ (mq L)) * u)) (ofR (R.ofQ 0)) 3 x),
        R.Le (norm (hGv' (fun u => ofR (R.ofQ (mq L)) * F' (z0 + ofR (R.ofQ (mq L)) * u)) (ofR (R.ofQ 0)) 3 x *
            inv (hGv (fun u => F (z0 + ofR (R.ofQ (mq L)) * u)) (ofR (R.ofQ 0)) 3 x) a))
          (R.ofQ (mq (eHL S z ((E.aff z0 h0 L).B (0 + 1) + 1) 3)) +
            R.ofQ (mq (qHL S z ((E.aff z0 h0 L).B (0 + 1) + 1) 3))) := by
  have hg' : R.Le (R.ofQ (invSucc z)) (norm ((fun u => F (z0 + ofR (R.ofQ (mq L)) * u)) (ofR (R.ofQ 0)))) :=
    R.le_trans hg (R.le_of_eqv (norm_respects (E.eF (eqv_symm (zr0 z0 _)))))
  have h := holo_logd_line (F := fun u => F (z0 + ofR (R.ofQ (mq L)) * u))
    (F' := fun u => ofR (R.ofQ (mq L)) * F' (z0 + ofR (R.ofQ (mq L)) * u)) (z0 := ofR (R.ofQ 0)) (m' := 3)
    (fun n a h ha hah hh => (E.aff z0 h0 L).der (0 + 1) n a h (db_ball ball0 ha) (db_ball ball0 hah) hh)
    (E.aff z0 h0 L).eF (E.aff z0 h0 L).eF'
    (fun a ha => (E.aff z0 h0 L).bF (0 + 1) a (db_ball ball0 ha))
    (fun a ha => (E.aff z0 h0 L).bF' (0 + 1) a (db_ball ball0 ha))
    ((E.aff z0 h0 L).uc_at ball0)
    (fun a ha => R.le_trans ((E.aff z0 h0 L).bd_at ball0 a ha) (R.ofQ_le (bump_le _)))
    (Nat.le_add_left 1 _) hg' S y0
  exact h

end Cx

end TDLean.Constructive
