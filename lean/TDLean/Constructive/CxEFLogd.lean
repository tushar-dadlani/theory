/-
  TDLean.Constructive.CxEFLogd -- **EF4: the logarithmic derivative against the model, and root separation**.

  * **`‖G′/G − Q‖ ≤ e`** when `‖G − P‖ ≤ ε`, `‖G′ − P′‖ ≤ ε′`, `QP = P′`, `‖Q‖ ≤ q`, `‖G‖ ≥ g` and
    `4(ε′ + qε)² ≤ (ge)²` (`Cx.logd_norm`): the norm form of `Cx.logd_cmp`. With `P = κp` the model and `Q` its
    root sum `Σ 1/(x − zⱼ)`, this is the input `L ≈ Σ 1/(x − zⱼ)` of the box formula.
  * **Root separation** (`Cx.sep_class`): a point `z` at distance at least `ρ` from every boundary point of `r`
    has its reading inside or outside `r` with margin `1/(E+1)`, once `2/(E+1) + 2/(n+1) < ρ`. Constructively:
    the inside and outside tests are decidable, and if both fail the reading lies within `1/(E+1)` of a side, so
    a boundary point (the clamp of the reading onto that side) is within `ρ` of `z`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFBox
import TDLean.Constructive.CxLogDerivCmp
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem lg1_alg (A I Q G : Cx) : Eqv ((A * I + -Q) * G) (A * (I * G) + -(Q * G)) :=
  ⟨RE.eqv [(A).re, (A).im, (I).re, (I).im, (Q).re, (Q).im, (G).re, (G).im]
      (e1 := (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 4))) (.var 6)) (.neg (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 5))) (.var 7)))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
      fun v => by qr2,
   RE.eqv [(A).re, (A).im, (I).re, (I).im, (Q).re, (Q).im, (G).re, (G).im]
      (e1 := (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 4))) (.var 7)) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 5))) (.var 6))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))) (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))
      fun v => by qr2⟩

theorem lg2_alg (A P1 Q G P : Cx) : Eqv (A + -(Q * G)) (A + -P1 + -(Q * (G + -P)) + (P1 + -(Q * P))) :=
  ⟨RE.eqv [(A).re, (A).im, (Q).re, (Q).im, (G).re, (G).im, (P1).re, (P1).im, (P).re, (P).im]
      (e1 := (.add (.var 0) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.add (.add (.var 0) (.neg (.var 6))) (.neg (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 8)))) (.neg (.mul (.var 3) (.add (.var 5) (.neg (.var 9)))))))) (.add (.var 6) (.neg (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))))))
      fun v => by qr2,
   RE.eqv [(A).re, (A).im, (Q).re, (Q).im, (G).re, (G).im, (P1).re, (P1).im, (P).re, (P).im]
      (e1 := (.add (.var 1) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      (e2 := (.add (.add (.add (.var 1) (.neg (.var 7))) (.neg (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 9)))) (.mul (.var 3) (.add (.var 4) (.neg (.var 8))))))) (.add (.var 7) (.neg (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))))))
      fun v => by qr2⟩

theorem eftri_alg (X C Z : Cx) : Eqv (X + -Z) (X + -C + (C + -Z)) :=
  ⟨RE.eqv [(X).re, (X).im, (Z).re, (Z).im, (C).re, (C).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 4) (.neg (.var 2)))))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im, (Z).re, (Z).im, (C).re, (C).im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 5) (.neg (.var 3)))))
      fun v => by qr2⟩

/-- **`‖G′/G − Q‖ ≤ e`**, the norm form of the log-derivative comparison. -/
theorem logd_norm {G G' P P' Qv : Cx} {ε ε' q g e : Q} (a : Apart0 G)
    (hGP : R.Le (norm (G + -P)) (R.ofQ ε)) (hGP' : R.Le (norm (G' + -P')) (R.ofQ ε'))
    (hQP : Eqv (Qv * P) P') (hQb : R.Le (norm Qv) (R.ofQ q)) (hG : R.Le (R.ofQ g) (norm G))
    (hg : 0 < g.num) (heg : 0 < (g * e).num)
    (hcond : Q.Le (mq 4 * ((ε' + q * ε) * (ε' + q * ε))) ((g * e) * (g * e))) :
    R.Le (norm (G' * inv G a + -Qv)) (R.ofQ e) := by
  have hq0 : R.Le (R.ofQ 0) (R.ofQ q) := R.le_trans (norm_nonneg _) hQb
  have hg0 : Q.Le 0 g := by
    unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have eXG : Eqv ((G' * inv G a + -Qv) * G) (G' + -P' + -(Qv * (G + -P))) := by
    refine eqv_trans (lg1_alg _ _ _ _) (eqv_trans (add_respects (eqv_trans (mul_respects (eqv_refl _)
      (eqv_trans (Cx.mul_comm _ _) (mul_inv G a))) (mul_one_eqv _)) (eqv_refl _)) ?_)
    refine eqv_trans (lg2_alg G' P' Qv G P) ?_
    have z : Eqv (P' + -(Qv * P)) (ofR (R.ofQ 0)) :=
      eqv_trans (add_respects (eqv_symm hQP) (eqv_refl _)) (sub_self_zero _)
    exact eqv_trans (add_respects (eqv_refl _) z) (addz_alg _)
  have hXG : R.Le (norm ((G' * inv G a + -Qv) * G)) (R.ofQ (ε' + q * ε)) :=
    R.le_of_eqv_of_le (norm_respects eXG) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hGP'
      (R.le_trans (R.le_of_eqv (norm_neg _)) (R.le_trans (norm_mul_le _ _) (rmul_le2 hQb hGP hq0 (norm_nonneg _)))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const ε') (.mul (.const q) (.const ε))) (e2 := .const (ε' + q * ε))
        fun _ => Q.eqv_refl _))))
  have hA0 : R.Le (R.ofQ 0) (R.ofQ (ε' + q * ε)) := R.le_trans (norm_nonneg _) hXG
  generalize G' * inv G a + -Qv = X at hXG ⊢
  have hN : R.Le (normSq X * normSq G) (R.ofQ (ε' + q * ε) * R.ofQ (ε' + q * ε)) :=
    R.le_of_eqv_of_le (R.eqv_symm (normSq_mul _ _)) (R.le_trans (normSq_le_norm_sq _)
      (rmul_le2 hXG hXG hA0 (norm_nonneg _)))
  have hG2 : R.Le (R.ofQ g * R.ofQ g) (R.ofQ (mq 2) * normSq G) :=
    R.le_trans (rmul_le2 hG hG (norm_nonneg _) (R.ofQ_le hg0)) (norm_sq_le_two G)
  have hX2 := norm_sq_le_two X
  have hsq : R.Le ((norm X * R.ofQ g) * (norm X * R.ofQ g)) (R.ofQ (g * e) * R.ofQ (g * e)) := by
    have s1 := rmul_le2 hX2 hG2 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (normSq_nonneg X))
      (R.mul_nonneg (R.ofQ_le hg0) (R.ofQ_le hg0))
    have s3 := R.mul_le_mul_ofQ (ofInt_nonneg 4) hN
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm X] (e1 := .mul (.mul (.var 0) (.const g)) (.mul (.var 0) (.const g)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.const g) (.const g))) fun v => by qr2)) (R.le_trans s1
        (R.le_trans (R.le_of_eqv (RE.eqv [normSq X, normSq G]
          (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
          (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 1))) fun v => by qr2)) (R.le_trans s3
            (R.le_trans (R.le_of_eqv (RE.eqv []
              (e1 := .mul (.const (mq 4)) (.mul (.const (ε' + q * ε)) (.const (ε' + q * ε))))
              (e2 := .const (mq 4 * ((ε' + q * ε) * (ε' + q * ε)))) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le hcond)
                (R.le_of_eqv (RE.eqv [] (e1 := .const ((g * e) * (g * e))) (e2 := .mul (.const (g * e)) (.const (g * e)))
                  fun _ => Q.eqv_refl _)))))))
  have hle := R.le_of_sq_le_q heg (R.mul_nonneg (norm_nonneg _) (R.ofQ_le hg0)) hsq
  have t := R.mul_le_mul_left' (R.ofQ_le (qinv_nonneg hg)) hle
  refine R.le_of_eqv_of_le (RE.eqv [norm X] (e1 := .var 0)
    (e2 := .mul (.const (Q.inv g hg)) (.mul (.var 0) (.const g))) fun v => ?_) (R.le_of_le_of_eqv t (RE.eqv []
      (e1 := .mul (.const (Q.inv g hg)) (.const (g * e))) (e2 := .const e) fun v => ?_))
  · simp only [RE.ev]; exact Q.eqv_trans (qinv_cancel hg _) (Q.mul_respects (Q.eqv_refl _) (Q.mul_comm _ _))
  · simp only [RE.ev]; exact Q.eqv_symm (qinv_cancel hg e)

/-! ### Root separation -/

theorem qle_of_not_lt {a b : Q} (h : ¬ Q.Lt a b) : Q.Le b a := by
  unfold Q.Lt at h; unfold Q.Le; omega

theorem qsub_le {c δ : Q} (hδ : Q.Le 0 δ) : Q.Le (c + -δ) c := by
  have h1 : Q.Le (-δ) 0 := by
    unfold Q.Le at hδ ⊢; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl] at hδ ⊢; omega
  refine Q.le_trans (Q.add_le_add (Q.le_refl c) h1) (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; iring

theorem qmin_ge {c b δ : Q} (hb : Q.Le (c + -δ) b) (hδ : Q.Le 0 δ) : Q.Le (c + -δ) (Q.min c b) := by
  unfold Q.min; split
  · exact qsub_le hδ
  · exact hb

theorem qmin_le {c b : Q} : Q.Le (Q.min c b) c := by
  unfold Q.min; split
  · exact Q.le_refl _
  · rename_i h; exact Q.le_of_lt (Q.lt_of_not_le h)

theorem qclamp_lo {a b c δ : Q} (hb : Q.Le (c + -δ) b) (hδ : Q.Le 0 δ) :
    Q.Le (c + -δ) (Q.max (Q.min c b) a) := by
  unfold Q.max; split
  · rename_i h; exact Q.le_trans (qmin_ge hb hδ) h
  · exact qmin_ge hb hδ

theorem qclamp_hi {a b c δ : Q} (ha : Q.Le a (c + δ)) (hδ : Q.Le 0 δ) :
    Q.Le (Q.max (Q.min c b) a) (c + δ) := by
  unfold Q.max; split
  · exact ha
  · exact Q.le_trans qmin_le (Q.le_add_of_nonneg_right hδ)

theorem abs_near {x : R} {c d : Q} (h1 : R.Le (R.ofQ (c + -d)) x) (h2 : R.Le x (R.ofQ (c + d))) :
    R.Le (R.abs (x + -R.ofQ c)) (R.ofQ d) :=
  R.abs_le_of_both (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (c + d)) (.neg (.const c))) (e2 := .const d) fun v => by qr2)))
    (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const c))))
      (e2 := .add (.const c) (.neg (.var 0))) fun v => by qr2)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const c) (.neg (.const (c + -d))))
          (e2 := .const d) fun v => by qr2))))

/-- The clamp of a rational reading onto a side moves it by at most `δ`. -/
theorem clamp_near {a b c δ : Q} (ha : Q.Le a (c + δ)) (hb : Q.Le (c + -δ) b) (hδ : Q.Le 0 δ) :
    R.Le (R.abs (R.clampQ a b (R.ofQ c) + -R.ofQ c)) (R.ofQ δ) := by
  have e : R.Eqv (R.clampQ a b (R.ofQ c)) (R.ofQ (Q.max (Q.min c b) a)) := R.eqv_refl _
  exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects e (R.eqv_refl _)))
    (abs_near (R.ofQ_le (qclamp_lo hb hδ)) (R.ofQ_le (qclamp_hi ha hδ)))

theorem far_contra' {x z : Cx} {q : Q × Q} {ρ δ η : Q} (hρ : R.Le (R.ofQ ρ) (norm (x + -z)))
    (hxq : R.Le (norm (x + -ctr q.1 q.2)) (R.ofQ (δ + δ))) (hqz : R.Le (norm (z + -ctr q.1 q.2)) (R.ofQ η))
    (hlt : Q.Lt (δ + δ + η) ρ) : False := by
  have h := R.le_trans hρ (R.le_trans (R.le_of_eqv (norm_respects (eftri_alg x (ctr q.1 q.2) z)))
    (R.le_trans (norm_add_le _ _) (R.add_le_add hxq (R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) hqz))))
  have h' : R.Le (R.ofQ ρ) (R.ofQ (δ + δ + η)) := R.le_of_le_of_eqv h (RE.eqv []
    (e1 := .add (.const (δ + δ)) (.const η)) (e2 := .const (δ + δ + η)) fun _ => Q.eqv_refl _)
  exact Q.lt_irrefl _ (Q.lt_of_lt_of_le hlt (R.ofQ_le_reflect h'))

instance (r : Rct) (E : Nat) (q : Q × Q) : Decidable (InM r E q) :=
  decidable_of_iff (Q.Lt r.x1 (q.1 + -invSucc E) ∧ Q.Lt (q.1 + invSucc E) r.x2 ∧ Q.Lt r.y1 (q.2 + -invSucc E) ∧
      Q.Lt (q.2 + invSucc E) r.y2)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.x1, h.x2, h.y1, h.y2⟩⟩

instance (r : Rct) (E : Nat) (q : Q × Q) : Decidable (OutM r E q) := by
  unfold OutM; infer_instance

/-- **Root separation**: a point `ρ`-far from `∂r` has its reading inside or outside `r` with margin. -/
theorem sep_class {r : Rct} {E n : Nat} {z : Cx} {ρ : Q}
    (hfar : OnBd r (fun x => R.Le (R.ofQ ρ) (norm (x + -z))))
    (hρ : Q.Lt (invSucc E + invSucc E + (invSucc n + invSucc n)) ρ) :
    InM r E (rqa n z) ∨ OutM r E (rqa n z) := by
  have hqz := norm_qa n z
  generalize rqa n z = q at hqz ⊢
  have hδ := invSucc_nonneg E
  by_cases hin : InM r E q
  · exact Or.inl hin
  by_cases hout : OutM r E q
  · exact Or.inr hout
  exfalso
  have nb1 : Q.Lt r.x1 (q.1 + invSucc E) := Q.lt_of_not_le fun h => hout (Or.inl h)
  have nb2 : Q.Lt (q.1 + -invSucc E) r.x2 := Q.lt_of_not_le fun h => hout (Or.inr (Or.inl h))
  have nb3 : Q.Lt r.y1 (q.2 + invSucc E) := Q.lt_of_not_le fun h => hout (Or.inr (Or.inr (Or.inl h)))
  have nb4 : Q.Lt (q.2 + -invSucc E) r.y2 := Q.lt_of_not_le fun h => hout (Or.inr (Or.inr (Or.inr h)))
  -- a point on a vertical side `Re s = X` with `|X − q₁| ≤ δ`
  have vside : ∀ X : Q, Q.Le (q.1 + -invSucc E) X → Q.Le X (q.1 + invSucc E) →
      R.Le (norm (vp X r.y1 r.y2 (R.ofQ q.2) + -ctr q.1 q.2)) (R.ofQ (invSucc E + invSucc E)) := fun X h1 h2 =>
    R.le_trans (R.add_le_add (abs_near (R.ofQ_le h1) (R.ofQ_le h2))
      (clamp_near (Q.le_of_lt nb3) (Q.le_of_lt nb4) hδ)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc E)) (.const (invSucc E))) (e2 := .const (invSucc E + invSucc E)) fun _ => Q.eqv_refl _))
  have hside : ∀ Y : Q, Q.Le (q.2 + -invSucc E) Y → Q.Le Y (q.2 + invSucc E) →
      R.Le (norm (hp Y r.x1 r.x2 (R.ofQ q.1) + -ctr q.1 q.2)) (R.ofQ (invSucc E + invSucc E)) := fun Y h1 h2 =>
    R.le_trans (R.add_le_add (clamp_near (Q.le_of_lt nb1) (Q.le_of_lt nb2) hδ)
      (abs_near (R.ofQ_le h1) (R.ofQ_le h2))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc E)) (.const (invSucc E))) (e2 := .const (invSucc E + invSucc E)) fun _ => Q.eqv_refl _))
  by_cases a1 : Q.Lt r.x1 (q.1 + -invSucc E)
  · by_cases a2 : Q.Lt (q.1 + invSucc E) r.x2
    · by_cases a3 : Q.Lt r.y1 (q.2 + -invSucc E)
      · by_cases a4 : Q.Lt (q.2 + invSucc E) r.y2
        · exact hin ⟨a1, a2, a3, a4⟩
        · exact far_contra' (hfar (R.ofQ q.1)).2.1 (hside r.y2 (Q.le_of_lt nb4) (qle_of_not_lt a4)) hqz hρ
      · exact far_contra' (hfar (R.ofQ q.1)).1 (hside r.y1 (qle_of_not_lt a3) (Q.le_of_lt nb3)) hqz hρ
    · exact far_contra' (hfar (R.ofQ q.2)).2.2.2 (vside r.x2 (Q.le_of_lt nb2) (qle_of_not_lt a2)) hqz hρ
  · exact far_contra' (hfar (R.ofQ q.2)).2.2.1 (vside r.x1 (qle_of_not_lt a1) (Q.le_of_lt nb1)) hqz hρ

/-! ### The box formula for a logarithmic derivative -/

theorem OnBd.map2 {r : Rct} {P1 P2 P3 : Cx → Prop} (h1 : OnBd r P1) (h2 : OnBd r P2)
    (f : ∀ z, P1 z → P2 z → P3 z) : OnBd r P3 :=
  fun t => ⟨f _ (h1 t).1 (h2 t).1, f _ (h1 t).2.1 (h2 t).2.1, f _ (h1 t).2.2.1 (h2 t).2.2.1,
    f _ (h1 t).2.2.2 (h2 t).2.2.2⟩

theorem dsqz_alg (u : Cx) : R.Eqv (normSq u) (dsq 0 0 (u + -ctr 0 0)) :=
  RE.eqv [u.re, u.im] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (e2 := .add (.mul (.add (.add (.var 0) (.neg (.const 0))) (.neg (.const 0)))
      (.add (.add (.var 0) (.neg (.const 0))) (.neg (.const 0))))
      (.mul (.add (.add (.var 1) (.neg (.const 0))) (.neg (.const 0)))
        (.add (.add (.var 1) (.neg (.const 0))) (.neg (.const 0))))) fun v => by qr2

theorem dsq0_alg (u : Cx) : R.Eqv (normSq u) (dsq 0 0 u) :=
  RE.eqv [u.re, u.im] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (e2 := .add (.mul (.add (.var 0) (.neg (.const 0))) (.add (.var 0) (.neg (.const 0))))
      (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0))))) fun v => by qr2

/-- `m²|u|² ≥ 1` from `‖u‖ ≥ d` and `m² d²/2 ≥ 1`. -/
theorem dsq_of_far {u : Cx} {d : Q} {m : Nat} (hd0 : Q.Le 0 d) (h : R.Le (R.ofQ d) (norm u))
    (hm : Q.Le (invSucc 0) (mq (m * m) * (d * d * invSucc 1))) :
    R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq 0 0 u) :=
  R.le_trans (R.ofQ_le hm) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (mq (m * m) * (d * d * invSucc 1))) (e2 := .mul (.const (mq (m * m))) (.const (d * d * invSucc 1)))
    fun _ => Q.eqv_refl _)) (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_of_le_of_eqv (ns_sep hd0 h) (dsq0_alg u))))

theorem sep_q (m0 n : Nat) (hn : 8 * m0 + 7 ≤ n) :
    Q.Lt (invSucc (4 * m0 + 3) + invSucc (4 * m0 + 3) + (invSucc n + invSucc n)) (invSucc m0) := by
  have h1 : Q.Le (invSucc (4 * m0 + 3) + invSucc (4 * m0 + 3) + (invSucc n + invSucc n))
      (invSucc (4 * m0 + 3) + invSucc (4 * m0 + 3) + (invSucc (8 * m0 + 7) + invSucc (8 * m0 + 7))) :=
    Q.add_le_add (Q.le_refl _) (Q.add_le_add (invSucc_anti hn) (invSucc_anti hn))
  have h2 : Q.Eqv (invSucc (4 * m0 + 3) + invSucc (4 * m0 + 3) + (invSucc (8 * m0 + 7) + invSucc (8 * m0 + 7)))
      ⟨3, 4 * (m0 + 1), by omega⟩ := by
    unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring
  have h3 : Q.Lt ⟨3, 4 * (m0 + 1), by omega⟩ (invSucc m0) := by
    unfold Q.Lt invSucc; simp only; push_cast; omega
  exact Q.lt_of_le_of_lt (Q.le_trans h1 (Q.le_of_eqv h2)) h3

theorem hm_q (m0 : Nat) :
    Q.Le (invSucc 0) (mq ((4 * m0 + 3 + 1) * (4 * m0 + 3 + 1)) * (invSucc m0 * invSucc m0 * invSucc 1)) := by
  unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den]
  have h0 : (0 : Int) ≤ (m0 : Int) * m0 := Int.mul_nonneg (by omega) (by omega)
  push_cast; revert h0; iring_nf; intro h0; omega

section
variable {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') {M : Nat} (hM1 : 1 ≤ M) (r : Rct)
  (sub : ∀ z, r.In z → r0.In z) (hM : r.Bd M)

set_option maxHeartbeats 2000000 in
include H hM1 sub in
/-- **The box formula for a logarithmic derivative**: if `G ≈ κp` with `G′ ≈ κp′` on `∂r`, `|G| ≥ 1/(k+1)` there
  and every root of the monic `p` is `1/(m₀+1)`-far from `∂r`, then `∮_{∂r} F·G′/G` is `2πi` times the sum of
  `F` over the readings of the roots inside `r`, up to `4B(e + deg·kL·2/(n+1))(|Δx| + |Δy|)`. -/
theorem box_logd {G G' : Cx → Cx} (HG : HoloR r G G') {mG n m0 C deg : Nat} {p : List Cx}
    (hlen : p.length = deg + 1) (hlead : Eqv (pcoef p deg) (ofR (R.ofQ 1))) {κ : Cx}
    (hzC : ∀ z ∈ (pfactor deg p hlen hlead).1, R.Le (norm z) (R.ofQ (mq C)))
    (hfar : OnBd r (fun x => ∀ z ∈ (pfactor deg p hlen hlead).1, R.Le (R.ofQ (invSucc m0)) (norm (x + -z))))
    {ε ε' q e : Q} {kg : Nat}
    (hmod : OnBd r (fun x => R.Le (norm (G x + -(κ * peval p x))) (R.ofQ ε) ∧
      R.Le (norm (G' x + -(κ * peval (pder p) x))) (R.ofQ ε') ∧ R.Le (R.ofQ (invSucc kg)) (norm (G x)) ∧
      R.Le (norm (wsumL (pfactor deg p hlen hlead).1 (4 * m0 + 3 + 1) x)) (R.ofQ q)))
    (hmG : Q.Le (invSucc 0) (mq (mG * mG) * (invSucc kg * invSucc kg * invSucc 1)))
    (he0 : Q.Le 0 e) (he : 0 < (invSucc kg * e).num)
    (hcond : Q.Le (mq 4 * ((ε' + q * ε) * (ε' + q * ε))) ((invSucc kg * e) * (invSucc kg * e)))
    (hn : 8 * m0 + 7 ≤ n) {ω : Nat → Nat} (hH : UCS r.In (fun z => F z * wF G G' mG z) ω) :
    R.Le (norm (rint (fun z => F z * wF G G' mG z) r hH hM +
        -(c2pi * fSum F (((pfactor deg p hlen hlead).1.map (rqa n)).filter (inB r (4 * m0 + 3))))))
      (R.ofQ 4 * ((R.ofQ (mq H.B) * (R.ofQ e + R.ofQ (mq (pfactor deg p hlen hlead).1.length *
        (mq (kL (4 * m0 + 3 + 1) (M + (C + 1))) * (invSucc n + invSucc n))))) *
          (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1))))) := by
  have hsep : ∀ z ∈ (pfactor deg p hlen hlead).1, InM r (4 * m0 + 3) (rqa n z) ∨ OutM r (4 * m0 + 3) (rqa n z) :=
    fun z hz => sep_class (fun t => ⟨(hfar t).1 z hz, (hfar t).2.1 z hz, (hfar t).2.2.1 z hz, (hfar t).2.2.2 z hz⟩)
      (sep_q m0 n hn)
  have hLb : ∀ z, r.In z → R.Le (norm (wF G G' mG z)) (R.ofQ (mq (HG.B' * (2 * HG.B * (mG * mG))))) :=
    fun z hz => bd_mul (HG.bF' z hz) (kern_bd_box (pbox_of_norm (HG.bF z hz)))
  have pt : ∀ x, (R.Le (norm (G x + -(κ * peval p x))) (R.ofQ ε) ∧
      R.Le (norm (G' x + -(κ * peval (pder p) x))) (R.ofQ ε') ∧ R.Le (R.ofQ (invSucc kg)) (norm (G x)) ∧
      R.Le (norm (wsumL (pfactor deg p hlen hlead).1 (4 * m0 + 3 + 1) x)) (R.ofQ q)) →
      (∀ z ∈ (pfactor deg p hlen hlead).1, R.Le (R.ofQ (invSucc m0)) (norm (x + -z))) →
      R.Le (norm (wF G G' mG x + -wsumL (pfactor deg p hlen hlead).1 (4 * m0 + 3 + 1) x)) (R.ofQ e) := by
    intro x hx hf
    have a : Apart0 (G x) := ⟨kg, hx.2.2.1⟩
    have hk : Eqv (kern 0 0 mG (G x)) (inv (G x) a) :=
      eqv_trans (kern_eq_inv (dsq_of_far (invSucc_nonneg kg) hx.2.2.1 hmG) ⟨kg, R.le_trans hx.2.2.1
        (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩) (inv_resp (wsub0 _) _ a)
    have hd : ∀ z ∈ (pfactor deg p hlen hlead).1,
        R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((4 * m0 + 3 + 1) * (4 * m0 + 3 + 1))) * dsq 0 0 (x + -z)) :=
      fun z hz => dsq_of_far (invSucc_nonneg m0) (hf z hz) (hm_q m0)
    have hQP : Eqv (wsumL (pfactor deg p hlen hlead).1 (4 * m0 + 3 + 1) x * (κ * peval p x)) (κ * peval (pder p) x) :=
      eqv_trans (wkp_alg _ _ _) (mul_respects (eqv_refl κ) (eqv_trans (mul_respects
        ((pfactor deg p hlen hlead).2.2 x) (eqv_refl _)) (eqv_symm (pfactor_logder _ x deg p hlen hlead hd))))
    have hg : 0 < (invSucc kg).num := by show (0 : Int) < 1; decide
    exact R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (eqv_refl _) hk) (eqv_refl _)))
      (logd_norm a hx.1 hx.2.1 hQP hx.2.2.2 hx.2.2.1 hg he hcond)
  exact box_formula H hM1 r sub hM (E := 4 * m0 + 3) (n := n) (C := C) _ hzC hsep (HG.ucs mG).2 hLb
    (R.ofQ_le he0) (OnBd.map2 hmod hfar pt) hH

end

end Cx

end TDLean.Constructive
