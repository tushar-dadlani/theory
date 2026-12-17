/-
  TDLean.Constructive.CxRectInt -- **integrals over the boundary of a rectangle**.

  For a rectangle `[x₁, x₂] × [y₁, y₂]` with rational corners (`Cx.Rct`) and `F` uniformly
  continuous on it (`Cx.UCS`), `Cx.rint F r = ∫_bottom + ∫_right − ∫_top − ∫_left`, each side a
  `Cx.intI` of `F` along a clamped parametrization (so `F` is only read on the rectangle).
  * integrals only see `[a, b]` (`Cx.intI_congr_on`);
  * **gluing**: cutting the rectangle vertically or horizontally splits the boundary integral
    (`Cx.glueV`, `Cx.glueH`);
  * linearity (`Cx.rint_add`, `Cx.rint_neg`), pointwise equality (`Cx.rint_congr`) and the bound
    `‖∮ E‖ ≤ 4e (|Δx| + |Δy|)` for `‖E‖ ≤ e` (`Cx.rint_bound`);
  * **affine functions integrate to `0`** (`Cx.rint_aff`), by the fundamental theorem of calculus
    on each side with the primitive `α(z − c) + β(z − c)²/2`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIntervalInt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem R.abs_clampQ_sub (a b : Q) (x y : R) :
    R.Le (R.abs (R.clampQ a b x + -R.clampQ a b y)) (R.abs (x + -y)) := fun n => by
  change Q.Le (Q.abs (Q.max (Q.min (x.seq (2 * n + 1)) b) a +
    -Q.max (Q.min (y.seq (2 * n + 1)) b) a))
    (Q.abs (x.seq (2 * n + 1) + -y.seq (2 * n + 1)) + (invSucc n + invSucc n))
  exact Q.le_trans (Q.le_trans (Q.abs_max_sub_le _ _ _) (Q.abs_min_sub_le _ _ _))
    (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem Q.sub_def' (a b : Q) : a - b = a + -b := rfl

theorem Q.sub_nonneg' {a b : Q} (h : Q.Le a b) : Q.Le 0 (b + -a) := by
  unfold Q.Le at *
  simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, Int.natCast_mul, Int.neg_mul, Int.zero_mul, Int.mul_one] at *
  omega

theorem R.pt_mem {a b : Q} (hab : Q.Le a b) {N i : Nat} (hi : i ≤ N) :
    Q.Le a (R.pt a b N i) ∧ Q.Le (R.pt a b N i) b := by
  refine ⟨Q.le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg i) (Q.mul_nonneg
    (Q.sub_nonneg' hab) (invSucc_nonneg N))), ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, N = i + d := ⟨N - i, by omega⟩
  have e : Q.Eqv (R.pt a b (i + d) i +
      (b + -a) * (ofInt ((d + 1 : Nat) : Int) * invSucc (i + d))) b := by
    unfold R.pt R.step
    unfold Q.Eqv; simp only [Q.sub_def', add_num, add_den, mul_num, mul_den, neg_num, neg_den,
      ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)
  exact Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.sub_nonneg' hab)
    (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))) e


theorem R.IsIntegralOn_congr_on {f g : R → R} {a b : Q} (hab : Q.Le a b) {I : R} {δ : Nat → Nat}
    (h : ∀ q, Q.Le a q → Q.Le q b → R.Eqv (f (R.ofQ q)) (g (R.ofQ q)))
    (hI : R.IsIntegralOn f a b I δ) : R.IsIntegralOn g a b I δ :=
  fun k N hm => by
    have hRS : R.Eqv (R.RS f a b N) (R.RS g a b N) :=
      R.sumR_congr (g := fun i => f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))
        (g' := fun i => g (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))
        fun i hi => R.mul_respects (h _ (R.pt_mem hab hi).1 (R.pt_mem hab hi).2) (R.eqv_refl _)
    have e := hI k N hm
    generalize R.RS f a b N = A at hRS e
    generalize R.RS g a b N = B at hRS ⊢
    exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
      (R.neg_respects (R.eqv_symm hRS)))) e

namespace Cx

/-- **Integrals only see `[a, b]`.** -/
theorem intI_congr_on {g1 g2 : R → Cx} {M1 M2 : Nat} {ω1 ω2 : Nat → Nat} (h1 : UCI g1 M1 ω1)
    (h2 : UCI g2 M2 ω2) {a b : Q} (ha1 : Q.Le (Q.abs a) (mq M1)) (hb1 : Q.Le (Q.abs b) (mq M1))
    (ha2 : Q.Le (Q.abs a) (mq M2)) (hb2 : Q.Le (Q.abs b) (mq M2)) (hab : Q.Le a b)
    (h : ∀ q, Q.Le a q → Q.Le q b → Eqv (g1 (R.ofQ q)) (g2 (R.ofQ q))) :
    Eqv (intI g1 h1 ha1 hb1) (intI g2 h2 ha2 hb2) :=
  eqv_symm (intI_of_spec h2 ha2 hb2 (R.IsIntegralOn_congr_on (f := fun x => (g1 x).re)
    (g := fun x => (g2 x).re) hab (fun q hq1 hq2 => (h q hq1 hq2).1)
    (R.integral_spec (reUCI h1) ha1 hb1)) (R.IsIntegralOn_congr_on (f := fun x => (g1 x).im)
      (g := fun x => (g2 x).im) hab (fun q hq1 hq2 => (h q hq1 hq2).2)
      (R.integral_spec (imUCI h1) ha1 hb1)))

theorem uci_add {f g : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} (hf : UCI f M ω1)
    (hg : UCI g M ω2) : UCI (fun t => f t + g t) M (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) :=
  fun k x y hx hy hxy => R.le_of_eqv_of_le (norm_respects (add2_alg _ _ _ _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (hf _ x y hx hy (R.le_trans hxy (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))))
      (hg _ x y hx hy (R.le_trans hxy (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1)))
        (.const (invSucc (2 * k + 1)))) (e2 := .const (invSucc k)) fun v => by
          simp only [RE.ev]; exact invSucc_double k))))

theorem uci_neg {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) :
    UCI (fun t => -f t) M ω :=
  fun k x y hx hy hxy => R.le_of_eqv_of_le (R.eqv_trans (norm_respects (neg2_alg' _ _))
    (norm_neg _)) (hf k x y hx hy hxy)

/-- `i`. -/
def cI : Cx := ⟨R.ofQ 0, R.ofQ 1⟩

theorem norm_cI_le : R.Le (norm cI) (R.ofQ 1) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const 1))) (e2 := .const 1)
    fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)

theorem norm_mul_cI (u : Cx) : R.Le (norm (u * cI)) (norm u) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg u) norm_cI_le)
    (R.le_of_eqv (RE.eqv [norm u] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
      fun v => by qr2)))

theorem mulcI_alg (a b : Cx) : Eqv (a * cI + -(b * cI)) ((a + -b) * cI) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im]
    (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1)))) (.neg (.add
      (.mul (.var 2) (.const 0)) (.neg (.mul (.var 3) (.const 1)))))))
    (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.const 0)) (.neg (.mul (.add (.var 1)
      (.neg (.var 3))) (.const 1)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring,
  RE.eqv [a.re, a.im, b.re, b.im]
    (e1 := (.add (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.neg (.add (.mul
      (.var 2) (.const 1)) (.mul (.var 3) (.const 0))))))
    (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.const 1)) (.mul (.add (.var 1) (.neg
      (.var 3))) (.const 0))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

theorem distrcI_alg (a b : Cx) : Eqv ((a + b) * cI) (a * cI + b * cI) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.const 0)) (.neg (.mul (.add (.var 1) (.var 3))
      (.const 1)))))
    (e2 := (.add (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1)))) (.add (.mul
      (.var 2) (.const 0)) (.neg (.mul (.var 3) (.const 1))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring,
  RE.eqv [a.re, a.im, b.re, b.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.const 1)) (.mul (.add (.var 1) (.var 3)) (.const
      0))))
    (e2 := (.add (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (.add (.mul (.var 2)
      (.const 1)) (.mul (.var 3) (.const 0)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

theorem negcI_alg (a : Cx) : Eqv (-a * cI) (-(a * cI)) :=
  ⟨RE.eqv [a.re, a.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.const 0)) (.neg (.mul (.neg (.var 1)) (.const 1)))))
    (e2 := (.neg (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring,
  RE.eqv [a.re, a.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.const 1)) (.mul (.neg (.var 1)) (.const 0))))
    (e2 := (.neg (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

/-! ## Rectangles -/

/-- **A rectangle** `[x₁, x₂] × [y₁, y₂]` with rational corners. -/
structure Rct where
  x1 : Q
  x2 : Q
  y1 : Q
  y2 : Q
  hx : Q.Lt x1 x2
  hy : Q.Lt y1 y2

/-- The closed rectangle. -/
abbrev Rct.In (r : Rct) (z : Cx) : Prop :=
  (R.Le (R.ofQ r.x1) z.re ∧ R.Le z.re (R.ofQ r.x2)) ∧
    (R.Le (R.ofQ r.y1) z.im ∧ R.Le z.im (R.ofQ r.y2))

/-- The corners lie in `[−M, M]`. -/
structure Rct.Bd (r : Rct) (M : Nat) : Prop where
  x1 : Q.Le (Q.abs r.x1) (mq M)
  x2 : Q.Le (Q.abs r.x2) (mq M)
  y1 : Q.Le (Q.abs r.y1) (mq M)
  y2 : Q.Le (Q.abs r.y2) (mq M)

/-- **Uniform continuity on a set**, with the modulus as data. -/
def UCS (D : Cx → Prop) (F : Cx → Cx) (ω : Nat → Nat) : Prop :=
  ∀ k z w, D z → D w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ω k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k))

theorem UCS.mono {D D' : Cx → Prop} (h : ∀ z, D' z → D z) {F : Cx → Cx} {ω : Nat → Nat}
    (hF : UCS D F ω) : UCS D' F ω :=
  fun k z w hz hw hzw => hF k z w (h z hz) (h w hw) hzw

/-- The horizontal side at height `y`, clamped to `[a, b]`. -/
def hp (y a b : Q) (t : R) : Cx := ⟨R.clampQ a b t, R.ofQ y⟩

/-- The vertical side at `x`, clamped to `[a, b]`. -/
def vp (x a b : Q) (t : R) : Cx := ⟨R.ofQ x, R.clampQ a b t⟩

theorem abs_self_sub (y : Q) : R.Eqv (R.abs (R.ofQ y + -R.ofQ y)) (R.ofQ 0) :=
  R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const y) (.neg (.const y)))
    (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring))
    (R.abs_of_nonneg (R.le_refl _))

theorem norm_hp_sub (y a b : Q) (t t' : R) :
    R.Le (norm (hp y a b t + -hp y a b t')) (R.abs (t + -t')) := by
  change R.Le (R.abs (R.clampQ a b t + -R.clampQ a b t') + R.abs (R.ofQ y + -R.ofQ y)) _
  exact R.le_trans (R.add_le_add (R.abs_clampQ_sub a b t t') (R.le_of_eqv (abs_self_sub y)))
    (R.le_of_eqv (RE.eqv [R.abs (t + -t')] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
      fun v => by qr2))

theorem norm_vp_sub (x a b : Q) (t t' : R) :
    R.Le (norm (vp x a b t + -vp x a b t')) (R.abs (t + -t')) := by
  change R.Le (R.abs (R.ofQ x + -R.ofQ x) + R.abs (R.clampQ a b t + -R.clampQ a b t')) _
  exact R.le_trans (R.add_le_add (R.le_of_eqv (abs_self_sub x)) (R.abs_clampQ_sub a b t t'))
    (R.le_of_eqv (RE.eqv [R.abs (t + -t')] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
      fun v => by qr2))

theorem hp_in (r : Rct) {y : Q} (h1 : Q.Le r.y1 y) (h2 : Q.Le y r.y2) (t : R) :
    r.In (hp y r.x1 r.x2 t) :=
  ⟨⟨R.clampQ_lo _ _ t, R.clampQ_hi (Q.le_of_lt r.hx) t⟩, ⟨R.ofQ_le h1, R.ofQ_le h2⟩⟩

theorem vp_in (r : Rct) {x : Q} (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2) (t : R) :
    r.In (vp x r.y1 r.y2 t) :=
  ⟨⟨R.ofQ_le h1, R.ofQ_le h2⟩, ⟨R.clampQ_lo _ _ t, R.clampQ_hi (Q.le_of_lt r.hy) t⟩⟩

theorem hp_uci {r : Rct} {F : Cx → Cx} {ω : Nat → Nat} (hF : UCS r.In F ω) {y : Q}
    (h1 : Q.Le r.y1 y) (h2 : Q.Le y r.y2) (M : Nat) :
    UCI (fun t => F (hp y r.x1 r.x2 t)) M ω :=
  fun k t t' _ _ h => hF k _ _ (hp_in r h1 h2 t) (hp_in r h1 h2 t')
    (R.le_trans (norm_hp_sub _ _ _ t t') h)

theorem vp_uci {r : Rct} {F : Cx → Cx} {ω : Nat → Nat} (hF : UCS r.In F ω) {x : Q}
    (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2) (M : Nat) :
    UCI (fun t => F (vp x r.y1 r.y2 t) * cI) M ω :=
  fun k t t' _ _ h => R.le_trans (R.le_of_eqv_of_le (norm_respects (mulcI_alg _ _))
    (norm_mul_cI _)) (hF k _ _ (vp_in r h1 h2 t) (vp_in r h1 h2 t')
      (R.le_trans (norm_vp_sub _ _ _ t t') h))

/-- **`∮_{∂r} F`**: bottom + right − top − left. -/
def rint (F : Cx → Cx) (r : Rct) {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M) :
    Cx :=
  intI (fun t => F (hp r.y1 r.x1 r.x2 t)) (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M)
      hM.x1 hM.x2 +
    intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI) (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M)
      hM.y1 hM.y2 +
    -intI (fun t => F (hp r.y2 r.x1 r.x2 t)) (hp_uci hF (Q.le_of_lt r.hy) (Q.le_refl _) M)
      hM.x1 hM.x2 +
    -intI (fun t => F (vp r.x1 r.y1 r.y2 t) * cI) (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M)
      hM.y1 hM.y2

/-- `∮` respects pointwise equality on the rectangle, whatever the data. -/
theorem rint_congr {F G : Cx → Cx} {r : Rct} {ω1 ω2 : Nat → Nat} (hF : UCS r.In F ω1)
    (hG : UCS r.In G ω2) {M1 M2 : Nat} (hM1 : r.Bd M1) (hM2 : r.Bd M2)
    (e : ∀ z, r.In z → Eqv (F z) (G z)) : Eqv (rint F r hF hM1) (rint G r hG hM2) :=
  add_respects (add_respects (add_respects
    (intI_congr _ _ _ _ _ _ fun t => e _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t))
    (intI_congr _ _ _ _ _ _ fun t => mul_respects (e _ (vp_in r (Q.le_of_lt r.hx)
      (Q.le_refl _) t)) (eqv_refl _)))
    (neg_respects (intI_congr _ _ _ _ _ _ fun t => e _ (hp_in r (Q.le_of_lt r.hy)
      (Q.le_refl _) t))))
    (neg_respects (intI_congr _ _ _ _ _ _ fun t => mul_respects (e _ (vp_in r (Q.le_refl _)
      (Q.le_of_lt r.hx) t)) (eqv_refl _)))

theorem add4_alg (B1 V1 T1 L1 B2 V2 T2 L2 : Cx) :
    Eqv ((B1 + V1 + -T1 + -L1) + (B2 + V2 + -T2 + -L2))
      ((B1 + B2) + (V1 + V2) + -(T1 + T2) + -(L1 + L2)) :=
  ⟨RE.eqv [B1.re, B1.im, V1.re, V1.im, T1.re, T1.im, L1.re, L1.im, B2.re, B2.im, V2.re, V2.im,
      T2.re, T2.im, L2.re, L2.im]
    (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.neg (.var 6))) (.add
      (.add (.add (.var 8) (.var 10)) (.neg (.var 12))) (.neg (.var 14)))))
    (e2 := (.add (.add (.add (.add (.var 0) (.var 8)) (.add (.var 2) (.var 10))) (.neg (.add (.var
      4) (.var 12)))) (.neg (.add (.var 6) (.var 14)))))
    fun v => by qring,
  RE.eqv [B1.re, B1.im, V1.re, V1.im, T1.re, T1.im, L1.re, L1.im, B2.re, B2.im, V2.re, V2.im,
      T2.re, T2.im, L2.re, L2.im]
    (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.neg (.var 7))) (.add
      (.add (.add (.var 9) (.var 11)) (.neg (.var 13))) (.neg (.var 15)))))
    (e2 := (.add (.add (.add (.add (.var 1) (.var 9)) (.add (.var 3) (.var 11))) (.neg (.add (.var
      5) (.var 13)))) (.neg (.add (.var 7) (.var 15)))))
    fun v => by qring⟩

theorem neg4_alg (B V T L : Cx) : Eqv (-(B + V + -T + -L)) (-B + -V + - -T + - -L) :=
  ⟨RE.eqv [B.re, B.im, V.re, V.im, T.re, T.im, L.re, L.im]
    (e1 := (.neg (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.neg (.var 6)))))
    (e2 := (.add (.add (.add (.neg (.var 0)) (.neg (.var 2))) (.neg (.neg (.var 4)))) (.neg (.neg
      (.var 6)))))
    fun v => by qring,
  RE.eqv [B.re, B.im, V.re, V.im, T.re, T.im, L.re, L.im]
    (e1 := (.neg (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.neg (.var 7)))))
    (e2 := (.add (.add (.add (.neg (.var 1)) (.neg (.var 3))) (.neg (.neg (.var 5)))) (.neg (.neg
      (.var 7)))))
    fun v => by qring⟩

/-- **Linearity**: `∮ (F + G) = ∮ F + ∮ G`. -/
theorem rint_add {F G : Cx → Cx} {r : Rct} {ω1 ω2 ω : Nat → Nat} (hF : UCS r.In F ω1)
    (hG : UCS r.In G ω2) (hFG : UCS r.In (fun z => F z + G z) ω) {M : Nat} (hM : r.Bd M) :
    Eqv (rint (fun z => F z + G z) r hFG hM) (rint F r hF hM + rint G r hG hM) := by
  refine eqv_symm (eqv_trans (add4_alg _ _ _ _ _ _ _ _) (add_respects (add_respects
    (add_respects (eqv_symm (intI_add _ _ _ _ _)) ?_) (neg_respects (eqv_symm
      (intI_add _ _ _ _ _)))) (neg_respects ?_)))
  · exact eqv_trans (eqv_symm (intI_add _ _ (uci_add (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M)
      (vp_uci hG (Q.le_of_lt r.hx) (Q.le_refl _) M)) _ _)) (intI_congr _ _ _ _ _ _
        fun t => eqv_symm (distrcI_alg _ _))
  · exact eqv_trans (eqv_symm (intI_add _ _ (uci_add (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M)
      (vp_uci hG (Q.le_refl _) (Q.le_of_lt r.hx) M)) _ _)) (intI_congr _ _ _ _ _ _
        fun t => eqv_symm (distrcI_alg _ _))

/-- **Linearity**: `∮ (−F) = −∮ F`. -/
theorem rint_neg {F : Cx → Cx} {r : Rct} {ω ω' : Nat → Nat} (hF : UCS r.In F ω)
    (hN : UCS r.In (fun z => -F z) ω') {M : Nat} (hM : r.Bd M) :
    Eqv (rint (fun z => -F z) r hN hM) (-rint F r hF hM) := by
  refine eqv_symm (eqv_trans (neg4_alg _ _ _ _) (add_respects (add_respects (add_respects
    (eqv_symm (intI_neg _ _ _ _)) ?_) (neg_respects (eqv_symm (intI_neg _ _ _ _))))
    (neg_respects ?_)))
  · exact eqv_trans (eqv_symm (intI_neg _ (uci_neg (vp_uci hF (Q.le_of_lt r.hx)
      (Q.le_refl _) M)) _ _)) (intI_congr _ _ _ _ _ _ fun t => eqv_symm (negcI_alg _))
  · exact eqv_trans (eqv_symm (intI_neg _ (uci_neg (vp_uci hF (Q.le_refl _)
      (Q.le_of_lt r.hx) M)) _ _)) (intI_congr _ _ _ _ _ _ fun t => eqv_symm (negcI_alg _))

/-! ## Gluing -/

/-- The left part `[x₁, c] × [y₁, y₂]`. -/
def Rct.left (r : Rct) (c : Q) (h : Q.Lt r.x1 c) : Rct := ⟨r.x1, c, r.y1, r.y2, h, r.hy⟩

/-- The right part `[c, x₂] × [y₁, y₂]`. -/
def Rct.right (r : Rct) (c : Q) (h : Q.Lt c r.x2) : Rct := ⟨c, r.x2, r.y1, r.y2, h, r.hy⟩

/-- The lower part `[x₁, x₂] × [y₁, c]`. -/
def Rct.down (r : Rct) (c : Q) (h : Q.Lt r.y1 c) : Rct := ⟨r.x1, r.x2, r.y1, c, r.hx, h⟩

/-- The upper part `[x₁, x₂] × [c, y₂]`. -/
def Rct.up (r : Rct) (c : Q) (h : Q.Lt c r.y2) : Rct := ⟨r.x1, r.x2, c, r.y2, r.hx, h⟩

theorem left_in {r : Rct} {c : Q} {h : Q.Lt r.x1 c} (h2 : Q.Le c r.x2) {z : Cx}
    (hz : (r.left c h).In z) : r.In z :=
  ⟨⟨hz.1.1, R.le_trans hz.1.2 (R.ofQ_le h2)⟩, hz.2⟩

theorem right_in {r : Rct} {c : Q} {h : Q.Lt c r.x2} (h1 : Q.Le r.x1 c) {z : Cx}
    (hz : (r.right c h).In z) : r.In z :=
  ⟨⟨R.le_trans (R.ofQ_le h1) hz.1.1, hz.1.2⟩, hz.2⟩

theorem down_in {r : Rct} {c : Q} {h : Q.Lt r.y1 c} (h2 : Q.Le c r.y2) {z : Cx}
    (hz : (r.down c h).In z) : r.In z :=
  ⟨hz.1, ⟨hz.2.1, R.le_trans hz.2.2 (R.ofQ_le h2)⟩⟩

theorem up_in {r : Rct} {c : Q} {h : Q.Lt c r.y2} (h1 : Q.Le r.y1 c) {z : Cx}
    (hz : (r.up c h).In z) : r.In z :=
  ⟨hz.1, ⟨R.le_trans (R.ofQ_le h1) hz.2.1, hz.2.2⟩⟩

theorem glueV_alg (BL Vc TL V1 BR V2 TR : Cx) :
    Eqv ((BL + Vc + -TL + -V1) + (BR + V2 + -TR + -Vc)) ((BL + BR) + V2 + -(TL + TR) + -V1) :=
  ⟨RE.eqv [BL.re, BL.im, Vc.re, Vc.im, TL.re, TL.im, V1.re, V1.im, BR.re, BR.im, V2.re, V2.im,
      TR.re, TR.im]
    (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.neg (.var 6))) (.add
      (.add (.add (.var 8) (.var 10)) (.neg (.var 12))) (.neg (.var 2)))))
    (e2 := (.add (.add (.add (.add (.var 0) (.var 8)) (.var 10)) (.neg (.add (.var 4) (.var 12))))
      (.neg (.var 6))))
    fun v => by qring,
  RE.eqv [BL.re, BL.im, Vc.re, Vc.im, TL.re, TL.im, V1.re, V1.im, BR.re, BR.im, V2.re, V2.im,
      TR.re, TR.im]
    (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.neg (.var 7))) (.add
      (.add (.add (.var 9) (.var 11)) (.neg (.var 13))) (.neg (.var 3)))))
    (e2 := (.add (.add (.add (.add (.var 1) (.var 9)) (.var 11)) (.neg (.add (.var 5) (.var 13))))
      (.neg (.var 7))))
    fun v => by qring⟩

theorem glueH_alg (B VR1 Tc VL1 VR2 T VL2 : Cx) :
    Eqv ((B + VR1 + -Tc + -VL1) + (Tc + VR2 + -T + -VL2)) (B + (VR1 + VR2) + -T + -(VL1 + VL2)) :=
  ⟨RE.eqv [B.re, B.im, VR1.re, VR1.im, Tc.re, Tc.im, VL1.re, VL1.im, VR2.re, VR2.im, T.re, T.im,
      VL2.re, VL2.im]
    (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.neg (.var 6))) (.add
      (.add (.add (.var 4) (.var 8)) (.neg (.var 10))) (.neg (.var 12)))))
    (e2 := (.add (.add (.add (.var 0) (.add (.var 2) (.var 8))) (.neg (.var 10))) (.neg (.add
      (.var 6) (.var 12)))))
    fun v => by qring,
  RE.eqv [B.re, B.im, VR1.re, VR1.im, Tc.re, Tc.im, VL1.re, VL1.im, VR2.re, VR2.im, T.re, T.im,
      VL2.re, VL2.im]
    (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.neg (.var 7))) (.add
      (.add (.add (.var 5) (.var 9)) (.neg (.var 11))) (.neg (.var 13)))))
    (e2 := (.add (.add (.add (.var 1) (.add (.var 3) (.var 9))) (.neg (.var 11))) (.neg (.add
      (.var 7) (.var 13)))))
    fun v => by qring⟩

theorem clamp_lo_eq {a b c : Q} {q : Q} (h1 : Q.Le a q) (h2 : Q.Le q c) (hcb : Q.Le c b) :
    R.Eqv (R.clampQ a b (R.ofQ q)) (R.clampQ a c (R.ofQ q)) :=
  R.eqv_trans (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le (Q.le_trans h2 hcb)))
    (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)))

theorem clamp_hi_eq {a b c : Q} {q : Q} (h1 : Q.Le c q) (h2 : Q.Le q b) (hac : Q.Le a c) :
    R.Eqv (R.clampQ a b (R.ofQ q)) (R.clampQ c b (R.ofQ q)) :=
  R.eqv_trans (R.clampQ_eqv (R.ofQ_le (Q.le_trans hac h1)) (R.ofQ_le h2))
    (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)))

section
variable {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))

include hFe in
/-- A horizontal side splits at `c`. -/
theorem hside_split {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)
    {y : Q} (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2) {c : Q} (h1 : Q.Lt r.x1 c)
    (h2 : Q.Lt c r.x2) (hc : Q.Le (Q.abs c) (mq M)) :
    Eqv (intI (fun t => F (hp y r.x1 c t))
          (hp_uci (r := r.left c h1) (hF.mono fun _ hz => left_in (Q.le_of_lt h2) hz) hy1 hy2 M)
          hM.x1 hc +
        intI (fun t => F (hp y c r.x2 t))
          (hp_uci (r := r.right c h2) (hF.mono fun _ hz => right_in (Q.le_of_lt h1) hz) hy1 hy2 M)
          hc hM.x2)
      (intI (fun t => F (hp y r.x1 r.x2 t)) (hp_uci hF hy1 hy2 M) hM.x1 hM.x2) := by
  have hs := intI_split (hp_uci hF hy1 hy2 M)
    (fun x x' h => hFe ⟨R.clampQ_respects _ _ h, R.eqv_refl _⟩) hM.x1 hc hM.x2 h1 h2
  have c1 := intI_congr_on (hp_uci hF hy1 hy2 M)
    (hp_uci (r := r.left c h1) (hF.mono fun _ hz => left_in (Q.le_of_lt h2) hz) hy1 hy2 M)
    hM.x1 hc hM.x1 hc (Q.le_of_lt h1) fun q hq1 hq2 =>
      hFe ⟨clamp_lo_eq hq1 hq2 (Q.le_of_lt h2), R.eqv_refl _⟩
  have c2 := intI_congr_on (hp_uci hF hy1 hy2 M)
    (hp_uci (r := r.right c h2) (hF.mono fun _ hz => right_in (Q.le_of_lt h1) hz) hy1 hy2 M)
    hc hM.x2 hc hM.x2 (Q.le_of_lt h2) fun q hq1 hq2 =>
      hFe ⟨clamp_hi_eq hq1 hq2 (Q.le_of_lt h1), R.eqv_refl _⟩
  exact eqv_symm (eqv_trans hs (add_respects c1 c2))

include hFe in
/-- A vertical side splits at `c`. -/
theorem vside_split {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)
    {x : Q} (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2) {c : Q} (h1 : Q.Lt r.y1 c)
    (h2 : Q.Lt c r.y2) (hc : Q.Le (Q.abs c) (mq M)) :
    Eqv (intI (fun t => F (vp x r.y1 c t) * cI)
          (vp_uci (r := r.down c h1) (hF.mono fun _ hz => down_in (Q.le_of_lt h2) hz) hx1 hx2 M)
          hM.y1 hc +
        intI (fun t => F (vp x c r.y2 t) * cI)
          (vp_uci (r := r.up c h2) (hF.mono fun _ hz => up_in (Q.le_of_lt h1) hz) hx1 hx2 M)
          hc hM.y2)
      (intI (fun t => F (vp x r.y1 r.y2 t) * cI) (vp_uci hF hx1 hx2 M) hM.y1 hM.y2) := by
  have hs := intI_split (vp_uci hF hx1 hx2 M) (fun t t' h => mul_respects
    (hFe ⟨R.eqv_refl _, R.clampQ_respects _ _ h⟩) (eqv_refl _)) hM.y1 hc hM.y2 h1 h2
  have c1 := intI_congr_on (vp_uci hF hx1 hx2 M)
    (vp_uci (r := r.down c h1) (hF.mono fun _ hz => down_in (Q.le_of_lt h2) hz) hx1 hx2 M)
    hM.y1 hc hM.y1 hc (Q.le_of_lt h1) fun q hq1 hq2 =>
      mul_respects (hFe ⟨R.eqv_refl _, clamp_lo_eq hq1 hq2 (Q.le_of_lt h2)⟩) (eqv_refl _)
  have c2 := intI_congr_on (vp_uci hF hx1 hx2 M)
    (vp_uci (r := r.up c h2) (hF.mono fun _ hz => up_in (Q.le_of_lt h1) hz) hx1 hx2 M)
    hc hM.y2 hc hM.y2 (Q.le_of_lt h2) fun q hq1 hq2 =>
      mul_respects (hFe ⟨R.eqv_refl _, clamp_hi_eq hq1 hq2 (Q.le_of_lt h1)⟩) (eqv_refl _)
  exact eqv_symm (eqv_trans hs (add_respects c1 c2))

include hFe in
/-- **Vertical gluing**: `∮_{left} + ∮_{right} = ∮`. -/
theorem glueV {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M) {c : Q}
    (h1 : Q.Lt r.x1 c) (h2 : Q.Lt c r.x2) (hc : Q.Le (Q.abs c) (mq M)) :
    Eqv (rint F (r.left c h1) (hF.mono fun _ hz => left_in (Q.le_of_lt h2) hz)
          ⟨hM.x1, hc, hM.y1, hM.y2⟩ +
        rint F (r.right c h2) (hF.mono fun _ hz => right_in (Q.le_of_lt h1) hz)
          ⟨hc, hM.x2, hM.y1, hM.y2⟩)
      (rint F r hF hM) := by
  refine eqv_trans (glueV_alg _ _ _ _ _ _ _) ?_
  exact add_respects (add_respects (add_respects
    (hside_split hFe hF hM (Q.le_refl _) (Q.le_of_lt r.hy) h1 h2 hc) (eqv_refl _))
    (neg_respects (hside_split hFe hF hM (Q.le_of_lt r.hy) (Q.le_refl _) h1 h2 hc))) (eqv_refl _)

include hFe in
/-- **Horizontal gluing**: `∮_{down} + ∮_{up} = ∮`. -/
theorem glueH {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M) {c : Q}
    (h1 : Q.Lt r.y1 c) (h2 : Q.Lt c r.y2) (hc : Q.Le (Q.abs c) (mq M)) :
    Eqv (rint F (r.down c h1) (hF.mono fun _ hz => down_in (Q.le_of_lt h2) hz)
          ⟨hM.x1, hM.x2, hM.y1, hc⟩ +
        rint F (r.up c h2) (hF.mono fun _ hz => up_in (Q.le_of_lt h1) hz)
          ⟨hM.x1, hM.x2, hc, hM.y2⟩)
      (rint F r hF hM) := by
  refine eqv_trans (glueH_alg _ _ _ _ _ _ _) ?_
  exact add_respects (add_respects (add_respects (eqv_refl _)
    (vside_split hFe hF hM (Q.le_of_lt r.hx) (Q.le_refl _) h1 h2 hc)) (eqv_refl _))
    (neg_respects (vside_split hFe hF hM (Q.le_refl _) (Q.le_of_lt r.hx) h1 h2 hc))

end

/-! ## The bound -/

/-- **`‖∮_{∂r} F‖ ≤ 4e (|Δx| + |Δy|)`** for `‖F‖ ≤ e` on the rectangle. -/
theorem rint_bound {F : Cx → Cx} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat}
    (hM : r.Bd M) {e : Q} (he : Q.Le 0 e) (hE : ∀ z, r.In z → R.Le (norm (F z)) (R.ofQ e)) :
    R.Le (norm (rint F r hF hM))
      (R.ofQ (mq 4 * e * (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)))) := by
  have b1 := intI_bound (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 he
    (fun t _ => hE _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t))
  have b2 := intI_bound (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2 he
    (fun t _ => R.le_trans (norm_mul_cI _) (hE _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t)))
  have b3 := intI_bound (hp_uci hF (Q.le_of_lt r.hy) (Q.le_refl _) M) hM.x1 hM.x2 he
    (fun t _ => hE _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t))
  have b4 := intI_bound (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M) hM.y1 hM.y2 he
    (fun t _ => R.le_trans (norm_mul_cI _) (hE _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t)))
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add b1 b2))
      (R.le_of_eqv_of_le (norm_neg _) b3))) (R.le_of_eqv_of_le (norm_neg _) b4)) ?_)
  generalize Q.abs (r.x2 - r.x1) = X
  generalize Q.abs (r.y2 - r.y1) = Y
  exact R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.add (.add (.const (e * X)) (.const (e * X)))
    (.add (.const (e * Y)) (.const (e * Y)))) (.add (.const (e * X)) (.const (e * X))))
      (.add (.const (e * Y)) (.const (e * Y))))
    (e2 := .const (mq 4 * e * (X + Y))) fun v => by qr2)

/-! ## Affine functions -/

/-- `α + β (z − c)`. -/
def aff (α β c0 : Cx) (z : Cx) : Cx := α + β * (z + -c0)

/-- `1/2`. -/
def hlf : Cx := ofR (R.ofQ (invSucc 1))

/-- The primitive `α (z − c) + β (z − c)²/2`. -/
def affP (α β c0 : Cx) (z : Cx) : Cx := α * (z + -c0) + β * ((z + -c0) * (z + -c0)) * hlf

theorem aff_respects (α β c0 : Cx) {a b : Cx} (h : Eqv a b) : Eqv (aff α β c0 a) (aff α β c0 b) :=
  add_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects h (eqv_refl _)))

theorem affP_respects (α β c0 : Cx) {a b : Cx} (h : Eqv a b) :
    Eqv (affP α β c0 a) (affP α β c0 b) :=
  add_respects (mul_respects (eqv_refl _) (add_respects h (eqv_refl _))) (mul_respects
    (mul_respects (eqv_refl _) (mul_respects (add_respects h (eqv_refl _))
      (add_respects h (eqv_refl _)))) (eqv_refl _))

theorem poly_alg (α β c0 z H : Cx) :
    Eqv (affP α β c0 (z + H) + -affP α β c0 z + -(aff α β c0 z * H)) (β * (H * H) * hlf) :=
  ⟨RE.eqv [α.re, α.im, β.re, β.im, c0.re, c0.im, z.re, z.im, H.re, H.im]
    (e1 := (.add (.add (.add (.add (.mul (.var 0) (.add (.add (.var 6) (.var 8)) (.neg (.var 4))))
      (.neg (.mul (.var 1) (.add (.add (.var 7) (.var 9)) (.neg (.var 5)))))) (.add (.mul (.add
      (.mul (.var 2) (.add (.mul (.add (.add (.var 6) (.var 8)) (.neg (.var 4))) (.add (.add (.var
      6) (.var 8)) (.neg (.var 4)))) (.neg (.mul (.add (.add (.var 7) (.var 9)) (.neg (.var 5)))
      (.add (.add (.var 7) (.var 9)) (.neg (.var 5))))))) (.neg (.mul (.var 3) (.add (.mul (.add
      (.add (.var 6) (.var 8)) (.neg (.var 4))) (.add (.add (.var 7) (.var 9)) (.neg (.var 5))))
      (.mul (.add (.add (.var 7) (.var 9)) (.neg (.var 5))) (.add (.add (.var 6) (.var 8)) (.neg
      (.var 4)))))))) (.const (invSucc 1))) (.neg (.mul (.add (.mul (.var 2) (.add (.mul (.add
      (.add (.var 6) (.var 8)) (.neg (.var 4))) (.add (.add (.var 7) (.var 9)) (.neg (.var 5))))
      (.mul (.add (.add (.var 7) (.var 9)) (.neg (.var 5))) (.add (.add (.var 6) (.var 8)) (.neg
      (.var 4)))))) (.mul (.var 3) (.add (.mul (.add (.add (.var 6) (.var 8)) (.neg (.var 4)))
      (.add (.add (.var 6) (.var 8)) (.neg (.var 4)))) (.neg (.mul (.add (.add (.var 7) (.var 9))
      (.neg (.var 5))) (.add (.add (.var 7) (.var 9)) (.neg (.var 5)))))))) (.const 0))))) (.neg
      (.add (.add (.mul (.var 0) (.add (.var 6) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var
      7) (.neg (.var 5)))))) (.add (.mul (.add (.mul (.var 2) (.add (.mul (.add (.var 6) (.neg
      (.var 4))) (.add (.var 6) (.neg (.var 4)))) (.neg (.mul (.add (.var 7) (.neg (.var 5)))
      (.add (.var 7) (.neg (.var 5))))))) (.neg (.mul (.var 3) (.add (.mul (.add (.var 6) (.neg
      (.var 4))) (.add (.var 7) (.neg (.var 5)))) (.mul (.add (.var 7) (.neg (.var 5))) (.add
      (.var 6) (.neg (.var 4)))))))) (.const (invSucc 1))) (.neg (.mul (.add (.mul (.var 2) (.add
      (.mul (.add (.var 6) (.neg (.var 4))) (.add (.var 7) (.neg (.var 5)))) (.mul (.add (.var 7)
      (.neg (.var 5))) (.add (.var 6) (.neg (.var 4)))))) (.mul (.var 3) (.add (.mul (.add (.var
      6) (.neg (.var 4))) (.add (.var 6) (.neg (.var 4)))) (.neg (.mul (.add (.var 7) (.neg (.var
      5))) (.add (.var 7) (.neg (.var 5)))))))) (.const 0))))))) (.neg (.add (.mul (.add (.var 0)
      (.add (.mul (.var 2) (.add (.var 6) (.neg (.var 4)))) (.neg (.mul (.var 3) (.add (.var 7)
      (.neg (.var 5))))))) (.var 8)) (.neg (.mul (.add (.var 1) (.add (.mul (.var 2) (.add (.var
      7) (.neg (.var 5)))) (.mul (.var 3) (.add (.var 6) (.neg (.var 4)))))) (.var 9)))))))
    (e2 := (.add (.mul (.add (.mul (.var 2) (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9)
      (.var 9))))) (.neg (.mul (.var 3) (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var
      8)))))) (.const (invSucc 1))) (.neg (.mul (.add (.mul (.var 2) (.add (.mul (.var 8) (.var
      9)) (.mul (.var 9) (.var 8)))) (.mul (.var 3) (.add (.mul (.var 8) (.var 8)) (.neg (.mul
      (.var 9) (.var 9)))))) (.const 0)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring,
  RE.eqv [α.re, α.im, β.re, β.im, c0.re, c0.im, z.re, z.im, H.re, H.im]
    (e1 := (.add (.add (.add (.add (.mul (.var 0) (.add (.add (.var 7) (.var 9)) (.neg (.var 5))))
      (.mul (.var 1) (.add (.add (.var 6) (.var 8)) (.neg (.var 4))))) (.add (.mul (.add (.mul
      (.var 2) (.add (.mul (.add (.add (.var 6) (.var 8)) (.neg (.var 4))) (.add (.add (.var 6)
      (.var 8)) (.neg (.var 4)))) (.neg (.mul (.add (.add (.var 7) (.var 9)) (.neg (.var 5)))
      (.add (.add (.var 7) (.var 9)) (.neg (.var 5))))))) (.neg (.mul (.var 3) (.add (.mul (.add
      (.add (.var 6) (.var 8)) (.neg (.var 4))) (.add (.add (.var 7) (.var 9)) (.neg (.var 5))))
      (.mul (.add (.add (.var 7) (.var 9)) (.neg (.var 5))) (.add (.add (.var 6) (.var 8)) (.neg
      (.var 4)))))))) (.const 0)) (.mul (.add (.mul (.var 2) (.add (.mul (.add (.add (.var 6)
      (.var 8)) (.neg (.var 4))) (.add (.add (.var 7) (.var 9)) (.neg (.var 5)))) (.mul (.add
      (.add (.var 7) (.var 9)) (.neg (.var 5))) (.add (.add (.var 6) (.var 8)) (.neg (.var 4))))))
      (.mul (.var 3) (.add (.mul (.add (.add (.var 6) (.var 8)) (.neg (.var 4))) (.add (.add (.var
      6) (.var 8)) (.neg (.var 4)))) (.neg (.mul (.add (.add (.var 7) (.var 9)) (.neg (.var 5)))
      (.add (.add (.var 7) (.var 9)) (.neg (.var 5)))))))) (.const (invSucc 1))))) (.neg (.add
      (.add (.mul (.var 0) (.add (.var 7) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 6) (.neg
      (.var 4))))) (.add (.mul (.add (.mul (.var 2) (.add (.mul (.add (.var 6) (.neg (.var 4)))
      (.add (.var 6) (.neg (.var 4)))) (.neg (.mul (.add (.var 7) (.neg (.var 5))) (.add (.var 7)
      (.neg (.var 5))))))) (.neg (.mul (.var 3) (.add (.mul (.add (.var 6) (.neg (.var 4))) (.add
      (.var 7) (.neg (.var 5)))) (.mul (.add (.var 7) (.neg (.var 5))) (.add (.var 6) (.neg (.var
      4)))))))) (.const 0)) (.mul (.add (.mul (.var 2) (.add (.mul (.add (.var 6) (.neg (.var 4)))
      (.add (.var 7) (.neg (.var 5)))) (.mul (.add (.var 7) (.neg (.var 5))) (.add (.var 6) (.neg
      (.var 4)))))) (.mul (.var 3) (.add (.mul (.add (.var 6) (.neg (.var 4))) (.add (.var 6)
      (.neg (.var 4)))) (.neg (.mul (.add (.var 7) (.neg (.var 5))) (.add (.var 7) (.neg (.var
      5)))))))) (.const (invSucc 1))))))) (.neg (.add (.mul (.add (.var 0) (.add (.mul (.var 2)
      (.add (.var 6) (.neg (.var 4)))) (.neg (.mul (.var 3) (.add (.var 7) (.neg (.var 5)))))))
      (.var 9)) (.mul (.add (.var 1) (.add (.mul (.var 2) (.add (.var 7) (.neg (.var 5)))) (.mul
      (.var 3) (.add (.var 6) (.neg (.var 4)))))) (.var 8))))))
    (e2 := (.add (.mul (.add (.mul (.var 2) (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9)
      (.var 9))))) (.neg (.mul (.var 3) (.add (.mul (.var 8) (.var 9)) (.mul (.var 9) (.var
      8)))))) (.const 0)) (.mul (.add (.mul (.var 2) (.add (.mul (.var 8) (.var 9)) (.mul (.var 9)
      (.var 8)))) (.mul (.var 3) (.add (.mul (.var 8) (.var 8)) (.neg (.mul (.var 9) (.var 9))))))
      (.const (invSucc 1)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

theorem norm_hlf_le : R.Le (norm hlf) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const (invSucc 1))) (.abs (.const 0)))
    (e2 := .const (invSucc 1)) fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide))
    (R.ofQ_le (invSucc_le_one 1))

theorem poly_norm {β H : Cx} {B : Nat} (hβ : R.Le (norm β) (R.ofQ (mq B))) {u : R}
    (hH : R.Le (norm H) u) :
    R.Le (norm (β * (H * H) * hlf)) (R.ofQ (mq B) * (u * u)) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) norm_hlf_le)
    (R.le_trans (R.le_of_eqv (RE.eqv [norm (β * (H * H))] (e1 := .mul (.var 0) (.const 1))
      (e2 := .var 0) fun v => by qr2)) (R.le_trans (norm_mul_le_of hβ)
        (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans (norm_mul_le _ _)
          (rmul_le2 hH hH (R.le_trans (norm_nonneg _) hH) (norm_nonneg _)))))))

/-- A quadratic remainder gives a derivative along `[−M, M]`. -/
theorem hasDerivRM_of_quad {G g : R → Cx} {B M : Nat}
    (hq : ∀ x h, R.Le (norm (G (x + h) + -G x + -(g x * ofR h)))
      (R.ofQ (mq B) * (R.abs h * R.abs h))) :
    HasDerivRM G g M (fun k => B * (k + 1)) := by
  intro k x h _ _ hs
  have ha := R.abs_nonneg h
  refine R.le_trans (hq x h) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (R.mul_le_mul_nonneg hs ha)) ?_)
  generalize R.abs h = n at ha ⊢
  exact R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .mul (.const (mq B)) (.mul (.const (invSucc (B * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (ofInt ((B : Nat) : Int) * invSucc (B * (k + 1)))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
      first | iring | (push_cast; iring)))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) ha)

theorem hsh_h (t h : R) (y : Q) : Eqv (⟨t + h, R.ofQ y⟩ : Cx) (⟨t, R.ofQ y⟩ + ofR h) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const y) (e2 := .add (.const y) (.const 0)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩

theorem hsh_v (x : Q) (t h : R) : Eqv (⟨R.ofQ x, t + h⟩ : Cx) (⟨R.ofQ x, t⟩ + cI * ofR h) :=
  ⟨RE.eqv [h] (e1 := .const x)
    (e2 := .add (.const x) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))))
    fun v => by qr2,
   RE.eqv [t, h] (e1 := .add (.var 0) (.var 1))
    (e2 := .add (.var 0) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 1))))
    fun v => by qr2⟩

theorem norm_cIh_le (h : R) : R.Le (norm (cI * ofR h)) (R.abs h) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg norm_cI_le (norm_nonneg _))
    (R.le_of_eqv (R.eqv_trans (RE.eqv [norm (ofR h)] (e1 := .mul (.const 1) (.var 0))
      (e2 := .var 0) fun v => by qr2) (norm_ofR h))))

theorem affH_deriv (α β c0 : Cx) (y : Q) (M : Nat) :
    HasDerivRM (fun t => affP α β c0 ⟨t, R.ofQ y⟩) (fun t => aff α β c0 ⟨t, R.ofQ y⟩) M
      (fun k => cxM β * (k + 1)) :=
  hasDerivRM_of_quad fun x h => R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects
    (add_respects (affP_respects α β c0 (hsh_h x h y)) (eqv_refl _)) (eqv_refl _))
    (poly_alg _ _ _ _ _))) (poly_norm (norm_le_cxM β) (R.le_of_eqv (norm_ofR h)))

theorem affV_deriv (α β c0 : Cx) (x : Q) (M : Nat) :
    HasDerivRM (fun t => affP α β c0 ⟨R.ofQ x, t⟩) (fun t => aff α β c0 ⟨R.ofQ x, t⟩ * cI) M
      (fun k => cxM β * (k + 1)) :=
  hasDerivRM_of_quad fun t h => R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects
    (add_respects (affP_respects α β c0 (hsh_v x t h)) (eqv_refl _)) (neg_respects
      (mul_assoc _ _ _))) (poly_alg _ _ _ _ _))) (poly_norm (norm_le_cxM β) (norm_cIh_le h))

theorem affsub_alg (α β c0 z w : Cx) :
    Eqv (aff α β c0 z + -aff α β c0 w) (β * (z + -w)) :=
  ⟨RE.eqv [α.re, α.im, β.re, β.im, c0.re, c0.im, z.re, z.im, w.re, w.im]
    (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.add (.var 6) (.neg (.var 4)))) (.neg (.mul
      (.var 3) (.add (.var 7) (.neg (.var 5))))))) (.neg (.add (.var 0) (.add (.mul (.var 2) (.add
      (.var 8) (.neg (.var 4)))) (.neg (.mul (.var 3) (.add (.var 9) (.neg (.var 5))))))))))
    (e2 := (.add (.mul (.var 2) (.add (.var 6) (.neg (.var 8)))) (.neg (.mul (.var 3) (.add (.var
      7) (.neg (.var 9)))))))
    fun v => by qring,
  RE.eqv [α.re, α.im, β.re, β.im, c0.re, c0.im, z.re, z.im, w.re, w.im]
    (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.add (.var 7) (.neg (.var 5)))) (.mul (.var
      3) (.add (.var 6) (.neg (.var 4)))))) (.neg (.add (.var 1) (.add (.mul (.var 2) (.add (.var
      9) (.neg (.var 5)))) (.mul (.var 3) (.add (.var 8) (.neg (.var 4)))))))))
    (e2 := (.add (.mul (.var 2) (.add (.var 7) (.neg (.var 9)))) (.mul (.var 3) (.add (.var 6)
      (.neg (.var 8))))))
    fun v => by qring⟩

theorem aff_sub (α β c0 z w : Cx) :
    R.Le (norm (aff α β c0 z + -aff α β c0 w)) (R.ofQ (mq (cxM β)) * norm (z + -w)) :=
  R.le_of_eqv_of_le (norm_respects (affsub_alg α β c0 z w)) (norm_mul_le_of (norm_le_cxM β))

theorem lip_uci {g : R → Cx} {B M : Nat}
    (hg : ∀ t t', R.Le (norm (g t + -g t')) (R.ofQ (mq B) * R.abs (t + -t'))) :
    UCI g M (fun k => B * (k + 1)) :=
  fun k t t' _ _ h => R.le_trans (hg t t') (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) h)
    (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq B)) (.const (invSucc (B * (k + 1)))))
      (e2 := .const (ofInt ((B : Nat) : Int) * invSucc (B * (k + 1)))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

theorem norm_h_sub (y : Q) (t t' : R) :
    R.Le (norm ((⟨t, R.ofQ y⟩ : Cx) + -⟨t', R.ofQ y⟩)) (R.abs (t + -t')) := by
  change R.Le (R.abs (t + -t') + R.abs (R.ofQ y + -R.ofQ y)) _
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv (abs_self_sub y)))
    (R.le_of_eqv (RE.eqv [R.abs (t + -t')] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
      fun v => by qr2))

theorem norm_v_sub (x : Q) (t t' : R) :
    R.Le (norm ((⟨R.ofQ x, t⟩ : Cx) + -⟨R.ofQ x, t'⟩)) (R.abs (t + -t')) := by
  change R.Le (R.abs (R.ofQ x + -R.ofQ x) + R.abs (t + -t')) _
  exact R.le_trans (R.add_le_add (R.le_of_eqv (abs_self_sub x)) (R.le_refl _))
    (R.le_of_eqv (RE.eqv [R.abs (t + -t')] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
      fun v => by qr2))

theorem affH_uci (α β c0 : Cx) (y : Q) (M : Nat) :
    UCI (fun t => aff α β c0 ⟨t, R.ofQ y⟩) M (fun k => cxM β * (k + 1)) :=
  lip_uci fun t t' => R.le_trans (aff_sub _ _ _ _ _) (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (norm_h_sub y t t'))

theorem affV_uci (α β c0 : Cx) (x : Q) (M : Nat) :
    UCI (fun t => aff α β c0 ⟨R.ofQ x, t⟩ * cI) M (fun k => cxM β * (k + 1)) :=
  lip_uci fun t t' => R.le_trans (R.le_of_eqv_of_le (norm_respects (mulcI_alg _ _))
    (norm_mul_cI _)) (R.le_trans (aff_sub _ _ _ _ _) (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (norm_v_sub x t t')))

theorem corner_alg (P11 P21 P22 P12 : Cx) :
    Eqv ((P21 + -P11) + (P22 + -P21) + -(P22 + -P12) + -(P12 + -P11)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [P11.re, P11.im, P21.re, P21.im, P22.re, P22.im, P12.re, P12.im]
    (e1 := (.add (.add (.add (.add (.var 2) (.neg (.var 0))) (.add (.var 4) (.neg (.var 2))))
      (.neg (.add (.var 4) (.neg (.var 6))))) (.neg (.add (.var 6) (.neg (.var 0))))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring,
  RE.eqv [P11.re, P11.im, P21.re, P21.im, P22.re, P22.im, P12.re, P12.im]
    (e1 := (.add (.add (.add (.add (.var 3) (.neg (.var 1))) (.add (.var 5) (.neg (.var 3))))
      (.neg (.add (.var 5) (.neg (.var 7))))) (.neg (.add (.var 7) (.neg (.var 1))))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

/-- **Affine functions integrate to `0`** over the boundary of a rectangle. -/
theorem rint_aff (α β c0 : Cx) {r : Rct} {ω : Nat → Nat} (hF : UCS r.In (aff α β c0) ω)
    {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) : Eqv (rint (aff α β c0) r hF hM) (ofR (R.ofQ 0)) := by
  have hx := Q.le_of_lt r.hx
  have hy := Q.le_of_lt r.hy
  have hP : ∀ x y, R.Eqv x y → ∀ q : Q, Eqv (affP α β c0 ⟨x, R.ofQ q⟩) (affP α β c0 ⟨y, R.ofQ q⟩) :=
    fun x y h q => affP_respects α β c0 ⟨h, R.eqv_refl _⟩
  have hP' : ∀ x y, R.Eqv x y → ∀ q : Q,
      Eqv (affP α β c0 ⟨R.ofQ q, x⟩) (affP α β c0 ⟨R.ofQ q, y⟩) :=
    fun x y h q => affP_respects α β c0 ⟨R.eqv_refl _, h⟩
  have eH : ∀ yq : Q, ∀ q, Q.Le r.x1 q → Q.Le q r.x2 →
      Eqv (aff α β c0 (hp yq r.x1 r.x2 (R.ofQ q))) (aff α β c0 ⟨R.ofQ q, R.ofQ yq⟩) :=
    fun yq q h1 h2 => aff_respects α β c0 ⟨R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2), R.eqv_refl _⟩
  have eV : ∀ xq : Q, ∀ q, Q.Le r.y1 q → Q.Le q r.y2 →
      Eqv (aff α β c0 (vp xq r.y1 r.y2 (R.ofQ q)) * cI) (aff α β c0 ⟨R.ofQ xq, R.ofQ q⟩ * cI) :=
    fun xq q h1 h2 => mul_respects (aff_respects α β c0 ⟨R.eqv_refl _,
      R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)⟩) (eqv_refl _)
  have s1 := eqv_trans (intI_congr_on (hp_uci hF (Q.le_refl _) hy M) (affH_uci α β c0 r.y1 M)
    hM.x1 hM.x2 hM.x1 hM.x2 hx (eH r.y1)) (intI_ftc _ (affH_deriv α β c0 r.y1 M)
      (fun x y h => hP x y h r.y1) hM1 hM.x1 hM.x2)
  have s2 := eqv_trans (intI_congr_on (vp_uci hF hx (Q.le_refl _) M) (affV_uci α β c0 r.x2 M)
    hM.y1 hM.y2 hM.y1 hM.y2 hy (eV r.x2)) (intI_ftc _ (affV_deriv α β c0 r.x2 M)
      (fun x y h => hP' x y h r.x2) hM1 hM.y1 hM.y2)
  have s3 := eqv_trans (intI_congr_on (hp_uci hF hy (Q.le_refl _) M) (affH_uci α β c0 r.y2 M)
    hM.x1 hM.x2 hM.x1 hM.x2 hx (eH r.y2)) (intI_ftc _ (affH_deriv α β c0 r.y2 M)
      (fun x y h => hP x y h r.y2) hM1 hM.x1 hM.x2)
  have s4 := eqv_trans (intI_congr_on (vp_uci hF (Q.le_refl _) hx M) (affV_uci α β c0 r.x1 M)
    hM.y1 hM.y2 hM.y1 hM.y2 hy (eV r.x1)) (intI_ftc _ (affV_deriv α β c0 r.x1 M)
      (fun x y h => hP' x y h r.x1) hM1 hM.y1 hM.y2)
  exact eqv_trans (add_respects (add_respects (add_respects s1 s2) (neg_respects s3))
    (neg_respects s4)) (corner_alg _ _ _ _)

end Cx

end TDLean.Constructive
