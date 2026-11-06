/-
  TDLean.PureReal.RectInt -- **H6: integrals over the boundary of a rectangle, with no axioms at all** (the port of
  `TDLean.Constructive.CxRectInt`).

  For a rectangle `[x₁, x₂] × [y₁, y₂]` with rational corners (`C.Rct`) and `F` uniformly continuous on it
  (`C.UCS`), `C.rint F r = ∫_bottom + ∫_right − ∫_top − ∫_left`, each side a `C.intI` of `F` along a clamped
  parametrization (so `F` is only read on the rectangle).
  * integrals only see `[a, b]` (`C.intI_congr_on`);
  * **gluing**: cutting the rectangle vertically or horizontally splits the boundary integral (`C.glueV`, `C.glueH`);
  * linearity (`C.rint_add`, `C.rint_neg`), pointwise equality (`C.rint_congr`) and the bound
    `n1 (∮ E) ≤ 4e (|Δx| + |Δy|)` for `n1 E ≤ e` (`C.rint_bound`);
  * **affine functions integrate to `0`** (`C.rint_aff`), by the fundamental theorem of calculus on each side with
    the primitive `α(z − c) + β(z − c)²/2`.
  The complex identities are proved by the normal forms of `QPoly` (`CE.eqvQ`).

  Guards: `TDLean/Audit/PureRealWave44.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Clamp

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Integrals only see `[a, b]` -/

theorem Q.sub_nonneg' {a b : Q} (h : Q.Le a b) : Q.Le 0 (b + -a) :=
  Q.le_of_eqv_of_le (Q.add_neg_self a) (Q.add_le_add h (Q.le_refl (-a)))

theorem R.pt_mem {a b : Q} (hab : Q.Le a b) {N i : Nat} (hi : i ≤ N) :
    Q.Le a (R.pt a b N i) ∧ Q.Le (R.pt a b N i) b := by
  have hs : Q.Le 0 (R.step a b N) := Q.mul_nonneg (Q.sub_nonneg' hab) (Q.invSucc_nonneg N)
  refine ⟨Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.ofNat_nonneg i) hs), ?_⟩
  obtain ⟨d, rfl⟩ := le_split hi
  have e : Q.Eqv (R.pt a b (i + d) i + qn (d + 1) * R.step a b (i + d)) b := by
    unfold R.pt R.step; generalize a = x; generalize b = y; pring
  exact Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.ofNat_nonneg _) hs)) e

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
    exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hRS)))) e

namespace C

/-- **Integrals only see `[a, b]`.** -/
theorem intI_congr_on {g1 g2 : R → C} {M1 M2 : Nat} {ω1 ω2 : Nat → Nat} (h1 : UCI g1 M1 ω1)
    (h2 : UCI g2 M2 ω2) {a b : Q} (ha1 : Q.Le (Q.abs a) (qn M1)) (hb1 : Q.Le (Q.abs b) (qn M1))
    (ha2 : Q.Le (Q.abs a) (qn M2)) (hb2 : Q.Le (Q.abs b) (qn M2)) (hab : Q.Le a b)
    (h : ∀ q, Q.Le a q → Q.Le q b → Eqv (g1 (R.ofQ q)) (g2 (R.ofQ q))) :
    Eqv (intI g1 h1 ha1 hb1) (intI g2 h2 ha2 hb2) :=
  eqv_symm (intI_of_spec h2 ha2 hb2 (R.IsIntegralOn_congr_on (f := fun x => (g1 x).re)
    (g := fun x => (g2 x).re) hab (fun q hq1 hq2 => (h q hq1 hq2).1)
    (R.integral_spec (reUCI h1) ha1 hb1)) (R.IsIntegralOn_congr_on (f := fun x => (g1 x).im)
      (g := fun x => (g2 x).im) hab (fun q hq1 hq2 => (h q hq1 hq2).2)
      (R.integral_spec (imUCI h1) ha1 hb1)))

/-! ### Complex identities -/

def add2L : CE := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3)))
def add2R : CE := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))

theorem add2_alg (a b c d : C) : Eqv (a + b + -(c + d)) ((a + -c) + (b + -d)) := by
  have h : Eqv (add2L.toC [a, b, c, d]) (add2R.toC [a, b, c, d]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

def neg2L : CE := .add (.neg (.var 0)) (.neg (.neg (.var 1)))
def neg2R : CE := .neg (.add (.var 0) (.neg (.var 1)))

theorem neg2_alg (a b : C) : Eqv (-a + - -b) (-(a + -b)) := by
  have h : Eqv (neg2L.toC [a, b]) (neg2R.toC [a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

def mulIL : CE := .add (.mul (.var 0) .I) (.neg (.mul (.var 1) .I))
def mulIR : CE := .mul (.add (.var 0) (.neg (.var 1))) .I

theorem mulI_alg (a b : C) : Eqv (a * I + -(b * I)) ((a + -b) * I) := by
  have h : Eqv (mulIL.toC [a, b]) (mulIR.toC [a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

def distrIL : CE := .mul (.add (.var 0) (.var 1)) .I
def distrIR : CE := .add (.mul (.var 0) .I) (.mul (.var 1) .I)

theorem distrI_alg (a b : C) : Eqv ((a + b) * I) (a * I + b * I) := by
  have h : Eqv (distrIL.toC [a, b]) (distrIR.toC [a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

def negIL : CE := .mul (.neg (.var 0)) .I
def negIR : CE := .neg (.mul (.var 0) .I)

theorem negI_alg (a : C) : Eqv (-a * I) (-(a * I)) := by
  have h : Eqv (negIL.toC [a]) (negIR.toC [a]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

/-! ### Norms -/

/-- A bound for `n1 z`, as a natural number. -/
def cxM (z : C) : Nat := R.bound z.re + R.bound z.im

theorem n1_le_cxM (z : C) : R.Le (n1 z) (R.ofQ (qn (cxM z))) :=
  R.le_trans (R.add_le_add (R.abs_le_bound z.re) (R.abs_le_bound z.im)) (R.le_of_eqv (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (show Q.Eqv (qn (R.bound z.re) + qn (R.bound z.im)) (qn (R.bound z.re + R.bound z.im)) by
      generalize R.bound z.re = u; generalize R.bound z.im = w; pring))))

theorem n1_mul_le_ofQ {z w : C} {c : Q} (hz : R.Le (n1 z) (R.ofQ c)) : R.Le (n1 (z * w)) (R.ofQ c * n1 w) :=
  R.le_trans (n1_mul_le z w) (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv
    (R.mul_le_mul_left (n1_nonneg w) hz) (R.mul_comm _ _)))

theorem R.mul_le_mul_both {a b c d : R} (ha : R.Le (R.ofQ 0) a) (hab : R.Le a b) (hc : R.Le (R.ofQ 0) c)
    (hcd : R.Le c d) : R.Le (a * c) (b * d) :=
  R.le_trans (R.mul_le_mul_left ha hcd) (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv
    (R.mul_le_mul_left (R.le_trans hc hcd) hab) (R.mul_comm _ _)))

theorem n1_I_le : R.Le (n1 I) (R.ofQ 1) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const 1))) (e2 := .const 1) fun _ => show Q.Eqv (Q.abs 0 + Q.abs 1) 1 by decide)

theorem n1_mul_I (u : C) : R.Le (n1 (u * I)) (n1 u) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_left (n1_nonneg u) n1_I_le)
    (R.le_of_eqv (RE.eqv [n1 u] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 * 1) (v 0)
      generalize v 0 = x; pring)))

theorem uci_add {f g : R → C} {M : Nat} {ω1 ω2 : Nat → Nat} (hf : UCI f M ω1)
    (hg : UCI g M ω2) : UCI (fun t => f t + g t) M (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) :=
  fun k x y hx hy hxy => R.le_of_eqv_of_le (n1_respects (add2_alg _ _ _ _))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add
      (hf _ x y hx hy (R.le_trans hxy (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))))
      (hg _ x y hx hy (R.le_trans hxy (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double k))))))

theorem uci_neg {f : R → C} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) : UCI (fun t => -f t) M ω :=
  fun k x y hx hy hxy => R.le_of_eqv_of_le (R.eqv_trans (n1_respects (neg2_alg _ _)) (n1_neg _)) (hf k x y hx hy hxy)

/-! ### Rectangles -/

/-- **A rectangle** `[x₁, x₂] × [y₁, y₂]` with rational corners. -/
structure Rct where
  x1 : Q
  x2 : Q
  y1 : Q
  y2 : Q
  hx : Q.Lt x1 x2
  hy : Q.Lt y1 y2

/-- The closed rectangle. -/
abbrev Rct.In (r : Rct) (z : C) : Prop :=
  (R.Le (R.ofQ r.x1) z.re ∧ R.Le z.re (R.ofQ r.x2)) ∧ (R.Le (R.ofQ r.y1) z.im ∧ R.Le z.im (R.ofQ r.y2))

/-- The corners lie in `[−M, M]`. -/
structure Rct.Bd (r : Rct) (M : Nat) : Prop where
  x1 : Q.Le (Q.abs r.x1) (qn M)
  x2 : Q.Le (Q.abs r.x2) (qn M)
  y1 : Q.Le (Q.abs r.y1) (qn M)
  y2 : Q.Le (Q.abs r.y2) (qn M)

/-- **Uniform continuity on a set**, with the modulus as data. -/
def UCS (D : C → Prop) (F : C → C) (ω : Nat → Nat) : Prop :=
  ∀ k z w, D z → D w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ω k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k))

theorem UCS.mono {D D' : C → Prop} (h : ∀ z, D' z → D z) {F : C → C} {ω : Nat → Nat}
    (hF : UCS D F ω) : UCS D' F ω :=
  fun k z w hz hw hzw => hF k z w (h z hz) (h w hw) hzw

/-- The horizontal side at height `y`, clamped to `[a, b]`. -/
def hp (y a b : Q) (t : R) : C := ⟨R.clampQ a b t, R.ofQ y⟩

/-- The vertical side at `x`, clamped to `[a, b]`. -/
def vp (x a b : Q) (t : R) : C := ⟨R.ofQ x, R.clampQ a b t⟩

theorem abs_self_sub (y : Q) : R.Eqv (R.abs (R.ofQ y + -R.ofQ y)) (R.ofQ 0) :=
  RE.eqv [] (e1 := .abs (.add (.const y) (.neg (.const y)))) (e2 := .const 0) fun _ =>
    Q.eqv_trans' (Q.abs_respects (Q.add_neg_self y)) (show Q.Eqv (Q.abs 0) 0 by decide)

theorem add_zero_r (u : R) : R.Eqv (u + R.ofQ 0) u :=
  RE.eqv [u] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by
    show Q.Eqv (v 0 + 0) (v 0)
    generalize v 0 = x; pring

theorem zero_add_r (u : R) : R.Eqv (R.ofQ 0 + u) u :=
  RE.eqv [u] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
    show Q.Eqv (0 + v 0) (v 0)
    generalize v 0 = x; pring

theorem n1_hp_sub (y a b : Q) (t t' : R) : R.Le (n1 (hp y a b t + -hp y a b t')) (R.abs (t + -t')) := by
  show R.Le (R.abs (R.clampQ a b t + -R.clampQ a b t') + R.abs (R.ofQ y + -R.ofQ y)) _
  exact R.le_trans (R.add_le_add (R.clampQ_lip a b t t') (R.le_of_eqv (abs_self_sub y))) (R.le_of_eqv (add_zero_r _))

theorem n1_vp_sub (x a b : Q) (t t' : R) : R.Le (n1 (vp x a b t + -vp x a b t')) (R.abs (t + -t')) := by
  show R.Le (R.abs (R.ofQ x + -R.ofQ x) + R.abs (R.clampQ a b t + -R.clampQ a b t')) _
  exact R.le_trans (R.add_le_add (R.le_of_eqv (abs_self_sub x)) (R.clampQ_lip a b t t')) (R.le_of_eqv (zero_add_r _))

theorem Q.le_of_lt' {a b : Q} (h : Q.Lt a b) : Q.Le a b := Z.le_of_lt h

theorem hp_in (r : Rct) {y : Q} (h1 : Q.Le r.y1 y) (h2 : Q.Le y r.y2) (t : R) : r.In (hp y r.x1 r.x2 t) :=
  ⟨⟨R.clampQ_lo _ _ t, R.clampQ_hi (Q.le_of_lt' r.hx) t⟩, ⟨R.ofQ_le h1, R.ofQ_le h2⟩⟩

theorem vp_in (r : Rct) {x : Q} (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2) (t : R) : r.In (vp x r.y1 r.y2 t) :=
  ⟨⟨R.ofQ_le h1, R.ofQ_le h2⟩, ⟨R.clampQ_lo _ _ t, R.clampQ_hi (Q.le_of_lt' r.hy) t⟩⟩

theorem hp_uci {r : Rct} {F : C → C} {ω : Nat → Nat} (hF : UCS r.In F ω) {y : Q}
    (h1 : Q.Le r.y1 y) (h2 : Q.Le y r.y2) (M : Nat) : UCI (fun t => F (hp y r.x1 r.x2 t)) M ω :=
  fun k t t' _ _ h => hF k _ _ (hp_in r h1 h2 t) (hp_in r h1 h2 t') (R.le_trans (n1_hp_sub _ _ _ t t') h)

theorem vp_uci {r : Rct} {F : C → C} {ω : Nat → Nat} (hF : UCS r.In F ω) {x : Q}
    (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2) (M : Nat) : UCI (fun t => F (vp x r.y1 r.y2 t) * I) M ω :=
  fun k t t' _ _ h => R.le_trans (R.le_of_eqv_of_le (n1_respects (mulI_alg _ _)) (n1_mul_I _))
    (hF k _ _ (vp_in r h1 h2 t) (vp_in r h1 h2 t') (R.le_trans (n1_vp_sub _ _ _ t t') h))

/-- **`∮_{∂r} F`**: bottom + right − top − left. -/
def rint (F : C → C) (r : Rct) {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M) : C :=
  intI (fun t => F (hp r.y1 r.x1 r.x2 t)) (hp_uci hF (Q.le_refl _) (Q.le_of_lt' r.hy) M) hM.x1 hM.x2 +
    intI (fun t => F (vp r.x2 r.y1 r.y2 t) * I) (vp_uci hF (Q.le_of_lt' r.hx) (Q.le_refl _) M) hM.y1 hM.y2 +
    -intI (fun t => F (hp r.y2 r.x1 r.x2 t)) (hp_uci hF (Q.le_of_lt' r.hy) (Q.le_refl _) M) hM.x1 hM.x2 +
    -intI (fun t => F (vp r.x1 r.y1 r.y2 t) * I) (vp_uci hF (Q.le_refl _) (Q.le_of_lt' r.hx) M) hM.y1 hM.y2

/-- `∮` respects pointwise equality on the rectangle, whatever the data. -/
theorem rint_congr {F G : C → C} {r : Rct} {ω1 ω2 : Nat → Nat} (hF : UCS r.In F ω1)
    (hG : UCS r.In G ω2) {M1 M2 : Nat} (hM1 : r.Bd M1) (hM2 : r.Bd M2)
    (e : ∀ z, r.In z → Eqv (F z) (G z)) : Eqv (rint F r hF hM1) (rint G r hG hM2) :=
  add_respects (add_respects (add_respects
    (intI_congr _ _ _ _ _ _ fun t => e _ (hp_in r (Q.le_refl _) (Q.le_of_lt' r.hy) t))
    (intI_congr _ _ _ _ _ _ fun t => mul_respects (e _ (vp_in r (Q.le_of_lt' r.hx) (Q.le_refl _) t)) (eqv_refl _)))
    (neg_respects (intI_congr _ _ _ _ _ _ fun t => e _ (hp_in r (Q.le_of_lt' r.hy) (Q.le_refl _) t))))
    (neg_respects (intI_congr _ _ _ _ _ _ fun t => mul_respects (e _ (vp_in r (Q.le_refl _) (Q.le_of_lt' r.hx) t))
      (eqv_refl _)))

def add4L : CE := .add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
  (.add (.add (.add (.var 4) (.var 5)) (.neg (.var 6))) (.neg (.var 7)))
def add4R : CE := .add (.add (.add (.add (.var 0) (.var 4)) (.add (.var 1) (.var 5))) (.neg (.add (.var 2) (.var 6))))
  (.neg (.add (.var 3) (.var 7)))

theorem add4_alg (B1 V1 T1 L1 B2 V2 T2 L2 : C) :
    Eqv ((B1 + V1 + -T1 + -L1) + (B2 + V2 + -T2 + -L2)) ((B1 + B2) + (V1 + V2) + -(T1 + T2) + -(L1 + L2)) := by
  have h : Eqv (add4L.toC [B1, V1, T1, L1, B2, V2, T2, L2]) (add4R.toC [B1, V1, T1, L1, B2, V2, T2, L2]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

def neg4L : CE := .neg (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
def neg4R : CE := .add (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.neg (.neg (.var 2)))) (.neg (.neg (.var 3)))

theorem neg4_alg (B V T L : C) : Eqv (-(B + V + -T + -L)) (-B + -V + - -T + - -L) := by
  have h : Eqv (neg4L.toC [B, V, T, L]) (neg4R.toC [B, V, T, L]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

/-- **Linearity**: `∮ (F + G) = ∮ F + ∮ G`. -/
theorem rint_add {F G : C → C} {r : Rct} {ω1 ω2 ω : Nat → Nat} (hF : UCS r.In F ω1)
    (hG : UCS r.In G ω2) (hFG : UCS r.In (fun z => F z + G z) ω) {M : Nat} (hM : r.Bd M) :
    Eqv (rint (fun z => F z + G z) r hFG hM) (rint F r hF hM + rint G r hG hM) := by
  refine eqv_symm (eqv_trans (add4_alg _ _ _ _ _ _ _ _) (add_respects (add_respects
    (add_respects (eqv_symm (intI_add _ _ _ _ _)) ?_) (neg_respects (eqv_symm
      (intI_add _ _ _ _ _)))) (neg_respects ?_)))
  · exact eqv_trans (eqv_symm (intI_add _ _ (uci_add (vp_uci hF (Q.le_of_lt' r.hx) (Q.le_refl _) M)
      (vp_uci hG (Q.le_of_lt' r.hx) (Q.le_refl _) M)) _ _)) (intI_congr _ _ _ _ _ _
        fun t => eqv_symm (distrI_alg _ _))
  · exact eqv_trans (eqv_symm (intI_add _ _ (uci_add (vp_uci hF (Q.le_refl _) (Q.le_of_lt' r.hx) M)
      (vp_uci hG (Q.le_refl _) (Q.le_of_lt' r.hx) M)) _ _)) (intI_congr _ _ _ _ _ _
        fun t => eqv_symm (distrI_alg _ _))

/-- **Linearity**: `∮ (−F) = −∮ F`. -/
theorem rint_neg {F : C → C} {r : Rct} {ω ω' : Nat → Nat} (hF : UCS r.In F ω)
    (hN : UCS r.In (fun z => -F z) ω') {M : Nat} (hM : r.Bd M) :
    Eqv (rint (fun z => -F z) r hN hM) (-rint F r hF hM) := by
  refine eqv_symm (eqv_trans (neg4_alg _ _ _ _) (add_respects (add_respects (add_respects
    (eqv_symm (intI_neg _ _ _ _)) ?_) (neg_respects (eqv_symm (intI_neg _ _ _ _)))) (neg_respects ?_)))
  · exact eqv_trans (eqv_symm (intI_neg _ (uci_neg (vp_uci hF (Q.le_of_lt' r.hx) (Q.le_refl _) M)) _ _))
      (intI_congr _ _ _ _ _ _ fun t => eqv_symm (negI_alg _))
  · exact eqv_trans (eqv_symm (intI_neg _ (uci_neg (vp_uci hF (Q.le_refl _) (Q.le_of_lt' r.hx) M)) _ _))
      (intI_congr _ _ _ _ _ _ fun t => eqv_symm (negI_alg _))

/-! ### Gluing -/

/-- The left part `[x₁, c] × [y₁, y₂]`. -/
def Rct.left (r : Rct) (c : Q) (h : Q.Lt r.x1 c) : Rct := ⟨r.x1, c, r.y1, r.y2, h, r.hy⟩

/-- The right part `[c, x₂] × [y₁, y₂]`. -/
def Rct.right (r : Rct) (c : Q) (h : Q.Lt c r.x2) : Rct := ⟨c, r.x2, r.y1, r.y2, h, r.hy⟩

/-- The lower part `[x₁, x₂] × [y₁, c]`. -/
def Rct.down (r : Rct) (c : Q) (h : Q.Lt r.y1 c) : Rct := ⟨r.x1, r.x2, r.y1, c, r.hx, h⟩

/-- The upper part `[x₁, x₂] × [c, y₂]`. -/
def Rct.up (r : Rct) (c : Q) (h : Q.Lt c r.y2) : Rct := ⟨r.x1, r.x2, c, r.y2, r.hx, h⟩

theorem left_in {r : Rct} {c : Q} {h : Q.Lt r.x1 c} (h2 : Q.Le c r.x2) {z : C} (hz : (r.left c h).In z) : r.In z :=
  ⟨⟨hz.1.1, R.le_trans hz.1.2 (R.ofQ_le h2)⟩, hz.2⟩

theorem right_in {r : Rct} {c : Q} {h : Q.Lt c r.x2} (h1 : Q.Le r.x1 c) {z : C} (hz : (r.right c h).In z) : r.In z :=
  ⟨⟨R.le_trans (R.ofQ_le h1) hz.1.1, hz.1.2⟩, hz.2⟩

theorem down_in {r : Rct} {c : Q} {h : Q.Lt r.y1 c} (h2 : Q.Le c r.y2) {z : C} (hz : (r.down c h).In z) : r.In z :=
  ⟨hz.1, ⟨hz.2.1, R.le_trans hz.2.2 (R.ofQ_le h2)⟩⟩

theorem up_in {r : Rct} {c : Q} {h : Q.Lt c r.y2} (h1 : Q.Le r.y1 c) {z : C} (hz : (r.up c h).In z) : r.In z :=
  ⟨hz.1, ⟨R.le_trans (R.ofQ_le h1) hz.2.1, hz.2.2⟩⟩

def glueVL : CE := .add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
  (.add (.add (.add (.var 4) (.var 5)) (.neg (.var 6))) (.neg (.var 1)))
def glueVR : CE := .add (.add (.add (.add (.var 0) (.var 4)) (.var 5)) (.neg (.add (.var 2) (.var 6)))) (.neg (.var 3))

theorem glueV_alg (BL Vc TL V1 BR V2 TR : C) :
    Eqv ((BL + Vc + -TL + -V1) + (BR + V2 + -TR + -Vc)) ((BL + BR) + V2 + -(TL + TR) + -V1) := by
  have h : Eqv (glueVL.toC [BL, Vc, TL, V1, BR, V2, TR]) (glueVR.toC [BL, Vc, TL, V1, BR, V2, TR]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

def glueHL : CE := .add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
  (.add (.add (.add (.var 2) (.var 4)) (.neg (.var 5))) (.neg (.var 6)))
def glueHR : CE := .add (.add (.add (.var 0) (.add (.var 1) (.var 4))) (.neg (.var 5))) (.neg (.add (.var 3) (.var 6)))

theorem glueH_alg (B VR1 Tc VL1 VR2 T VL2 : C) :
    Eqv ((B + VR1 + -Tc + -VL1) + (Tc + VR2 + -T + -VL2)) (B + (VR1 + VR2) + -T + -(VL1 + VL2)) := by
  have h : Eqv (glueHL.toC [B, VR1, Tc, VL1, VR2, T, VL2]) (glueHR.toC [B, VR1, Tc, VL1, VR2, T, VL2]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

theorem clamp_lo_eq {a b c : Q} {q : Q} (h1 : Q.Le a q) (h2 : Q.Le q c) (hcb : Q.Le c b) :
    R.Eqv (R.clampQ a b (R.ofQ q)) (R.clampQ a c (R.ofQ q)) :=
  R.eqv_trans (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le (Q.le_trans h2 hcb)))
    (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)))

theorem clamp_hi_eq {a b c : Q} {q : Q} (h1 : Q.Le c q) (h2 : Q.Le q b) (hac : Q.Le a c) :
    R.Eqv (R.clampQ a b (R.ofQ q)) (R.clampQ c b (R.ofQ q)) :=
  R.eqv_trans (R.clampQ_eqv (R.ofQ_le (Q.le_trans hac h1)) (R.ofQ_le h2))
    (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)))

section
variable {F : C → C} (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))

include hFe in
/-- A horizontal side splits at `c`. -/
theorem hside_split {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)
    {y : Q} (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2) {c : Q} (h1 : Q.Lt r.x1 c)
    (h2 : Q.Lt c r.x2) (hc : Q.Le (Q.abs c) (qn M)) :
    Eqv (intI (fun t => F (hp y r.x1 c t))
          (hp_uci (r := r.left c h1) (hF.mono fun _ hz => left_in (Q.le_of_lt' h2) hz) hy1 hy2 M) hM.x1 hc +
        intI (fun t => F (hp y c r.x2 t))
          (hp_uci (r := r.right c h2) (hF.mono fun _ hz => right_in (Q.le_of_lt' h1) hz) hy1 hy2 M) hc hM.x2)
      (intI (fun t => F (hp y r.x1 r.x2 t)) (hp_uci hF hy1 hy2 M) hM.x1 hM.x2) := by
  have hs := intI_split (hp_uci hF hy1 hy2 M)
    (fun h => hFe ⟨R.clampQ_respects _ _ h, R.eqv_refl _⟩) hM.x1 hc hM.x2 h1 h2
  have c1 := intI_congr_on (hp_uci hF hy1 hy2 M)
    (hp_uci (r := r.left c h1) (hF.mono fun _ hz => left_in (Q.le_of_lt' h2) hz) hy1 hy2 M)
    hM.x1 hc hM.x1 hc (Q.le_of_lt' h1) fun q hq1 hq2 =>
      hFe ⟨clamp_lo_eq hq1 hq2 (Q.le_of_lt' h2), R.eqv_refl _⟩
  have c2 := intI_congr_on (hp_uci hF hy1 hy2 M)
    (hp_uci (r := r.right c h2) (hF.mono fun _ hz => right_in (Q.le_of_lt' h1) hz) hy1 hy2 M)
    hc hM.x2 hc hM.x2 (Q.le_of_lt' h2) fun q hq1 hq2 =>
      hFe ⟨clamp_hi_eq hq1 hq2 (Q.le_of_lt' h1), R.eqv_refl _⟩
  exact eqv_symm (eqv_trans hs (add_respects c1 c2))

include hFe in
/-- A vertical side splits at `c`. -/
theorem vside_split {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)
    {x : Q} (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2) {c : Q} (h1 : Q.Lt r.y1 c)
    (h2 : Q.Lt c r.y2) (hc : Q.Le (Q.abs c) (qn M)) :
    Eqv (intI (fun t => F (vp x r.y1 c t) * I)
          (vp_uci (r := r.down c h1) (hF.mono fun _ hz => down_in (Q.le_of_lt' h2) hz) hx1 hx2 M) hM.y1 hc +
        intI (fun t => F (vp x c r.y2 t) * I)
          (vp_uci (r := r.up c h2) (hF.mono fun _ hz => up_in (Q.le_of_lt' h1) hz) hx1 hx2 M) hc hM.y2)
      (intI (fun t => F (vp x r.y1 r.y2 t) * I) (vp_uci hF hx1 hx2 M) hM.y1 hM.y2) := by
  have hs := intI_split (vp_uci hF hx1 hx2 M) (fun h => mul_respects
    (hFe ⟨R.eqv_refl _, R.clampQ_respects _ _ h⟩) (eqv_refl _)) hM.y1 hc hM.y2 h1 h2
  have c1 := intI_congr_on (vp_uci hF hx1 hx2 M)
    (vp_uci (r := r.down c h1) (hF.mono fun _ hz => down_in (Q.le_of_lt' h2) hz) hx1 hx2 M)
    hM.y1 hc hM.y1 hc (Q.le_of_lt' h1) fun q hq1 hq2 =>
      mul_respects (hFe ⟨R.eqv_refl _, clamp_lo_eq hq1 hq2 (Q.le_of_lt' h2)⟩) (eqv_refl _)
  have c2 := intI_congr_on (vp_uci hF hx1 hx2 M)
    (vp_uci (r := r.up c h2) (hF.mono fun _ hz => up_in (Q.le_of_lt' h1) hz) hx1 hx2 M)
    hc hM.y2 hc hM.y2 (Q.le_of_lt' h2) fun q hq1 hq2 =>
      mul_respects (hFe ⟨R.eqv_refl _, clamp_hi_eq hq1 hq2 (Q.le_of_lt' h1)⟩) (eqv_refl _)
  exact eqv_symm (eqv_trans hs (add_respects c1 c2))

include hFe in
/-- **Vertical gluing**: `∮_{left} + ∮_{right} = ∮`. -/
theorem glueV {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M) {c : Q}
    (h1 : Q.Lt r.x1 c) (h2 : Q.Lt c r.x2) (hc : Q.Le (Q.abs c) (qn M)) :
    Eqv (rint F (r.left c h1) (hF.mono fun _ hz => left_in (Q.le_of_lt' h2) hz) ⟨hM.x1, hc, hM.y1, hM.y2⟩ +
        rint F (r.right c h2) (hF.mono fun _ hz => right_in (Q.le_of_lt' h1) hz) ⟨hc, hM.x2, hM.y1, hM.y2⟩)
      (rint F r hF hM) := by
  refine eqv_trans (glueV_alg _ _ _ _ _ _ _) ?_
  exact add_respects (add_respects (add_respects
    (hside_split hFe hF hM (Q.le_refl _) (Q.le_of_lt' r.hy) h1 h2 hc) (eqv_refl _))
    (neg_respects (hside_split hFe hF hM (Q.le_of_lt' r.hy) (Q.le_refl _) h1 h2 hc))) (eqv_refl _)

include hFe in
/-- **Horizontal gluing**: `∮_{down} + ∮_{up} = ∮`. -/
theorem glueH {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M) {c : Q}
    (h1 : Q.Lt r.y1 c) (h2 : Q.Lt c r.y2) (hc : Q.Le (Q.abs c) (qn M)) :
    Eqv (rint F (r.down c h1) (hF.mono fun _ hz => down_in (Q.le_of_lt' h2) hz) ⟨hM.x1, hM.x2, hM.y1, hc⟩ +
        rint F (r.up c h2) (hF.mono fun _ hz => up_in (Q.le_of_lt' h1) hz) ⟨hM.x1, hM.x2, hc, hM.y2⟩)
      (rint F r hF hM) := by
  refine eqv_trans (glueH_alg _ _ _ _ _ _ _) ?_
  exact add_respects (add_respects (add_respects (eqv_refl _)
    (vside_split hFe hF hM (Q.le_of_lt' r.hx) (Q.le_refl _) h1 h2 hc)) (eqv_refl _))
    (neg_respects (vside_split hFe hF hM (Q.le_refl _) (Q.le_of_lt' r.hx) h1 h2 hc))

end

/-! ### The bound -/

/-- **`n1 (∮_{∂r} F) ≤ 4e (|Δx| + |Δy|)`** for `n1 F ≤ e` on the rectangle. -/
theorem rint_bound {F : C → C} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat}
    (hM : r.Bd M) {e : Q} (he : Q.Le 0 e) (hE : ∀ z, r.In z → R.Le (n1 (F z)) (R.ofQ e)) :
    R.Le (n1 (rint F r hF hM)) (R.ofQ (qn 4 * e * (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)))) := by
  have b1 := intI_bound (hp_uci hF (Q.le_refl _) (Q.le_of_lt' r.hy) M) hM.x1 hM.x2 he
    (fun t _ => hE _ (hp_in r (Q.le_refl _) (Q.le_of_lt' r.hy) t))
  have b2 := intI_bound (vp_uci hF (Q.le_of_lt' r.hx) (Q.le_refl _) M) hM.y1 hM.y2 he
    (fun t _ => R.le_trans (n1_mul_I _) (hE _ (vp_in r (Q.le_of_lt' r.hx) (Q.le_refl _) t)))
  have b3 := intI_bound (hp_uci hF (Q.le_of_lt' r.hy) (Q.le_refl _) M) hM.x1 hM.x2 he
    (fun t _ => hE _ (hp_in r (Q.le_of_lt' r.hy) (Q.le_refl _) t))
  have b4 := intI_bound (vp_uci hF (Q.le_refl _) (Q.le_of_lt' r.hx) M) hM.y1 hM.y2 he
    (fun t _ => R.le_trans (n1_mul_I _) (hE _ (vp_in r (Q.le_refl _) (Q.le_of_lt' r.hx) t)))
  refine R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _)
    (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add b1 b2))
      (R.le_of_eqv_of_le (n1_neg _) b3))) (R.le_of_eqv_of_le (n1_neg _) b4)) ?_)
  generalize Q.abs (r.x2 - r.x1) = X
  generalize Q.abs (r.y2 - r.y1) = Y
  refine R.le_of_eqv (R.eqv_trans (R.add_respects (R.add_respects R.ofQ_add (R.eqv_refl _)) (R.eqv_refl _))
    (R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_))))
  generalize e = u; pring

/-! ### Affine functions -/

/-- `α + β (z − c)`. -/
def aff (α β c0 : C) (z : C) : C := α + β * (z + -c0)

/-- `1/2`. -/
def hlf : C := ofR (R.ofQ (invSucc 1))

/-- The primitive `α (z − c) + β (z − c)²/2`. -/
def affP (α β c0 : C) (z : C) : C := α * (z + -c0) + β * ((z + -c0) * (z + -c0)) * hlf

theorem aff_respects (α β c0 : C) {a b : C} (h : Eqv a b) : Eqv (aff α β c0 a) (aff α β c0 b) :=
  add_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects h (eqv_refl _)))

theorem affP_respects (α β c0 : C) {a b : C} (h : Eqv a b) : Eqv (affP α β c0 a) (affP α β c0 b) :=
  add_respects (mul_respects (eqv_refl _) (add_respects h (eqv_refl _))) (mul_respects
    (mul_respects (eqv_refl _) (mul_respects (add_respects h (eqv_refl _)) (add_respects h (eqv_refl _)))) (eqv_refl _))

/-- `affP` at `v`, over the variables `α, β, c₀` (`0, 1, 2`). -/
def affPE (v : CE) : CE :=
  .add (.mul (.var 0) (.add v (.neg (.var 2))))
    (.mul (.mul (.var 1) (.mul (.add v (.neg (.var 2))) (.add v (.neg (.var 2))))) (.ofQ (invSucc 1)))

def affE (v : CE) : CE := .add (.var 0) (.mul (.var 1) (.add v (.neg (.var 2))))

def polyL : CE := .add (.add (affPE (.add (.var 3) (.var 4))) (.neg (affPE (.var 3)))) (.neg (.mul (affE (.var 3)) (.var 4)))
def polyR : CE := .mul (.mul (.var 1) (.mul (.var 4) (.var 4))) (.ofQ (invSucc 1))

theorem poly_alg (α β c0 z H : C) :
    Eqv (affP α β c0 (z + H) + -affP α β c0 z + -(aff α β c0 z * H)) (β * (H * H) * hlf) := by
  have h : Eqv (polyL.toC [α, β, c0, z, H]) (polyR.toC [α, β, c0, z, H]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

theorem n1_hlf_le : R.Le (n1 hlf) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const (invSucc 1))) (.abs (.const 0)))
    (e2 := .const (invSucc 1)) fun _ => show Q.Eqv (Q.abs (invSucc 1) + Q.abs 0) (invSucc 1) by decide))
    (R.ofQ_le (Q.invSucc_le_one 1))

theorem poly_norm {β H : C} {B : Nat} (hβ : R.Le (n1 β) (R.ofQ (qn B))) {u : R} (hH : R.Le (n1 H) u) :
    R.Le (n1 (β * (H * H) * hlf)) (R.ofQ (qn B) * (u * u)) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_left (n1_nonneg _) n1_hlf_le)
    (R.le_trans (R.le_of_eqv (RE.eqv [n1 (β * (H * H))] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 * 1) (v 0)
      generalize v 0 = x; pring)) (R.le_trans (n1_mul_le_ofQ hβ)
        (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg B)) (R.le_trans (n1_mul_le _ _)
          (R.mul_le_mul_both (n1_nonneg _) hH (n1_nonneg _) hH))))))

/-- A quadratic remainder gives a derivative along `[−M, M]`. -/
theorem hasDerivRM_of_quad {G g : R → C} {B M : Nat}
    (hq : ∀ x h, R.Le (n1 (G (x + h) + -G x + -(g x * ofR h))) (R.ofQ (qn B) * (R.abs h * R.abs h))) :
    HasDerivRM G g M (fun k => B * (k + 1)) := by
  intro k x h _ _ hs
  have ha := R.abs_nonneg h
  refine R.le_trans (hq x h) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg B))
    (R.mul_le_mul_both ha hs ha (R.le_refl _))) ?_)
  generalize R.abs h = n at ha ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .mul (.const (qn B)) (.mul (.const (invSucc (B * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (qn B * invSucc (B * (k + 1)))) (.var 0)) fun v => by
      show Q.Eqv (qn B * (invSucc (B * (k + 1)) * v 0)) (qn B * invSucc (B * (k + 1)) * v 0)
      generalize v 0 = x; generalize qn B = b; generalize invSucc (B * (k + 1)) = i; pring)) ?_
  exact R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv
    (R.mul_le_mul_left ha (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))) (R.mul_comm _ _))

theorem hsh_h (t h : R) (y : Q) : Eqv (⟨t + h, R.ofQ y⟩ : C) (⟨t, R.ofQ y⟩ + ofR h) :=
  ⟨R.eqv_refl _, R.eqv_symm (add_zero_r _)⟩

theorem hsh_v (x : Q) (t h : R) : Eqv (⟨R.ofQ x, t + h⟩ : C) (⟨R.ofQ x, t⟩ + I * ofR h) :=
  ⟨RE.eqv [h] (e1 := .const x)
    (e2 := .add (.const x) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) fun v => by
      show Q.Eqv x (x + (0 * v 0 + -(1 * 0)))
      generalize v 0 = w; generalize x = y; pring,
   RE.eqv [t, h] (e1 := .add (.var 0) (.var 1))
    (e2 := .add (.var 0) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 1)))) fun v => by
      show Q.Eqv (v 0 + v 1) (v 0 + (0 * 0 + 1 * v 1))
      generalize v 0 = a; generalize v 1 = b; pring⟩

theorem n1_Ih_le (h : R) : R.Le (n1 (I * ofR h)) (R.abs h) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv
    (R.mul_le_mul_left (n1_nonneg _) n1_I_le) (R.mul_comm _ _)))
    (R.le_of_eqv (R.eqv_trans (RE.eqv [n1 (ofR h)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (1 * v 0) (v 0)
      generalize v 0 = a; pring) (n1_ofR h))))

theorem affH_deriv (α β c0 : C) (y : Q) (M : Nat) :
    HasDerivRM (fun t => affP α β c0 ⟨t, R.ofQ y⟩) (fun t => aff α β c0 ⟨t, R.ofQ y⟩) M (fun k => cxM β * (k + 1)) :=
  hasDerivRM_of_quad fun x h => R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects
    (add_respects (affP_respects α β c0 (hsh_h x h y)) (eqv_refl _)) (eqv_refl _))
    (poly_alg _ _ _ _ _))) (poly_norm (n1_le_cxM β) (R.le_of_eqv (n1_ofR h)))

theorem affV_deriv (α β c0 : C) (x : Q) (M : Nat) :
    HasDerivRM (fun t => affP α β c0 ⟨R.ofQ x, t⟩) (fun t => aff α β c0 ⟨R.ofQ x, t⟩ * I) M
      (fun k => cxM β * (k + 1)) :=
  hasDerivRM_of_quad fun t h => R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects
    (add_respects (affP_respects α β c0 (hsh_v x t h)) (eqv_refl _)) (neg_respects
      (mul_assoc _ _ _))) (poly_alg _ _ _ _ _))) (poly_norm (n1_le_cxM β) (n1_Ih_le h))

def affsubL : CE := .add (affE (.var 3)) (.neg (affE (.var 4)))
def affsubR : CE := .mul (.var 1) (.add (.var 3) (.neg (.var 4)))

theorem affsub_alg (α β c0 z w : C) : Eqv (aff α β c0 z + -aff α β c0 w) (β * (z + -w)) := by
  have h : Eqv (affsubL.toC [α, β, c0, z, w]) (affsubR.toC [α, β, c0, z, w]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

theorem aff_sub (α β c0 z w : C) :
    R.Le (n1 (aff α β c0 z + -aff α β c0 w)) (R.ofQ (qn (cxM β)) * n1 (z + -w)) :=
  R.le_of_eqv_of_le (n1_respects (affsub_alg α β c0 z w)) (n1_mul_le_ofQ (n1_le_cxM β))

theorem lip_uci {g : R → C} {B M : Nat} (hg : ∀ t t', R.Le (n1 (g t + -g t')) (R.ofQ (qn B) * R.abs (t + -t'))) :
    UCI g M (fun k => B * (k + 1)) :=
  fun k t t' _ _ h => R.le_trans (hg t t') (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg B)) h)
    (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))))

theorem n1_h_sub (y : Q) (t t' : R) : R.Le (n1 ((⟨t, R.ofQ y⟩ : C) + -⟨t', R.ofQ y⟩)) (R.abs (t + -t')) := by
  show R.Le (R.abs (t + -t') + R.abs (R.ofQ y + -R.ofQ y)) _
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv (abs_self_sub y))) (R.le_of_eqv (add_zero_r _))

theorem n1_v_sub (x : Q) (t t' : R) : R.Le (n1 ((⟨R.ofQ x, t⟩ : C) + -⟨R.ofQ x, t'⟩)) (R.abs (t + -t')) := by
  show R.Le (R.abs (R.ofQ x + -R.ofQ x) + R.abs (t + -t')) _
  exact R.le_trans (R.add_le_add (R.le_of_eqv (abs_self_sub x)) (R.le_refl _)) (R.le_of_eqv (zero_add_r _))

theorem affH_uci (α β c0 : C) (y : Q) (M : Nat) :
    UCI (fun t => aff α β c0 ⟨t, R.ofQ y⟩) M (fun k => cxM β * (k + 1)) :=
  lip_uci fun t t' => R.le_trans (aff_sub _ _ _ _ _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (n1_h_sub y t t'))

theorem affV_uci (α β c0 : C) (x : Q) (M : Nat) :
    UCI (fun t => aff α β c0 ⟨R.ofQ x, t⟩ * I) M (fun k => cxM β * (k + 1)) :=
  lip_uci fun t t' => R.le_trans (R.le_of_eqv_of_le (n1_respects (mulI_alg _ _)) (n1_mul_I _))
    (R.le_trans (aff_sub _ _ _ _ _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (n1_v_sub x t t')))

def cornerL : CE := .add (.add (.add (.add (.var 1) (.neg (.var 0))) (.add (.var 2) (.neg (.var 1))))
  (.neg (.add (.var 2) (.neg (.var 3))))) (.neg (.add (.var 3) (.neg (.var 0))))
def cornerR : CE := .ofQ 0

theorem corner_alg (P11 P21 P22 P12 : C) :
    Eqv ((P21 + -P11) + (P22 + -P21) + -(P22 + -P12) + -(P12 + -P11)) (ofR (R.ofQ 0)) := by
  have h : Eqv (cornerL.toC [P11, P21, P22, P12]) (cornerR.toC [P11, P21, P22, P12]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

/-- **Affine functions integrate to `0`** over the boundary of a rectangle. -/
theorem rint_aff (α β c0 : C) {r : Rct} {ω : Nat → Nat} (hF : UCS r.In (aff α β c0) ω)
    {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) : Eqv (rint (aff α β c0) r hF hM) (ofR (R.ofQ 0)) := by
  have hx := Q.le_of_lt' r.hx
  have hy := Q.le_of_lt' r.hy
  have hP : ∀ q : Q, ∀ {x y : R}, R.Eqv x y → Eqv (affP α β c0 ⟨x, R.ofQ q⟩) (affP α β c0 ⟨y, R.ofQ q⟩) :=
    fun _ _ _ h => affP_respects α β c0 ⟨h, R.eqv_refl _⟩
  have hP' : ∀ q : Q, ∀ {x y : R}, R.Eqv x y → Eqv (affP α β c0 ⟨R.ofQ q, x⟩) (affP α β c0 ⟨R.ofQ q, y⟩) :=
    fun _ _ _ h => affP_respects α β c0 ⟨R.eqv_refl _, h⟩
  have eH : ∀ yq : Q, ∀ q, Q.Le r.x1 q → Q.Le q r.x2 →
      Eqv (aff α β c0 (hp yq r.x1 r.x2 (R.ofQ q))) (aff α β c0 ⟨R.ofQ q, R.ofQ yq⟩) :=
    fun yq q h1 h2 => aff_respects α β c0 ⟨R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2), R.eqv_refl _⟩
  have eV : ∀ xq : Q, ∀ q, Q.Le r.y1 q → Q.Le q r.y2 →
      Eqv (aff α β c0 (vp xq r.y1 r.y2 (R.ofQ q)) * I) (aff α β c0 ⟨R.ofQ xq, R.ofQ q⟩ * I) :=
    fun xq q h1 h2 => mul_respects (aff_respects α β c0 ⟨R.eqv_refl _,
      R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)⟩) (eqv_refl _)
  have s1 := eqv_trans (intI_congr_on (hp_uci hF (Q.le_refl _) hy M) (affH_uci α β c0 r.y1 M)
    hM.x1 hM.x2 hM.x1 hM.x2 hx (eH r.y1)) (intI_ftc _ (affH_deriv α β c0 r.y1 M) (hP r.y1) hM1 hM.x1 hM.x2)
  have s2 := eqv_trans (intI_congr_on (vp_uci hF hx (Q.le_refl _) M) (affV_uci α β c0 r.x2 M)
    hM.y1 hM.y2 hM.y1 hM.y2 hy (eV r.x2)) (intI_ftc _ (affV_deriv α β c0 r.x2 M) (hP' r.x2) hM1 hM.y1 hM.y2)
  have s3 := eqv_trans (intI_congr_on (hp_uci hF hy (Q.le_refl _) M) (affH_uci α β c0 r.y2 M)
    hM.x1 hM.x2 hM.x1 hM.x2 hx (eH r.y2)) (intI_ftc _ (affH_deriv α β c0 r.y2 M) (hP r.y2) hM1 hM.x1 hM.x2)
  have s4 := eqv_trans (intI_congr_on (vp_uci hF (Q.le_refl _) hx M) (affV_uci α β c0 r.x1 M)
    hM.y1 hM.y2 hM.y1 hM.y2 hy (eV r.x1)) (intI_ftc _ (affV_deriv α β c0 r.x1 M) (hP' r.x1) hM1 hM.y1 hM.y2)
  exact eqv_trans (add_respects (add_respects (add_respects s1 s2) (neg_respects s3)) (neg_respects s4))
    (corner_alg _ _ _ _)

end C

end TDLean.PureReal
