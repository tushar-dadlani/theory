/-
  TDLean.Constructive.CxGaussShift -- **the Gaussian under imaginary shifts**:
  `∫_ℝ e^{−a(u + ib)²} du = ∫_ℝ e^{−au²} du` for real `a > 0`, rational `b ≥ 0`.

  `z ↦ e^{−az²}` is entire, so Cauchy's theorem (`Cx.rect_cauchy`) on `[−N, N] × [0, b]` makes
  the top and bottom sides differ by the vertical sides, which are `≤ 4b e^{ab²} e^{−aN²}`; the
  truncations converge to the line integrals (`Cx.LInt_trunc`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxScale
import TDLean.Constructive.CxRectCauchy
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The Gaussian** `e^{−a z²}`. -/
abbrev gF (a : R) (z : Cx) : Cx := exp (-(ofR a * (z * z)))

theorem gF_respects (a : R) {z w : Cx} (h : Eqv z w) : Eqv (gF a z) (gF a w) :=
  exp_respects (neg_respects (mul_respects (eqv_refl _) (mul_respects h h)))

theorem gdiff_alg (A z w : Cx) :
    Eqv (-(A * (z * z)) + -(-(A * (w * w)))) (-(A * ((z + w) * (z + -w)))) :=
  ⟨RE.eqv [A.re, A.im, z.re, z.im, w.re, w.im]
    (e1 := (.add (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3)
      (.var 3))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var
      2))))))) (.neg (.neg (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var
      5) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var
      4))))))))))
    (e2 := (.neg (.add (.mul (.var 0) (.add (.mul (.add (.var 2) (.var 4)) (.add (.var 2) (.neg
      (.var 4)))) (.neg (.mul (.add (.var 3) (.var 5)) (.add (.var 3) (.neg (.var 5))))))) (.neg
      (.mul (.var 1) (.add (.mul (.add (.var 2) (.var 4)) (.add (.var 3) (.neg (.var 5)))) (.mul
      (.add (.var 3) (.var 5)) (.add (.var 2) (.neg (.var 4))))))))))
    fun v => by qring,
  RE.eqv [A.re, A.im, z.re, z.im, w.re, w.im]
    (e1 := (.add (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var
      2)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))))))
      (.neg (.neg (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))))
      (.mul (.var 1) (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5))))))))))
    (e2 := (.neg (.add (.mul (.var 0) (.add (.mul (.add (.var 2) (.var 4)) (.add (.var 3) (.neg
      (.var 5)))) (.mul (.add (.var 3) (.var 5)) (.add (.var 2) (.neg (.var 4)))))) (.mul (.var 1)
      (.add (.mul (.add (.var 2) (.var 4)) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.add
      (.var 3) (.var 5)) (.add (.var 3) (.neg (.var 5))))))))))
    fun v => by qring⟩

/-- The Lipschitz constant of `e^{−az²}` on `‖z‖ ≤ B`, `0 ≤ a ≤ A`. -/
abbrev gLip (A B : Nat) : Nat :=
  2 * eB (A * (B * B)) * (1 + 2 * (A * (B * B)) * eB (2 * (A * (B * B)))) * (A * (B + B))

theorem gF_lip {a : R} {A B : Nat} (ha : R.Le (norm (ofR a)) (R.ofQ (mq A))) {z w : Cx}
    (hz : R.Le (norm z) (R.ofQ (mq B))) (hw : R.Le (norm w) (R.ofQ (mq B))) :
    R.Le (norm (gF a z + -gF a w)) (R.ofQ (mq (gLip A B)) * norm (z + -w)) := by
  have bz := bd_neg (bd_mul ha (bd_mul hz hz))
  have bw := bd_neg (bd_mul ha (bd_mul hw hw))
  have hW : R.Le (norm (-(ofR a * (z * z)) + -(-(ofR a * (w * w))))) (R.ofQ (mq (2 * (A * (B * B))))) :=
    R.le_trans (bd_add bz (bd_neg bw)) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega))))
  have hd : R.Le (norm (-(ofR a * (z * z)) + -(-(ofR a * (w * w)))))
      (R.ofQ (mq (A * (B + B))) * norm (z + -w)) := by
    refine R.le_of_eqv_of_le (norm_respects (gdiff_alg _ _ _)) (R.le_of_eqv_of_le (norm_neg _) ?_)
    refine R.le_trans (norm_mul_le_of ha) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (norm_mul_le_of (bd_add hz hw))) (R.le_of_eqv (RE.eqv [norm (z + -w)]
        (e1 := .mul (.const (mq A)) (.mul (.const (mq (B + B))) (.var 0)))
        (e2 := .mul (.const (mq (A * (B + B)))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
          simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring))))
  refine R.le_trans (exp_sub_le _ _ hW) (R.le_trans (rmul_le2 (norm_exp_ball bw)
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hd) (R.ofQ_le (ofInt_nonneg _))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (R.le_of_eqv ?_))
  exact RE.eqv [norm (z + -w)]
    (e1 := .mul (.const (mq (2 * eB (A * (B * B))))) (.mul (.const (mq (1 + 2 * (A * (B * B)) *
      eB (2 * (A * (B * B)))))) (.mul (.const (mq (A * (B + B)))) (.var 0))))
    (e2 := .mul (.const (mq (gLip A B))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold gLip
      generalize eB (A * (B * B)) = E1; generalize eB (2 * (A * (B * B))) = E2
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
      first | iring | (push_cast; iring)

/-! ## The rectangle `[−(N+1), N+1] × [0, b]` -/

theorem negmq_lt_mq (N : Nat) : Q.Lt (-mq (N + 1)) (mq (N + 1)) := by
  unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega

/-- The rectangle `[−(N+1), N+1] × [0, b]`. -/
def rG (N : Nat) {b : Q} (hb : Q.Lt 0 b) : Rct := ⟨-mq (N + 1), mq (N + 1), 0, b, negmq_lt_mq N, hb⟩

theorem rG_norm {N Bb : Nat} {b : Q} (hb : Q.Lt 0 b) (hbB : Q.Le b (mq Bb)) {z : Cx}
    (hz : (rG N hb).In z) : R.Le (norm z) (R.ofQ (mq (N + 1 + Bb))) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
  have hre : R.Le (R.abs z.re) (R.ofQ (mq (N + 1))) := R.abs_le_of_both h2
    (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-mq (N + 1))))
      (e2 := .const (mq (N + 1))) fun v => by qr2)))
  have him : R.Le (R.abs z.im) (R.ofQ (mq Bb)) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg h3) (R.le_trans h4 (R.ofQ_le hbB))
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (mq_add _ _))

theorem rG_bd (N Bb : Nat) {b : Q} (hb : Q.Lt 0 b) (hbB : Q.Le b (mq Bb)) :
    (rG N hb).Bd (N + 1 + Bb) :=
  ⟨Q.le_trans (negmq_abs_le (N + 1)) (ofInt_le (Int.ofNat_le.2 (by omega))),
   Q.le_trans (mq_abs_le (N + 1)) (ofInt_le (Int.ofNat_le.2 (by omega))),
   zero_abs_le _,
   Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_of_lt hb))) (Q.le_trans hbB
     (ofInt_le (Int.ofNat_le.2 (by omega))))⟩

theorem gF_ucs {a : R} {A : Nat} (ha : R.Le (norm (ofR a)) (R.ofQ (mq A))) {N Bb : Nat} {b : Q}
    (hb : Q.Lt 0 b) (hbB : Q.Le b (mq Bb)) :
    UCS (rG N hb).In (gF a) (fun k => gLip A (N + 1 + Bb) * (k + 1)) := fun k z w hz hw h =>
  R.le_trans (gF_lip ha (rG_norm hb hbB hz) (rG_norm hb hbB hw)) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (gLip A (N + 1 + Bb)))) (.const (invSucc (gLip A (N + 1 + Bb) * (k + 1)))))
      (e2 := .const (ofInt ((gLip A (N + 1 + Bb) : Nat) : Int) * invSucc (gLip A (N + 1 + Bb) * (k + 1))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

theorem gF_holo {a : R} {A : Nat} (ha : R.Le (norm (ofR a)) (R.ofQ (mq A))) {D : Cx → Prop}
    {B : Nat} (hD : ∀ z, D z → R.Le (norm z) (R.ofQ (mq B))) :
    HoloOn D (fun z _ => gF a z) :=
  holo_exp (holo_neg (holo_mul (holo_const (ofR a) ha) (holo_mul (holo_id hD) (holo_id hD))))

theorem rint_side_alg (B V1 T V2 : Cx) (h : Eqv (B + V1 + -T + -V2) (ofR (R.ofQ 0))) :
    Eqv (T + -B) (V1 + -V2) := by
  have e : Eqv (T + -B) ((V1 + -V2) + -(B + V1 + -T + -V2)) :=
    ⟨RE.eqv [B.re, V1.re, T.re, V2.re] (e1 := .add (.var 2) (.neg (.var 0)))
        (e2 := .add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.add (.add (.var 0) (.var 1))
          (.neg (.var 2))) (.neg (.var 3))))) fun v => by qring,
      RE.eqv [B.im, V1.im, T.im, V2.im] (e1 := .add (.var 2) (.neg (.var 0)))
        (e2 := .add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.add (.add (.var 0) (.var 1))
          (.neg (.var 2))) (.neg (.var 3))))) fun v => by qring⟩
  refine eqv_trans e (eqv_trans (add_respects (eqv_refl _) (neg_respects h)) ?_)
  exact ⟨RE.eqv [(V1 + -V2).re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qringc,
    RE.eqv [(V1 + -V2).im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qringc⟩

/-- **Cauchy for the Gaussian**: top minus bottom equals the vertical sides. -/
theorem gauss_rect {a : R} {A : Nat} (ha : R.Le (norm (ofR a)) (R.ofQ (mq A))) (N Bb : Nat) {b : Q}
    (hb : Q.Lt 0 b) (hbB : Q.Le b (mq Bb)) :
    let r := rG N hb
    let hF := gF_ucs ha (N := N) hb hbB
    let hM := rG_bd N Bb hb hbB
    Eqv (intI (fun t => gF a (hp r.y2 r.x1 r.x2 t)) (hp_uci hF (Q.le_of_lt r.hy) (Q.le_refl _) _)
          hM.x1 hM.x2 + -intI (fun t => gF a (hp r.y1 r.x1 r.x2 t))
          (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) _) hM.x1 hM.x2)
      (intI (fun t => gF a (vp r.x2 r.y1 r.y2 t) * cI) (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) _)
          hM.y1 hM.y2 + -intI (fun t => gF a (vp r.x1 r.y1 r.y2 t) * cI)
          (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) _) hM.y1 hM.y2) := by
  intro r hF hM
  obtain ⟨G, ωd, _, _, hD, _, _⟩ := gF_holo ha (D := r.In) (fun z hz => rG_norm hb hbB hz)
  have hc := rect_cauchy (fun e => gF_respects a e) hF hD (M := N + 1 + Bb) (by omega) r
    (fun _ h => h) hM
  exact rint_side_alg _ _ _ _ hc

/-! ## The sides -/

theorem gF_re_eqv (a x y : R) :
    R.Eqv (-(ofR a * ((⟨x, y⟩ : Cx) * ⟨x, y⟩))).re (a * (y * y) + -(a * (x * x))) :=
  RE.eqv [a, x, y]
    (e1 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2)))))
      (.neg (.mul (.const 0) (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 1)))))))
    (e2 := .add (.mul (.var 0) (.mul (.var 2) (.var 2))) (.neg (.mul (.var 0) (.mul (.var 1) (.var 1)))))
    fun v => by qringc

theorem gF_norm_le (a x y : R) :
    R.Le (norm (gF a ⟨x, y⟩)) (R.ofQ (mq 2) * R.exp (a * (y * y) + -(a * (x * x)))) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_of_eqv (R.exp_respects (gF_re_eqv a x y))))

/-- **A vertical side** is `≤ 4 Bb e^{ab² − ax²}`. -/
theorem vert_bound {a : R} (ha0 : R.Le (R.ofQ 0) a) {b : Q} (hb : Q.Lt 0 b) {Bb : Nat}
    (hbB : Q.Le b (mq Bb)) (x : Q) {M : Nat} {ω : Nat → Nat}
    (hU : UCI (fun t => gF a (vp x 0 b t) * cI) M ω) (h0 : Q.Le (Q.abs 0) (mq M))
    (h1 : Q.Le (Q.abs b) (mq M)) :
    R.Le (norm (intI _ hU h0 h1))
      ((R.ofQ (mq 2) * R.exp (a * (R.ofQ b * R.ofQ b) + -(a * (R.ofQ x * R.ofQ x)))) *
        R.ofQ (mq Bb) + (R.ofQ (mq 2) * R.exp (a * (R.ofQ b * R.ofQ b) +
          -(a * (R.ofQ x * R.ofQ x)))) * R.ofQ (mq Bb)) := by
  have hC := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2))
    (R.exp_nonneg (a * (R.ofQ b * R.ofQ b) + -(a * (R.ofQ x * R.ofQ x))))
  refine R.le_trans (intI_bound_R hU h0 h1 hC fun t _ => ?_) ?_
  · have hy0 := R.clampQ_lo 0 b t
    have hyb := R.clampQ_hi (Q.le_of_lt hb) t
    have hyy : R.Le (R.clampQ 0 b t * R.clampQ 0 b t) (R.ofQ b * R.ofQ b) :=
      rmul_le2 hyb hyb (R.le_trans hy0 hyb) hy0
    exact R.le_trans (norm_mul_cI _) (R.le_trans (gF_norm_le a _ _) (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (R.exp_mono (R.add_le_add (R.mul_le_mul_left' ha0 hyy)
        (R.le_refl _)))))
  · have hbq : Q.Le (Q.abs (b - 0)) (mq Bb) := by
      refine Q.le_of_eqv_of_le (Q.abs_respects (?_ : Q.Eqv b (b - 0))) (Q.le_trans
        (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_of_lt hb))) hbB)
      simp only [Q.sub_def']; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
    exact R.add_le_add (R.mul_le_mul_left' hC (R.ofQ_le hbq)) (R.mul_le_mul_left' hC (R.ofQ_le hbq))

/-- The horizontal line `u ↦ e^{−a(u + iy)²}`. -/
abbrev gHl (a : R) (y : Q) (u : R) : Cx := gF a ⟨u, R.ofQ y⟩

theorem gHl_locuc {a : R} {A : Nat} (ha : R.Le (norm (ofR a)) (R.ofQ (mq A))) {y : Q} {Y : Nat}
    (hy : Q.Le (Q.abs y) (mq Y)) : LocUC (gHl a y) (fun A' k => gLip A (A' + Y) * (k + 1)) := by
  intro A' k u v hu hv h
  have nb : ∀ w, R.Le (R.abs w) (R.ofQ (mq A')) →
      R.Le (norm (⟨w, R.ofQ y⟩ : Cx)) (R.ofQ (mq (A' + Y))) := fun w hw =>
    R.le_trans (R.add_le_add hw (R.abs_ofQ_le hy)) (R.le_of_eqv (mq_add _ _))
  have hd : R.Eqv (norm ((⟨u, R.ofQ y⟩ : Cx) + -⟨v, R.ofQ y⟩)) (R.abs (u + -v)) := by
    change R.Eqv (R.abs (u + -v) + R.abs (R.ofQ y + -R.ofQ y)) _
    exact R.eqv_trans (R.add_respects (R.eqv_refl _) (abs_self_sub y)) (RE.eqv [R.abs (u + -v)]
      (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qr2)
  refine R.le_trans (gF_lip ha (nb u hu) (nb v hv)) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv_of_le hd h)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (gLip A (A' + Y)))) (.const (invSucc (gLip A (A' + Y) * (k + 1)))))
      (e2 := .const (ofInt ((gLip A (A' + Y) : Nat) : Int) * invSucc (gLip A (A' + Y) * (k + 1))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

theorem a_le_A {a : R} {A : Nat} (haA : R.Le (norm (ofR a)) (R.ofQ (mq A))) : R.Le a (R.ofQ (mq A)) :=
  R.le_trans (R.le_abs_self' a) (R.le_of_eqv_of_le (R.eqv_symm (norm_ofR a)) haA)

/-- `u² ≥ |u| − 1/4`. -/
theorem sq_ge_abs (u : R) : R.Le (R.abs u + -R.ofQ (invSucc 3)) (u * u) := by
  have h := R.mul_self_nonneg (R.abs u + -R.ofQ (invSucc 1))
  have e : R.Eqv (u * u) (R.abs u * R.abs u) :=
    R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg u))) (R.abs_mul_eqv u u)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.abs u]
    (e1 := .add (.var 0) (.neg (.const (invSucc 3))))
    (e2 := .add (.add (.var 0) (.neg (.const (invSucc 3)))) (.const 0)) fun v => by qringc))
    (R.add_le_add (R.le_refl _) h)) (R.le_of_eqv ?_)
  exact RE.eqv [R.abs u] (e1 := .add (.add (.var 0) (.neg (.const (invSucc 3))))
      (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.add (.var 0) (.neg (.const (invSucc 1))))))
    (e2 := .mul (.var 0) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv invSucc
      simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; first | iring | (push_cast; iring)

/-- The decay constant of `e^{−a(u+iy)²}`. -/
abbrev gHK (A Y J : Nat) : Nat := 2 * eB (A * (Y * Y + 1)) * (6 * (J + 1) * (J + 1))

theorem gHl_tdecay {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a)
    (haA : R.Le (norm (ofR a)) (R.ofQ (mq A))) {y : Q} {Y : Nat} (hy : Q.Le (Q.abs y) (mq Y)) :
    TDecay (gHl a y) (gHK A Y J) := by
  intro n u hu
  have ha0' : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (invSucc_nonneg _)) ha0
  have hA := a_le_A haA
  have hyy : R.Le (R.ofQ y * R.ofQ y) (R.ofQ (mq (Y * Y))) := by
    have hy' := R.abs_ofQ_le hy
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg _)))
      (R.abs_mul_eqv _ _))) (R.le_trans (rmul_le2 hy' hy' (R.ofQ_le (ofInt_nonneg _))
        (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq Y)) (.const (mq Y)))
          (e2 := .const (mq (Y * Y))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]
            first | iring | (push_cast; iring))))
  -- `a y² − a u² ≤ A(Y² + 1) − n/(J+1)`
  have hX : R.Le (a * (R.ofQ y * R.ofQ y) + -(a * (u * u)))
      (R.ofQ (mq (A * (Y * Y + 1))) + -R.ofQ (invSucc J * mq n)) := by
    have s1 : R.Le (-(a * (u * u))) (-(a * (R.abs u + -R.ofQ (invSucc 3)))) :=
      R.neg_le_neg (R.mul_le_mul_left' ha0' (sq_ge_abs u))
    have s2 : R.Le (R.ofQ (invSucc J * mq n)) (a * R.abs u) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc J * mq n))
        (e2 := .mul (.const (invSucc J)) (.const (mq n))) fun _ => Q.eqv_refl _))
        (rmul_le2 ha0 hu ha0' (R.ofQ_le (ofInt_nonneg _)))
    refine R.le_trans (R.add_le_add (R.le_refl _) s1) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [a, R.ofQ y * R.ofQ y, R.abs u]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.add (.var 2)
        (.neg (.const (invSucc 3)))))))
      (e2 := .add (.mul (.var 0) (.add (.var 1) (.const (invSucc 3)))) (.neg (.mul (.var 0) (.var 2))))
      fun v => by qring)) (R.add_le_add ?_ (R.neg_le_neg s2))
    refine R.le_trans (rmul_le2 hA (R.add_le_add hyy (R.ofQ_le (invSucc_le_one 3)))
      (R.ofQ_le (ofInt_nonneg _)) (R.add_nonneg' (R.mul_self_nonneg _) (R.ofQ_le (invSucc_nonneg _))))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq A)) (.add (.const (mq (Y * Y))) (.const 1)))
        (e2 := .const (mq (A * (Y * Y + 1)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul,
            Int.natCast_add]; first | iring | (push_cast; iring)))
  refine R.le_trans (gF_norm_le a u _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono hX) (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (rmul_le2
      (rexp_le_eB' (R.le_refl _)) (exp_neg_lin_le J n) (R.ofQ_le (ofInt_nonneg _))
      (R.exp_nonneg _))))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 n] (e1 := .mul (.const (mq 2)) (.mul (.const (mq (eB (A * (Y * Y + 1)))))
      (.mul (.const (mq (6 * (J + 1) * (J + 1)))) (.var 0))))
    (e2 := .mul (.const (mq (gHK A Y J))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold gHK; generalize eB (A * (Y * Y + 1)) = E
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem vexp_small {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a)
    (haA : R.Le (norm (ofR a)) (R.ofQ (mq A))) {b : Q} (hb : Q.Lt 0 b) {Bb : Nat}
    (hbB : Q.Le b (mq Bb)) (N : Nat) (x : Q) (hx : Q.Le (mq (N + 1)) (x * x)) :
    R.Le (R.exp (a * (R.ofQ b * R.ofQ b) + -(a * (R.ofQ x * R.ofQ x))))
      (R.ofQ (mq (eB (A * (Bb * Bb)))) * (R.ofQ (mq (6 * (J + 1) * (J + 1))) * r2 (N + 1))) := by
  have ha0' : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (invSucc_nonneg _)) ha0
  have hb0 : R.Le (R.ofQ 0) (R.ofQ b) := R.ofQ_le (Q.le_of_lt hb)
  have hbb : R.Le (a * (R.ofQ b * R.ofQ b)) (R.ofQ (mq (A * (Bb * Bb)))) :=
    R.le_trans (rmul_le2 (a_le_A haA) (rmul_le2 (R.ofQ_le hbB) (R.ofQ_le hbB)
      (R.ofQ_le (ofInt_nonneg _)) hb0) (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg hb0 hb0))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq A)) (.mul (.const (mq Bb)) (.const (mq Bb))))
        (e2 := .const (mq (A * (Bb * Bb)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]
          first | iring | (push_cast; iring)))
  have hxx : R.Le (R.ofQ (invSucc J * mq (N + 1))) (a * (R.ofQ x * R.ofQ x)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc J * mq (N + 1)))
      (e2 := .mul (.const (invSucc J)) (.const (mq (N + 1)))) fun _ => Q.eqv_refl _))
      (rmul_le2 ha0 (R.le_trans (R.ofQ_le hx) (R.le_of_eqv (RE.eqv [] (e1 := .const (x * x))
        (e2 := .mul (.const x) (.const x)) fun _ => Q.eqv_refl _))) ha0' (R.ofQ_le (ofInt_nonneg _)))
  refine R.le_trans (R.exp_mono (R.add_le_add hbb (R.neg_le_neg hxx))) (R.le_trans
    (R.le_of_eqv (R.exp_add _ _)) (rmul_le2 (rexp_le_eB' (R.le_refl _)) (exp_neg_lin_le J (N + 1))
      (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))

theorem sq_ge_succ (N : Nat) : Q.Le (mq (N + 1)) (mq (N + 1) * mq (N + 1)) := by
  have h := Int.ofNat_le.2 (Nat.le_mul_self (N + 1))
  unfold Q.Le mq ofInt; simp only [mul_num, mul_den]; push_cast at h ⊢; rw [Int.mul_one, Int.mul_one]; exact h

/-- `E = e^{A Bb²} 6(J+1)²`. -/
abbrev gE (A Bb J : Nat) : Nat := eB (A * (Bb * Bb)) * (6 * (J + 1) * (J + 1))

theorem vside {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a)
    (haA : R.Le (norm (ofR a)) (R.ofQ (mq A))) {b : Q} (hb : Q.Lt 0 b) {Bb : Nat}
    (hbB : Q.Le b (mq Bb)) (N k : Nat) (hk : k ≤ N + 1) (x : Q) (hx : Q.Le (mq (N + 1)) (x * x))
    {M : Nat} {ω : Nat → Nat} (hU : UCI (fun t => gF a (vp x 0 b t) * cI) M ω)
    (h0 : Q.Le (Q.abs 0) (mq M)) (h1 : Q.Le (Q.abs b) (mq M)) :
    R.Le (norm (intI _ hU h0 h1)) (R.ofQ (mq (4 * (Bb * gE A Bb J))) * R.ofQ (invSucc k)) := by
  have ha0' : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (invSucc_nonneg _)) ha0
  have hv := vert_bound ha0' hb hbB x hU h0 h1
  have hs := vexp_small ha0 haA hb hbB N x hx
  have hr := sq_inv_le hk
  have hC : R.Le (R.ofQ (mq 2) * R.exp (a * (R.ofQ b * R.ofQ b) + -(a * (R.ofQ x * R.ofQ x))))
      (R.ofQ (mq (2 * gE A Bb J)) * R.ofQ (invSucc k)) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans hs
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        hr)))) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq 2)) (.mul (.const (mq (eB (A * (Bb * Bb)))))
            (.mul (.const (mq (6 * (J + 1) * (J + 1)))) (.const (invSucc k)))))
          (e2 := .mul (.const (mq (2 * gE A Bb J))) (.const (invSucc k))) fun v => by
            simp only [RE.ev]; unfold gE; generalize eB (A * (Bb * Bb)) = E
            unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]
            first | iring | (push_cast; iring)))
  refine R.le_trans hv (R.le_trans (R.add_le_add (R.mul_le_mul_nonneg hC (R.ofQ_le (ofInt_nonneg _)))
    (R.mul_le_mul_nonneg hC (R.ofQ_le (ofInt_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.mul (.mul (.const (mq (2 * gE A Bb J))) (.const (invSucc k)))
      (.const (mq Bb))) (.mul (.mul (.const (mq (2 * gE A Bb J))) (.const (invSucc k)))
      (.const (mq Bb))))
    (e2 := .mul (.const (mq (4 * (Bb * gE A Bb J)))) (.const (invSucc k))) fun v => by
      simp only [RE.ev]; generalize gE A Bb J = E; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem fin_alg (Lb L0 Ib I0 V1 V2 : Cx) (h : Eqv (Ib + -I0) (V1 + -V2)) :
    Eqv (Lb + -L0) ((Lb + -Ib) + ((V1 + -V2) + -(L0 + -I0))) := by
  refine eqv_trans ?_ (add_respects (eqv_refl _) (add_respects h (eqv_refl _)))
  exact ⟨RE.eqv [Lb.re, L0.re, Ib.re, I0.re] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 2) (.neg (.var 3)))
        (.neg (.add (.var 1) (.neg (.var 3)))))) fun v => by qring,
    RE.eqv [Lb.im, L0.im, Ib.im, I0.im] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 2) (.neg (.var 3)))
        (.neg (.add (.var 1) (.neg (.var 3)))))) fun v => by qring⟩

theorem b_abs {b : Q} (hb : Q.Lt 0 b) {Bb : Nat} (hbB : Q.Le b (mq Bb)) : Q.Le (Q.abs b) (mq Bb) :=
  Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_of_lt hb))) hbB

/-- **The Gaussian under an imaginary shift**: `∫_ℝ e^{−a(u + ib)²} du = ∫_ℝ e^{−au²} du`. -/
theorem gauss_shift {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a)
    (haA : R.Le (norm (ofR a)) (R.ofQ (mq A))) {b : Q} (hb : Q.Lt 0 b) {Bb : Nat}
    (hbB : Q.Le b (mq Bb)) :
    Eqv (LInt (gHl a b) (gHl_locuc haA (b_abs hb hbB)) (gHl_tdecay ha0 haA (b_abs hb hbB)))
      (LInt (gHl a 0) (gHl_locuc haA (zero_abs_le 0)) (gHl_tdecay ha0 haA (zero_abs_le 0))) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 4 + 8 * (Bb * gE A Bb J) + 4) fun k => ?_)
  obtain ⟨N, hN⟩ : ∃ N, N = dμ (2 * gHK A Bb J) 0 k + dμ (2 * gHK A 0 J) 0 k + k := ⟨_, rfl⟩
  have tb := LInt_trunc (gHl_locuc haA (b_abs hb hbB)) (gHl_tdecay ha0 haA (b_abs hb hbB)) k N
    (by omega)
  have t0 := LInt_trunc (gHl_locuc haA (zero_abs_le 0)) (gHl_tdecay ha0 haA (zero_abs_le 0)) k N
    (by omega)
  have g := gauss_rect haA N Bb hb hbB
  dsimp only at g
  have hU := gF_ucs haA (N := N) hb hbB
  have hM := rG_bd N Bb hb hbB
  have cT := intI_congr_on (hp_uci hU (Q.le_of_lt hb) (Q.le_refl b) (N + 1 + Bb))
    ((gHl_locuc haA (b_abs hb hbB)) (N + 1)) hM.x1 hM.x2 (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))
    (Q.le_of_lt (negmq_lt_mq N)) fun q h0 h1 => gF_respects a ⟨clamp_self h0 h1, R.eqv_refl _⟩
  have cB := intI_congr_on (hp_uci hU (Q.le_refl 0) (Q.le_of_lt hb) (N + 1 + Bb))
    ((gHl_locuc haA (zero_abs_le 0)) (N + 1)) hM.x1 hM.x2 (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))
    (Q.le_of_lt (negmq_lt_mq N)) fun q h0 h1 => gF_respects a ⟨clamp_self h0 h1, R.eqv_refl _⟩
  have hk : k ≤ N + 1 := by omega
  have v1 := vside ha0 haA hb hbB N k hk (mq (N + 1)) (sq_ge_succ N)
    (vp_uci hU (Q.le_of_lt (negmq_lt_mq N)) (Q.le_refl _) (N + 1 + Bb)) hM.y1 hM.y2
  have enn : Q.Eqv (mq (N + 1) * mq (N + 1)) (-mq (N + 1) * -mq (N + 1)) := by
    unfold Q.Eqv; simp only [mul_num, mul_den, neg_num, neg_den]; iring
  have hxn : Q.Le (mq (N + 1)) (-mq (N + 1) * -mq (N + 1)) :=
    Q.le_trans (sq_ge_succ N) (Q.le_of_eqv enn)
  have v2 := vside ha0 haA hb hbB N k hk (-mq (N + 1)) hxn
    (vp_uci hU (Q.le_refl _) (Q.le_of_lt (negmq_lt_mq N)) (N + 1 + Bb)) hM.y1 hM.y2
  have hIV := eqv_trans (add_respects (eqv_symm cT) (neg_respects (eqv_symm cB))) g
  refine R.le_of_eqv_of_le (norm_respects (fin_alg _ _ _ _ _ _ hIV)) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add tb (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _)
      (R.add_le_add v1 (R.le_of_eqv_of_le (norm_neg _) v2))) (R.le_of_eqv_of_le (norm_neg _) t0))))
    (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (ofInt ((4 : Nat) : Int) * invSucc k))
      (.add (.add (.mul (.const (mq (4 * (Bb * gE A Bb J)))) (.const (invSucc k)))
        (.mul (.const (mq (4 * (Bb * gE A Bb J)))) (.const (invSucc k))))
        (.const (ofInt ((4 : Nat) : Int) * invSucc k))))
    (e2 := .add (.const 0) (.const (ofInt ((4 + 8 * (Bb * gE A Bb J) + 4 : Nat) : Int) *
      invSucc k))) fun v => by
      simp only [RE.ev]; generalize gE A Bb J = E; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, Int.natCast_mul, Int.natCast_add]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
