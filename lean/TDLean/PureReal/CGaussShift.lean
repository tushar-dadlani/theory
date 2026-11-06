/-
  TDLean.PureReal.CGaussShift -- **H63: the Gaussian under imaginary shifts, `∫_ℝ e^{−a(u + ib)²} du = ∫_ℝ e^{−au²} du` for
  real `a > 0`, rational `b > 0`, with no axioms at all** (the parts of `TDLean.Constructive.CxGaussShift` the RH chain uses).

  `z ↦ e^{−az²}` is holomorphic (`C.gF_holo`), so Cauchy's theorem (`C.rect_cauchy`) on `[−(N+1), N+1] × [0, b]` makes the
  top and bottom sides differ by the vertical sides (`C.gauss_rect`), which are `≤ 4b e^{ab²} e^{−aN²}` (`C.vside`); the
  truncations converge to the line integrals (`C.LInt_trunc`): **`C.gauss_shift`**.

  Guards: `TDLean/Audit/PureRealWave103.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CScale

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem R.add_nonneg2 {x y : R} (hx : R.Le (R.ofQ 0) x) (hy : R.Le (R.ofQ 0) y) : R.Le (R.ofQ 0) (x + y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by decide))
    (R.add_le_add hx hy)

namespace C

def gdiff_algL : CE := (.add (.neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) (.neg (.neg (.mul (.var 0) (.mul (.var 2) (.var 2))))))
def gdiff_algR : CE := (.neg (.mul (.var 0) (.mul (.add (.var 1) (.var 2)) (.add (.var 1) (.neg (.var 2))))))

theorem gdiff_alg (A z w : C) : Eqv ((-((A * (z * z)))) + (-((-((A * (w * w))))))) (-((A * ((z + w) * (z + (-w)))))) := by
  have e : Eqv (gdiff_algL.toC [A, z, w]) (gdiff_algR.toC [A, z, w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def rsideb_algL : CE := (.add (.var 2) (.neg (.var 0)))
def rsideb_algR : CE := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))))

theorem rsideb_alg (B V1 T V2 : C) : Eqv (T + (-B)) ((V1 + (-V2)) + (-((((B + V1) + (-T)) + (-V2))))) := by
  have e : Eqv (rsideb_algL.toC [B, V1, T, V2]) (rsideb_algR.toC [B, V1, T, V2]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def subzero_algL : CE := (.add (.var 0) (.neg (.ofQ 0)))
def subzero_algR : CE := (.var 0)

theorem subzero_alg (X : C) : Eqv (X + (-(ofR (R.ofQ 0)))) X := by
  have e : Eqv (subzero_algL.toC [X]) (subzero_algR.toC [X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def finb_algL : CE := (.add (.var 0) (.neg (.var 1)))
def finb_algR : CE := (.add (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.add (.var 1) (.neg (.var 3))))))

theorem finb_alg (Lb L0 Ib I0 : C) : Eqv (Lb + (-L0)) ((Lb + (-Ib)) + ((Ib + (-I0)) + (-((L0 + (-I0)))))) := by
  have e : Eqv (finb_algL.toC [Lb, L0, Ib, I0]) (finb_algR.toC [Lb, L0, Ib, I0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-- **The Gaussian** `e^{−a z²}`. -/
abbrev gF (a : R) (z : C) : C := cexp (-(ofR a * (z * z)))

theorem gF_respects (a : R) {z w : C} (h : Eqv z w) : Eqv (gF a z) (gF a w) :=
  cexp_respects (neg_respects (mul_respects (eqv_refl _) (mul_respects h h)))

/-- The Lipschitz constant of `e^{−az²}` on `n1 z ≤ B`, `0 ≤ a ≤ A`. -/
abbrev gLip (A B : Nat) : Nat := 2 * eB (A * (B * B)) * (1 + 2 * (A * (B * B)) * eB (2 * (A * (B * B)))) * (A * (B + B))

theorem mul3g_c (X Y Z : Nat) (x : R) :
    R.Eqv (R.ofQ (qn X) * (R.ofQ (qn Y) * (R.ofQ (qn Z) * x))) (R.ofQ (qn (X * Y * Z)) * x) :=
  RE.eqv [x] (e1 := .mul (.const (qn X)) (.mul (.const (qn Y)) (.mul (.const (qn Z)) (.var 0)))) (e2 := .mul (.const (qn (X * Y * Z))) (.var 0))
    fun v => by
      show Q.Eqv (qn X * (qn Y * (qn Z * v 0))) (qn (X * Y * Z) * v 0)
      generalize v 0 = y; pring

theorem two_X_le (X : Nat) : Q.Le (qn (X + X)) (qn (2 * X)) := Q.le_of_eqv' (by pring)

theorem gF_lip {a : R} {A B : Nat} (ha : R.Le (n1 (ofR a)) (R.ofQ (qn A))) {z w : C} (hz : R.Le (n1 z) (R.ofQ (qn B)))
    (hw : R.Le (n1 w) (R.ofQ (qn B))) : R.Le (n1 (gF a z + -gF a w)) (R.ofQ (qn (gLip A B)) * n1 (z + -w)) := by
  have bz := bd_neg (bd_mul ha (bd_mul hz hz))
  have bw := bd_neg (bd_mul ha (bd_mul hw hw))
  have hW : R.Le (n1 (-(ofR a * (z * z)) + -(-(ofR a * (w * w))))) (R.ofQ (qn (2 * (A * (B * B))))) :=
    R.le_trans (bd_add bz (bd_neg bw)) (R.ofQ_le (two_X_le _))
  have hd : R.Le (n1 (-(ofR a * (z * z)) + -(-(ofR a * (w * w))))) (R.ofQ (qn (A * (B + B))) * n1 (z + -w)) := by
    refine R.le_of_eqv_of_le (n1_respects (gdiff_alg _ _ _)) (R.le_of_eqv_of_le (n1_neg _) ?_)
    exact R.le_trans (n1_mul_le_ofQ ha) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (n1_mul_le_ofQ (bd_add hz hw)))
      (R.le_of_eqv (qmul_c _ _ _)))
  exact R.le_trans (exp_sub_le _ _ hW) (R.le_trans (rmul_le2 (norm_exp_ball bw) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hd)
    (R.ofQ_le (Q.ofNat_nonneg _)) (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))) (R.le_of_eqv (mul3g_c _ _ _ _)))

/-! ### The rectangle `[−(N+1), N+1] × [0, b]` -/

theorem negmq_lt_mq (N : Nat) : Q.Lt (-qn (N + 1)) (qn (N + 1)) :=
  Q.lt_of_lt_of_le (qlt_congr (Q.add_lt_add_of_lt_of_le (qn_pos_succ N) (Q.le_refl (-qn (N + 1))))
      (show Q.Eqv (-qn (N + 1)) (0 + -qn (N + 1)) by generalize qn (N + 1) = q; pring)
      (show Q.Eqv (qn (N + 1) + -qn (N + 1)) 0 by generalize qn (N + 1) = q; pring))
    (Q.le_of_lt (qn_pos_succ N))

/-- The rectangle `[−(N+1), N+1] × [0, b]`. -/
def rG (N : Nat) {b : Q} (hb : Q.Lt 0 b) : Rct := ⟨-qn (N + 1), qn (N + 1), 0, b, negmq_lt_mq N, hb⟩

theorem rG_norm {N Bb : Nat} {b : Q} (hb : Q.Lt 0 b) (hbB : Q.Le b (qn Bb)) {z : C} (hz : (rG N hb).In z) :
    R.Le (n1 z) (R.ofQ (qn (N + 1 + Bb))) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
  have hre : R.Le (R.abs z.re) (R.ofQ (qn (N + 1))) := R.abs_le_of_two h1 h2
  have him : R.Le (R.abs z.im) (R.ofQ (qn Bb)) := R.le_of_eqv_of_le (R.abs_of_nonneg' h3) (R.le_trans h4 (R.ofQ_le hbB))
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (qnR_add _ _))

theorem rG_bd (N Bb : Nat) {b : Q} (hb : Q.Lt 0 b) (hbB : Q.Le b (qn Bb)) : (rG N hb).Bd (N + 1 + Bb) :=
  ⟨Q.le_trans (negmq_abs_le (N + 1)) (Q.ofZ_le (Z.ofNat_le (Nat.le_add_right _ _))),
   Q.le_trans (mq_abs_le (N + 1)) (Q.ofZ_le (Z.ofNat_le (Nat.le_add_right _ _))),
   zero_abs_le _,
   Q.le_trans (Q.le_of_eqv' (Q.abs_of_nonneg (Q.le_of_lt hb))) (Q.le_trans hbB (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left _ _))))⟩

theorem gF_ucs {a : R} {A : Nat} (ha : R.Le (n1 (ofR a)) (R.ofQ (qn A))) {N Bb : Nat} {b : Q} (hb : Q.Lt 0 b) (hbB : Q.Le b (qn Bb)) :
    UCS (rG N hb).In (gF a) (fun k => gLip A (N + 1 + Bb) * (k + 1)) := fun _ _ _ hz hw h =>
  R.le_trans (gF_lip ha (rG_norm hb hbB hz) (rG_norm hb hbB hw)) (small_mul h)

theorem gF_holo {a : R} {A : Nat} (ha : R.Le (n1 (ofR a)) (R.ofQ (qn A))) {D : C → Prop} {B : Nat}
    (hD : ∀ z, D z → R.Le (n1 z) (R.ofQ (qn B))) : HoloOn D (fun z _ => gF a z) :=
  holo_exp (holo_neg (holo_mul (holo_const (ofR a) ha) (holo_mul (holo_id hD) (holo_id hD))))

theorem rint_side_alg (B V1 T V2 : C) (h : Eqv (B + V1 + -T + -V2) (ofR (R.ofQ 0))) : Eqv (T + -B) (V1 + -V2) :=
  eqv_trans (rsideb_alg _ _ _ _) (eqv_trans (add_respects (eqv_refl _) (neg_respects h)) (subzero_alg _))

/-- **Cauchy for the Gaussian**: top minus bottom equals the vertical sides. -/
theorem gauss_rect {a : R} {A : Nat} (ha : R.Le (n1 (ofR a)) (R.ofQ (qn A))) (N Bb : Nat) {b : Q} (hb : Q.Lt 0 b) (hbB : Q.Le b (qn Bb)) :
    let r := rG N hb
    let hF := gF_ucs ha (N := N) hb hbB
    let hM := rG_bd N Bb hb hbB
    Eqv (intI (fun t => gF a (hp r.y2 r.x1 r.x2 t)) (hp_uci hF (Q.le_of_lt' r.hy) (Q.le_refl _) _) hM.x1 hM.x2 +
          -intI (fun t => gF a (hp r.y1 r.x1 r.x2 t)) (hp_uci hF (Q.le_refl _) (Q.le_of_lt' r.hy) _) hM.x1 hM.x2)
      (intI (fun t => gF a (vp r.x2 r.y1 r.y2 t) * I) (vp_uci hF (Q.le_of_lt' r.hx) (Q.le_refl _) _) hM.y1 hM.y2 +
          -intI (fun t => gF a (vp r.x1 r.y1 r.y2 t) * I) (vp_uci hF (Q.le_refl _) (Q.le_of_lt' r.hx) _) hM.y1 hM.y2) := by
  intro r hF hM
  obtain ⟨G, ωd, _, _, hD, _, _⟩ := gF_holo ha (D := r.In) (fun z hz => rG_norm hb hbB hz)
  have hc := rect_cauchy (fun e => gF_respects a e) hF hD (M := N + 1 + Bb)
    (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le N)) (Nat.le_add_right _ _)) r (fun _ h => h) hM
  exact rint_side_alg _ _ _ _ hc

/-! ### The sides -/

theorem gF_re_eqv (a x y : R) : R.Eqv (-(ofR a * ((⟨x, y⟩ : C) * ⟨x, y⟩))).re (a * (y * y) + -(a * (x * x))) :=
  RE.eqv [a, x, y]
    (e1 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2)))))
      (.neg (.mul (.const 0) (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 1)))))))
    (e2 := .add (.mul (.var 0) (.mul (.var 2) (.var 2))) (.neg (.mul (.var 0) (.mul (.var 1) (.var 1))))) fun v => by
      show Q.Eqv (-(v 0 * (v 1 * v 1 + -(v 2 * v 2)) + -(0 * (v 1 * v 2 + v 2 * v 1)))) (v 0 * (v 2 * v 2) + -(v 0 * (v 1 * v 1)))
      generalize v 0 = p; generalize v 1 = q; generalize v 2 = r; pring

theorem gF_norm_le (a x y : R) : R.Le (n1 (gF a ⟨x, y⟩)) (R.ofQ (qn 2) * R.exp (a * (y * y) + -(a * (x * x)))) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_of_eqv (R.exp_respects (gF_re_eqv a x y))))

/-- **A vertical side** is `≤ 4 Bb e^{ab² − ax²}`. -/
theorem vert_bound {a : R} (ha0 : R.Le (R.ofQ 0) a) {b : Q} (hb : Q.Lt 0 b) {Bb : Nat} (hbB : Q.Le b (qn Bb)) (x : Q) {M : Nat}
    {ω : Nat → Nat} (hU : UCI (fun t => gF a (vp x 0 b t) * I) M ω) (h0 : Q.Le (Q.abs 0) (qn M)) (h1 : Q.Le (Q.abs b) (qn M)) :
    R.Le (n1 (intI _ hU h0 h1))
      ((R.ofQ (qn 2) * R.exp (a * (R.ofQ b * R.ofQ b) + -(a * (R.ofQ x * R.ofQ x)))) * R.ofQ (qn Bb) +
        (R.ofQ (qn 2) * R.exp (a * (R.ofQ b * R.ofQ b) + -(a * (R.ofQ x * R.ofQ x)))) * R.ofQ (qn Bb)) := by
  have hC := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) (R.exp_nonneg (a * (R.ofQ b * R.ofQ b) + -(a * (R.ofQ x * R.ofQ x))))
  refine R.le_trans (intI_bound_R hU h0 h1 hC fun t _ => ?_) ?_
  · have hy0 := R.clampQ_lo 0 b t
    have hyb := R.clampQ_hi (Q.le_of_lt hb) t
    have hyy : R.Le (R.clampQ 0 b t * R.clampQ 0 b t) (R.ofQ b * R.ofQ b) := rmul_le2 hyb hyb (R.le_trans hy0 hyb) hy0
    exact R.le_trans (n1_mul_I _) (R.le_trans (gF_norm_le a _ _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (R.exp_mono (R.add_le_add (R.mul_le_mul_left ha0 hyy) (R.le_refl _)))))
  · have hbq : Q.Le (Q.abs (b - 0)) (qn Bb) :=
      Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv b (b - 0) by generalize b = y; pring)) (Q.le_trans (Q.le_of_eqv' (Q.abs_of_nonneg (Q.le_of_lt hb))) hbB)
    exact R.add_le_add (R.mul_le_mul_left hC (R.ofQ_le hbq)) (R.mul_le_mul_left hC (R.ofQ_le hbq))

/-- The horizontal line `u ↦ e^{−a(u + iy)²}`. -/
abbrev gHl (a : R) (y : Q) (u : R) : C := gF a ⟨u, R.ofQ y⟩

theorem gHl_locuc {a : R} {A : Nat} (ha : R.Le (n1 (ofR a)) (R.ofQ (qn A))) {y : Q} {Y : Nat} (hy : Q.Le (Q.abs y) (qn Y)) :
    LocUC (gHl a y) (fun A' k => gLip A (A' + Y) * (k + 1)) := by
  intro A' k u v hu hv h
  have nb : ∀ w, R.Le (R.abs w) (R.ofQ (qn A')) → R.Le (n1 (⟨w, R.ofQ y⟩ : C)) (R.ofQ (qn (A' + Y))) := fun w hw =>
    R.le_trans (R.add_le_add hw (R.abs_ofQ_le hy)) (R.le_of_eqv (qnR_add _ _))
  have hd : R.Eqv (n1 ((⟨u, R.ofQ y⟩ : C) + -⟨v, R.ofQ y⟩)) (R.abs (u + -v)) := by
    show R.Eqv (R.abs (u + -v) + R.abs (R.ofQ y + -R.ofQ y)) _
    exact R.eqv_trans (R.add_respects (R.eqv_refl _) (abs_self_sub y)) (add_zero_r _)
  exact R.le_trans (gF_lip ha (nb u hu) (nb v hv)) (small_mul (R.le_of_eqv_of_le hd h))

theorem a_le_A {a : R} {A : Nat} (haA : R.Le (n1 (ofR a)) (R.ofQ (qn A))) : R.Le a (R.ofQ (qn A)) :=
  R.le_trans (R.le_abs_self' a) (R.le_of_eqv_of_le (R.eqv_symm (n1_ofR a)) haA)

/-- `u² ≥ |u| − 1/4`. -/
theorem sq_ge_abs (u : R) : R.Le (R.abs u + -R.ofQ (invSucc 3)) (u * u) := by
  have h := R.sq_nonneg (R.abs u + -R.ofQ (invSucc 1))
  have e : R.Eqv (u * u) (R.abs u * R.abs u) := R.eqv_trans (R.eqv_symm (R.abs_of_nonneg' (R.sq_nonneg u))) (R.abs_mul_eqv u u)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  generalize R.abs u = x at h ⊢
  refine R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm (add_zero_r _))) (R.add_le_add (R.le_refl _) h)) (R.le_of_eqv ?_)
  exact RE.eqv [x] (e1 := .add (.add (.var 0) (.neg (.const (invSucc 3)))) (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.add (.var 0) (.neg (.const (invSucc 1))))))
    (e2 := .mul (.var 0) (.var 0)) fun v => by
      show Q.Eqv (v 0 + -invSucc 3 + (v 0 + -invSucc 1) * (v 0 + -invSucc 1)) (v 0 * v 0)
      generalize v 0 = y; pring

/-- The decay constant of `e^{−a(u+iy)²}`. -/
abbrev gHK (A Y J : Nat) : Nat := 2 * eB (A * (Y * Y + 1)) * (6 * (J + 1) * (J + 1))

theorem gHl_tdecay {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a) (haA : R.Le (n1 (ofR a)) (R.ofQ (qn A))) {y : Q} {Y : Nat}
    (hy : Q.Le (Q.abs y) (qn Y)) : TDecay (gHl a y) (gHK A Y J) := by
  intro n u hu
  have ha0' : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) ha0
  have hA := a_le_A haA
  have hyy : R.Le (R.ofQ y * R.ofQ y) (R.ofQ (qn (Y * Y))) := by
    have hy' := R.abs_ofQ_le hy
    exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_of_nonneg' (R.sq_nonneg _))) (R.abs_mul_eqv _ _)))
      (R.le_trans (rmul_le2 hy' hy' (R.ofQ_le (Q.ofNat_nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by pring)))))
  have hX : R.Le (a * (R.ofQ y * R.ofQ y) + -(a * (u * u))) (R.ofQ (qn (A * (Y * Y + 1))) + -R.ofQ (invSucc J * qn n)) := by
    have s1 : R.Le (-(a * (u * u))) (-(a * (R.abs u + -R.ofQ (invSucc 3)))) := R.neg_le_neg (R.mul_le_mul_left ha0' (sq_ge_abs u))
    have s2 : R.Le (R.ofQ (invSucc J * qn n)) (a * R.abs u) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (rmul_le2 ha0 hu ha0' (R.ofQ_le (Q.ofNat_nonneg _)))
    refine R.le_trans (R.add_le_add (R.le_refl _) s1) ?_
    have hyy' : R.Le (R.ofQ y * R.ofQ y + R.ofQ (invSucc 3)) (R.ofQ (qn (Y * Y)) + R.ofQ 1) := R.add_le_add hyy (R.ofQ_le (Q.invSucc_le_one 3))
    have hpos : R.Le (R.ofQ 0) (R.ofQ y * R.ofQ y + R.ofQ (invSucc 3)) := R.add_nonneg2 (R.sq_nonneg _) (R.ofQ_le (Q.invSucc_nonneg _))
    generalize R.ofQ y * R.ofQ y = w at hyy' hpos ⊢
    generalize R.abs u = au at s2 ⊢
    refine R.le_trans (R.le_of_eqv (RE.eqv [a, w, au] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.add (.var 2) (.neg (.const (invSucc 3)))))))
      (e2 := .add (.mul (.var 0) (.add (.var 1) (.const (invSucc 3)))) (.neg (.mul (.var 0) (.var 2)))) fun v => by
        show Q.Eqv (v 0 * v 1 + -(v 0 * (v 2 + -invSucc 3))) (v 0 * (v 1 + invSucc 3) + -(v 0 * v 2))
        generalize v 0 = p; generalize v 1 = q; generalize v 2 = r; generalize invSucc 3 = i; pring)) (R.add_le_add ?_ (R.neg_le_neg s2))
    exact R.le_trans (rmul_le2 hA hyy' (R.ofQ_le (Q.ofNat_nonneg _)) hpos) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn A)) (.add (.const (qn (Y * Y))) (.const 1)))
      (e2 := .const (qn (A * (Y * Y + 1)))) fun _ => show Q.Eqv (qn A * (qn (Y * Y) + 1)) (qn (A * (Y * Y + 1))) by pring))
  exact R.le_trans (gF_norm_le a u _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans (R.exp_mono hX)
    (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (rmul_le2 (rexp_le_eB' (R.le_refl _)) (exp_neg_lin_le J n) (R.ofQ_le (Q.ofNat_nonneg _))
      (R.exp_nonneg _))))) (R.le_of_eqv (mul3_c _ _ _)))

theorem vexp_small {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a) (haA : R.Le (n1 (ofR a)) (R.ofQ (qn A))) {b : Q} (hb : Q.Lt 0 b)
    {Bb : Nat} (hbB : Q.Le b (qn Bb)) (N : Nat) (x : Q) (hx : Q.Le (qn (N + 1)) (x * x)) :
    R.Le (R.exp (a * (R.ofQ b * R.ofQ b) + -(a * (R.ofQ x * R.ofQ x))))
      (R.ofQ (qn (eB (A * (Bb * Bb)))) * (R.ofQ (qn (6 * (J + 1) * (J + 1))) * r2 (N + 1))) := by
  have ha0' : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) ha0
  have hb0 : R.Le (R.ofQ 0) (R.ofQ b) := R.ofQ_le (Q.le_of_lt hb)
  have hbb : R.Le (a * (R.ofQ b * R.ofQ b)) (R.ofQ (qn (A * (Bb * Bb)))) :=
    R.le_trans (rmul_le2 (a_le_A haA) (rmul_le2 (R.ofQ_le hbB) (R.ofQ_le hbB) (R.ofQ_le (Q.ofNat_nonneg _)) hb0) (R.ofQ_le (Q.ofNat_nonneg _))
      (R.mul_nonneg hb0 hb0)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn A)) (.mul (.const (qn Bb)) (.const (qn Bb))))
        (e2 := .const (qn (A * (Bb * Bb)))) fun _ => show Q.Eqv (qn A * (qn Bb * qn Bb)) (qn (A * (Bb * Bb))) by pring))
  have hxx : R.Le (R.ofQ (invSucc J * qn (N + 1))) (a * (R.ofQ x * R.ofQ x)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (rmul_le2 ha0 (R.le_trans (R.ofQ_le hx) (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))))
      ha0' (R.ofQ_le (Q.ofNat_nonneg _)))
  exact R.le_trans (R.exp_mono (R.add_le_add hbb (R.neg_le_neg hxx))) (R.le_trans (R.le_of_eqv (R.exp_add _ _))
    (rmul_le2 (rexp_le_eB' (R.le_refl _)) (exp_neg_lin_le J (N + 1)) (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)))

theorem sq_ge_succ (N : Nat) : Q.Le (qn (N + 1)) (qn (N + 1) * qn (N + 1)) :=
  Q.le_trans (Q.ofZ_le (Z.ofNat_le (Nat.le_mul_of_pos_left (N + 1) (Nat.succ_pos N)))) (Q.le_of_eqv' (by pring))

/-- `E = e^{A Bb²} 6(J+1)²`. -/
abbrev gE (A Bb J : Nat) : Nat := eB (A * (Bb * Bb)) * (6 * (J + 1) * (J + 1))

theorem mul3b_c (E F : Nat) (i : Q) :
    R.Eqv (R.ofQ (qn 2) * (R.ofQ (qn E) * (R.ofQ (qn F) * R.ofQ i))) (R.ofQ (qn (2 * (E * F))) * R.ofQ i) :=
  RE.eqv [] (e1 := .mul (.const (qn 2)) (.mul (.const (qn E)) (.mul (.const (qn F)) (.const i)))) (e2 := .mul (.const (qn (2 * (E * F)))) (.const i))
    fun _ => by
      show Q.Eqv (qn 2 * (qn E * (qn F * i))) (qn (2 * (E * F)) * i)
      generalize i = y; pring

theorem vside_c (G B : Nat) (i : Q) :
    R.Eqv ((R.ofQ (qn (2 * G)) * R.ofQ i) * R.ofQ (qn B) + (R.ofQ (qn (2 * G)) * R.ofQ i) * R.ofQ (qn B)) (R.ofQ (qn (4 * (B * G))) * R.ofQ i) :=
  RE.eqv [] (e1 := .add (.mul (.mul (.const (qn (2 * G))) (.const i)) (.const (qn B))) (.mul (.mul (.const (qn (2 * G))) (.const i)) (.const (qn B))))
    (e2 := .mul (.const (qn (4 * (B * G)))) (.const i)) fun _ => by
      show Q.Eqv (qn (2 * G) * i * qn B + qn (2 * G) * i * qn B) (qn (4 * (B * G)) * i)
      generalize i = y; pring

theorem vside {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a) (haA : R.Le (n1 (ofR a)) (R.ofQ (qn A))) {b : Q} (hb : Q.Lt 0 b) {Bb : Nat}
    (hbB : Q.Le b (qn Bb)) (N k : Nat) (hk : k ≤ N + 1) (x : Q) (hx : Q.Le (qn (N + 1)) (x * x)) {M : Nat} {ω : Nat → Nat}
    (hU : UCI (fun t => gF a (vp x 0 b t) * I) M ω) (h0 : Q.Le (Q.abs 0) (qn M)) (h1 : Q.Le (Q.abs b) (qn M)) :
    R.Le (n1 (intI _ hU h0 h1)) (R.ofQ (qn (4 * (Bb * gE A Bb J))) * R.ofQ (invSucc k)) := by
  have ha0' : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) ha0
  have hv := vert_bound ha0' hb hbB x hU h0 h1
  have hs := vexp_small ha0 haA hb hbB N x hx
  have hr := sq_inv_le hk
  have hC : R.Le (R.ofQ (qn 2) * R.exp (a * (R.ofQ b * R.ofQ b) + -(a * (R.ofQ x * R.ofQ x)))) (R.ofQ (qn (2 * gE A Bb J)) * R.ofQ (invSucc k)) :=
    R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans hs (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hr)))) (R.le_of_eqv (mul3b_c _ _ _))
  exact R.le_trans hv (R.le_trans (R.add_le_add (R.mul_le_mul_right_r hC (R.ofQ_le (Q.ofNat_nonneg _)))
    (R.mul_le_mul_right_r hC (R.ofQ_le (Q.ofNat_nonneg _)))) (R.le_of_eqv (vside_c _ _ _)))

theorem fin_alg (Lb L0 Ib I0 V1 V2 : C) (h : Eqv (Ib + -I0) (V1 + -V2)) : Eqv (Lb + -L0) ((Lb + -Ib) + ((V1 + -V2) + -(L0 + -I0))) :=
  eqv_trans (finb_alg _ _ _ _) (add_respects (eqv_refl _) (add_respects h (eqv_refl _)))

theorem b_abs {b : Q} (hb : Q.Lt 0 b) {Bb : Nat} (hbB : Q.Le b (qn Bb)) : Q.Le (Q.abs b) (qn Bb) :=
  Q.le_trans (Q.le_of_eqv' (Q.abs_of_nonneg (Q.le_of_lt hb))) hbB

theorem gshift_err (G : Nat) (i : Q) :
    Q.Eqv (qn 4 * i + (qn (4 * G) * i + qn (4 * G) * i + qn 4 * i)) (0 + qn (4 + 8 * G + 4) * i) := by
  generalize i = y; pring

/-- **The Gaussian under an imaginary shift**: `∫_ℝ e^{−a(u + ib)²} du = ∫_ℝ e^{−au²} du`. -/
theorem gauss_shift {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a) (haA : R.Le (n1 (ofR a)) (R.ofQ (qn A))) {b : Q} (hb : Q.Lt 0 b)
    {Bb : Nat} (hbB : Q.Le b (qn Bb)) :
    Eqv (LInt (gHl a b) (gHl_locuc haA (b_abs hb hbB)) (gHl_tdecay ha0 haA (b_abs hb hbB)))
      (LInt (gHl a 0) (gHl_locuc haA (zero_abs_le 0)) (gHl_tdecay ha0 haA (zero_abs_le 0))) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 4 + 8 * (Bb * gE A Bb J) + 4) fun k => ?_)
  generalize hN : dμ (2 * gHK A Bb J) 0 k + dμ (2 * gHK A 0 J) 0 k + k = N
  have tb := LInt_trunc (gHl_locuc haA (b_abs hb hbB)) (gHl_tdecay ha0 haA (b_abs hb hbB)) k N
    (hN ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have t0 := LInt_trunc (gHl_locuc haA (zero_abs_le 0)) (gHl_tdecay ha0 haA (zero_abs_le 0)) k N
    (hN ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have g := gauss_rect haA N Bb hb hbB
  dsimp only at g
  have hU := gF_ucs haA (N := N) hb hbB
  have hM := rG_bd N Bb hb hbB
  have cT := intI_congr_on (hp_uci hU (Q.le_of_lt' hb) (Q.le_refl b) (N + 1 + Bb)) ((gHl_locuc haA (b_abs hb hbB)) (N + 1)) hM.x1 hM.x2
    (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) (Q.le_of_lt (negmq_lt_mq N)) fun q h0 h1 => gF_respects a ⟨clamp_self h0 h1, R.eqv_refl _⟩
  have cB := intI_congr_on (hp_uci hU (Q.le_refl 0) (Q.le_of_lt' hb) (N + 1 + Bb)) ((gHl_locuc haA (zero_abs_le 0)) (N + 1)) hM.x1 hM.x2
    (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) (Q.le_of_lt (negmq_lt_mq N)) fun q h0 h1 => gF_respects a ⟨clamp_self h0 h1, R.eqv_refl _⟩
  have hk : k ≤ N + 1 := Nat.le_succ_of_le (hN ▸ Nat.le_add_left _ _)
  have v1 := vside ha0 haA hb hbB N k hk (qn (N + 1)) (sq_ge_succ N) (vp_uci hU (Q.le_of_lt' (negmq_lt_mq N)) (Q.le_refl _) (N + 1 + Bb)) hM.y1 hM.y2
  have hxn : Q.Le (qn (N + 1)) (-qn (N + 1) * -qn (N + 1)) :=
    Q.le_trans (sq_ge_succ N) (Q.le_of_eqv' (by generalize qn (N + 1) = q; pring))
  have v2 := vside ha0 haA hb hbB N k hk (-qn (N + 1)) hxn (vp_uci hU (Q.le_refl _) (Q.le_of_lt' (negmq_lt_mq N)) (N + 1 + Bb)) hM.y1 hM.y2
  have hIV := eqv_trans (add_respects (eqv_symm cT) (neg_respects (eqv_symm cB))) g
  refine R.le_of_eqv_of_le (n1_respects (fin_alg _ _ _ _ _ _ hIV)) (R.le_trans (n1_add_le _ _) (R.le_trans
    (R.add_le_add tb (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add v1 (R.le_of_eqv_of_le (n1_neg _) v2)))
      (R.le_of_eqv_of_le (n1_neg _) t0)))) (R.le_of_eqv ?_)))
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.add_respects (R.add_respects (R.ofQ_mulE _ _) (R.ofQ_mulE _ _)) (R.eqv_refl _))) ?_
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_trans (R.add_respects R.ofQ_add (R.eqv_refl _)) R.ofQ_add)) ?_
  refine R.eqv_trans R.ofQ_add (R.eqv_trans (R.ofQ_eqv (gshift_err _ _)) (R.eqv_symm R.ofQ_add))

end C

end TDLean.PureReal
