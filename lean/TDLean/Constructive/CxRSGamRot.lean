/-
  TDLean.Constructive.CxRSGamRot -- **the Gamma integral along a rotated line** (W588, Riemann–Siegel RS4a).

  * **`lint_rotate`**: for `H` holomorphic on every box `[−(N+1), N+1] × [0, φ]` (`Cx.bxS`) with
    `‖H(z)‖ ≤ Ks (n+1)^{−2}` for `|Re z| ≥ n` on the strip, `∫_ℝ H(x) dx = ∫_ℝ H(x + iφ) dx`: the right
    half is `hint_rotate` (W585) for `H`, the left half is `hint_rotate` for the reflected function
    `z ↦ H(iφ − z)` (`Cx.nreflD`, `Cx.ucs_refl`), whose vertical piece is the same segment integral run
    backwards (`Cx.vpiece_refl`: `intI_refl` and the clamp at rational points).
  * **`Gam_rot`**: for `λ = e^{L + iφ}`, `0 ≤ L`, `0 < φ` with `cos ≥ 1/(Kk+1)` on `[0, φ]` (`CosLow`),
    `Re v ≥ 1/(j+1)`: **`λ^v (T_λ(v) + L_λ(v)) = Γ(v)`**, i.e. `∫_ℝ e^{vx − λeˣ} dx = λ^{−v} Γ(v)`
    (`Cx.Tint`, `Cx.Lneg` of `CxRSGam`). The integrand `H(z) = e^{vz − e^{z+L}}` (`Cx.Hrot`) is holomorphic
    with the explicit modulus `Cx.ωHrot` (`compD` of `exp` twice, `Cx.Hrot_deriv`), decays on both sides of the
    strip (`Cx.Hrot_decay`), is the real-`λ` integrand `e^{vx − e^L eˣ}` of `Gam_scale` on the axis
    (`Cx.Hrot_axis`) and `e^{ivφ} e^{vx − λeˣ}` on the top side (`Cx.Hrot_top`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRSGam
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The boxes `[−(N+1), N+1] × [0, φ]` -/

theorem neg_mq_lt (N : Nat) : Q.Lt (-(mq (N + 1))) (mq (N + 1)) := by
  unfold Q.Lt; simp only [neg_num, neg_den, mq, ofInt]; omega

theorem neg_mq_le_zero (N : Nat) : Q.Le (-(mq (N + 1))) 0 := by
  unfold Q.Le; simp only [neg_num, neg_den, mq, ofInt, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  omega

/-- The box `[−(N+1), N+1] × [0, φ]`. -/
def bxS (N : Nat) {φ : Q} (hφ : Q.Lt 0 φ) : Rct := ⟨-(mq (N + 1)), mq (N + 1), 0, φ, neg_mq_lt N, hφ⟩

theorem rHS_sub_bxS (N : Nat) {φ : Q} (hφ : Q.Lt 0 φ) : ∀ z, (rHS N hφ).In z → (bxS N hφ).In z :=
  fun _ hz => ⟨⟨R.le_trans (R.ofQ_le (neg_mq_le_zero N)) hz.1.1, hz.1.2⟩, hz.2⟩

/-- `‖z‖ ≤ N + 1 + Bb` on the box. -/
theorem bxS_norm {N Bb : Nat} {φ : Q} (hφ : Q.Lt 0 φ) (hbB : Q.Le φ (mq Bb)) {z : Cx}
    (hz : (bxS N hφ).In z) : R.Le (norm z) (R.ofQ (mq (N + 1 + Bb))) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
  have hre : R.Le (R.abs z.re) (R.ofQ (mq (N + 1))) := by
    refine R.abs_le_of_both h2 ?_
    refine R.le_trans (R.neg_le_neg h1) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .neg (.const (-(mq (N + 1))))) (e2 := .const (mq (N + 1))) fun v => by
      simp only [RE.ev]; qeq
  have him : R.Le (R.abs z.im) (R.ofQ (mq Bb)) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg h3) (R.le_trans h4 (R.ofQ_le hbB))
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (mq_add _ _))

/-- The reflection `z ↦ iφ − z` maps `rHS N` into the box. -/
theorem refl_in (N : Nat) {φ : Q} (hφ : Q.Lt 0 φ) :
    ∀ z, (rHS N hφ).In z → (bxS N hφ).In ((⟨R.ofQ 0, R.ofQ φ⟩ : Cx) + -z) := by
  intro z hz
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show R.Le (R.ofQ (-(mq (N + 1)))) (R.ofQ 0 + -z.re)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq (N + 1)))) (e2 := .neg (.const (mq (N + 1))))
      fun v => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg h2) (R.le_of_eqv ?_))
    exact RE.eqv [z.re] (e1 := .neg (.var 0)) (e2 := .add (.const 0) (.neg (.var 0))) fun v => by qringc
  · show R.Le (R.ofQ 0 + -z.re) (R.ofQ (mq (N + 1)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [z.re] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
      fun v => by qringc)) (R.le_trans (R.neg_le_neg h1) ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))
      (R.ofQ_le (ofInt_nonneg _))
  · show R.Le (R.ofQ 0) (R.ofQ φ + -z.im)
    exact R.sub_nonneg h4
  · show R.Le (R.ofQ φ + -z.im) (R.ofQ φ)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h3)) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ φ] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qringc

theorem refl_sub_alg (c z w : Cx) : Eqv ((c + -z) + -(c + -w)) (-(z + -w)) :=
  CE.eqv [c, z, w] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 2)))))
    (e2 := .neg (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- Uniform continuity of the reflected function on `rHS N`. -/
theorem ucs_refl {φ : Q} (hφ : Q.Lt 0 φ) {N : Nat} {H : Cx → Cx} {ω : Nat → Nat}
    (hU : UCS (bxS N hφ).In H ω) :
    UCS (rHS N hφ).In (fun z => H ((⟨R.ofQ 0, R.ofQ φ⟩ : Cx) + -z)) ω := fun k z w hz hw hzw =>
  hU k _ _ (refl_in N hφ z hz) (refl_in N hφ w hw)
    (R.le_of_eqv_of_le (R.eqv_trans (norm_respects (refl_sub_alg _ _ _)) (norm_neg _)) hzw)

/-- `z ↦ c − z` has derivative `−1`. -/
theorem nreflD {D : Cx → Prop} (c : Cx) :
    HasDerivOnD D (fun z _ => c + -z) (fun _ _ => -ofR (R.ofQ 1)) (fun _ => 0) := by
  intro k z h _ _ _
  have e : Eqv (c + -(z + h) + -(c + -z) + -(-ofR (R.ofQ 1) * h)) (ofR (R.ofQ 0)) :=
    CE.eqv [c, z, h] (e1 := .add (.add (.add (.var 0) (.neg (.add (.var 1) (.var 2))))
      (.neg (.add (.var 0) (.neg (.var 1))))) (.neg (.mul (.neg (.const 1)) (.var 2))))
      (e2 := .const 0) (fun v => by cering) (fun v => by cering)
  exact R.le_of_eqv_of_le (norm_zero_eqv e) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _))

/-- The modulus of `compD`. -/
abbrev ωcomp (ωF ωK : Nat → Nat) (B : Nat) : Nat → Nat := fun k =>
  ωK (B * (2 * k + 1 + 1)) + (B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)

/-- The derivative of the reflected function on `rHS N`. -/
theorem derivD_refl {φ : Q} (hφ : Q.Lt 0 φ) {N : Nat} {H G : Cx → Cx}
    (hHe : ∀ {a b : Cx}, Eqv a b → Eqv (H a) (H b)) {ωd : Nat → Nat}
    (hDer : HasDerivOnD (bxS N hφ).In (fun z _ => H z) (fun z _ => G z) ωd) {BG : Nat}
    (hGb : ∀ z, (bxS N hφ).In z → R.Le (norm (G z)) (R.ofQ (mq BG))) :
    HasDerivOnD (rHS N hφ).In (fun z _ => H ((⟨R.ofQ 0, R.ofQ φ⟩ : Cx) + -z))
      (fun z _ => G ((⟨R.ofQ 0, R.ofQ φ⟩ : Cx) + -z) * -ofR (R.ofQ 1)) (ωcomp ωd (fun _ => 0) (BG + 1)) :=
  compD (E := (bxS N hφ).In) (fun h ha => Rct.In_respects h ha) hDer hHe (nreflD _) (refl_in N hφ)
    (fun z hz => R.le_trans (hGb _ (refl_in N hφ z hz)) (mq_cast_le (Nat.le_succ _)))
    (fun _ _ => R.le_trans (R.le_of_eqv_of_le (norm_neg _) norm_ofR_one') (mq_cast_le (Nat.le_add_left 1 _)))

/-! ## The vertical piece of the reflected function -/

/-- The reflected vertical parametrisation is uniformly continuous. -/
theorem vp_refl_uci {r : Rct} {F : Cx → Cx} {ω : Nat → Nat} (hF : UCS r.In F ω) {x : Q}
    (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2) (c : Q) (M : Nat) :
    UCI (fun t => F (vp x r.y1 r.y2 (R.ofQ c + -t)) * cI) M ω := by
  intro k t t' _ _ h
  refine R.le_trans (R.le_of_eqv_of_le (norm_respects (mulcI_alg _ _)) (norm_mul_cI _))
    (hF k _ _ (vp_in r h1 h2 _) (vp_in r h1 h2 _) (R.le_trans (norm_vp_sub _ _ _ _ _) ?_))
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [R.ofQ c, t, t']
    (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 2)))))
    (e2 := .neg (.add (.var 1) (.neg (.var 2)))) fun v => by qring)) (R.le_of_eqv_of_le (R.abs_neg_eqv _) h)

theorem qsub_self (a : Q) : Q.Eqv (a - a) 0 := by
  show Q.Eqv (a + -a) 0
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem qsub_zero (a : Q) : Q.Eqv (a - 0) a := by
  show Q.Eqv (a + -0) a
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring

/-- **The vertical piece of `z ↦ H(iφ − z)` is the vertical piece of `H`** (the segment run backwards). -/
theorem vpiece_refl {H : Cx → Cx} (hHe : ∀ {a b : Cx}, Eqv a b → Eqv (H a) (H b)) {φ : Q} (hφ : Q.Lt 0 φ)
    {Bb : Nat} (hbB : Q.Le φ (mq Bb)) {ω0 ω0' : Nat → Nat} (hU0 : UCS (rHS 0 hφ).In H ω0)
    (hU0' : UCS (rHS 0 hφ).In (fun z => H ((⟨R.ofQ 0, R.ofQ φ⟩ : Cx) + -z)) ω0') :
    Eqv (vpiece (fun z => H ((⟨R.ofQ 0, R.ofQ φ⟩ : Cx) + -z)) hφ hbB hU0') (vpiece H hφ hbB hU0) := by
  have hge : ∀ x y, R.Eqv x y → Eqv (H (vp (rHS 0 hφ).x1 (rHS 0 hφ).y1 (rHS 0 hφ).y2 x) * cI)
      (H (vp (rHS 0 hφ).x1 (rHS 0 hφ).y1 (rHS 0 hφ).y2 y) * cI) :=
    fun _ _ e => mul_respects (hHe (vp_respects _ _ _ e)) (eqv_refl _)
  have hgr := vp_refl_uci hU0 (Q.le_refl _) (Q.le_of_lt (rHS 0 hφ).hx) φ (0 + 1 + Bb)
  have hφ0 : Q.Le 0 φ := Q.le_of_lt hφ
  have hB := rHS_bd 0 hφ hbB
  -- the reflected integrand agrees with the reflected parametrisation at rational points
  have e1 : Eqv (vpiece (fun z => H ((⟨R.ofQ 0, R.ofQ φ⟩ : Cx) + -z)) hφ hbB hU0')
      (intI (fun t => H (vp (rHS 0 hφ).x1 (rHS 0 hφ).y1 (rHS 0 hφ).y2 (R.ofQ φ + -t)) * cI) hgr hB.y1 hB.y2) := by
    unfold vpiece
    refine intI_congr_on _ _ _ _ _ _ hφ0 fun q hq0 hqφ => ?_
    refine mul_respects (hHe ?_) (eqv_refl _)
    have c1 : R.Eqv (R.clampQ 0 φ (R.ofQ q)) (R.ofQ q) := R.clampQ_eqv (R.ofQ_le hq0) (R.ofQ_le hqφ)
    have c2 : R.Eqv (R.clampQ 0 φ (R.ofQ φ + -R.ofQ q)) (R.ofQ φ + -R.ofQ q) :=
      R.clampQ_eqv (R.sub_nonneg (R.ofQ_le hqφ)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hq0)))
        (R.le_of_eqv (RE.eqv [R.ofQ φ] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qringc)))
    refine ⟨?_, ?_⟩
    · show R.Eqv (R.ofQ 0 + -R.ofQ 0) (R.ofQ 0)
      exact RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2
    · show R.Eqv (R.ofQ φ + -R.clampQ 0 φ (R.ofQ q)) (R.clampQ 0 φ (R.ofQ φ + -R.ofQ q))
      exact R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects c1)) (R.eqv_symm c2)
  -- the reflection
  have ha' : Q.Le (Q.abs (φ - φ)) (mq (0 + 1 + Bb)) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm (qsub_self φ))) (zero_abs_le _)
  have hb' : Q.Le (Q.abs (φ - 0)) (mq (0 + 1 + Bb)) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm (qsub_zero φ))) hB.y2
  have e2 := intI_refl φ (vp_uci hU0 (Q.le_refl _) (Q.le_of_lt (rHS 0 hφ).hx) (0 + 1 + Bb)) hgr hge hφ0
    hB.y1 hB.y2 ha' hb'
  have e3 := intI_endpoints (vp_uci hU0 (Q.le_refl _) (Q.le_of_lt (rHS 0 hφ).hx) (0 + 1 + Bb))
    (vp_uci hU0 (Q.le_refl _) (Q.le_of_lt (rHS 0 hφ).hx) (0 + 1 + Bb)) hge (qsub_self φ) (qsub_zero φ) ha' hb'
    hB.y1 hB.y2
  exact eqv_trans e1 (eqv_trans e2 e3)

/-! ## The two-sided rotation -/

theorem lrot_alg (V A B : Cx) : Eqv ((V + A) + (-V + B)) (A + B) :=
  CE.eqv [V, A, B] (e1 := .add (.add (.var 0) (.var 1)) (.add (.neg (.var 0)) (.var 2)))
    (e2 := .add (.var 1) (.var 2)) (fun v => by cering) (fun v => by cering)

theorem lrot_mv (P V Q : Cx) (h : Eqv P (V + Q)) : Eqv Q (-V + P) :=
  eqv_trans (CE.eqv [V, Q] (e1 := .var 1) (e2 := .add (.neg (.var 0)) (.add (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)) (add_respects (eqv_refl _) (eqv_symm h))

/-- **`∫_ℝ H(x) dx = ∫_ℝ H(x + iφ) dx`** for `H` holomorphic on the boxes `[−(N+1), N+1] × [0, φ]`,
  with the two-sided decay `‖H(z)‖ ≤ Ks (n+1)^{−2}` for `|Re z| ≥ n` on the strip. -/
theorem lint_rotate {H : Cx → Cx} (hHe : ∀ {a b : Cx}, Eqv a b → Eqv (H a) (H b))
    {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb))
    {G : Cx → Cx} {ωd : Nat → Nat → Nat}
    (hDer : ∀ N, HasDerivOnD (bxS N hφ).In (fun z _ => H z) (fun z _ => G z) (ωd N))
    {BG : Nat → Nat} (hGb : ∀ N z, (bxS N hφ).In z → R.Le (norm (G z)) (R.ofQ (mq (BG N))))
    {Ks : Nat} (hdec : ∀ n (z : Cx), R.Le (R.ofQ (mq n)) (R.abs z.re) → R.Le (R.ofQ 0) z.im →
      R.Le z.im (R.ofQ φ) → R.Le (norm (H z)) (R.ofQ (mq Ks) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n))
    {f g : R → Cx} (hf0 : ∀ x, Eqv (f x) (H ⟨x, R.ofQ 0⟩)) (hg0 : ∀ x, Eqv (g x) (H ⟨x, R.ofQ φ⟩))
    {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : TDecay f K) (hU' : LocUC g ω')
    (hD' : TDecay g K') :
    Eqv (LInt f hU hD) (LInt g hU' hD') := by
  -- uniform continuity on the boxes
  have hUS : ∀ N, UCS (bxS N hφ).In H (fun k => ωd N 0 + (BG N + 1) * (k + 1)) := fun N =>
    ucs_of_deriv (fun h ha => Rct.In_respects h ha) hHe (hDer N) (hGb N)
  -- the right half
  have hdecR : ∀ n (z : Cx), R.Le (R.ofQ (mq n)) z.re → R.Le (R.ofQ 0) z.im → R.Le z.im (R.ofQ φ) →
      R.Le (norm (H z)) (R.ofQ (mq Ks) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    fun n z hn h0 h1 => hdec n z (abs_ge_of_ge hn) h0 h1
  have hD1 : ∀ N, HasDerivOnD (rHS N hφ).In (fun z _ => H z) (fun z _ => G z) (ωd N) := fun N =>
    hasDerivOnD_congrG (hasDerivOnD_congr (hasDerivOnD_mono (rHS_sub_bxS N hφ) (hDer N))
      (fun _ _ => eqv_refl _)) (fun _ _ => eqv_refl _)
  have hU1 : ∀ N, UCS (rHS N hφ).In H (fun k => ωd N 0 + (BG N + 1) * (k + 1)) :=
    fun N => UCS.mono (rHS_sub_bxS N hφ) (hUS N)
  have eR := hint_rotate hHe hφ hbB hU1 hD1 hdecR hf0 hg0 hU (rdecay_of hD) hU' (rdecay_of hD')
  -- the left half, through the reflection
  iset c : Cx := ⟨R.ofQ 0, R.ofQ φ⟩ with hc
  have hGe : ∀ {a b : Cx}, Eqv a b → Eqv (H (c + -a)) (H (c + -b)) :=
    fun e => hHe (add_respects (eqv_refl _) (neg_respects e))
  have hdecL : ∀ n (z : Cx), R.Le (R.ofQ (mq n)) z.re → R.Le (R.ofQ 0) z.im → R.Le z.im (R.ofQ φ) →
      R.Le (norm (H (c + -z))) (R.ofQ (mq Ks) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
    intro n z hn h0 h1
    refine hdec n (c + -z) ?_ (R.sub_nonneg h1) ?_
    · show R.Le (R.ofQ (mq n)) (R.abs (R.ofQ 0 + -z.re))
      refine R.le_trans hn (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_symm (R.eqv_trans
        (R.abs_respects (RE.eqv [z.re] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
          fun v => by qringc)) (R.abs_neg_eqv _)))))
    · show R.Le (R.ofQ φ + -z.im) (R.ofQ φ)
      refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h0)) (R.le_of_eqv ?_)
      exact RE.eqv [R.ofQ φ] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qringc
  have hf0' : ∀ x, Eqv (g (-x)) (H (c + -(⟨x, R.ofQ 0⟩ : Cx))) := fun x =>
    eqv_trans (hg0 (-x)) (hHe ⟨RE.eqv [x] (e1 := .neg (.var 0)) (e2 := .add (.const 0) (.neg (.var 0)))
      fun v => by qringc, RE.eqv [R.ofQ φ] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qringc⟩)
  have hg0' : ∀ x, Eqv (f (-x)) (H (c + -(⟨x, R.ofQ φ⟩ : Cx))) := fun x =>
    eqv_trans (hf0 (-x)) (hHe ⟨RE.eqv [x] (e1 := .neg (.var 0)) (e2 := .add (.const 0) (.neg (.var 0)))
      fun v => by qringc, RE.eqv [R.ofQ φ] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qringc⟩)
  have eL := hint_rotate (H := fun z => H (c + -z)) hGe hφ hbB
    (ωS := fun N k => ωd N 0 + (BG N + 1) * (k + 1)) (fun N => ucs_refl hφ (hUS N))
    (ωd := fun N => ωcomp (ωd N) (fun _ => 0) (BG N + 1)) (fun N => derivD_refl hφ hHe (hDer N) (hGb N))
    hdecL hf0' hg0' (locuc_neg hU') (rdecay_neg hD') (locuc_neg hU) (rdecay_neg hD)
  -- the vertical pieces agree
  have eV := vpiece_refl hHe hφ hbB (hU1 0) (ucs_refl hφ (hUS 0))
  -- assemble
  have e2 := lrot_mv _ _ _ eL
  show Eqv (HInt f hU (rdecay_of hD) + HInt (fun u => f (-u)) (locuc_neg hU) (rdecay_neg hD))
    (HInt g hU' (rdecay_of hD') + HInt (fun u => g (-u)) (locuc_neg hU') (rdecay_neg hD'))
  refine eqv_trans (add_respects eR (eqv_trans e2 (add_respects (neg_respects eV) (eqv_refl _)))) ?_
  exact lrot_alg _ _ _

/-! ## The integrand `e^{vz − e^{z+L}}` -/

/-- `H(z) = e^{vz − e^{z+L}}`. -/
def Hrot (v : Cx) (L : R) (z : Cx) : Cx := exp (v * z + -exp (z + ofR L))

/-- Its derivative `H(z)(v − e^{z+L}·1)`. -/
def Hrot' (v : Cx) (L : R) (z : Cx) : Cx := Hrot v L z * (v + -(exp (z + ofR L) * ofR (R.ofQ 1)))

theorem Hrot_respects (v : Cx) (L : R) {a b : Cx} (h : Eqv a b) : Eqv (Hrot v L a) (Hrot v L b) :=
  exp_respects (add_respects (mul_respects (eqv_refl _) h) (neg_respects (exp_respects (add_respects h (eqv_refl _)))))

/-- `z ↦ z + c` has derivative `1`. -/
theorem addcD {D : Cx → Prop} (c : Cx) :
    HasDerivOnD D (fun z _ => z + c) (fun _ _ => ofR (R.ofQ 1)) (fun _ => 0) := by
  intro k z h _ _ _
  have e : Eqv (z + h + c + -(z + c) + -(ofR (R.ofQ 1) * h)) (ofR (R.ofQ 0)) :=
    CE.eqv [c, z, h] (e1 := .add (.add (.add (.add (.var 1) (.var 2)) (.var 0)) (.neg (.add (.var 1) (.var 0))))
      (.neg (.mul (.const 1) (.var 2)))) (e2 := .const 0) (fun v => by cering) (fun v => by cering)
  exact R.le_of_eqv_of_le (norm_zero_eqv e) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _))

/-- The bounds in the chain rule. -/
abbrev hgB2 (Lb B : Nat) : Nat := 2 * eB (B + Lb) + 1
abbrev hgB3 (S Lb B : Nat) : Nat := S * B + hgB2 Lb B
abbrev hgB4 (S Lb B : Nat) : Nat := 2 * eB (hgB3 S Lb B) + S + hgB2 Lb B
abbrev ωexpB (B : Nat) : Nat → Nat := fun k => expC B * (k + 1)
abbrev ωadd (ωF ωG : Nat → Nat) : Nat → Nat := fun k => ωF (2 * k + 1) + ωG (2 * k + 1)
/-- The modulus of `H` on a domain with `‖z‖ ≤ B`. -/
abbrev ωHrot (S Lb B : Nat) : Nat → Nat :=
  ωcomp (ωexpB (hgB3 S Lb B)) (ωadd (fun _ => 0) (ωcomp (ωexpB (B + Lb)) (fun _ => 0) (hgB2 Lb B))) (hgB4 S Lb B)

theorem norm_exp_zL {L : R} {Lb : Nat} (hL : R.Le (R.abs L) (R.ofQ (mq Lb))) {B : Nat} {z : Cx}
    (hz : R.Le (norm z) (R.ofQ (mq B))) : R.Le (norm (exp (z + ofR L))) (R.ofQ (mq (hgB2 Lb B))) :=
  R.le_trans (norm_exp_ball (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hz (norm_ofR_le hL))
    (R.le_of_eqv (mq_add _ _))))) (mq_cast_le (Nat.le_succ _))

/-- **`H` has the derivative `H'`** on any domain with `‖z‖ ≤ B`. -/
theorem Hrot_deriv {D : Cx → Prop} {v : Cx} {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) {L : R} {Lb : Nat} (hL : R.Le (R.abs L) (R.ofQ (mq Lb))) {B : Nat}
    (hB : ∀ z, D z → R.Le (norm z) (R.ofQ (mq B))) :
    HasDerivOnD D (fun z _ => Hrot v L z) (fun z _ => Hrot' v L z) (ωHrot S Lb B) := by
  have hzL : ∀ z, D z → R.Le (norm (z + ofR L)) (R.ofQ (mq (B + Lb))) := fun z hz =>
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hB z hz) (norm_ofR_le hL)) (R.le_of_eqv (mq_add _ _)))
  have h1 : HasDerivOnD D (fun z _ => exp (z + ofR L)) (fun z _ => exp (z + ofR L) * ofR (R.ofQ 1))
      (ωcomp (ωexpB (B + Lb)) (fun _ => 0) (hgB2 Lb B)) :=
    compD (E := fun y => R.Le (norm y) (R.ofQ (mq (B + Lb)))) (fun h hy => R.le_of_eqv_of_le (R.eqv_symm (norm_respects h)) hy)
      (exp_hasDerivOnD (B + Lb)) (fun h => exp_respects h) (addcD (ofR L)) hzL
      (fun z hz => norm_exp_zL hL (hB z hz))
      (fun _ _ => R.le_trans norm_ofR_one' (mq_cast_le (Nat.le_add_left 1 _)))
  have h2 := addD (linD (D := D) v) (negD h1)
  have hK : ∀ z, D z → R.Le (norm (v * z + -exp (z + ofR L))) (R.ofQ (mq (hgB3 S Lb B))) := fun z hz =>
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _)
      (R.le_trans (rmul_le2 hS (hB z hz) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
        (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))) (R.le_of_eqv_of_le (norm_neg _) (norm_exp_zL hL (hB z hz))))
      (R.le_of_eqv (mq_add _ _)))
  have hGK : ∀ z, D z → R.Le (norm (v + -(exp (z + ofR L) * ofR (R.ofQ 1)))) (R.ofQ (mq (hgB4 S Lb B))) := fun z hz =>
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hS (R.le_of_eqv_of_le (norm_neg _)
      (norm_mul_le_one (norm_exp_zL hL (hB z hz)) norm_ofR_one'))) (R.le_trans (R.le_of_eqv (mq_add _ _))
        (mq_cast_le (by unfold hgB4; omega))))
  exact compD (E := fun y => R.Le (norm y) (R.ofQ (mq (hgB3 S Lb B))))
    (fun h hy => R.le_of_eqv_of_le (R.eqv_symm (norm_respects h)) hy) (exp_hasDerivOnD (hgB3 S Lb B))
    (fun h => exp_respects h) h2 hK
    (fun z hz => R.le_trans (norm_exp_ball (hK z hz)) (mq_cast_le (by unfold hgB4; omega))) hGK

/-- The bound of `H'` on a domain with `‖z‖ ≤ B`. -/
abbrev BHrot' (S Lb B : Nat) : Nat := 2 * eB (hgB3 S Lb B) * hgB4 S Lb B

theorem Hrot'_bd {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {L : R} {Lb : Nat}
    (hL : R.Le (R.abs L) (R.ofQ (mq Lb))) {B : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq B))) :
    R.Le (norm (Hrot' v L z)) (R.ofQ (mq (BHrot' S Lb B))) := by
  have hK : R.Le (norm (v * z + -exp (z + ofR L))) (R.ofQ (mq (hgB3 S Lb B))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _)
      (R.le_trans (rmul_le2 hS hz (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
        (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))) (R.le_of_eqv_of_le (norm_neg _) (norm_exp_zL hL hz)))
      (R.le_of_eqv (mq_add _ _)))
  have hGK : R.Le (norm (v + -(exp (z + ofR L) * ofR (R.ofQ 1)))) (R.ofQ (mq (hgB4 S Lb B))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hS (R.le_of_eqv_of_le (norm_neg _)
      (norm_mul_le_one (norm_exp_zL hL hz) norm_ofR_one'))) (R.le_trans (R.le_of_eqv (mq_add _ _))
        (mq_cast_le (by unfold hgB4; omega))))
  have e : R.Eqv (R.ofQ (mq (2 * eB (hgB3 S Lb B))) * R.ofQ (mq (hgB4 S Lb B))) (R.ofQ (mq (BHrot' S Lb B))) :=
    R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by
      unfold BHrot'; generalize eB (hgB3 S Lb B) = E; generalize hgB4 S Lb B = F
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring))
  show R.Le (norm (Hrot v L z * (v + -(exp (z + ofR L) * ofR (R.ofQ 1))))) _
  exact R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_exp_ball hK) hGK (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) (R.le_of_eqv e))

/-! ## Decay on the strip -/

/-- `−Im v · y ≤ S φ` for `0 ≤ y ≤ φ`, `‖v‖ ≤ S`. -/
theorem negim_le {v : Cx} {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S))) {y : R} {φ : Q}
    (h0 : R.Le (R.ofQ 0) y) (h1 : R.Le y (R.ofQ φ)) : R.Le (-(v.im * y)) (R.ofQ (mq S) * R.ofQ φ) := by
  have him1 : R.Le (-v.im) (R.ofQ (mq S)) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (R.le_trans (abs_im_le v) hS)
  exact R.le_trans (R.le_of_eqv (RE.eqv [v.im, y] (e1 := .neg (.mul (.var 0) (.var 1))) (e2 := .mul (.neg (.var 0)) (.var 1))
    fun v => by simp only [RE.ev]; qeq)) (rmul_le2 him1 h1 (R.ofQ_le (ofInt_nonneg _)) h0)

/-- The decay constant of `H` on the strip. -/
abbrev KsG (j S Kk Bb : Nat) : Nat :=
  2 * eB (S * Bb) * (6 * eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)) + 6 * (j + 1) * (j + 1))

/-- **Two-sided decay of `H` on the strip**: `‖H(z)‖ ≤ KsG (n+1)^{−2}` for `|Re z| ≥ n`, `0 ≤ Im z ≤ φ`. -/
theorem Hrot_decay {v : Cx} {j S : Nat} (hv : ZStrip j v) (hS : R.Le (norm v) (R.ofQ (mq S))) {φ : Q} {Kk : Nat}
    (hc : CosLow φ Kk) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) {L : R} (hL0 : R.Le (R.ofQ 0) L) :
    ∀ n (z : Cx), R.Le (R.ofQ (mq n)) (R.abs z.re) → R.Le (R.ofQ 0) z.im → R.Le z.im (R.ofQ φ) →
      R.Le (norm (Hrot v L z)) (R.ofQ (mq (KsG j S Kk Bb)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := by
  intro n z hn h0 h1
  have hκ0 : R.Le (R.ofQ 0) (R.ofQ (invSucc Kk)) := R.ofQ_le (invSucc_nonneg _)
  have hcos : R.Le (R.ofQ (invSucc Kk)) (R.cos (z.im + R.ofQ 0)) :=
    R.le_of_le_of_eqv (hc z.im h0 h1) (R.cos_respects (R.eqv_symm (R.add_zero0 _)))
  have hS0 : R.Le (R.ofQ 0) (R.ofQ (mq S)) := R.ofQ_le (ofInt_nonneg _)
  have hSφ : R.Le (R.ofQ (mq S) * R.ofQ φ) (R.ofQ (mq (S * Bb))) :=
    R.le_trans (R.mul_le_mul_left' hS0 (R.ofQ_le hbB)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _))
      (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))))
  have hr := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  -- the real part of the exponent
  show R.Le (norm (exp (v * z + -exp (z + ofR L)))) _
  refine R.le_trans (norm_exp_le2 _) ?_
  show R.Le (R.ofQ (mq 2) * R.exp ((v * z).re + -(R.exp (z.re + L) * R.cos (z.im + R.ofQ 0)))) _
  have split : R.Le (R.ofQ (mq (2 * eB (S * Bb))) * (R.ofQ (mq (6 * eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)))) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) +
      R.ofQ (mq (2 * eB (S * Bb))) * (R.ofQ (mq (6 * (j + 1) * (j + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n))
      (R.ofQ (mq (KsG j S Kk Bb)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) :=
    R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .add (.mul (.const (mq (2 * eB (S * Bb)))) (.mul (.const (mq (6 * eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1))))) (.var 0)))
        (.mul (.const (mq (2 * eB (S * Bb)))) (.mul (.const (mq (6 * (j + 1) * (j + 1)))) (.var 0))))
      (e2 := .mul (.const (mq (KsG j S Kk Bb))) (.var 0)) fun v => by
        simp only [RE.ev]; unfold KsG; generalize v 0 = a; generalize eB (S * Bb) = E1
        generalize eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)) = E2; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, mul_num, mul_den, Int.natCast_add, Int.natCast_mul]; push_cast; iring)
  have p1 := R.mul_nonneg (R.ofQ_le (ofInt_nonneg (2 * eB (S * Bb))))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg (6 * eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1))))) hr)
  have p2 := R.mul_nonneg (R.ofQ_le (ofInt_nonneg (2 * eB (S * Bb))))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg (6 * (j + 1) * (j + 1)))) hr)
  have hE1 : R.Le (R.ofQ 0) (R.ofQ (mq (eB (S * Bb)))) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_cases z.re (fun hneg => ?_) (fun hpos => ?_)
  · -- `Re z ≤ 0`: the exponent is `≤ Sφ − n/(j+1)`
    have hab := abs_of_nonpos' hneg
    have hxn : R.Le z.re (-R.ofQ (mq n)) := R.le_trans (R.le_of_eqv (RE.eqv [z.re]
      (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qring))
      (R.neg_le_neg (R.le_trans hn (R.le_of_eqv hab)))
    have hre : R.Le (v * z).re (R.ofQ (mq S) * R.ofQ φ + -R.ofQ (invSucc j * mq n)) := by
      show R.Le (v.re * z.re + -(v.im * z.im)) _
      refine R.le_trans (R.add_le_add (re_mul_nonpos hv hneg) (negim_le hS h0 h1)) ?_
      refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hxn) (R.le_refl _)) (R.le_of_eqv ?_)
      exact RE.eqv [R.ofQ (mq S) * R.ofQ φ] (e1 := .add (.mul (.const (invSucc j)) (.neg (.const (mq n)))) (.var 0))
        (e2 := .add (.var 0) (.neg (.const (invSucc j * mq n)))) fun v => by simp only [RE.ev]; qeq
    have hX : R.Le ((v * z).re + -(R.exp (z.re + L) * R.cos (z.im + R.ofQ 0)))
        (R.ofQ (mq (S * Bb)) + -R.ofQ (invSucc j * mq n)) :=
      R.le_trans (R.add_le_add hre (R.neg_le_neg (R.mul_nonneg (R.exp_nonneg _) (R.le_trans hκ0 hcos))))
        (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq S) * R.ofQ φ, R.ofQ (invSucc j * mq n)]
          (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.const 0))) (e2 := .add (.var 0) (.neg (.var 1)))
          fun v => by qringc)) (R.add_le_add hSφ (R.le_refl _)))
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.exp_mono hX)
      (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (rmul_le2 (exp_le_eB _) (exp_neg_lin_le j n) hE1 (R.exp_nonneg _))))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .mul (.const (mq 2)) (.mul (.const (mq (eB (S * Bb)))) (.mul (.const (mq (6 * (j + 1) * (j + 1)))) (.var 0))))
      (e2 := .mul (.const (mq (2 * eB (S * Bb)))) (.mul (.const (mq (6 * (j + 1) * (j + 1)))) (.var 0))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize eB (S * Bb) = E1; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)) ?_
    exact R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (2 * eB (S * Bb))) *
      (R.ofQ (mq (6 * (j + 1) * (j + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n)]
      (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add p1 (R.le_refl _))) split
  · -- `Re z ≥ 0`: the exponent is `≤ Sφ + S Re z − κ e^{Re z}`
    have hxn : R.Le (R.ofQ (mq n)) z.re := R.le_trans hn (R.le_of_eqv (R.abs_of_nonneg hpos))
    have hre := re_wu_le hS hpos h0 h1
    have hex : R.Le (R.exp z.re) (R.exp (z.re + L)) :=
      R.exp_mono (R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.add_le_add (R.le_refl _) hL0))
    have hprod : R.Le (R.exp z.re * R.ofQ (invSucc Kk)) (R.exp (z.re + L) * R.cos (z.im + R.ofQ 0)) :=
      rmul_le2 hex hcos (R.exp_nonneg _) hκ0
    have hX : R.Le ((v * z).re + -(R.exp (z.re + L) * R.cos (z.im + R.ofQ 0)))
        (R.ofQ (mq (S * Bb)) + (R.ofQ (mq S) * z.re + -(R.ofQ (invSucc Kk) * R.exp z.re))) :=
      R.le_trans (R.add_le_add hre (R.neg_le_neg hprod)) (R.le_trans (R.le_of_eqv (RE.eqv
        [R.ofQ (mq S) * z.re, R.ofQ (mq S) * R.ofQ φ, R.exp z.re]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.mul (.var 2) (.const (invSucc Kk)))))
        (e2 := .add (.var 1) (.add (.var 0) (.neg (.mul (.const (invSucc Kk)) (.var 2))))) fun v => by qring))
        (R.add_le_add hSφ (R.le_refl _)))
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.exp_mono hX)
      (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (rmul_le2 (exp_le_eB _) (R.le_trans (absorb_kappa S Kk hpos)
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.exp_mono (R.neg_le_neg hxn)) (exp_neg_n_le n))))
        hE1 (R.exp_nonneg _))))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .mul (.const (mq 2)) (.mul (.const (mq (eB (S * Bb)))) (.mul (.const (mq (eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)))))
        (.mul (.const (mq 6)) (.var 0)))))
      (e2 := .mul (.const (mq (2 * eB (S * Bb)))) (.mul (.const (mq (6 * eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1))))) (.var 0)))
      fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize eB (S * Bb) = E1
        generalize eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)) = E2; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)) ?_
    exact R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (2 * eB (S * Bb))) *
      (R.ofQ (mq (6 * eB ((S + 1) * (S + 1) * (2 * Kk + 1 + 1)))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n)]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) p2)) split

/-! ## The axis and the top side -/

/-- The real-`λ` integrand of `Gam_scale`, `e^{vx − e^L eˣ}`. -/
abbrev fL (v : Cx) (L : R) (u : R) : Cx := exp (v * ofR u + -ofR (R.exp L * R.exp u))

theorem fL_eqv (v : Cx) (L u : R) : Eqv (exp (-(v * ofR L)) * gu v (u + L)) (fL v L u) :=
  eqv_trans (mul_respects (eqv_refl _) (gu_shift_eqv v L u)) (expneg_cancel _ _)

/-- **On the axis, `H(x) = e^{vx − e^L eˣ}`.** -/
theorem Hrot_axis (v : Cx) (L x : R) : Eqv (fL v L x) (Hrot v L ⟨x, R.ofQ 0⟩) := by
  refine exp_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm ?_)))
  show Eqv (exp (ofR x + ofR L)) (ofR (R.exp L * R.exp x))
  exact eqv_trans (exp_respects (eqv_symm (ofR_add x L))) (eqv_trans (exp_ofR _)
    (ofR_respects' (R.eqv_trans (R.exp_add x L) (R.mul_comm _ _))))

theorem hg_top_alg (v lam X Y E : Cx) :
    Eqv (v * (X + Y) + -(E * lam)) (v * Y + (v * X + (-lam) * E)) :=
  CE.eqv [v, lam, X, Y, E]
    (e1 := .add (.mul (.var 0) (.add (.var 2) (.var 3))) (.neg (.mul (.var 4) (.var 1))))
    (e2 := .add (.mul (.var 0) (.var 3)) (.add (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 4))))
    (fun v => by cering) (fun v => by cering)

/-- The top-side integrand `e^{ivφ} e^{vx − λeˣ}`, `λ = e^{L + iφ}`. -/
abbrev gTop (v : Cx) (L : R) (φ : Q) (x : R) : Cx :=
  exp (v * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx)) * eE v (-exp (⟨L, R.ofQ φ⟩ : Cx)) x

/-- **On the top side, `H(x + iφ) = e^{ivφ} e^{vx − λeˣ}`.** -/
theorem Hrot_top (v : Cx) (L : R) (φ : Q) (x : R) : Eqv (gTop v L φ x) (Hrot v L ⟨x, R.ofQ φ⟩) := by
  have e1 : Eqv ((⟨x, R.ofQ φ⟩ : Cx) + ofR L) (ofR x + (⟨L, R.ofQ φ⟩ : Cx)) :=
    ⟨R.eqv_refl _, RE.eqv [R.ofQ φ] (e1 := .add (.var 0) (.const 0)) (e2 := .add (.const 0) (.var 0)) fun v => by qringc⟩
  have e2 : Eqv (⟨x, R.ofQ φ⟩ : Cx) (ofR x + (⟨R.ofQ 0, R.ofQ φ⟩ : Cx)) :=
    ⟨RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc,
     RE.eqv [R.ofQ φ] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc⟩
  refine eqv_symm (eqv_trans (exp_respects (eqv_trans (add_respects (mul_respects (eqv_refl _) e2)
    (neg_respects (eqv_trans (exp_respects e1) (exp_add _ _)))) (hg_top_alg _ _ _ _ _))) (exp_add _ _))

/-- `Re λ ≥ κ` for `λ = e^{L + iφ}`, `L ≥ 0`, `cos φ ≥ κ`. -/
theorem lam_re_ge {φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {L : R} (hL0 : R.Le (R.ofQ 0) L) :
    R.Le (R.ofQ (invSucc Kk)) (exp (⟨L, R.ofQ φ⟩ : Cx)).re := by
  show R.Le _ (R.exp L * R.cos (R.ofQ φ))
  have h := hc (R.ofQ φ) (R.ofQ_le (Q.le_of_lt hφ)) (R.le_refl _)
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (one_mulR _))) (rmul_le2 (exp_ge_one hL0) h (R.exp_nonneg _)
    (R.ofQ_le (invSucc_nonneg _)))

theorem lam_split_alg (v A Y : Cx) : Eqv (v * A + v * Y) (v * (A + Y)) :=
  CE.eqv [v, A, Y] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)

/-- **`λ^v (T_λ(v) + L_λ(v)) = Γ(v)`** for `λ = e^{L + iφ}`: the Gamma integral along the rotated line. -/
theorem Gam_rot {j S : Nat} {v : Cx} (hv : ZStrip j v) (hS : R.Le (norm v) (R.ofQ (mq S))) {φ : Q} {Kk : Nat}
    (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) {L : R} (hL0 : R.Le (R.ofQ 0) L)
    {J : Nat} (hL1 : R.Le L (R.ofQ (mq (2 ^ J)))) :
    Eqv (exp (v * (⟨L, R.ofQ φ⟩ : Cx)) *
        (Tint v (exp (⟨L, R.ofQ φ⟩ : Cx)) hS (lam_re_ge hc hφ hL0) + Lneg v (exp (⟨L, R.ofQ φ⟩ : Cx)) hv (lam_re_ge hc hφ hL0)))
      (Gam j S v hv hS) := by
  have hLa : R.Le (R.abs L) (R.ofQ (mq (2 ^ J))) := R.le_of_eqv_of_le (R.abs_of_nonneg hL0) hL1
  have hlam := lam_re_ge hc hφ hL0
  -- the two sides of the strip
  have hUf := locuc_congr (fL_eqv v L) (locuc_cmul (exp (-(v * ofR L))) (gu_locuc v hLa))
  have hDf := decay_congr (fL_eqv v L) (decay_cmul _ (gu_tdecay hv hS hL0 hL1))
  have hUg := locuc_cmul (exp (v * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx))) (eE_locuc v (exp (⟨L, R.ofQ φ⟩ : Cx)))
  have hDg := decay_cmul (exp (v * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx))) (eE_tdecay hv hS hlam)
  have hrot := lint_rotate (H := Hrot v L) (fun h => Hrot_respects v L h) hφ hbB
    (ωd := fun N => ωHrot S (2 ^ J) (N + 1 + Bb))
    (fun N => Hrot_deriv hS hLa fun _ hz => bxS_norm hφ hbB hz)
    (BG := fun N => BHrot' S (2 ^ J) (N + 1 + Bb)) (fun _ _ hz => Hrot'_bd hS hLa (bxS_norm hφ hbB hz))
    (Hrot_decay hv hS hc hbB hL0) (Hrot_axis v L) (Hrot_top v L φ) hUf hDf hUg hDg
  have hsc := Gam_scale hv hS hL0 hL1 hUf hDf
  have hcm := LInt_cmul (exp (v * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx))) (eE_locuc v _) (eE_tdecay hv hS hlam) hUg hDg
  have hsplit := LInt_eE hv hS hlam
  -- `e^{vL} e^{v·iφ} = e^{v(L + iφ)}`
  have eexp : Eqv (exp (v * ofR L) * exp (v * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx))) (exp (v * (⟨L, R.ofQ φ⟩ : Cx))) :=
    eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eqv_trans (lam_split_alg _ _ _) (mul_respects (eqv_refl _)
      ⟨RE.eqv [L] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qringc,
       RE.eqv [R.ofQ φ] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qringc⟩)))
  refine eqv_trans ?_ hsc
  refine eqv_trans (mul_respects (eqv_symm eexp) (eqv_refl _)) (eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) ?_))
  exact eqv_symm (eqv_trans hrot (eqv_trans hcm (mul_respects (eqv_refl _) hsplit)))

end Cx

end TDLean.Constructive
