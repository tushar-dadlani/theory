/-
  TDLean.Constructive.CxRSRotate -- **rotating a half-line integral** (W585, Riemann–Siegel RS1):
  for `H` holomorphic on the half-strip `Re u ≥ 0`, `0 ≤ Im u ≤ φ`, and small for `Re u` large,
  `∫_0^∞ H(x) dx = ∫_{[0, iφ]} H + ∫_0^∞ H(x + iφ) dx`.

  Cauchy's theorem (`Cx.rect_cauchy`) on `[0, N+1] × [0, φ]`: bottom + right − top − left = 0; the
  bottom and top sides are the truncations `∫_0^{N+1}` of the two half-line integrals (`Cx.hpiece_dsum`,
  `Cx.dLim_spec`), the right side is `≤ 2φ Ks (N+2)^{−2}`, and the left side `∫_{[0, iφ]} H` does not
  depend on `N`. The same template as `Cx.gauss_shift`, with one side fixed. The half-line integral of
  the rotated function is the first step of the Riemann–Siegel route: applied to `e^{wu} ψ(e^u)` it
  turns `Λ₀(w)` into incomplete-gamma integrals along the ray `Im u = φ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGaussShift
import TDLean.Constructive.CxLineTrunc
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The half-strip rectangles -/

theorem zero_lt_mq_succ (N : Nat) : Q.Lt 0 (mq (N + 1)) := by
  unfold Q.Lt mq ofInt; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; omega

/-- The rectangle `[0, N+1] × [0, φ]`. -/
def rHS (N : Nat) {φ : Q} (hφ : Q.Lt 0 φ) : Rct := ⟨0, mq (N + 1), 0, φ, zero_lt_mq_succ N, hφ⟩

theorem rHS_bd (N : Nat) {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) :
    (rHS N hφ).Bd (N + 1 + Bb) :=
  ⟨zero_abs_le _, mq_abs_le' (by omega), zero_abs_le _,
    Q.le_trans (b_abs hφ hbB) (ofInt_le (Int.ofNat_le.mpr (by omega)))⟩

/-- The vertical piece `∫_{[0, iφ]} H`, as the left side of `rHS 0`. -/
def vpiece (H : Cx → Cx) {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) {ω0 : Nat → Nat}
    (hU0 : UCS (rHS 0 hφ).In H ω0) : Cx :=
  intI (fun t => H (vp (rHS 0 hφ).x1 (rHS 0 hφ).y1 (rHS 0 hφ).y2 t) * cI)
    (vp_uci hU0 (Q.le_refl _) (Q.le_of_lt (rHS 0 hφ).hx) (0 + 1 + Bb)) (rHS_bd 0 hφ hbB).y1
    (rHS_bd 0 hφ hbB).y2

/-! ## Algebra -/

theorem rot_alg (Hf Hg B T V1 V2 : Cx) (h : Eqv (T + -B) (V1 + -V2)) :
    Eqv (Hf + -(V2 + Hg)) ((Hf + -B) + (-V1 + (T + -Hg))) := by
  have hT0 : Eqv T (B + (T + -B)) :=
    ⟨RE.eqv [T.re, B.re] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
        fun v => by qring,
      RE.eqv [T.im, B.im] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
        fun v => by qring⟩
  have hT : Eqv T (B + (V1 + -V2)) := eqv_trans hT0 (add_respects (eqv_refl _) h)
  refine eqv_trans ?_ (add_respects (eqv_refl _) (add_respects (eqv_refl _)
    (add_respects (eqv_symm hT) (eqv_refl _))))
  exact ⟨RE.eqv [Hf.re, Hg.re, B.re, V1.re, V2.re]
      (e1 := .add (.var 0) (.neg (.add (.var 4) (.var 1))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.neg (.var 3))
        (.add (.add (.var 2) (.add (.var 3) (.neg (.var 4)))) (.neg (.var 1))))) fun v => by qring,
    RE.eqv [Hf.im, Hg.im, B.im, V1.im, V2.im]
      (e1 := .add (.var 0) (.neg (.add (.var 4) (.var 1))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.neg (.var 3))
        (.add (.add (.var 2) (.add (.var 3) (.neg (.var 4)))) (.neg (.var 1))))) fun v => by qring⟩

/-! ## The right side is small -/

/-- `(N+2)^{−2} ≤ 1/(k+1)` for `k ≤ N`. -/
theorem rpow2_small {k N : Nat} (hk : k ≤ N) :
    R.Le (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) N) (R.ofQ (invSucc k)) :=
  R.le_trans (R.rpow_anti (σ := R.ofQ 1 + R.ofQ (invSucc 0)) (σ' := R.ofQ (invSucc 0))
    (R.le_of_le_of_eqv (R.ofQ_le (by decide : Q.Le (invSucc 0) (1 + invSucc 0))) R.ofQ_add) N)
    (R.rpow_small 0 k N (by simp only [Nat.zero_add, Nat.pow_one]; omega))

/-- The right side of `rHS N`: `‖∫_{[N+1, N+1+iφ]} H‖ ≤ 2 φ Ks/(k+1)` for `k ≤ N + 1`. -/
theorem rside_small {H : Cx → Cx} {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb))
    {Ks : Nat} (hdec : ∀ n (z : Cx), R.Le (R.ofQ (mq n)) z.re → R.Le (R.ofQ 0) z.im →
      R.Le z.im (R.ofQ φ) → R.Le (norm (H z)) (R.ofQ (mq Ks) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n))
    (N k : Nat) (hk : k ≤ N + 1) {M : Nat} {ω : Nat → Nat}
    (hU : UCI (fun t => H (vp (mq (N + 1)) 0 φ t) * cI) M ω) (h0 : Q.Le (Q.abs 0) (mq M))
    (h1 : Q.Le (Q.abs φ) (mq M)) :
    R.Le (norm (intI _ hU h0 h1)) (R.ofQ (mq (2 * (Ks * Bb))) * R.ofQ (invSucc k)) := by
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq Ks) * R.ofQ (invSucc k)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _))
  have hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) →
      R.Le (norm (H (vp (mq (N + 1)) 0 φ y) * cI)) (R.ofQ (mq Ks) * R.ofQ (invSucc k)) := fun y _ => by
    refine R.le_trans (norm_mul_cI _) (R.le_trans (hdec (N + 1) _ (R.le_refl _) (R.clampQ_lo _ _ _)
      (R.clampQ_hi (Q.le_of_lt hφ) _)) ?_)
    exact R.mul_le_mul_ofQ (ofInt_nonneg _) (rpow2_small hk)
  refine R.le_trans (intI_bound_R hU h0 h1 hC hB) ?_
  have hφa : Q.Le (Q.abs (φ - 0)) (mq Bb) := by
    refine Q.le_of_eqv_of_le (Q.abs_respects (?_ : Q.Eqv φ (φ - 0))) (Q.le_trans
      (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_of_lt hφ))) hbB)
    simp only [Q.sub_def']; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' hC (R.ofQ_le hφa))
    (R.mul_le_mul_left' hC (R.ofQ_le hφa))) ?_
  exact R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.mul (.const (mq Ks)) (.const (invSucc k))) (.const (mq Bb)))
    (.mul (.mul (.const (mq Ks)) (.const (invSucc k))) (.const (mq Bb))))
    (e2 := .mul (.const (mq (2 * (Ks * Bb)))) (.const (invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring))

/-! ## The horizontal sides are the truncated half-line integrals -/

/-- The bottom side of `rHS N` is `∫_0^{N+1} f` when `f(x) = H(x)`. -/
theorem rHS_bottom {H : Cx → Cx} (hHe : ∀ {a b : Cx}, Eqv a b → Eqv (H a) (H b)) {φ : Q}
    (hφ : Q.Lt 0 φ) {N Bb : Nat} (hbB : Q.Le φ (mq Bb)) {ωS : Nat → Nat}
    (hUS : UCS (rHS N hφ).In H ωS) {f : R → Cx} (hf0 : ∀ x, Eqv (f x) (H ⟨x, R.ofQ 0⟩))
    {ω : Nat → Nat → Nat} (hU : LocUC f ω) :
    Eqv (intI (fun t => H (hp (rHS N hφ).y1 (rHS N hφ).x1 (rHS N hφ).x2 t))
        (hp_uci hUS (Q.le_refl _) (Q.le_of_lt (rHS N hφ).hy) (N + 1 + Bb)) (rHS_bd N hφ hbB).x1
        (rHS_bd N hφ hbB).x2)
      (intI f (hU (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))) :=
  intI_congr_on _ _ _ _ _ _ (Q.le_of_lt (zero_lt_mq_succ N)) fun q h0 h1 => by
    have e : Eqv (hp (rHS N hφ).y1 (rHS N hφ).x1 (rHS N hφ).x2 (R.ofQ q)) ⟨R.ofQ q, R.ofQ 0⟩ :=
      ⟨clamp_self h0 h1, R.eqv_refl _⟩
    exact eqv_trans (hHe e) (eqv_symm (hf0 _))

/-- The top side of `rHS N` is `∫_0^{N+1} g` when `g(x) = H(x + iφ)`. -/
theorem rHS_top {H : Cx → Cx} (hHe : ∀ {a b : Cx}, Eqv a b → Eqv (H a) (H b)) {φ : Q}
    (hφ : Q.Lt 0 φ) {N Bb : Nat} (hbB : Q.Le φ (mq Bb)) {ωS : Nat → Nat}
    (hUS : UCS (rHS N hφ).In H ωS) {g : R → Cx} (hg0 : ∀ x, Eqv (g x) (H ⟨x, R.ofQ φ⟩))
    {ω' : Nat → Nat → Nat} (hU' : LocUC g ω') :
    Eqv (intI (fun t => H (hp (rHS N hφ).y2 (rHS N hφ).x1 (rHS N hφ).x2 t))
        (hp_uci hUS (Q.le_of_lt (rHS N hφ).hy) (Q.le_refl _) (N + 1 + Bb)) (rHS_bd N hφ hbB).x1
        (rHS_bd N hφ hbB).x2)
      (intI g (hU' (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))) :=
  intI_congr_on _ _ _ _ _ _ (Q.le_of_lt (zero_lt_mq_succ N)) fun q h0 h1 => by
    have e : Eqv (hp (rHS N hφ).y2 (rHS N hφ).x1 (rHS N hφ).x2 (R.ofQ q)) ⟨R.ofQ q, R.ofQ φ⟩ :=
      ⟨clamp_self h0 h1, R.eqv_refl _⟩
    exact eqv_trans (hHe e) (eqv_symm (hg0 _))

/-! ## The rotation -/

/-- **Rotating a half-line integral.** `H` is holomorphic on every `[0, N+1] × [0, φ]` (uniformly
  continuous with a derivative there) and `‖H(z)‖ ≤ Ks (n+1)^{−2}` on the half-strip for `Re z ≥ n`;
  `f(x) = H(x)` and `g(x) = H(x + iφ)` are the restrictions to the bottom and the top. Then
  `∫_0^∞ f = ∫_{[0, iφ]} H + ∫_0^∞ g`. -/
theorem hint_rotate {H : Cx → Cx} (hHe : ∀ {a b : Cx}, Eqv a b → Eqv (H a) (H b))
    {φ : Q} (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb))
    {ωS : Nat → Nat → Nat} (hUS : ∀ N, UCS (rHS N hφ).In H (ωS N))
    {G : Cx → Cx} {ωd : Nat → Nat → Nat}
    (hDer : ∀ N, HasDerivOnD (rHS N hφ).In (fun z _ => H z) (fun z _ => G z) (ωd N))
    {Ks : Nat} (hdec : ∀ n (z : Cx), R.Le (R.ofQ (mq n)) z.re → R.Le (R.ofQ 0) z.im →
      R.Le z.im (R.ofQ φ) → R.Le (norm (H z)) (R.ofQ (mq Ks) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n))
    {f g : R → Cx} (hf0 : ∀ x, Eqv (f x) (H ⟨x, R.ofQ 0⟩)) (hg0 : ∀ x, Eqv (g x) (H ⟨x, R.ofQ φ⟩))
    {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : RDecay f K) (hU' : LocUC g ω')
    (hD' : RDecay g K') :
    Eqv (HInt f hU hD) (vpiece H hφ hbB (hUS 0) + HInt g hU' hD') := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 4 + 2 * (Ks * Bb)) fun k => ?_)
  obtain ⟨N, hN⟩ : ∃ N, N = dμ (2 * K) 0 k + dμ (2 * K') 0 k + k := ⟨_, rfl⟩
  -- the truncations
  have sB := dLim_spec (hpiece_bound hU hD) k N (by omega)
  have sT := dLim_spec (hpiece_bound hU' hD') k N (by omega)
  have eB := hpiece_dsum hU N
  have eT := hpiece_dsum hU' N
  -- Cauchy on `rHS N`
  have hM := rHS_bd N hφ hbB
  have hc := rect_cauchy hHe (hUS N) (hDer N) (M := N + 1 + Bb) (by omega) (rHS N hφ) (fun _ h => h) hM
  have hcs := rint_side_alg _ _ _ _ hc
  -- bottom and top sides are the truncated integrals
  have cB := rHS_bottom hHe hφ hbB (hUS N) hf0 hU
  have cT := rHS_top hHe hφ hbB (hUS N) hg0 hU'
  -- the left side does not depend on `N`
  have cL : Eqv (intI (fun t => H (vp (rHS N hφ).x1 (rHS N hφ).y1 (rHS N hφ).y2 t) * cI)
      (vp_uci (hUS N) (Q.le_refl _) (Q.le_of_lt (rHS N hφ).hx) (N + 1 + Bb)) hM.y1 hM.y2)
      (vpiece H hφ hbB (hUS 0)) :=
    intI_congr _ _ _ _ _ _ fun _ => eqv_refl _
  -- the right side is small
  have v1 := rside_small hφ hbB hdec N k (by omega)
    (vp_uci (hUS N) (Q.le_of_lt (rHS N hφ).hx) (Q.le_refl _) (N + 1 + Bb)) hM.y1 hM.y2
  -- assemble: `T − B = V1 − V2` with `B = ∫_0^{N+1} f`, `T = ∫_0^{N+1} g`
  have hTB : Eqv (intI g (hU' (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) +
      -intI f (hU (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1)))
      (intI (fun t => H (vp (rHS N hφ).x2 (rHS N hφ).y1 (rHS N hφ).y2 t) * cI)
        (vp_uci (hUS N) (Q.le_of_lt (rHS N hφ).hx) (Q.le_refl _) (N + 1 + Bb)) hM.y1 hM.y2 +
       -vpiece H hφ hbB (hUS 0)) :=
    eqv_trans (add_respects (eqv_symm cT) (neg_respects (eqv_symm cB)))
      (eqv_trans hcs (add_respects (eqv_refl _) (neg_respects cL)))
  have hA := rot_alg (HInt f hU hD) (HInt g hU' hD') _ _ _ _ hTB
  have b1 : R.Le (norm (HInt f hU hD + -intI f (hU (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))))
      (R.ofQ (invSucc k + invSucc k)) :=
    R.le_of_eqv_of_le (norm_sub_comm _ _)
      (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm eB) (eqv_refl _))) sB)
  have b2 : R.Le (norm (intI g (hU' (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1)) + -HInt g hU' hD'))
      (R.ofQ (invSucc k + invSucc k)) :=
    R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm eT) (eqv_refl _))) sT
  refine R.le_of_eqv_of_le (norm_respects hA) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add b1 (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) v1) b2)))
    (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k))
        (.add (.mul (.const (mq (2 * (Ks * Bb)))) (.const (invSucc k))) (.const (invSucc k + invSucc k))))
      (e2 := .add (.const 0) (.const (ofInt ((4 + 2 * (Ks * Bb) : Nat) : Int) * invSucc k))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
        simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, Int.natCast_mul, Int.natCast_add]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
