/-
  TDLean.Constructive.CxRgtWeight -- **the weighted right side of Turing's rectangle is `O(2^{−n})`** (W625, Turing's
  bound TB5, part 12).

  On the far right edge `Re w = x₂` of a rectangle `r`, with `h(t) = Re(ξ'/ξ − G'/G)(x₂ + it)`:
  * `Ψ(t) = arg ζ(2(x₂ + it))`, the imaginary part of the principal logarithm at the clamped edge point, is a total
    function of `t` (`Cx.rgtPsi`; the strip and log domains at real points, `Cx.vpR_FD`, `Cx.vpR_zLD`), Lipschitz
    (`Cx.rgtPsi_uc`, from `Cx.lg_lip` and `Cx.zetaC_lip`) and bounded by `4/2^n` when `2x₂ ≥ n + 2` (`Cx.rgtPsi_bd`);
  * on every sub-rectangle `[x₁, x₂] × [s, t]`, `∫ₛᵗ h = Ψ(t) − Ψ(s)` (`Cx.rgt_int_sub`, from `Cx.rgt_xi_sub_g` and the
    agreement of the clamped integrands on `[s, t]`);
  * hence `Ψ' = h` at the rational points (`Cx.R.hasDerivIQ_of_int`) and **`|∫_{y₁}^{y₂} (t − b) h| ≤
    (|y₂ − b| + |y₁ − b| + |y₂ − y₁|) · 4/2^n`** (`Cx.rgt_weighted_bd`, `Cx.R.integral_lin_weight_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGamRight
import TDLean.Constructive.CxIntDeriv

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `|Im A − Im B| ≤ ‖A − B‖` (generic, so that the projection is matched cheaply). -/
theorem im_sub_le_norm (A B : Cx) : R.Le (R.abs (A.im + -B.im)) (norm (A + -B)) := abs_im_le (A + -B)

/-! ## Generic pieces -/

theorem mul_cI_alg (u : Cx) : Eqv (u * cI) ⟨-u.im, u.re⟩ :=
  ⟨RE.eqv [u.re, u.im] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1))))
    (e2 := .neg (.var 1)) fun v => by qr2,
   RE.eqv [u.re, u.im] (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0)))
    (e2 := .var 0) fun v => by qr2⟩

theorem im_mul_cI (u : Cx) : R.Eqv (u * cI).im u.re := (mul_cI_alg u).2

theorem im_add_neg (X Y : Cx) : R.Eqv (X + -Y).im (X.im + -Y.im) := R.eqv_refl _

/-- `∫ h = ∫ f₁ − ∫ f₂` when `h = f₁ − f₂` at the rational points of `[a, b]`. -/
theorem R.integral_sub_congr_on {f1 f2 h : R → R} {M : Nat} {ωa ωb ωh : Nat → Nat} (u1 : R.UCOn f1 M ωa)
    (u2 : R.UCOn f2 M ωb) (uh : R.UCOn h M ωh) {a b : Q} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (e : ∀ q, Q.Le a q → Q.Le q b → R.Eqv (f1 (R.ofQ q) + -f2 (R.ofQ q)) (h (R.ofQ q))) :
    R.Eqv (R.integral uh ha hb) (R.integral u1 ha hb + -R.integral u2 ha hb) :=
  R.integral_unique (R.integral_spec uh ha hb)
    (R.IsIntegralOn_congr_on (f := fun x => f1 x + -f2 x) (g := h) hab e (R.IsIntegralOn_add (R.integral_spec u1 ha hb) (R.IsIntegralOn_neg (R.integral_spec u2 ha hb))))

theorem eqv_zero_of_abs_le {x : R} (h : R.Le (R.abs x) (R.ofQ 0)) : R.Eqv x (R.ofQ 0) := by
  have h1 : R.Le (-x) (R.ofQ 0) := R.le_trans (R.neg_le_abs x) h
  refine R.le_antisymm (R.le_trans (R.le_abs_self' _) h) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)) (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [x]
      (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qringc))))

/-- An integral over a degenerate interval vanishes. -/
theorem R.integral_degen {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω) {C : R} (hC : R.Le (R.ofQ 0) C)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (R.abs (f y)) C) {s : Q} (hs : Q.Le (Q.abs s) (mq M)) :
    R.Eqv (R.integral hf hs hs) (R.ofQ 0) :=
  eqv_zero_of_abs_le (R.le_trans (R.integral_abs_le_R hf hC hB hs hs) (R.le_trans
    (R.mul_le_mul_left' hC (R.ofQ_le (abs_sub_self_le (Q.le_refl 0)))) (R.le_of_eqv (RE.eqv [C]
      (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qringc))))

/-- **Interval integrals on `s < t` suffice** for `R.hasDerivIQ_of_int`, given a global bound of `h`
  and `Ψ` respecting equality. -/
theorem R.hasDerivIQ_of_int_lt {h Ψ : R → R} {M : Nat} {ω : Nat → Nat} (hh : R.UCOn h M ω) {y1 y2 : Q}
    (h1 : Q.Le (Q.abs y1) (mq M)) (h2 : Q.Le (Q.abs y2) (mq M)) {C : R} (hC : R.Le (R.ofQ 0) C)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (R.abs (h y)) C)
    (hhe : ∀ x y, R.Eqv x y → R.Eqv (h x) (h y)) (hΨe : ∀ x y, R.Eqv x y → R.Eqv (Ψ x) (Ψ y))
    (hI : ∀ (s t : Q) (hs : Q.Le (Q.abs s) (mq M)) (ht : Q.Le (Q.abs t) (mq M)), Q.Le y1 s → Q.Lt s t → Q.Le t y2 →
      R.Eqv (R.integral hh hs ht) (Ψ (R.ofQ t) + -Ψ (R.ofQ s))) :
    R.HasDerivIQ Ψ h y1 y2 ω := by
  refine R.hasDerivIQ_of_int hh h1 h2 fun s t hs ht h1s hst ht2 => ?_
  by_cases hlt : Q.Lt s t
  · exact hI s t hs ht h1s hlt ht2
  · have e : Q.Eqv t s := Q.le_antisymm' (Q.le_of_not_lt' hlt) hst
    refine R.eqv_trans (R.integral_congr hh hhe hs ht hs e) (R.eqv_trans (R.integral_degen hh hC hB hs) ?_)
    exact R.eqv_symm (R.eqv_trans (R.add_respects (hΨe _ _ (R.ofQ_eqv e)) (R.eqv_refl _))
      (RE.eqv [Ψ (R.ofQ s)] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc))

theorem vp_uci0 {r : Rct} {F : Cx → Cx} {ω : Nat → Nat} (hF : UCS r.In F ω) {x : Q}
    (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2) (M : Nat) : UCI (fun t => F (vp x r.y1 r.y2 t)) M ω :=
  fun k t t' _ _ h => hF k _ _ (vp_in r h1 h2 t) (vp_in r h1 h2 t') (R.le_trans (norm_vp_sub _ _ _ t t') h)

/-- The sub-rectangle `[x₁, x₂] × [s, t]`. -/
abbrev subR (r : Rct) (s t : Q) (hst : Q.Lt s t) : Rct := ⟨r.x1, r.x2, s, t, r.hx, hst⟩

theorem subR_in {r : Rct} {s t : Q} {hst : Q.Lt s t} (hs : Q.Le r.y1 s) (ht : Q.Le t r.y2) {w : Cx}
    (hw : (subR r s t hst).In w) : r.In w :=
  ⟨hw.1, ⟨R.le_trans (R.ofQ_le hs) hw.2.1, R.le_trans hw.2.2 (R.ofQ_le ht)⟩⟩

/-! ## The edge point at real heights -/

section
variable {r : Rct} {M : Nat} (hM : r.Bd M) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2)
  (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))

include hM h14 hk in
/-- The right edge point at any real height is in the strip domain. -/
theorem vpR_FD (t : R) : FD (2 * 1 + 1) (M + M) k (vp r.x2 r.y1 r.y2 t) := by
  refine ⟨pt_re_ge (vp_re_eqv r.x2 r.y1 r.y2 t) h14, ?_,
    pt_re_le_norm (ptq_half_re (vp_re_eqv r.x2 r.y1 r.y2 t)) hk⟩
  have := in_ballR hM (vp_in r (Q.le_of_lt r.hx) (Q.le_refl r.x2) t)
  rwa [Nat.two_mul] at this

theorem vpR_ZH (t : R) (hσ : Q.Le (mq sig0) (r.x2 + r.x2)) :
    ZHalf 0 (vp r.x2 r.y1 r.y2 t + vp r.x2 r.y1 r.y2 t) :=
  R.le_trans (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc sig0 zμ; decide)))
    (R.le_trans (R.ofQ_le hσ) (R.le_of_eqv (R.eqv_symm R.ofQ_add)))

include hM h14 hk hσ in
/-- `ζ(2w)` at the edge point is in the log domain. -/
theorem vpR_zLD (t : R) :
    LD 1 2 (zetaC (2 * 1 + 1) ((M + M) + (M + M)) (vp r.x2 r.y1 r.y2 t + vp r.x2 r.y1 r.y2 t)
      (FD_cdom (vpR_FD hM h14 hk t)).1.1 (FD_cdom (vpR_FD hM h14 hk t)).1.2 ⟨k, (FD_cdom (vpR_FD hM h14 hk t)).2⟩) :=
  near_one_LD (zetaC_near (FD_cdom (vpR_FD hM h14 hk t)) (vpR_ZH t hσ)
    (R.le_trans (R.ofQ_le hσ) (R.le_of_eqv (R.eqv_symm R.ofQ_add))))

/-- **`Ψ(t) = arg ζ(2(x₂ + it))`** at the clamped edge point. -/
abbrev rgtPsi (t : R) : R := (lgD 1 2 _ (vpR_zLD hM h14 hk hσ t)).im

theorem rgtPsi_resp {t t' : R} (e : R.Eqv t t') : R.Eqv (rgtPsi hM h14 hk hσ t) (rgtPsi hM h14 hk hσ t') :=
  (lg_resp _ _ (zetaC_resp (FD_cdom (vpR_FD hM h14 hk t)) (FD_cdom (vpR_FD hM h14 hk t'))
    (add_respects (vp_resp _ _ _ e) (vp_resp _ _ _ e)))).2

/-- **`|Ψ| ≤ 4/2^n`** when `2x₂ ≥ n + 2`, `n ≥ 2`. -/
theorem rgtPsi_bd {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2)) (t : R) :
    R.Le (R.abs (rgtPsi hM h14 hk hσ t)) (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) := by
  have hre : R.Le (R.ofQ (mq (2 + n))) (vp r.x2 r.y1 r.y2 t + vp r.x2 r.y1 r.y2 t).re :=
    R.le_trans (R.ofQ_le hσn) (R.le_of_eqv (R.eqv_symm R.ofQ_add))
  have hre2 : R.Le (R.ofQ (mq 2)) (vp r.x2 r.y1 r.y2 t + vp r.x2 r.y1 r.y2 t).re :=
    R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega)) hre
  have hN := R.le_trans (zetaC_near_exp (FD_cdom (vpR_FD hM h14 hk t)) (vpR_ZH t hσ) hre2) (zNc_le_pow hre)
  exact arg_near_one (vpR_zLD hM h14 hk hσ t) hN (R.ofQ_le (two_pow_inv_half hn))

/-- The Lipschitz modulus of `Ψ`. -/
abbrev psiW (M k : Nat) (K : Nat) : Nat := (lgK 1 2 * zLip (2 * 1 + 1) ((M + M) + (M + M)) k * 2) * (K + 1) + 31

/-- **`Ψ` is uniformly continuous** (Lipschitz at small scales). -/
theorem rgtPsi_uc (N : Nat) : R.UCOn (rgtPsi hM h14 hk hσ) N (psiW M k) := by
  intro K t s _ _ hts
  have hd : R.Le (norm (vp r.x2 r.y1 r.y2 t + -vp r.x2 r.y1 r.y2 s)) (R.abs (t + -s)) := norm_vp_sub _ _ _ _ _
  have hd31 : R.Le (norm (vp r.x2 r.y1 r.y2 t + -vp r.x2 r.y1 r.y2 s)) (R.ofQ (invSucc 31)) :=
    R.le_trans hd (R.le_trans hts (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  have hh : R.Le (norm ((vp r.x2 r.y1 r.y2 t + vp r.x2 r.y1 r.y2 t) + -(vp r.x2 r.y1 r.y2 s + vp r.x2 r.y1 r.y2 s)))
      (norm (vp r.x2 r.y1 r.y2 t + -vp r.x2 r.y1 r.y2 s) + norm (vp r.x2 r.y1 r.y2 t + -vp r.x2 r.y1 r.y2 s)) :=
    R.le_of_eqv_of_le (norm_respects (twosub_alg _ _)) (norm_add_le _ _)
  have hh15 := R.le_trans hh (R.le_trans (R.add_le_add hd31 hd31) (R.le_of_eqv (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (invSucc_double 15)))))
  have Cs := FD_cdom (vpR_FD hM h14 hk s)
  have Ct := FD_cdom (vpR_FD hM h14 hk t)
  have Csh := CDom_respects (twice_alg (vp r.x2 r.y1 r.y2 s) (vp r.x2 r.y1 r.y2 t)) Ct
  have hz := zetaC_lip Cs Csh hh15
  have hzt : Eqv (zetaC (2 * 1 + 1) ((M + M) + (M + M)) _ Ct.1.1 Ct.1.2 ⟨k, Ct.2⟩)
      (zetaC (2 * 1 + 1) ((M + M) + (M + M)) _ Csh.1.1 Csh.1.2 ⟨k, Csh.2⟩) :=
    zetaC_resp Ct Csh (twice_alg _ _)
  have hB : R.Le (norm (lgD 1 2 _ (vpR_zLD hM h14 hk hσ t) + -lgD 1 2 _ (vpR_zLD hM h14 hk hσ s))) (R.ofQ (invSucc K)) := by
    refine R.le_trans (lg_lip (vpR_zLD hM h14 hk hσ s) (vpR_zLD hM h14 hk hσ t)) (R.le_trans
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv_of_le (norm_respects (add_respects hzt (eqv_refl _))) hz)) ?_)
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_of_eqv_of_le (norm_respects (twosub_alg _ _)) (norm_add_le _ _)))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (vp r.x2 r.y1 r.y2 t + -vp r.x2 r.y1 r.y2 s)]
      (e1 := .mul (.const (mq (lgK 1 2))) (.mul (.const (mq (zLip (2 * 1 + 1) ((M + M) + (M + M)) k))) (.add (.var 0) (.var 0))))
      (e2 := .mul (.const (mq (lgK 1 2 * zLip (2 * 1 + 1) ((M + M) + (M + M)) k * 2))) (.var 0)) fun v => by
        generalize lgK 1 2 = A; generalize zLip (2 * 1 + 1) ((M + M) + (M + M)) k = B; qringc)) ?_
    exact small_mul (R.le_trans hd (R.le_trans hts (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))))
  exact R.le_trans (im_sub_le_norm (lgD 1 2 _ (vpR_zLD hM h14 hk hσ t)) (lgD 1 2 _ (vpR_zLD hM h14 hk hσ s))) hB

end

/-! ## The weighted right side -/

/-- **`h(t) = Re(ξ'/ξ − G'/G)(x₂ + it)`** (kernel index `E + 1`). -/
abbrev rgtH {j S : Nat} {rC : Rct} (hC : ∀ w, rC.In w → GD j S w) (r : Rct) (E : Nat) (t : R) : R :=
  (wF Xi Xid (E + 1) (vp r.x2 r.y1 r.y2 t) + -wF (GmT hC) (GmTD hC) (E + 1) (vp r.x2 r.y1 r.y2 t)).re

section
variable {j S kj : Nat} {rC r : Rct} (hC : ∀ w, rC.In w → GD j S w) {m : Nat}
  (hsub : ∀ z, r.In z → ∀ w, DB z m w → rC.In w) (hFDj : ∀ w, r.In w → FD j S kj w)
  {M : Nat} (hM : r.Bd M) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
  (hσ : Q.Le (mq sig0) (r.x2 + r.x2)) (E : Nat)

include hsub in
theorem rgtH_uc : R.UCOn (rgtH hC r E) M
    (fun k => ((xiHolo hM).ucs (E + 1)).1 (2 * k + 1) + ((gfHolo hC hsub).ucs (E + 1)).1 (2 * k + 1)) :=
  reUCI (uci_sub (vp_uci0 ((xiHolo hM).ucs (E + 1)).2 (Q.le_of_lt r.hx) (Q.le_refl _) M)
    (vp_uci0 ((gfHolo hC hsub).ucs (E + 1)).2 (Q.le_of_lt r.hx) (Q.le_refl _) M))

/-- The bound of `h`. -/
abbrev rgtHB (hsub : ∀ z, r.In z → ∀ w, DB z m w → rC.In w) : Nat :=
  (xiHolo hM).B' * (2 * (xiHolo hM).B * ((E + 1) * (E + 1))) +
    (gfHolo hC hsub).B' * (2 * (gfHolo hC hsub).B * ((E + 1) * (E + 1)))

theorem re_sub_abs_le (A B : Cx) : R.Le (R.abs (A + -B).re) (norm A + norm B) :=
  R.le_trans (R.abs_add_le _ _) (R.add_le_add (abs_re_le A) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (abs_re_le B)))

theorem rgtH_bd (t : R) : R.Le (R.abs (rgtH hC r E t)) (R.ofQ (mq (rgtHB hC hM E hsub))) :=
  R.le_trans (re_sub_abs_le _ _) (R.le_trans (R.add_le_add
    (wF_bd_r (xiHolo hM) (E + 1) (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t))
    (wF_bd_r (gfHolo hC hsub) (E + 1) (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t))) (R.le_of_eqv (mq_addR _ _)))

theorem rgtH_resp {t t' : R} (e : R.Eqv t t') : R.Eqv (rgtH hC r E t) (rgtH hC r E t') :=
  (add_respects (mul_respects (Xid_respects (vp_resp _ _ _ e)) (kern_respects 0 0 _ (Xi_respects (vp_resp _ _ _ e))))
    (neg_respects (mul_respects (GmTD_resp hC (vp_resp _ _ _ e)) (kern_respects 0 0 _ (GmT_resp hC (vp_resp _ _ _ e)))))).1


include hsub hFDj in
/-- **On every sub-rectangle, `∫ₛᵗ h = Ψ(t) − Ψ(s)`.** -/
theorem rgt_int_sub (hM1 : 1 ≤ M) {c : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E)
    (hlowX : ∀ w, r.In w → R.Le (R.ofQ (invSucc c)) (norm (Xi w)))
    (hlowG : ∀ w, r.In w → R.Le (R.ofQ (invSucc c)) (norm (GmT hC w)))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZ : Q.Le (mq Z0) r.x2)
    {s t : Q} (hs : Q.Le (Q.abs s) (mq M)) (ht : Q.Le (Q.abs t) (mq M)) (h1 : Q.Le r.y1 s) (hst : Q.Lt s t)
    (h2 : Q.Le t r.y2) :
    R.Eqv (R.integral (rgtH_uc hC hsub hM E) hs ht) (rgtPsi hM h14 hk hσ (R.ofQ t) + -rgtPsi hM h14 hk hσ (R.ofQ s)) := by
  have hx1 := Q.le_of_lt r.hx
  have hM' : (subR r s t hst).Bd M := ⟨hM.x1, hM.x2, hs, ht⟩
  have hsub' : ∀ z, (subR r s t hst).In z → ∀ w, DB z m w → rC.In w := fun z hz => hsub z (subR_in h1 h2 hz)
  have hFDj' : ∀ w, (subR r s t hst).In w → FD j S kj w := fun w hw => hFDj w (subR_in h1 h2 hw)
  have key := (rgt_xi_sub_g hC hsub' hFDj' hM' hM1 hE
    (fun τ => hlowX _ (subR_in h1 h2 (vp_in (subR r s t hst) hx1 (Q.le_refl _) τ)))
    (fun τ => hlowG _ (subR_in h1 h2 (vp_in (subR r s t hst) hx1 (Q.le_refl _) τ))) h14 hk he hZ hσ).2
  have uX := vp_uci ((xiHolo hM').ucs (E + 1)).2 (r := subR r s t hst) hx1 (Q.le_refl _) M
  have uG := vp_uci ((gfHolo hC hsub').ucs (E + 1)).2 (r := subR r s t hst) hx1 (Q.le_refl _) M
  have vq : ∀ q, Q.Le s q → Q.Le q t → Eqv (vp r.x2 s t (R.ofQ q)) (vp r.x2 r.y1 r.y2 (R.ofQ q)) := fun q hq1 hq2 =>
    ⟨R.eqv_refl _, R.eqv_trans (clamp_self hq1 hq2) (R.eqv_symm (clamp_self (Q.le_trans h1 hq1) (Q.le_trans hq2 h2)))⟩
  have eI := R.integral_sub_congr_on (imUCI uX) (imUCI uG) (rgtH_uc hC hsub hM E) (Q.le_of_lt hst) hs ht
    fun q hq1 hq2 => R.add_respects
      (R.eqv_trans (im_mul_cI _) (mul_respects (Xid_respects (vq q hq1 hq2))
        (kern_respects 0 0 _ (Xi_respects (vq q hq1 hq2)))).1)
      (R.neg_respects (R.eqv_trans (im_mul_cI _) (mul_respects (GmTD_resp hC (vq q hq1 hq2))
        (kern_respects 0 0 _ (GmT_resp hC (vq q hq1 hq2)))).1))
  have Ct := FD_cdom (vp_FD hM' hM'.x2 h14 hk (Q.le_of_lt hst) (Q.le_refl t))
  have Cs := FD_cdom (vp_FD hM' hM'.x2 h14 hk (Q.le_refl s) (Q.le_of_lt hst))
  have eΨt : R.Eqv (rgtPsi hM h14 hk hσ (R.ofQ t)) (zlogR hM' h14 hk hσ t (Q.le_of_lt hst) (Q.le_refl _)).im :=
    (lg_resp _ _ (zetaC_resp (FD_cdom (vpR_FD hM h14 hk (R.ofQ t))) Ct
      (add_respects (eqv_symm (vq t (Q.le_of_lt hst) (Q.le_refl t))) (eqv_symm (vq t (Q.le_of_lt hst) (Q.le_refl t)))))).2
  have eΨs : R.Eqv (rgtPsi hM h14 hk hσ (R.ofQ s)) (zlogR hM' h14 hk hσ s (Q.le_refl _) (Q.le_of_lt hst)).im :=
    (lg_resp _ _ (zetaC_resp (FD_cdom (vpR_FD hM h14 hk (R.ofQ s))) Cs
      (add_respects (eqv_symm (vq s (Q.le_refl s) (Q.le_of_lt hst))) (eqv_symm (vq s (Q.le_refl s) (Q.le_of_lt hst)))))).2
  refine R.eqv_trans eI (R.eqv_trans (R.eqv_trans (R.add_respects (R.eqv_symm (intI_im uX hs ht))
    (R.neg_respects (R.eqv_symm (intI_im uG hs ht)))) (R.eqv_trans (R.eqv_symm (im_add_neg _ _)) key)) ?_)
  exact R.eqv_trans (im_add_neg _ _) (R.add_respects (R.eqv_symm eΨt) (R.neg_respects (R.eqv_symm eΨs)))


include hsub hFDj h14 hk hσ in
/-- **The weighted right side is `O(2^{−n})`**: `|∫_{y₁}^{y₂} (t − b) Re(ξ'/ξ − G'/G)(x₂ + it) dt| ≤
  (|y₂ − b| + |y₁ − b| + |y₂ − y₁|) · 4/2^n` when `2x₂ ≥ n + 2`, `n ≥ 2`. -/
theorem rgt_weighted_bd (hM1 : 1 ≤ M) {c : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E)
    (hlowX : ∀ w, r.In w → R.Le (R.ofQ (invSucc c)) (norm (Xi w)))
    (hlowG : ∀ w, r.In w → R.Le (R.ofQ (invSucc c)) (norm (GmT hC w)))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZ : Q.Le (mq Z0) r.x2)
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2)) {b : Q} {Bb : Nat} (hb0 : Q.Le (Q.abs b) (mq Bb))
    {ωW : Nat → Nat} (hW : R.UCOn (fun x => (x + -R.ofQ b) * rgtH hC r E x) M ωW) :
    R.Le (R.abs (R.integral hW hM.y1 hM.y2))
      ((R.abs (R.ofQ r.y2 + -R.ofQ b) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) +
        R.abs (R.ofQ r.y1 + -R.ofQ b) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
        (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) := by
  have hD := R.hasDerivIQ_of_int_lt (rgtH_uc hC hsub hM E) hM.y1 hM.y2 (R.ofQ_le (ofInt_nonneg _))
    (fun y _ => rgtH_bd hC hsub hM E y) (fun _ _ e => rgtH_resp hC E e) (fun _ _ e => rgtPsi_resp hM h14 hk hσ e)
    (fun s t hs ht h1 hst h2 => rgt_int_sub hC hsub hFDj hM h14 hk hσ E hM1 hE hlowX hlowG he hZ hs ht h1 hst h2)
  exact R.integral_lin_weight_bd (rgtPsi_uc hM h14 hk hσ M) hW (Q.le_of_lt r.hy) hM.y1 hM.y2 hD
    (fun _ _ e => rgtPsi_resp hM h14 hk hσ e)
    (fun t h1 h2 => lin_bdQ hb0 (R.abs_ofQ_le (abs_between h1 h2 hM.y1 hM.y2)))
    (fun t _ _ => rgtH_bd hC hsub hM E (R.ofQ t))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))))
    (rgtPsi_bd hM h14 hk hσ hn hσn)

end

end Cx

end TDLean.Constructive
