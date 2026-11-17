/-
  TDLean.Constructive.CxRectExact -- **exact integrands on rectangles and `∮ z^{−j} = 0` for `j ≥ 2`**
  (Move 7, stage 2, the bridge, part 1; W819).

  * **`Cx.rint_exact`**: if `Φ = F′` on the four sides of `r` — `F` has the derivative `G` on a set `D` that contains
    the four full side lines (`HasDerivOnD`), and `Φ = G` on `D ∩ r` — then `∮_{∂r} Φ = 0`. Each side is
    `F(end) − F(start)` by the fundamental theorem of calculus (`Cx.intI_ftc`) along the line, and the four
    differences cancel. `Φ` only has to be uniformly continuous on `r` (it may be a clamped kernel inside).
  * The kernel `K = kern 0 0 (E₀+1)` (`= 1/z` where `|Re z|` or `|Im z|` is `≥ 1/(E₀+1)`) has the derivative `−K²` on
    the far part of a box (`Cx.kern_hasDeriv`: `K₁ − K₀ + K₀²h = K₀²K₁h² + (K₁a − K₀b)(1 − hK₀)` with
    `a = 1 − zK₀`, `b = 1 − (z+h)K₁`).
  * **`Cx.rint_K2`, `Cx.rint_K3`, `Cx.rint_K4`**: `∮_{∂r} K^j = 0` for `j = 2, 3, 4`, for any rectangle containing `0`
    with a rational margin (antiderivatives `−K`, `K²`, `K³`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTestDecay

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Derivatives along lines -/

theorem rxabs_le_two {x h : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hh : R.Le (R.abs h) (R.ofQ (mq M))) :
    R.Le (R.abs (x + h)) (R.ofQ (mq (M + M))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hh) (R.le_trans (R.le_of_eqv R.ofQ_add)
    (R.ofQ_le (Q.le_of_eqv (mq_addQ M M)))))

theorem rxabs_le_dbl {x : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M))) : R.Le (R.abs x) (R.ofQ (mq (M + M))) :=
  R.le_trans hx (R.ofQ_le (mqw_mono (Nat.le_add_right _ _)))

section Exact
variable {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F G : Cx → Cx}
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {ω : Nat → Nat}
  (hD : HasDerivOnD D (fun z _ => F z) (fun z _ => G z) ω)

theorem rxhline_alg (x h : R) (y : Q) : Eqv ((⟨x, R.ofQ y⟩ : Cx) + ofR h) ⟨x + h, R.ofQ y⟩ :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const y) (.const 0)) (e2 := .const y) fun v => by qrc⟩

include hDe hFe hD in
/-- Along a horizontal line: `t ↦ F(t + iy)` has the derivative `G(t + iy)`. -/
theorem rxline_h_der {M : Nat} {y : Q} (hl : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq (M + M))) → D ⟨t, R.ofQ y⟩) :
    HasDerivRM (fun t => F ⟨t, R.ofQ y⟩) (fun t => G ⟨t, R.ofQ y⟩) M ω := by
  intro k x h hx hh hs
  have e := rxhline_alg x h y
  have hz := hl x (rxabs_le_dbl hx)
  have hzh := hDe (eqv_symm e) (hl (x + h) (rxabs_le_two hx hh))
  have hn : R.Le (norm (ofR h)) (R.abs h) := R.le_of_eqv (norm_ofR h)
  have d := hD k _ (ofR h) hz hzh (R.le_trans hn hs)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe (eqv_symm e)) (eqv_refl _)) (eqv_refl _)))
    (R.le_trans d (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hn))

theorem rxvline_alg (x : Q) (t h : R) : Eqv ((⟨R.ofQ x, t⟩ : Cx) + ofR h * cI) ⟨R.ofQ x, t + h⟩ :=
  ⟨RE.eqv [h] (e1 := .add (.const x) (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))
      (e2 := .const x) fun v => by qrc,
   RE.eqv [t, h] (e1 := .add (.var 0) (.add (.mul (.var 1) (.const 1)) (.mul (.const 0) (.const 0))))
      (e2 := .add (.var 0) (.var 1)) fun v => by qrc⟩

theorem rxvder_alg (A g h : Cx) : Eqv (A + -(g * (h * cI))) (A + -((g * cI) * h)) :=
  add_respects (eqv_refl _) (neg_respects (CE.eqv [g, h] (e1 := .mul (.var 0) (.mul (.var 1) .ci))
    (e2 := .mul (.mul (.var 0) .ci) (.var 1)) (fun v => by cering) (fun v => by cering)))

include hDe hFe hD in
/-- Along a vertical line: `t ↦ F(x + it)` has the derivative `G(x + it)·i`. -/
theorem rxline_v_der {M : Nat} {x : Q} (hl : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq (M + M))) → D ⟨R.ofQ x, t⟩) :
    HasDerivRM (fun t => F ⟨R.ofQ x, t⟩) (fun t => G ⟨R.ofQ x, t⟩ * cI) M ω := by
  intro k t h ht hh hs
  have e := rxvline_alg x t h
  have hz := hl t (rxabs_le_dbl ht)
  have hzh := hDe (eqv_symm e) (hl (t + h) (rxabs_le_two ht hh))
  have hn : R.Le (norm (ofR h * cI)) (R.abs h) := R.le_trans (norm_mul_cI _) (R.le_of_eqv (norm_ofR h))
  have d := hD k _ (ofR h * cI) hz hzh (R.le_trans hn hs)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (add_respects (hFe (eqv_symm e)) (eqv_refl _))
    (eqv_refl _)) (eqv_symm (rxvder_alg _ _ _)))) (R.le_trans d (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hn))

end Exact

theorem rxnorm_h_sub (a b : R) (y : Q) : R.Le (norm ((⟨a, R.ofQ y⟩ : Cx) + -⟨b, R.ofQ y⟩)) (R.abs (a + -b)) := by
  change R.Le (R.abs (a + -b) + R.abs (R.ofQ y + -R.ofQ y)) _
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv (abs_self_sub y)))
    (R.le_of_eqv (RE.eqv [R.abs (a + -b)] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrc))

theorem rxnorm_v_sub (a b : R) (x : Q) : R.Le (norm ((⟨R.ofQ x, a⟩ : Cx) + -⟨R.ofQ x, b⟩)) (R.abs (a + -b)) := by
  change R.Le (R.abs (R.ofQ x + -R.ofQ x) + R.abs (a + -b)) _
  exact R.le_trans (R.add_le_add (R.le_of_eqv (abs_self_sub x)) (R.le_refl _))
    (R.le_of_eqv (RE.eqv [R.abs (a + -b)] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qrc))

/-- The four corner values cancel. -/
theorem rxcorner_alg (Fa Fb Fc Fd : Cx) :
    Eqv ((Fb + -Fa) + (Fc + -Fb) + -(Fc + -Fd) + -(Fd + -Fa)) (ofR (R.ofQ 0)) :=
  CE.eqv [Fa, Fb, Fc, Fd] (e1 := .add (.add (.add (.add (.var 1) (.neg (.var 0))) (.add (.var 2) (.neg (.var 1))))
      (.neg (.add (.var 2) (.neg (.var 3))))) (.neg (.add (.var 3) (.neg (.var 0)))))
    (e2 := .const 0) (fun v => by cering) (fun v => by cering)

/-- **`∮_{∂r} F′ = 0`**: an exact integrand on the boundary integrates to zero. -/
theorem rint_exact {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F G : Cx → Cx}
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {ω ωG : Nat → Nat}
    (hD : HasDerivOnD D (fun z _ => F z) (fun z _ => G z) ω) (hGU : UCS D G ωG)
    {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {Φ : Cx → Cx} {ωΦ : Nat → Nat} (hΦ : UCS r.In Φ ωΦ)
    (hΦe : ∀ {a b : Cx}, Eqv a b → Eqv (Φ a) (Φ b))
    (hl : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq (M + M))) →
      D ⟨t, R.ofQ r.y1⟩ ∧ D ⟨t, R.ofQ r.y2⟩ ∧ D ⟨R.ofQ r.x1, t⟩ ∧ D ⟨R.ofQ r.x2, t⟩)
    (agree : ∀ z, D z → r.In z → Eqv (Φ z) (G z)) :
    Eqv (rint Φ r hΦ hM) (ofR (R.ofQ 0)) := by
  have hx := Q.le_of_lt r.hx
  have hy := Q.le_of_lt r.hy
  -- uniform continuity along the lines
  have uh : ∀ {y : Q}, (∀ t : R, R.Le (R.abs t) (R.ofQ (mq (M + M))) → D ⟨t, R.ofQ y⟩) →
      UCI (fun t => G ⟨t, R.ofQ y⟩) M ωG := fun hl' k a b ha hb hab =>
    hGU k _ _ (hl' a (rxabs_le_dbl ha)) (hl' b (rxabs_le_dbl hb)) (R.le_trans (rxnorm_h_sub a b _) hab)
  have uv : ∀ {x : Q}, (∀ t : R, R.Le (R.abs t) (R.ofQ (mq (M + M))) → D ⟨R.ofQ x, t⟩) →
      UCI (fun t => G ⟨R.ofQ x, t⟩ * cI) M ωG := fun hl' k a b ha hb hab =>
    R.le_trans (R.le_of_eqv_of_le (norm_respects (mulcI_alg _ _)) (norm_mul_cI _))
      (hGU k _ _ (hl' a (rxabs_le_dbl ha)) (hl' b (rxabs_le_dbl hb)) (R.le_trans (rxnorm_v_sub a b _) hab))
  have l1 : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq (M + M))) → D ⟨t, R.ofQ r.y1⟩ := fun t h => (hl t h).1
  have l2 : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq (M + M))) → D ⟨t, R.ofQ r.y2⟩ := fun t h => (hl t h).2.1
  have l3 : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq (M + M))) → D ⟨R.ofQ r.x1, t⟩ := fun t h => (hl t h).2.2.1
  have l4 : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq (M + M))) → D ⟨R.ofQ r.x2, t⟩ := fun t h => (hl t h).2.2.2
  have fh : ∀ y : Q, ∀ a b : R, R.Eqv a b → Eqv (F ⟨a, R.ofQ y⟩) (F ⟨b, R.ofQ y⟩) := fun y a b e => hFe ⟨e, R.eqv_refl _⟩
  have fv : ∀ x : Q, ∀ a b : R, R.Eqv a b → Eqv (F ⟨R.ofQ x, a⟩) (F ⟨R.ofQ x, b⟩) := fun x a b e => hFe ⟨R.eqv_refl _, e⟩
  -- the sides
  have sB := intI_ftc (uh l1) (rxline_h_der hDe hFe hD l1) (fh r.y1) hM1 hM.x1 hM.x2
  have sT := intI_ftc (uh l2) (rxline_h_der hDe hFe hD l2) (fh r.y2) hM1 hM.x1 hM.x2
  have sL := intI_ftc (uv l3) (rxline_v_der hDe hFe hD l3) (fv r.x1) hM1 hM.y1 hM.y2
  have sR := intI_ftc (uv l4) (rxline_v_der hDe hFe hD l4) (fv r.x2) hM1 hM.y1 hM.y2
  have cH : ∀ {y : Q} (h1 : Q.Le r.y1 y) (h2 : Q.Le y r.y2)
      (hl' : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq (M + M))) → D ⟨t, R.ofQ y⟩),
      Eqv (intI (fun t => Φ (hp y r.x1 r.x2 t)) (hp_uci hΦ h1 h2 M) hM.x1 hM.x2)
        (intI (fun t => G ⟨t, R.ofQ y⟩) (uh hl') hM.x1 hM.x2) := fun {y} h1 h2 hl' =>
    intI_congr_on _ _ hM.x1 hM.x2 hM.x1 hM.x2 hx fun q q1 q2 => by
      have e : Eqv (hp y r.x1 r.x2 (R.ofQ q)) ⟨R.ofQ q, R.ofQ y⟩ := ⟨clamp_self q1 q2, R.eqv_refl _⟩
      have hq : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq (M + M))) :=
        rxabs_le_dbl (R.abs_ofQ_le (Q.abs_le_between hM.x1 hM.x2 q1 q2))
      exact eqv_trans (hΦe e) (agree _ (hl' _ hq) (r.In_respects e (hp_in r h1 h2 (R.ofQ q))))
  have cV : ∀ {x : Q} (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2)
      (hl' : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq (M + M))) → D ⟨R.ofQ x, t⟩),
      Eqv (intI (fun t => Φ (vp x r.y1 r.y2 t) * cI) (vp_uci hΦ h1 h2 M) hM.y1 hM.y2)
        (intI (fun t => G ⟨R.ofQ x, t⟩ * cI) (uv hl') hM.y1 hM.y2) := fun {x} h1 h2 hl' =>
    intI_congr_on _ _ hM.y1 hM.y2 hM.y1 hM.y2 hy fun q q1 q2 => by
      have e : Eqv (vp x r.y1 r.y2 (R.ofQ q)) ⟨R.ofQ x, R.ofQ q⟩ := ⟨R.eqv_refl _, clamp_self q1 q2⟩
      have hq : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq (M + M))) :=
        rxabs_le_dbl (R.abs_ofQ_le (Q.abs_le_between hM.y1 hM.y2 q1 q2))
      exact mul_respects (eqv_trans (hΦe e) (agree _ (hl' _ hq) (r.In_respects e (vp_in r h1 h2 (R.ofQ q)))))
        (eqv_refl _)
  show Eqv (_ + _ + -_ + -_) _
  refine eqv_trans (add_respects (add_respects (add_respects (eqv_trans (cH (Q.le_refl _) hy l1) sB)
    (eqv_trans (cV hx (Q.le_refl _) l4) sR)) (neg_respects (eqv_trans (cH hy (Q.le_refl _) l2) sT)))
    (neg_respects (eqv_trans (cV (Q.le_refl _) hx l3) sL))) ?_
  exact rxcorner_alg _ _ _ _

/-! ## The kernel `1/z` and its powers -/

/-- The far part of a box: where the kernel is `1/z`. -/
abbrev rxFB (E0 B : Nat) (z : Cx) : Prop := Far 0 0 E0 z ∧ PBox 0 0 B z

theorem rxFB_respects {E0 B : Nat} {a b : Cx} (e : Eqv a b) (h : rxFB E0 B a) : rxFB E0 B b := by
  have er : R.Eqv (a.re + -R.ofQ 0) (b.re + -R.ofQ 0) := R.add_respects e.1 (R.eqv_refl _)
  have ei : R.Eqv (a.im + -R.ofQ 0) (b.im + -R.ofQ 0) := R.add_respects e.2 (R.eqv_refl _)
  refine ⟨?_, R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm er)) h.2.1, R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm ei)) h.2.2⟩
  rcases h.1 with h1 | h1
  · exact Or.inl (R.le_trans h1 (R.le_of_eqv (R.abs_respects er)))
  · exact Or.inr (R.le_trans h1 (R.le_of_eqv (R.abs_respects ei)))

abbrev rxKK (E0 : Nat) (z : Cx) : Cx := kern 0 0 (E0 + 1) z

/-- The kernel bound on the box. -/
abbrev rxBK (E0 B : Nat) : Nat := 2 * B * ((E0 + 1) * (E0 + 1))

theorem rxKK_mul {E0 B : Nat} {z : Cx} (h : rxFB E0 B z) : Eqv (z * rxKK E0 z) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_symm (wsub0 z)) (eqv_refl _)) (kern_mul (far_dsq (Nat.le_refl E0) h.1))

theorem rxkder_alg (zc h K0 K1 : Cx) :
    Eqv (K1 + -K0 + -(-(K0 * K0) * h))
      (K0 * K0 * K1 * (h * h) + (K1 * (ofR (R.ofQ 1) + -(zc * K0)) + -(K0 * (ofR (R.ofQ 1) + -((zc + h) * K1)))) *
        (ofR (R.ofQ 1) + -(h * K0))) :=
  CE.eqv [zc, h, K0, K1] (e1 := .add (.add (.var 3) (.neg (.var 2))) (.neg (.mul (.neg (.mul (.var 2) (.var 2))) (.var 1))))
    (e2 := .add (.mul (.mul (.mul (.var 2) (.var 2)) (.var 3)) (.mul (.var 1) (.var 1)))
      (.mul (.add (.mul (.var 3) (.add (.const 1) (.neg (.mul (.var 0) (.var 2)))))
        (.neg (.mul (.var 2) (.add (.const 1) (.neg (.mul (.add (.var 0) (.var 1)) (.var 3)))))))
        (.add (.const 1) (.neg (.mul (.var 1) (.var 2))))))
    (fun v => by cering) (fun v => by cering)

theorem rxkz_alg (X K0 K1 L : Cx) :
    Eqv (X + (K1 * (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) + -(K0 * (ofR (R.ofQ 1) + -ofR (R.ofQ 1)))) * L) X :=
  CE.eqv [X, K0, K1, L] (e1 := .add (.var 0) (.mul (.add (.mul (.var 2) (.add (.const 1) (.neg (.const 1))))
      (.neg (.mul (.var 1) (.add (.const 1) (.neg (.const 1)))))) (.var 3)))
    (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-- **`K′ = −K²`** on the far part of the box. -/
theorem kern_hasDeriv (E0 B : Nat) :
    HasDerivOnD (rxFB E0 B) (fun z _ => rxKK E0 z) (fun z _ => -(rxKK E0 z * rxKK E0 z))
      (fun k => rxBK E0 B * rxBK E0 B * rxBK E0 B * (k + 1)) := by
  intro k z h hz hzh hh
  show R.Le (norm (rxKK E0 (z + h) + -rxKK E0 z + -(-(rxKK E0 z * rxKK E0 z) * h))) (R.ofQ (invSucc k) * norm h)
  have b0 : R.Le (norm (rxKK E0 z)) (R.ofQ (mq (rxBK E0 B))) := kern_bd_box hz.2
  have b1 : R.Le (norm (rxKK E0 (z + h))) (R.ofQ (mq (rxBK E0 B))) := kern_bd_box hzh.2
  have a0 := rxKK_mul hz
  have a1 := rxKK_mul hzh
  generalize rxKK E0 z = K0 at a0 b0 ⊢
  generalize rxKK E0 (z + h) = K1 at a1 b1 ⊢
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (rxkder_alg z h K0 K1) (eqv_trans (add_respects (eqv_refl _)
    (mul_respects (add_respects (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects a0)))
      (neg_respects (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects a1))))) (eqv_refl _)))
    (rxkz_alg _ _ _ _)))) ?_
  have hn := norm_nonneg h
  have hb3 : R.Le (norm (K0 * K0 * K1)) (R.ofQ (mq (rxBK E0 B * rxBK E0 B * rxBK E0 B))) := bd_mul (bd_mul b0 b0) b1
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hb3 (norm_mul_le h h) (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) ?_)
  have hs : R.Le (norm h * norm h) (R.ofQ (invSucc (rxBK E0 B * rxBK E0 B * rxBK E0 B * (k + 1))) * norm h) :=
    R.mul_le_mul_nonneg hh hn
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hs) ?_
  generalize norm h = η at hn ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [η] (e1 := .mul (.const (mq (rxBK E0 B * rxBK E0 B * rxBK E0 B)))
    (.mul (.const (invSucc (rxBK E0 B * rxBK E0 B * rxBK E0 B * (k + 1)))) (.var 0)))
    (e2 := .mul (.mul (.const (mq (rxBK E0 B * rxBK E0 B * rxBK E0 B))) (.const (invSucc (rxBK E0 B * rxBK E0 B * rxBK E0 B * (k + 1)))))
      (.var 0)) fun v => by qrc)) (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) hn)

/-! ## `∮ K^j = 0` -/

/-- A constant multiple keeps uniform continuity (with a bounded constant). -/
theorem ucs_cmulC {D : Cx → Prop} (c : Cx) {F : Cx → Cx} {ω : Nat → Nat} (hF : UCS D F ω) :
    UCS D (fun z => c * F z) (fun k => ω (cxM c * (k + 1))) := fun k z w hz hw hzw => by
  have h := hF (cxM c * (k + 1)) z w hz hw hzw
  refine R.le_of_eqv_of_le (norm_respects (CE.eqv [c, F z, F w] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)))
    (R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) h)
      (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le ?_))))
  exact ofInt_mul_invSucc_le (Nat.le_succ _)

/-- `(−2)·X = 0` gives `X = 0`. -/
theorem rx_cancel2 {X : Cx} (h : Eqv (ofR (R.ofQ (-mq 2)) * X) (ofR (R.ofQ 0))) : Eqv X (ofR (R.ofQ 0)) :=
  eqv_trans (CE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (-invSucc 1)) (.mul (.const (-mq 2)) (.var 0)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (eqv_refl _) h) (mul_zero_eqv _))

/-- `(−3)·X = 0` gives `X = 0`. -/
theorem rx_cancel3 {X : Cx} (h : Eqv (ofR (R.ofQ (-mq 3)) * X) (ofR (R.ofQ 0))) : Eqv X (ofR (R.ofQ 0)) :=
  eqv_trans (CE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (-invSucc 2)) (.mul (.const (-mq 3)) (.var 0)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (eqv_refl _) h) (mul_zero_eqv _))

section KInt
variable {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {E0 : Nat}
  (hx1 : Q.Lt r.x1 (0 + -invSucc E0)) (hx2 : Q.Lt (0 + invSucc E0) r.x2)
  (hy1 : Q.Lt r.y1 (0 + -invSucc E0)) (hy2 : Q.Lt (0 + invSucc E0) r.y2)

/-- The box used: half-side `2M + 1`. -/
abbrev rxBB (M : Nat) : Nat := M + M + 1

theorem rxabs_le_of_in {x : R} {a b : Q} {M : Nat} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ b))
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) : R.Le (R.abs (x + -R.ofQ 0)) (R.ofQ (mq (rxBB M))) := by
  have e0 : R.Eqv (x + -R.ofQ 0) x := RE.eqv [x] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc
  refine R.le_of_eqv_of_le (R.abs_respects e0) (R.le_trans (R.abs_le_of_both
    (R.le_trans h2 (R.ofQ_le (Q.le_trans (le_abs_self _) hb)))
    (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv (negq a)) (R.ofQ_le (Q.le_trans (le_abs_self _)
      (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg a)) ha)))))) (R.ofQ_le (mqw_mono (Nat.le_trans (Nat.le_add_right M M) (Nat.le_succ _)))))

theorem rxin_box (hM : r.Bd M) {z : Cx} (hz : r.In z) : PBox 0 0 (rxBB M) z :=
  ⟨rxabs_le_of_in hz.1.1 hz.1.2 hM.x1 hM.x2, rxabs_le_of_in hz.2.1 hz.2.2 hM.y1 hM.y2⟩

theorem rxucs_congr {D : Cx → Prop} {F G : Cx → Cx} {ω : Nat → Nat} (h : UCS D F ω) (e : ∀ z, Eqv (F z) (G z)) :
    UCS D G ω := fun k z w hz hw hzw =>
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (e z)) (neg_respects (eqv_symm (e w))))) (h k z w hz hw hzw)

theorem rxK_ucs (E0 B : Nat) : UCS (rxFB E0 B) (rxKK E0) (fun k => kL (E0 + 1) B * (k + 1)) :=
  (kern_ucs 0 0 (E0 + 1) B).mono fun _ hz => hz.2

theorem rxK_bd {E0 B : Nat} {z : Cx} (hz : PBox 0 0 B z) : R.Le (norm (rxKK E0 z)) (R.ofQ (mq (rxBK E0 B))) :=
  kern_bd_box hz

include hM hy1 hy2 hx1 hx2 in
/-- The four side lines lie in the far part of the box. -/
theorem rx_lines : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq (M + M))) →
    rxFB E0 (rxBB M) ⟨t, R.ofQ r.y1⟩ ∧ rxFB E0 (rxBB M) ⟨t, R.ofQ r.y2⟩ ∧
      rxFB E0 (rxBB M) ⟨R.ofQ r.x1, t⟩ ∧ rxFB E0 (rxBB M) ⟨R.ofQ r.x2, t⟩ := by
  intro t ht
  have e0 : ∀ x : R, R.Eqv (x + -R.ofQ 0) x := fun x => RE.eqv [x] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
    fun v => by qrc
  have bt : R.Le (R.abs (t + -R.ofQ 0)) (R.ofQ (mq (rxBB M))) :=
    R.le_of_eqv_of_le (R.abs_respects (e0 t)) (R.le_trans ht (R.ofQ_le (mqw_mono (Nat.le_succ _))))
  have bq : ∀ q : Q, Q.Le (Q.abs q) (mq M) → R.Le (R.abs (R.ofQ q + -R.ofQ 0)) (R.ofQ (mq (rxBB M))) := fun q hq =>
    R.le_of_eqv_of_le (R.abs_respects (e0 _)) (R.le_trans (R.abs_ofQ_le hq)
      (R.ofQ_le (mqw_mono (Nat.le_trans (Nat.le_add_right M M) (Nat.le_succ _)))))
  exact ⟨⟨Or.inr (far_re_le (R.ofQ_le (Q.le_of_lt hy1))), bt, bq _ hM.y1⟩,
    ⟨Or.inr (far_re_ge (R.ofQ_le (Q.le_of_lt hy2))), bt, bq _ hM.y2⟩,
    ⟨Or.inl (far_re_le (R.ofQ_le (Q.le_of_lt hx1))), bq _ hM.x1, bt⟩,
    ⟨Or.inl (far_re_ge (R.ofQ_le (Q.le_of_lt hx2))), bq _ hM.x2, bt⟩⟩

theorem rxk2_alg (K : Cx) : Eqv (-(-(K * K))) (K * K) :=
  CE.eqv [K] (e1 := .neg (.neg (.mul (.var 0) (.var 0)))) (e2 := .mul (.var 0) (.var 0)) (fun v => by cering) (fun v => by cering)

theorem rxk3_alg (K : Cx) : Eqv (-(K * K) * K + K * -(K * K)) (ofR (R.ofQ (-mq 2)) * (K * K * K)) :=
  CE.eqv [K] (e1 := .add (.mul (.neg (.mul (.var 0) (.var 0))) (.var 0)) (.mul (.var 0) (.neg (.mul (.var 0) (.var 0)))))
    (e2 := .mul (.const (-mq 2)) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (fun v => by cering) (fun v => by cering)

theorem rxk4_alg (K : Cx) :
    Eqv ((-(K * K) * K + K * -(K * K)) * K + K * K * -(K * K)) (ofR (R.ofQ (-mq 3)) * (K * K * K * K)) :=
  CE.eqv [K] (e1 := .add (.mul (.add (.mul (.neg (.mul (.var 0) (.var 0))) (.var 0)) (.mul (.var 0) (.neg (.mul (.var 0) (.var 0)))))
      (.var 0)) (.mul (.mul (.var 0) (.var 0)) (.neg (.mul (.var 0) (.var 0)))))
    (e2 := .mul (.const (-mq 3)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))) (fun v => by cering) (fun v => by cering)

include hM hM1 hy1 hy2 hx1 hx2 in
/-- **`∮ K² = 0`.** -/
theorem rint_K2 {ω : Nat → Nat} (hU : UCS r.In (fun z => rxKK E0 z * rxKK E0 z) ω) :
    Eqv (rint (fun z => rxKK E0 z * rxKK E0 z) r hU hM) (ofR (R.ofQ 0)) := by
  have hD := negD (kern_hasDeriv E0 (rxBB M))
  have hGU : UCS (rxFB E0 (rxBB M)) (fun z => -(-(rxKK E0 z * rxKK E0 z))) _ :=
    rxucs_congr (ucs_mul (rxK_ucs E0 (rxBB M)) (rxK_ucs E0 (rxBB M)) (fun z hz => rxK_bd hz.2) (fun z hz => rxK_bd hz.2))
      (fun z => eqv_symm (rxk2_alg _))
  exact rint_exact rxFB_respects (F := fun z => -rxKK E0 z) (fun e => neg_respects (kern_respects 0 0 _ e)) hD hGU hM hM1 hU
    (fun e => mul_respects (kern_respects 0 0 _ e) (kern_respects 0 0 _ e)) (rx_lines hM hx1 hx2 hy1 hy2)
    (fun z _ _ => eqv_symm (rxk2_alg _))

include hM hM1 hy1 hy2 hx1 hx2 in
/-- **`∮ K³ = 0`.** -/
theorem rint_K3 {ω : Nat → Nat} (hU : UCS r.In (fun z => rxKK E0 z * rxKK E0 z * rxKK E0 z) ω) :
    Eqv (rint (fun z => rxKK E0 z * rxKK E0 z * rxKK E0 z) r hU hM) (ofR (R.ofQ 0)) := by
  have k := kern_hasDeriv E0 (rxBB M)
  have b1 : ∀ z (hz : rxFB E0 (rxBB M) z), R.Le (norm (rxKK E0 z)) (R.ofQ (mq (rxBK E0 (rxBB M)))) := fun z hz => rxK_bd hz.2
  have b2 : ∀ z (hz : rxFB E0 (rxBB M) z), R.Le (norm (-(rxKK E0 z * rxKK E0 z)))
      (R.ofQ (mq (rxBK E0 (rxBB M) * rxBK E0 (rxBB M)))) := fun z hz => bd_neg (bd_mul (rxK_bd hz.2) (rxK_bd hz.2))
  have hD := mulD k k b1 b2 b1 b2
  have hU2 := ucs_mul (rxK_ucs E0 (rxBB M)) (rxK_ucs E0 (rxBB M)) (fun z hz => rxK_bd hz.2) (fun z hz => rxK_bd hz.2)
  have hU3 := ucs_mul hU2 (rxK_ucs E0 (rxBB M)) (fun z hz => bd_mul (rxK_bd hz.2) (rxK_bd hz.2)) (fun z hz => rxK_bd hz.2)
  have hGU : UCS (rxFB E0 (rxBB M)) (fun z => -(rxKK E0 z * rxKK E0 z) * rxKK E0 z + rxKK E0 z * -(rxKK E0 z * rxKK E0 z)) _ :=
    rxucs_congr (ucs_cmulC (ofR (R.ofQ (-mq 2))) hU3) (fun z => eqv_symm (rxk3_alg _))
  have hUc : UCS r.In (fun z => ofR (R.ofQ (-mq 2)) * (rxKK E0 z * rxKK E0 z * rxKK E0 z)) _ := ucs_cmulC _ hU
  have h0 := rint_exact rxFB_respects (F := fun z => rxKK E0 z * rxKK E0 z)
    (fun e => mul_respects (kern_respects 0 0 _ e) (kern_respects 0 0 _ e)) hD hGU hM hM1 hUc
    (fun e => mul_respects (eqv_refl _) (mul_respects (mul_respects (kern_respects 0 0 _ e) (kern_respects 0 0 _ e))
      (kern_respects 0 0 _ e))) (rx_lines hM hx1 hx2 hy1 hy2) (fun z _ _ => eqv_symm (rxk3_alg _))
  have h1 := eqv_trans (eqv_symm (rint_cmul _ hU hUc hM)) h0
  exact rx_cancel2 h1

include hM hM1 hy1 hy2 hx1 hx2 in
/-- **`∮ K⁴ = 0`.** -/
theorem rint_K4 {ω : Nat → Nat} (hU : UCS r.In (fun z => rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z) ω) :
    Eqv (rint (fun z => rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z) r hU hM) (ofR (R.ofQ 0)) := by
  have k := kern_hasDeriv E0 (rxBB M)
  have b1 : ∀ z (hz : rxFB E0 (rxBB M) z), R.Le (norm (rxKK E0 z)) (R.ofQ (mq (rxBK E0 (rxBB M)))) := fun z hz => rxK_bd hz.2
  have b2 : ∀ z (hz : rxFB E0 (rxBB M) z), R.Le (norm (-(rxKK E0 z * rxKK E0 z)))
      (R.ofQ (mq (rxBK E0 (rxBB M) * rxBK E0 (rxBB M)))) := fun z hz => bd_neg (bd_mul (rxK_bd hz.2) (rxK_bd hz.2))
  have bK2 : ∀ z (hz : rxFB E0 (rxBB M) z), R.Le (norm (rxKK E0 z * rxKK E0 z))
      (R.ofQ (mq (rxBK E0 (rxBB M) * rxBK E0 (rxBB M)))) := fun z hz => bd_mul (rxK_bd hz.2) (rxK_bd hz.2)
  have bD2 : ∀ z (hz : rxFB E0 (rxBB M) z), R.Le (norm (-(rxKK E0 z * rxKK E0 z) * rxKK E0 z + rxKK E0 z * -(rxKK E0 z * rxKK E0 z)))
      (R.ofQ (mq (rxBK E0 (rxBB M) * rxBK E0 (rxBB M) * rxBK E0 (rxBB M) + rxBK E0 (rxBB M) * (rxBK E0 (rxBB M) * rxBK E0 (rxBB M))))) :=
    fun z hz => bd_add (bd_mul (b2 z hz) (b1 z hz)) (bd_mul (b1 z hz) (b2 z hz))
  have hD := mulD (mulD k k b1 b2 b1 b2) k bK2 bD2 b1 b2
  have hU2 := ucs_mul (rxK_ucs E0 (rxBB M)) (rxK_ucs E0 (rxBB M)) (fun z hz => rxK_bd hz.2) (fun z hz => rxK_bd hz.2)
  have hU3 := ucs_mul hU2 (rxK_ucs E0 (rxBB M)) (fun z hz => bd_mul (rxK_bd hz.2) (rxK_bd hz.2)) (fun z hz => rxK_bd hz.2)
  have hU4 := ucs_mul hU3 (rxK_ucs E0 (rxBB M)) (fun z hz => bd_mul (bd_mul (rxK_bd hz.2) (rxK_bd hz.2)) (rxK_bd hz.2))
    (fun z hz => rxK_bd hz.2)
  have hGU := rxucs_congr (ucs_cmulC (ofR (R.ofQ (-mq 3))) hU4) (fun z => eqv_symm (rxk4_alg (rxKK E0 z)))
  have hUc : UCS r.In (fun z => ofR (R.ofQ (-mq 3)) * (rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z)) _ := ucs_cmulC _ hU
  have h0 := rint_exact rxFB_respects (F := fun z => rxKK E0 z * rxKK E0 z * rxKK E0 z)
    (fun e => mul_respects (mul_respects (kern_respects 0 0 _ e) (kern_respects 0 0 _ e)) (kern_respects 0 0 _ e)) hD hGU
    hM hM1 hUc (fun e => mul_respects (eqv_refl _) (mul_respects (mul_respects (mul_respects (kern_respects 0 0 _ e)
      (kern_respects 0 0 _ e)) (kern_respects 0 0 _ e)) (kern_respects 0 0 _ e))) (rx_lines hM hx1 hx2 hy1 hy2)
    (fun z _ _ => eqv_symm (rxk4_alg _))
  have h1 := eqv_trans (eqv_symm (rint_cmul _ hU hUc hM)) h0
  exact rx_cancel3 h1

end KInt

end Cx

end TDLean.Constructive
