/-
  TDLean.Constructive.CxLiGlue -- **W1063: gluing the damped Li contour** (move 14, L4).

  * **`Cx.lg_split5`**: `∮_{∂r} F` is the sum over six pieces of `r` (three vertical cuts, the middle column cut
    twice horizontally), for every choice of the data of the pieces (`Cx.rint_hsplit`, `Cx.rint_vsplit`);
  * **`Cx.lg_rotodd`**: on a rectangle symmetric about `Re w = 1/4` and `ℝ`,
    `∮_{∂r} F = bottom + right` of the odd part `F(w) − F(1/2 − w)` (`Cx.rint_rot` and `Cx.rint_odd`);
  * `Cx.lg_phi_ucs`, `Cx.lg_phi_resp`: the damped Li integrand `W_n·φ_C·ξ′/ξ` is uniformly continuous on
    rectangles and respects equality; `Cx.ucs_rot`: so is its half-turn on symmetric rectangles.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiEdge

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Six pieces -/

theorem lg_sub {r r' : Rct} (h1 : Q.Le r.x1 r'.x1) (h2 : Q.Le r'.x2 r.x2) (h3 : Q.Le r.y1 r'.y1)
    (h4 : Q.Le r'.y2 r.y2) : ∀ z, r'.In z → r.In z := fun _ hz =>
  ⟨⟨R.le_trans (R.ofQ_le h1) hz.1.1, R.le_trans hz.1.2 (R.ofQ_le h2)⟩,
    ⟨R.le_trans (R.ofQ_le h3) hz.2.1, R.le_trans hz.2.2 (R.ofQ_le h4)⟩⟩

section Split
variable {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (r : Rct) {xa xb xc ya yb : Q}
  (h1 : Q.Lt r.x1 xa) (h2 : Q.Lt xa xb) (h3 : Q.Lt xb xc) (h4 : Q.Lt xc r.x2) (h5 : Q.Lt r.y1 ya) (h6 : Q.Lt ya yb)
  (h7 : Q.Lt yb r.y2)

/-- The right part after the first cut. -/
abbrev lgR1 : Rct := rcutR r xa (Q.lt_trans h2 (Q.lt_trans h3 h4))
/-- The right part after the second cut. -/
abbrev lgR2 : Rct := rcutR (lgR1 r h2 h3 h4) xb (Q.lt_trans h3 h4)
/-- The middle column. -/
abbrev lgCol : Rct := rcutL (lgR2 r h2 h3 h4) xc h3
/-- The upper part of the column after the first horizontal cut. -/
abbrev lgC2 : Rct := rcutHi (lgCol r h2 h3 h4) ya (Q.lt_trans h6 h7)

include hFe in
/-- **Six pieces**: `P₁ = [x₁, x_a]`, `P₂ = [x_a, x_b]`, the column `[x_b, x_c]` cut at `y_a`, `y_b`, `P₅ = [x_c, x₂]`. -/
theorem lg_split5 {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M) (hxa : Q.Le (Q.abs xa) (mq M))
    (hxb : Q.Le (Q.abs xb) (mq M)) (hxc : Q.Le (Q.abs xc) (mq M)) (hya : Q.Le (Q.abs ya) (mq M))
    (hyb : Q.Le (Q.abs yb) (mq M))
    {ω1 ω2 ω3 ω4 ω5 ω6 : Nat → Nat}
    (U1 : UCS (rcutL r xa h1).In F ω1) (B1 : (rcutL r xa h1).Bd M)
    (U2 : UCS (rcutL (lgR1 r h2 h3 h4) xb h2).In F ω2) (B2 : (rcutL (lgR1 r h2 h3 h4) xb h2).Bd M)
    (U3 : UCS (rcutLo (lgCol r h2 h3 h4) ya h5).In F ω3) (B3 : (rcutLo (lgCol r h2 h3 h4) ya h5).Bd M)
    (U4 : UCS (rcutLo (lgC2 r h2 h3 h4 h6 h7) yb h6).In F ω4) (B4 : (rcutLo (lgC2 r h2 h3 h4 h6 h7) yb h6).Bd M)
    (U5 : UCS (rcutHi (lgC2 r h2 h3 h4 h6 h7) yb h7).In F ω5) (B5 : (rcutHi (lgC2 r h2 h3 h4 h6 h7) yb h7).Bd M)
    (U6 : UCS (rcutR (lgR2 r h2 h3 h4) xc h4).In F ω6) (B6 : (rcutR (lgR2 r h2 h3 h4) xc h4).Bd M) :
    Eqv (rint F r hF hM)
      (rint F _ U1 B1 + (rint F _ U2 B2 + ((rint F _ U3 B3 + (rint F _ U4 B4 + rint F _ U5 B5)) + rint F _ U6 B6))) := by
  have hx2a : Q.Lt xa r.x2 := Q.lt_trans h2 (Q.lt_trans h3 h4)
  have u1 : UCS (lgR1 r h2 h3 h4).In F ω := UCS.mono (lg_sub (r := r) (r' := lgR1 r h2 h3 h4) (Q.le_of_lt h1) (Q.le_refl _) (Q.le_refl _) (Q.le_refl _)) hF
  have u2 : UCS (lgR2 r h2 h3 h4).In F ω := UCS.mono (lg_sub (r := r) (r' := lgR2 r h2 h3 h4) (Q.le_of_lt (Q.lt_trans h1 h2)) (Q.le_refl _)
    (Q.le_refl _) (Q.le_refl _)) hF
  have u3 : UCS (lgCol r h2 h3 h4).In F ω := UCS.mono (lg_sub (r := r) (r' := lgCol r h2 h3 h4) (Q.le_of_lt (Q.lt_trans h1 h2))
    (Q.le_of_lt h4) (Q.le_refl _) (Q.le_refl _)) hF
  have u4 : UCS (lgC2 r h2 h3 h4 h6 h7).In F ω := UCS.mono (lg_sub (r := r) (r' := lgC2 r h2 h3 h4 h6 h7) (Q.le_of_lt (Q.lt_trans h1 h2))
    (Q.le_of_lt h4) (Q.le_of_lt h5) (Q.le_refl _)) hF
  have s1 := rint_hsplit hFe r h1 hx2a hF hM hxa
  have s2 := rint_hsplit hFe (lgR1 r h2 h3 h4) h2 (Q.lt_trans h3 h4) u1 ⟨hxa, hM.x2, hM.y1, hM.y2⟩ hxb
  have s3 := rint_hsplit hFe (lgR2 r h2 h3 h4) h3 h4 u2 ⟨hxb, hM.x2, hM.y1, hM.y2⟩ hxc
  have s4 := rint_vsplit hFe (lgCol r h2 h3 h4) h5 (Q.lt_trans h6 h7) u3 ⟨hxb, hxc, hM.y1, hM.y2⟩ hya
  have s5 := rint_vsplit hFe (lgC2 r h2 h3 h4 h6 h7) h6 h7 u4 ⟨hxb, hxc, hya, hM.y2⟩ hyb
  refine eqv_trans s1 (add_respects (rint_congr _ _ _ _ fun _ _ => eqv_refl _) ?_)
  refine eqv_trans s2 (add_respects (rint_congr _ _ _ _ fun _ _ => eqv_refl _) ?_)
  refine eqv_trans s3 (add_respects ?_ (rint_congr _ _ _ _ fun _ _ => eqv_refl _))
  refine eqv_trans s4 (add_respects (rint_congr _ _ _ _ fun _ _ => eqv_refl _) ?_)
  exact eqv_trans s5 (add_respects (rint_congr _ _ _ _ fun _ _ => eqv_refl _) (rint_congr _ _ _ _ fun _ _ => eqv_refl _))

end Split

/-! ## The half-turn and the odd part -/

theorem lg_half {x y : Cx} (h : Eqv (x + x) (y + y)) : Eqv x y := by
  have e : ∀ u : Cx, Eqv u (hf * (u + u)) := fun u => CE.eqv [u] (e1 := .var 0)
    (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (fun v => by cering) (fun v => by cering)
  exact eqv_trans (e x) (eqv_trans (mul_respects (eqv_refl _) h) (eqv_symm (e y)))

theorem lg_odd_alg (A B : Cx) : Eqv (A + -B) (-(B + -A)) :=
  CE.eqv [A, B] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0))))
    (fun v => by cering) (fun v => by cering)

theorem lg_hh (z : Cx) : Eqv (hf + -(hf + -z)) z :=
  CE.eqv [z] (e1 := .add (.const (invSucc 1)) (.neg (.add (.const (invSucc 1)) (.neg (.var 0))))) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering)

section RotOdd
variable {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  {r : Rct} (hxs : Q.Eqv (hfQ - r.x2) r.x1) (hxs' : Q.Eqv (hfQ - r.x1) r.x2) (hys : Q.Eqv (0 - r.y2) r.y1)
  (hys' : Q.Eqv (0 - r.y1) r.y2)

include hFe hxs hxs' hys hys' in
/-- **`∮_{∂r} F = bottom + right` of the odd part `F(w) − F(1/2 − w)`** on a symmetric rectangle. -/
theorem lg_rotodd {ω ωr ωo : Nat → Nat} (hF : UCS r.In F ω) (hFr : UCS r.In (fun w => F (hf + -w)) ωr)
    (hFo : UCS r.In (fun w => F w + -F (hf + -w)) ωo) {M : Nat} (hM : r.Bd M) :
    Eqv (rint F r hF hM)
      (intI (fun t => F (hp r.y1 r.x1 r.x2 t) + -F (hf + -hp r.y1 r.x1 r.x2 t))
          (hp_uci hFo (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 +
        intI (fun t => (F (vp r.x2 r.y1 r.y2 t) + -F (hf + -vp r.x2 r.y1 r.y2 t)) * cI)
          (vp_uci hFo (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2) := by
  have hGe : ∀ {a b : Cx}, Eqv a b → Eqv (F a + -F (hf + -a)) (F b + -F (hf + -b)) := fun e =>
    add_respects (hFe e) (neg_respects (hFe (add_respects (eqv_refl _) (neg_respects e))))
  have hodd : ∀ z, Eqv (F (hf + -z) + -F (hf + -(hf + -z))) (-(F z + -F (hf + -z))) := fun z =>
    eqv_trans (add_respects (eqv_refl _) (neg_respects (hFe (lg_hh z)))) (lg_odd_alg _ _)
  have ho := rint_odd hGe hodd hxs hxs' hys hys' hFo hM
  have hrot := rint_rot hFe hxs hxs' hys hys' hF hM hFr
  have hN := ucs_neg hFr
  have ha := rint_add hF hN hFo hM
  have hn := rint_neg hFr hN hM
  refine lg_half (eqv_trans ?_ ho)
  exact eqv_symm (eqv_trans ha (add_respects (eqv_refl _) (eqv_trans hn (eqv_trans (neg_respects hrot)
    (negneg_c _)))))

end RotOdd

/-- The half-turn of a uniformly continuous function on a symmetric rectangle. -/
theorem ucs_rot {r : Rct} (hxs : Q.Eqv (hfQ - r.x2) r.x1) (hxs' : Q.Eqv (hfQ - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) {F : Cx → Cx} {ω : Nat → Nat}
    (hF : UCS r.In F ω) : UCS r.In (fun w => F (hf + -w)) ω := by
  have hin : ∀ z, r.In z → r.In (hf + -z) := fun z hz => by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show R.Le _ (R.ofQ (invSucc 1) + -z.re)
      refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hxs)) (R.eqv_symm (rot_qeq _ _))))
        (R.add_le_add (R.le_refl _) (R.neg_le_neg hz.1.2))
    · show R.Le (R.ofQ (invSucc 1) + -z.re) _
      exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hz.1.1))
        (R.le_of_eqv (R.eqv_trans (rot_qeq _ _) (R.ofQ_eqv hxs')))
    · show R.Le _ (R.ofQ 0 + -z.im)
      exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hys)) (R.eqv_symm (rot_qeq _ _))))
        (R.add_le_add (R.le_refl _) (R.neg_le_neg hz.2.2))
    · show R.Le (R.ofQ 0 + -z.im) _
      exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hz.2.1))
        (R.le_of_eqv (R.eqv_trans (rot_qeq _ _) (R.ofQ_eqv hys')))
  intro k z w hz hw h
  refine hF k _ _ (hin z hz) (hin w hw) (R.le_of_eqv_of_le (R.eqv_trans (norm_respects (CE.eqv [z, w]
    (e1 := .add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.add (.const (invSucc 1)) (.neg (.var 1)))))
    (e2 := .neg (.add (.var 0) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering))) (norm_neg _)) h)

/-! ## The damped integrand -/

theorem lbW_resp (n E0 : Nat) {a b : Cx} (e : Eqv a b) : Eqv (lbW n E0 a) (lbW n E0 b) :=
  eqv_trans (lr_W n E0 a) (eqv_trans (add_respects (eqv_refl _) (neg_respects (pow_respects (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (kern_respects _ _ _ e))) n))) (eqv_symm (lr_W n E0 b)))

theorem lg_phi_resp (n E0 C mk : Nat) {a b : Cx} (e : Eqv a b) : Eqv (liPhi n E0 C mk a) (liPhi n E0 C mk b) :=
  mul_respects (mul_respects (lbW_resp n E0 e) (dpPhi_respects C e)) (wF_respects mk e)

theorem lg_phi_ucs {r : Rct} {M : Nat} (hM : r.Bd M) (n E0 C mk : Nat) : ∃ ω, UCS r.In (liPhi n E0 C mk) ω := by
  obtain ⟨_, uW⟩ := lb_ucsW hM n E0
  have hWb : ∀ z, r.In z → R.Le (norm (lbW n E0 z)) (R.ofQ (mq (1 + (1 + 1 * rxBK E0 (roBB M 1)) ^ n))) :=
    fun z hz => R.le_of_eqv_of_le (norm_respects (lr_W n E0 z)) (bd_add one_bd1 (bd_neg (pow_DB (lw_Ib hM hz) n)))
  have uP := UCS.mono (fun z hz => in_ballR hM hz) ((dpEnt C).uc (2 * M))
  have hPb : ∀ z, r.In z → R.Le (norm (dpPhi C z)) (R.ofQ (mq ((dpEnt C).B (2 * M)))) :=
    fun z hz => (dpEnt C).bF _ z (in_ballR hM hz)
  exact ⟨_, ucs_mul (ucs_mul uW uP hWb hPb) ((xiHolo hM).ucs mk).2 (fun z hz => bd_mul (hWb z hz) (hPb z hz))
    (fun z hz => wF_bd_r (xiHolo hM) mk hz)⟩

end Cx

end TDLean.Constructive
