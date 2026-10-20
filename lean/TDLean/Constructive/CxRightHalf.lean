/-
  TDLean.Constructive.CxRightHalf -- **the zero count of `ξ` from the right half of the contour**.

  On a rectangle symmetric under `w ↦ 1/2 − w` the contour integral of an odd integrand is
  `2(∫_bottom + ∫_right)` (`Cx.rint_sym`). Splitting the bottom at `Re w = 1/4`, its left half reflects onto
  minus the right half of the top (`Cx.side_refl2`, reflection with different intervals), so
  **`∮_{∂r} g = 2(∫_{bottom, Re w ≥ 1/4} + ∫_right − ∫_{top, Re w ≥ 1/4})`** (`Cx.rint_right`): only
  `Re s ≥ 1/2` is used -- the classical contour for `N(T)`. In particular for the zero count of `ξ`
  (`Cx.xiCount_right`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiGamma

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem rh_alg (T B V : Cx) : Eqv ((-T + B) + V) ((B + V) + -T) :=
  ⟨RE.eqv [T.re, T.im, B.re, B.im, V.re, V.im]
    (e1 := (.add (.add (.neg (.var 0)) (.var 2)) (.var 4)))
    (e2 := (.add (.add (.var 2) (.var 4)) (.neg (.var 0)))) fun v => by qringc,
  RE.eqv [T.re, T.im, B.re, B.im, V.re, V.im]
    (e1 := (.add (.add (.neg (.var 1)) (.var 3)) (.var 5)))
    (e2 := (.add (.add (.var 3) (.var 5)) (.neg (.var 1)))) fun v => by qringc⟩

/-- **Reflection between two intervals**: `H(q) = −G(c − q)` on `[a, b]` and `c − [a, b] = [a', b']` give
  `∫ₐᵇ H = −∫_{a'}^{b'} G`. -/
theorem side_refl2 {G H : R → Cx} {ω ωH : Nat → Nat} {M : Nat} (c : Q)
    (hGU : ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) → R.Le (norm (G x + -G y)) (R.ofQ (invSucc k)))
    (hG : UCI G M ω) (hH : UCI H M ωH) (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y))
    {a b a' b' : Q} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (ha2 : Q.Le (Q.abs a') (mq M)) (hb2 : Q.Le (Q.abs b') (mq M))
    (ea : Q.Eqv (c - b) a') (eb : Q.Eqv (c - a) b')
    (hHG : ∀ q, Q.Le a q → Q.Le q b → Eqv (H (R.ofQ q)) (-(G (R.ofQ c + -R.ofQ q)))) :
    Eqv (intI H hH ha hb) (-(intI G hG ha2 hb2)) := by
  have hGr : UCI (fun u => G (R.ofQ c + -u)) M ω := fun k x y _ _ h => hGU k _ _ (R.le_trans (R.le_of_eqv
    (R.eqv_trans (R.abs_respects (RE.eqv [R.ofQ c, x, y]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 2)))))
      (e2 := .neg (.add (.var 1) (.neg (.var 2)))) fun v => by qring)) (R.abs_neg_eqv _))) h)
  have ha' : Q.Le (Q.abs (c - b)) (mq M) := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm ea)) ha2
  have hb' : Q.Le (Q.abs (c - a)) (mq M) := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm eb)) hb2
  have r := intI_refl c hG hGr hGe hab ha hb ha' hb'
  have en := intI_endpoints hG hG hGe ea eb ha' hb' ha2 hb2
  have hn := intI_neg hGr (uci_neg hGr) ha hb
  exact eqv_trans (intI_congr_on hH (uci_neg hGr) ha hb ha hb hab hHG) (eqv_trans hn (neg_respects (eqv_trans r en)))

theorem hp_gu2 {g : Cx → Cx} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) :
    ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) →
      R.Le (norm (g (hp r.y2 r.x1 r.x2 x) + -g (hp r.y2 r.x1 r.x2 y))) (R.ofQ (invSucc k)) :=
  fun k x y h => hF k _ _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) x)
    (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) y) (R.le_trans (norm_hp_sub _ _ _ x y) h)

/-- The bottom side right of `Re w = 1/4`. -/
abbrev rBotR {g : Cx → Cx} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) {M : Nat} (hM : r.Bd M)
    (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) : Cx :=
  intI (fun t => g (hp r.y1 r.x1 r.x2 t)) (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hc hM.x2

/-- The top side right of `Re w = 1/4`. -/
abbrev rTopR {g : Cx → Cx} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) {M : Nat} (hM : r.Bd M)
    (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) : Cx :=
  intI (fun t => g (hp r.y2 r.x1 r.x2 t)) (hp_uci hF (Q.le_of_lt r.hy) (Q.le_refl _) M) hc hM.x2

theorem quarter_refl : Q.Eqv (invSucc 1 - invSucc 3) (invSucc 3) := by
  unfold Q.Eqv; decide

/-- **`∮_{∂r} g = 2(∫_{bottom, Re ≥ 1/4} + ∫_right − ∫_{top, Re ≥ 1/4})`** for `g` odd about `1/4`. -/
theorem rint_right {g : Cx → Cx} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) {M : Nat} (hM : r.Bd M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hy : Q.Eqv (r.y1 + r.y2) 0)
    (hodd : ∀ z, Eqv (g (hf + -z)) (-(g z))) (hge : ∀ a b, Eqv a b → Eqv (g a) (g b))
    (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h1 : Q.Lt r.x1 (invSucc 3)) (h2 : Q.Lt (invSucc 3) r.x2) :
    Eqv (rint g r hF hM) (((rBotR hF hM hc + rRgt hF hM) + -rTopR hF hM hc) +
      ((rBotR hF hM hc + rRgt hF hM) + -rTopR hF hM hc)) := by
  have hxR : R.Eqv (R.ofQ r.x1 + R.ofQ r.x2) (R.ofQ (invSucc 1)) := R.eqv_trans R.ofQ_add (R.ofQ_eqv hx)
  have hyR : R.Eqv (R.ofQ r.y1 + R.ofQ r.y2) (R.ofQ 0) := R.eqv_trans R.ofQ_add (R.ofQ_eqv hy)
  have hsplit := intI_split (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M)
    (fun x y h => hge _ _ (hp_respects _ _ _ h)) hM.x1 hc hM.x2 h1 h2
  have hL : Eqv (intI (fun t => g (hp r.y1 r.x1 r.x2 t)) (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hc)
      (-rTopR hF hM hc) :=
    side_refl2 (invSucc 1) (hp_gu2 hF) _ _ (fun _ _ h => hge _ _ (hp_respects _ _ _ h)) (Q.le_of_lt h1) _ _ _ _
      quarter_refl (q_end2 hx) fun q hq1 hq2 => odd_flip hodd hge
        ⟨refl_clamp hxR (R.ofQ_le hq1) (R.ofQ_le (Q.le_trans hq2 (Q.le_of_lt h2))), refl_const hyR⟩
  refine eqv_trans (rint_sym hF hM hx hy hodd hge) ?_
  have hB : Eqv (rBot hF hM + rRgt hF hM) ((rBotR hF hM hc + rRgt hF hM) + -rTopR hF hM hc) :=
    eqv_trans (add_respects (eqv_trans hsplit (add_respects hL (eqv_refl _))) (eqv_refl _)) (rh_alg _ _ _)
  exact add_respects hB hB

/-- **The zero count of `ξ` from the right half of the symmetric contour.** -/
theorem xiCount_right {r : Rct} {M : Nat} (hM : r.Bd M) (c : Nat) (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1))
    (hy : Q.Eqv (r.y1 + r.y2) 0) (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h1 : Q.Lt r.x1 (invSucc 3))
    (h2 : Q.Lt (invSucc 3) r.x2) :
    Eqv (xiCount hM c)
      (((rBotR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc + rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM) +
          -rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc) +
        ((rBotR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc + rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM) +
          -rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc)) :=
  rint_right _ hM hx hy (wXi_odd _) (fun _ _ e => wXi_respects _ e) hc h1 h2
theorem subback_alg (X Y : Cx) : Eqv X (Y + (X + -Y)) :=
  ⟨RE.eqv [X.re, X.im, Y.re, Y.im]
    (e1 := (.var 0))
    (e2 := (.add (.var 2) (.add (.var 0) (.neg (.var 2))))) fun v => by qringc,
  RE.eqv [X.re, X.im, Y.re, Y.im]
    (e1 := (.var 1))
    (e2 := (.add (.var 3) (.add (.var 1) (.neg (.var 3))))) fun v => by qringc⟩


theorem of_sub_eqv {X Y D : Cx} (h : Eqv (X + -Y) D) : Eqv X (Y + D) :=
  eqv_trans (subback_alg X Y) (add_respects (eqv_refl _) h)

/-- **A horizontal side of the zero count of `ξ`, as `ζ` plus the change of `L`**: on `[a, b]` at height `y`,
  `∫ ξ'/ξ = ∫ ζ'/ζ + L(b) − L(a)` for any path data of `ζ(2·)`. -/
theorem xi_side_h {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    {y : Q} (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2)
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (hp y r.x1 r.x2 t))))
    {a b : Q} (hxa : Q.Le r.x1 a) (hab : Q.Lt a b) (hxb : Q.Le b r.x2) (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M))
    {γ2 γ2' : R → Cx} {ωd2 ωg2 : Nat → Nat} {c2 B2 B2' : Nat}
    (hd2 : HasDerivI γ2 γ2' a b ωd2) (hγe2 : ∀ x y, R.Eqv x y → Eqv (γ2 x) (γ2 y))
    (hlow2 : ∀ t, R.Le (R.ofQ (invSucc c2)) (norm (γ2 t)))
    (hB2 : ∀ t, R.Le (norm (γ2 t)) (R.ofQ (mq B2))) (hB2' : ∀ t, R.Le (norm (γ2' t)) (R.ofQ (mq B2')))
    (hgu2 : UCI (fun t => γ2' t * inv (γ2 t) ⟨c2, hlow2 t⟩) M ωg2)
    (hge2 : ∀ x y, R.Eqv x y → Eqv (γ2' x * inv (γ2 x) ⟨c2, hlow2 x⟩) (γ2' y * inv (γ2 y) ⟨c2, hlow2 y⟩))
    {j S k e' S' j0 S0 : Nat} {u ub w0 : Cx} (hu : Eqv (ub * u) (ofR (R.ofQ 1)))
    (hU : R.Le (norm u) (R.ofQ (mq 1))) (hS1 : 1 ≤ S) (hS1' : 1 ≤ S')
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS0 : R.Le (norm w0) (R.ofQ (mq S0)))
    (hZ0 : R.Le (R.ofQ (mq Z0)) (norm w0))
    (hw : ∀ s : Q, Q.Le a s → Q.Le s b → FD (2 * j + 1) S k (hp y r.x1 r.x2 (R.ofQ s)))
    (hw2 : ∀ s : Q, Q.Le a s → Q.Le s b → LD e' S' (u * (hp y r.x1 r.x2 (R.ofQ s) + -hf)))
    (hwZ : ∀ s : Q, Q.Le a s → Q.Le s b → R.Le (R.ofQ (mq Z0)) (norm (hp y r.x1 r.x2 (R.ofQ s))))
    (hZt : ∀ (s : Q) (h1 : Q.Le a s) (h2 : Q.Le s b), Eqv (γ2 (R.ofQ s))
      (zetaC (2 * j + 1) (S + S) (hp y r.x1 r.x2 (R.ofQ s) + hp y r.x1 r.x2 (R.ofQ s)) (FD_cdom (hw s h1 h2)).1.1
        (FD_cdom (hw s h1 h2)).1.2 ⟨k, (FD_cdom (hw s h1 h2)).2⟩)) :
    Eqv (intI (fun t => wF Xi Xid (E' + 1) (hp y r.x1 r.x2 t)) (hp_uci ((xiHolo hM).ucs (E' + 1)).2 hy1 hy2 M) ha hb)
      (intI _ hgu2 ha hb +
        (Lxi u (hp y r.x1 r.x2 (R.ofQ b)) ⟨(hw b (Q.le_of_lt hab) (Q.le_refl b)).1, (hw b (Q.le_of_lt hab) (Q.le_refl b)).2.1⟩
            (hw2 b (Q.le_of_lt hab) (Q.le_refl b)) (hwZ b (Q.le_of_lt hab) (Q.le_refl b)) +
          -Lxi u (hp y r.x1 r.x2 (R.ofQ a)) ⟨(hw a (Q.le_refl a) (Q.le_of_lt hab)).1, (hw a (Q.le_refl a) (Q.le_of_lt hab)).2.1⟩
            (hw2 a (Q.le_refl a) (Q.le_of_lt hab)) (hwZ a (Q.le_refl a) (Q.le_of_lt hab)))) := by
  have hk : ∀ t, Eqv (wF Xi Xid (E' + 1) (hp y r.x1 r.x2 t)) (Xid (hp y r.x1 r.x2 t) * inv (Xi (hp y r.x1 r.x2 t)) ⟨c, hlow t⟩) :=
    fun t => mul_respects (eqv_refl _) (kern0_inv hE (hlow t))
  have hgu1 := uci_congr (hp_uci ((xiHolo hM).ucs (E' + 1)).2 hy1 hy2 M) hk
  have P := xi_zeta_path (γ1 := fun t => Xi (hp y r.x1 r.x2 t)) (γ1' := fun t => Xid (hp y r.x1 r.x2 t))
    (B1 := (xiHolo hM).B) (B1' := (xiHolo hM).B')
    ((hp_derivI (xiHolo hM).der (xiHolo hM).eF hy1 hy2).sub hxa hxb) (fun _ _ e => Xi_respects (hp_resp _ _ _ e)) hlow
    (fun t => (xiHolo hM).bF _ (hp_in r hy1 hy2 t)) (fun t => (xiHolo hM).bF' _ (hp_in r hy1 hy2 t)) hgu1
    (fun _ _ e => mul_respects (Xid_respects (hp_resp _ _ _ e)) (inv_resp (Xi_respects (hp_resp _ _ _ e)) _ _))
    hd2 hγe2 hlow2 hB2 hB2' hgu2 hge2 hab ha hb hM1 hu hU hS1 hS1' hd0 hS0 hZ0 hw hw2 hwZ
    (fun s t => norm_hp_sub _ _ _ _ _) (fun _ _ e => hp_resp _ _ _ e) (fun _ _ _ => eqv_refl _) hZt
  exact eqv_trans (intI_congr _ hgu1 _ _ ha hb hk) (of_sub_eqv P)

/-- **The right side of the zero count of `ξ`, as `ζ` plus the change of `L`.** -/
theorem xi_side_v {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    {x : Q} (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2)
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp x r.y1 r.y2 t))))
    {a b : Q} (hya : Q.Le r.y1 a) (hab : Q.Lt a b) (hyb : Q.Le b r.y2) (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M))
    {γ2 γ2' : R → Cx} {ωd2 ωg2 : Nat → Nat} {c2 B2 B2' : Nat}
    (hd2 : HasDerivI γ2 γ2' a b ωd2) (hγe2 : ∀ x y, R.Eqv x y → Eqv (γ2 x) (γ2 y))
    (hlow2 : ∀ t, R.Le (R.ofQ (invSucc c2)) (norm (γ2 t)))
    (hB2 : ∀ t, R.Le (norm (γ2 t)) (R.ofQ (mq B2))) (hB2' : ∀ t, R.Le (norm (γ2' t)) (R.ofQ (mq B2')))
    (hgu2 : UCI (fun t => γ2' t * inv (γ2 t) ⟨c2, hlow2 t⟩) M ωg2)
    (hge2 : ∀ x y, R.Eqv x y → Eqv (γ2' x * inv (γ2 x) ⟨c2, hlow2 x⟩) (γ2' y * inv (γ2 y) ⟨c2, hlow2 y⟩))
    {j S k e' S' j0 S0 : Nat} {u ub w0 : Cx} (hu : Eqv (ub * u) (ofR (R.ofQ 1)))
    (hU : R.Le (norm u) (R.ofQ (mq 1))) (hS1 : 1 ≤ S) (hS1' : 1 ≤ S')
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS0 : R.Le (norm w0) (R.ofQ (mq S0)))
    (hZ0 : R.Le (R.ofQ (mq Z0)) (norm w0))
    (hw : ∀ s : Q, Q.Le a s → Q.Le s b → FD (2 * j + 1) S k (vp x r.y1 r.y2 (R.ofQ s)))
    (hw2 : ∀ s : Q, Q.Le a s → Q.Le s b → LD e' S' (u * (vp x r.y1 r.y2 (R.ofQ s) + -hf)))
    (hwZ : ∀ s : Q, Q.Le a s → Q.Le s b → R.Le (R.ofQ (mq Z0)) (norm (vp x r.y1 r.y2 (R.ofQ s))))
    (hZt : ∀ (s : Q) (h1 : Q.Le a s) (h2 : Q.Le s b), Eqv (γ2 (R.ofQ s))
      (zetaC (2 * j + 1) (S + S) (vp x r.y1 r.y2 (R.ofQ s) + vp x r.y1 r.y2 (R.ofQ s)) (FD_cdom (hw s h1 h2)).1.1
        (FD_cdom (hw s h1 h2)).1.2 ⟨k, (FD_cdom (hw s h1 h2)).2⟩)) :
    Eqv (intI (fun t => wF Xi Xid (E' + 1) (vp x r.y1 r.y2 t) * cI) (vp_uci ((xiHolo hM).ucs (E' + 1)).2 hx1 hx2 M) ha hb)
      (intI _ hgu2 ha hb +
        (Lxi u (vp x r.y1 r.y2 (R.ofQ b)) ⟨(hw b (Q.le_of_lt hab) (Q.le_refl b)).1, (hw b (Q.le_of_lt hab) (Q.le_refl b)).2.1⟩
            (hw2 b (Q.le_of_lt hab) (Q.le_refl b)) (hwZ b (Q.le_of_lt hab) (Q.le_refl b)) +
          -Lxi u (vp x r.y1 r.y2 (R.ofQ a)) ⟨(hw a (Q.le_refl a) (Q.le_of_lt hab)).1, (hw a (Q.le_refl a) (Q.le_of_lt hab)).2.1⟩
            (hw2 a (Q.le_refl a) (Q.le_of_lt hab)) (hwZ a (Q.le_refl a) (Q.le_of_lt hab)))) := by
  have hk : ∀ t, Eqv (wF Xi Xid (E' + 1) (vp x r.y1 r.y2 t) * cI)
      ((Xid (vp x r.y1 r.y2 t) * cI) * inv (Xi (vp x r.y1 r.y2 t)) ⟨c, hlow t⟩) :=
    fun t => eqv_trans (mul_respects (mul_respects (eqv_refl _) (kern0_inv hE (hlow t))) (eqv_refl _)) (ci_alg _ _)
  have hgu1 := uci_congr (vp_uci ((xiHolo hM).ucs (E' + 1)).2 hx1 hx2 M) hk
  have P := xi_zeta_path (γ1 := fun t => Xi (vp x r.y1 r.y2 t)) (γ1' := fun t => Xid (vp x r.y1 r.y2 t) * cI)
    (B1 := (xiHolo hM).B) (B1' := (xiHolo hM).B')
    ((vp_derivI (xiHolo hM).der (xiHolo hM).eF hx1 hx2).sub hya hyb) (fun _ _ e => Xi_respects (vp_resp _ _ _ e)) hlow
    (fun t => (xiHolo hM).bF _ (vp_in r hx1 hx2 t))
    (fun t => R.le_trans (norm_mul_cI _) ((xiHolo hM).bF' _ (vp_in r hx1 hx2 t))) hgu1
    (fun _ _ e => mul_respects (mul_respects (Xid_respects (vp_resp _ _ _ e)) (eqv_refl cI))
      (inv_resp (Xi_respects (vp_resp _ _ _ e)) _ _))
    hd2 hγe2 hlow2 hB2 hB2' hgu2 hge2 hab ha hb hM1 hu hU hS1 hS1' hd0 hS0 hZ0 hw hw2 hwZ
    (fun s t => norm_vp_sub _ _ _ _ _) (fun _ _ e => vp_resp _ _ _ e) (fun _ _ _ => eqv_refl _) hZt
  exact eqv_trans (intI_congr _ hgu1 _ _ ha hb hk) (of_sub_eqv P)

end Cx

end TDLean.Constructive
