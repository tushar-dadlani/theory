/-
  TDLean.Constructive.CxWindLoop -- **W1402b: the winding integral of a rectangle as a count of quarter turns**
  (move 21, explicit formula, step E7c-ii-6).

  UNCONDITIONAL, generic. For `F` holomorphic on a rectangle (`Cx.HoloR`) with `|F| ≥ 1/(c+1)` on the boundary
  (`Cx.BdLowF`), and each of the four sides split into half-plane pieces (`Cx.SideOK`, W1402a):
  * `Cx.side_hp`, `Cx.side_vp`: the side integrals of the winding integrand `wF = F'·kern₀(F)` are
    `log(i^{q_last}F(end)) − log(i^{q₀}F(start)) − i(π/2)·D_side` (`Cx.side_half`, with `kern₀(F) = 1/F` on the
    boundary, `Cx.kern0_inv`);
  * at the four corners the sides meet with quarter steps `d₁ … d₄` (`Cx.junction`), and all the logarithms
    cancel: **`Cx.wind_half`**: `∮_{∂r} F'/F = −i(π/2)·(D_B + D_R − D_T − D_L + d₁ + d₂ + d₃ + d₄)`;
  * **`Cx.wind_count`**: if that integer is `−4N`, the winding integral is `2πi·N` -- the count datum `hcount` of
    `Cx.CData` (W770), from a list of directions and rational breakpoints, with no argument evaluated.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindHalf
import TDLean.Constructive.CxArgPrin
import TDLean.Constructive.CxRgtWeight
import TDLean.Constructive.CxLineCount
import TDLean.Constructive.CxWinding
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem LD_resp {e S : Nat} {z w : Cx} (h : LD e S z) (hz : Eqv z w) : LD e S w :=
  ⟨R.le_trans h.1 (R.le_of_eqv hz.1), R.le_trans (R.le_of_eqv (norm_respects (eqv_symm hz))) h.2⟩

section Loop
variable {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat}
  (hE : 2 * (2 * c + 1) + 1 ≤ E')

include hM1 hE in
/-- **A horizontal side of half-plane pieces.** -/
theorem side_hp {y : Q} (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2)
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (hp y r.x1 r.x2 t)))) {e S q : Nat} {rest : List (Q × Nat)}
    (hS : SideOK (fun t => F (hp y r.x1 r.x2 t)) e S r.x1 q rest r.x2) :
    Eqv (intI (fun t => wF F F' (E' + 1) (hp y r.x1 r.x2 t)) (hp_uci (h.ucs (E' + 1)).2 hy1 hy2 M) hM.x1 hM.x2)
      ((lgD e S _ (SideOK_end rest _ q _ hS) + -lgD e S _ (SideOK_start rest _ q _ hS)) + -Yq (dsumQ q rest)) := by
  have hk' : ∀ t, Eqv (wF F F' (E' + 1) (hp y r.x1 r.x2 t))
      (F' (hp y r.x1 r.x2 t) * inv (F (hp y r.x1 r.x2 t)) ⟨c, hlow t⟩) :=
    fun t => mul_respects (eqv_refl _) (kern0_inv hE (hlow t))
  have hgu1 := uci_congr (hp_uci (h.ucs (E' + 1)).2 hy1 hy2 M) hk'
  have Sd := side_half (γ := fun t => F (hp y r.x1 r.x2 t)) (γ' := fun t => F' (hp y r.x1 r.x2 t))
    (fun _ _ e => h.eF (hp_resp _ _ _ e)) hlow (fun t => h.bF _ (hp_in r hy1 hy2 t))
    (fun t => h.bF' _ (hp_in r hy1 hy2 t)) hgu1
    (fun _ _ e => mul_respects (h.eF' (hp_resp _ _ _ e)) (inv_resp (h.eF (hp_resp _ _ _ e)) _ _)) hM1
    (hp_uci h.uF hy1 hy2 M) rest r.x1 q r.x2 hS (hp_derivI h.der h.eF hy1 hy2) hM.x1 hM.x2
  exact eqv_trans (intI_congr _ hgu1 _ _ hM.x1 hM.x2 hk') Sd

include hM1 hE in
/-- **A vertical side of half-plane pieces** (the integrand carries `dz = i dt`). -/
theorem side_vp {x : Q} (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2)
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (vp x r.y1 r.y2 t)))) {e S q : Nat} {rest : List (Q × Nat)}
    (hS : SideOK (fun t => F (vp x r.y1 r.y2 t)) e S r.y1 q rest r.y2) :
    Eqv (intI (fun t => wF F F' (E' + 1) (vp x r.y1 r.y2 t) * cI) (vp_uci (h.ucs (E' + 1)).2 hx1 hx2 M) hM.y1 hM.y2)
      ((lgD e S _ (SideOK_end rest _ q _ hS) + -lgD e S _ (SideOK_start rest _ q _ hS)) + -Yq (dsumQ q rest)) := by
  have hk' : ∀ t, Eqv (wF F F' (E' + 1) (vp x r.y1 r.y2 t) * cI)
      ((F' (vp x r.y1 r.y2 t) * cI) * inv (F (vp x r.y1 r.y2 t)) ⟨c, hlow t⟩) :=
    fun t => eqv_trans (mul_respects (mul_respects (eqv_refl _) (kern0_inv hE (hlow t))) (eqv_refl _)) (ci_alg _ _)
  have hgu1 := uci_congr (vp_uci (h.ucs (E' + 1)).2 hx1 hx2 M) hk'
  have Sd := side_half (γ := fun t => F (vp x r.y1 r.y2 t)) (γ' := fun t => F' (vp x r.y1 r.y2 t) * cI)
    (fun _ _ e => h.eF (vp_resp _ _ _ e)) hlow (fun t => h.bF _ (vp_in r hx1 hx2 t))
    (fun t => R.le_trans (norm_mul_cI _) (h.bF' _ (vp_in r hx1 hx2 t))) hgu1
    (fun _ _ e => mul_respects (mul_respects (h.eF' (vp_resp _ _ _ e)) (eqv_refl cI))
      (inv_resp (h.eF (vp_resp _ _ _ e)) _ _)) hM1
    (vp_uci0 h.uF hx1 hx2 M) rest r.y1 q r.y2 hS (vp_derivI h.der h.eF hx1 hx2) hM.y1 hM.y2
  exact eqv_trans (intI_congr _ hgu1 _ _ hM.y1 hM.y2 hk') Sd

theorem loop_alg (LBe LBs LRe LRs LTe LTs LLe LLs YB YR YT YL Y1 Y2 Y3 Y4 : Cx)
    (h1 : Eqv (LRs + -LBe) Y1) (h2 : Eqv (LTe + -LRe) Y2) (h3 : Eqv (LLe + -LTs) Y3) (h4 : Eqv (LBs + -LLs) Y4) :
    Eqv (((LBe + -LBs) + -YB) + ((LRe + -LRs) + -YR) + -((LTe + -LTs) + -YT) + -((LLe + -LLs) + -YL))
      (-(YB + YR + -YT + -YL + Y1 + Y2 + Y3 + Y4)) := by
  refine eqv_trans ?_ (neg_respects (add_respects (add_respects (add_respects (add_respects (eqv_refl _) h1) h2) h3) h4))
  exact CE.eqv [LBe, LBs, LRe, LRs, LTe, LTs, LLe, LLs, YB, YR, YT, YL]
    (e1 := .add (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 8)))
      (.add (.add (.var 2) (.neg (.var 3))) (.neg (.var 9))))
      (.neg (.add (.add (.var 4) (.neg (.var 5))) (.neg (.var 10)))))
      (.neg (.add (.add (.var 6) (.neg (.var 7))) (.neg (.var 11)))))
    (e2 := .neg (.add (.add (.add (.add (.add (.add (.add (.var 8) (.var 9)) (.neg (.var 10))) (.neg (.var 11)))
      (.add (.var 3) (.neg (.var 0)))) (.add (.var 4) (.neg (.var 2)))) (.add (.var 6) (.neg (.var 5))))
      (.add (.var 1) (.neg (.var 7)))))
    (fun v => by cering) (fun v => by cering)

theorem Yq_lin (a b c d e f g k : Int) :
    Eqv (Yq a + Yq b + -Yq c + -Yq d + Yq e + Yq f + Yq g + Yq k) (Yq (a + b - c - d + e + f + g + k)) :=
  ⟨RE.eqv [] (e1 := .add (.add (.add (.add (.add (.add (.add (.const 0) (.const 0)) (.neg (.const 0))) (.neg (.const 0)))
      (.const 0)) (.const 0)) (.const 0)) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide,
    RE.eqv [R.piHalf]
      (e1 := .add (.add (.add (.add (.add (.add (.add (.mul (.const (ofInt a)) (.var 0)) (.mul (.const (ofInt b)) (.var 0)))
        (.neg (.mul (.const (ofInt c)) (.var 0)))) (.neg (.mul (.const (ofInt d)) (.var 0))))
        (.mul (.const (ofInt e)) (.var 0))) (.mul (.const (ofInt f)) (.var 0))) (.mul (.const (ofInt g)) (.var 0)))
        (.mul (.const (ofInt k)) (.var 0)))
      (e2 := .mul (.const (ofInt (a + b - c - d + e + f + g + k))) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
        push_cast; iring⟩

include hM1 hE in
/-- **The winding integral from half-plane pieces**: `∮ F'/F = −i(π/2)·D_loop`. -/
theorem wind_half (hlow : BdLowF r F c) {e S : Nat}
    {qB qR qT qL : Nat} {rB rR rT rL : List (Q × Nat)}
    (hB : SideOK (fun t => F (hp r.y1 r.x1 r.x2 t)) e S r.x1 qB rB r.x2)
    (hR : SideOK (fun t => F (vp r.x2 r.y1 r.y2 t)) e S r.y1 qR rR r.y2)
    (hT : SideOK (fun t => F (hp r.y2 r.x1 r.x2 t)) e S r.x1 qT rT r.x2)
    (hL : SideOK (fun t => F (vp r.x1 r.y1 r.y2 t)) e S r.y1 qL rL r.y2)
    {d1 d2 d3 d4 : Int} (h1 : qstep (lastQ qB rB) qR = some d1) (h2 : qstep (lastQ qR rR) (lastQ qT rT) = some d2)
    (h3 : qstep qT (lastQ qL rL) = some d3) (h4 : qstep qL qB = some d4) :
    Eqv (windI h (E' + 1) hM)
      (-Yq (dsumQ qB rB + dsumQ qR rR - dsumQ qT rT - dsumQ qL rL + d1 + d2 + d3 + d4)) := by
  have lx := Q.le_of_lt r.hx
  have ly := Q.le_of_lt r.hy
  have SB := side_hp h hM hM1 hE (Q.le_refl _) ly (fun t => (hlow t).1) hB
  have ST := side_hp h hM hM1 hE ly (Q.le_refl _) (fun t => (hlow t).2.1) hT
  have SL := side_vp h hM hM1 hE (Q.le_refl _) lx (fun t => (hlow t).2.2.1) hL
  have SR := side_vp h hM hM1 hE lx (Q.le_refl _) (fun t => (hlow t).2.2.2) hR
  -- the corners
  have c21 := h.eF (corner r lx (Q.le_refl _) (Q.le_refl _) ly)
  have c22 := h.eF (corner r lx (Q.le_refl _) ly (Q.le_refl _))
  have c11 := h.eF (corner r (Q.le_refl _) lx (Q.le_refl _) ly)
  have c12 := h.eF (corner r (Q.le_refl _) lx ly (Q.le_refl _))
  have eB := SideOK_end rB _ qB _ hB
  have sB := SideOK_start rB _ qB _ hB
  have eR := SideOK_end rR _ qR _ hR
  have sR := SideOK_start rR _ qR _ hR
  have eT := SideOK_end rT _ qT _ hT
  have sT := SideOK_start rT _ qT _ hT
  have eL := SideOK_end rL _ qL _ hL
  have sL := SideOK_start rL _ qL _ hL
  have eB' := LD_resp eB (mul_respects (eqv_refl _) c21)
  have J1 := junction h1 eB' sR
  have eT' := LD_resp eT (mul_respects (eqv_refl _) c22)
  have J2 := junction h2 eR eT'
  have sT' := LD_resp sT (mul_respects (eqv_refl _) c12)
  have J3 := junction h3 sT' eL
  have sB' := LD_resp sB (mul_respects (eqv_refl _) c11)
  have J4 := junction h4 sL sB'
  have K1 : Eqv (lgD e S _ sR + -lgD e S _ eB) (Yq d1) :=
    eqv_trans (add_respects (eqv_refl _) (neg_respects (lg_resp _ _ (mul_respects (eqv_refl _) c21)))) J1
  have K2 : Eqv (lgD e S _ eT + -lgD e S _ eR) (Yq d2) :=
    eqv_trans (add_respects (lg_resp _ _ (mul_respects (eqv_refl _) c22)) (eqv_refl _)) J2
  have K3 : Eqv (lgD e S _ eL + -lgD e S _ sT) (Yq d3) :=
    eqv_trans (add_respects (eqv_refl _) (neg_respects (lg_resp _ _ (mul_respects (eqv_refl _) c12)))) J3
  have K4 : Eqv (lgD e S _ sB + -lgD e S _ sL) (Yq d4) :=
    eqv_trans (add_respects (lg_resp _ _ (mul_respects (eqv_refl _) c11)) (eqv_refl _)) J4
  show Eqv (rint (wF F F' (E' + 1)) r (h.ucs (E' + 1)).2 hM) _
  unfold rint
  refine eqv_trans (add_respects (add_respects (add_respects SB SR) (neg_respects ST)) (neg_respects SL)) ?_
  refine eqv_trans (loop_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K1 K2 K3 K4) (neg_respects (Yq_lin _ _ _ _ _ _ _ _))

end Loop

/-- `−i(π/2)(−4N) = 2πi N`. -/
theorem yq_count (N : Nat) : Eqv (-Yq (-(4 * (N : Int)))) (c2pi * ofR (R.ofQ (mq N))) := by
  have hπ := R.pi_eq_four_arctan_one
  have hH := R.two_arctan_one
  constructor
  · show R.Eqv (-R.ofQ 0) (R.ofQ 0 * R.ofQ (mq N) + -((R.ofQ 2 * R.pi) * R.ofQ 0))
    exact RE.eqv [R.pi] (e1 := .neg (.const 0))
      (e2 := .add (.mul (.const 0) (.const (mq N))) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0)))) fun v => by qrc
  · show R.Eqv (-(R.ofQ (ofInt (-(4 * (N : Int)))) * R.piHalf)) (R.ofQ 0 * R.ofQ 0 + (R.ofQ 2 * R.pi) * R.ofQ (mq N))
    refine R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hH))) (R.eqv_trans ?_
      (R.add_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hπ)) (R.eqv_refl _))))
    generalize R.arctan (R.ofQ 1) = A
    exact RE.eqv [A] (e1 := .neg (.mul (.const (ofInt (-(4 * (N : Int))))) (.add (.var 0) (.var 0))))
      (e2 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.mul (.const 4) (.var 0))) (.const (mq N))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
          show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]
        push_cast; iring

/-- **The count**: half-plane pieces whose quarter steps add up to `−4N` give `∮ F'/F = 2πi N`. -/
theorem wind_count {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat}
    (hE : 2 * (2 * c + 1) + 1 ≤ E') (hlow : BdLowF r F c) {e S : Nat}
    {qB qR qT qL : Nat} {rB rR rT rL : List (Q × Nat)}
    (hB : SideOK (fun t => F (hp r.y1 r.x1 r.x2 t)) e S r.x1 qB rB r.x2)
    (hR : SideOK (fun t => F (vp r.x2 r.y1 r.y2 t)) e S r.y1 qR rR r.y2)
    (hT : SideOK (fun t => F (hp r.y2 r.x1 r.x2 t)) e S r.x1 qT rT r.x2)
    (hL : SideOK (fun t => F (vp r.x1 r.y1 r.y2 t)) e S r.y1 qL rL r.y2)
    {d1 d2 d3 d4 : Int} (h1 : qstep (lastQ qB rB) qR = some d1) (h2 : qstep (lastQ qR rR) (lastQ qT rT) = some d2)
    (h3 : qstep qT (lastQ qL rL) = some d3) (h4 : qstep qL qB = some d4) {N : Nat}
    (hN : dsumQ qB rB + dsumQ qR rR - dsumQ qT rT - dsumQ qL rL + d1 + d2 + d3 + d4 = -(4 * (N : Int))) :
    Eqv (windI h (E' + 1) hM) (c2pi * ofR (R.ofQ (mq N))) := by
  have w := wind_half h hM hM1 hE hlow hB hR hT hL h1 h2 h3 h4
  rw [hN] at w
  exact eqv_trans w (yq_count N)

end Cx

end TDLean.Constructive
