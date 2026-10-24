/-
  TDLean.Constructive.CxEFStack -- **EF7b (generic): integrals over stacked rectangles add**.

  Cutting a rectangle at a rational height `y`: `∮_{∂r} F = ∮_{∂r_lo} F + ∮_{∂r_hi} F` (`Cx.rint_vsplit`), the two
  integrals along the cut cancel and each vertical side splits by additivity of `∫` (`Cx.intI_split`) after
  unclamping the parametrisation. Stacking boxes `[x₁, x₂] × [y_k, y_{k+1}]`, `k ≤ N`, by induction: if
  `‖∮_{∂r_k} F − S_k‖ ≤ ε_k` for each box then **`‖∮ over the tall rectangle − Σ S_k‖ ≤ Σ ε_k`** (`Cx.rint_stack`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFAt

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem vsplit_alg (B Rl Rh Tl T Ll Lh : Cx) : Eqv (B + (Rl + Rh) + -T + -(Ll + Lh)) ((B + Rl + -Tl + -Ll) + (Tl + Rh + -T + -Lh)) :=
  ⟨RE.eqv [(B).re, (B).im, (Rl).re, (Rl).im, (Rh).re, (Rh).im, (T).re, (T).im, (Ll).re, (Ll).im, (Lh).re, (Lh).im, (Tl).re, (Tl).im]
      (e1 := (.add (.add (.add (.var 0) (.add (.var 2) (.var 4))) (.neg (.var 6))) (.neg (.add (.var 8) (.var 10)))))
      (e2 := (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 12))) (.neg (.var 8))) (.add (.add (.add (.var 12) (.var 4)) (.neg (.var 6))) (.neg (.var 10)))))
      fun v => by qr2,
   RE.eqv [(B).re, (B).im, (Rl).re, (Rl).im, (Rh).re, (Rh).im, (T).re, (T).im, (Ll).re, (Ll).im, (Lh).re, (Lh).im, (Tl).re, (Tl).im]
      (e1 := (.add (.add (.add (.var 1) (.add (.var 3) (.var 5))) (.neg (.var 7))) (.neg (.add (.var 9) (.var 11)))))
      (e2 := (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 13))) (.neg (.var 9))) (.add (.add (.add (.var 13) (.var 5)) (.neg (.var 7))) (.neg (.var 11)))))
      fun v => by qr2⟩

theorem stk_alg (A B S1 S2 : Cx) : Eqv ((A + B) + -(S1 + S2)) ((A + -S1) + (B + -S2)) :=
  ⟨RE.eqv [(A).re, (A).im, (B).re, (B).im, (S1).re, (S1).im, (S2).re, (S2).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 2) (.neg (.var 6)))))
      fun v => by qr2,
   RE.eqv [(A).re, (A).im, (B).re, (B).im, (S1).re, (S1).im, (S2).re, (S2).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 3) (.neg (.var 7)))))
      fun v => by qr2⟩


/-- `Σ_{k<N} f k`. -/
def csumK (f : Nat → Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | N + 1 => csumK f N + f N

/-- `Σ_{k<N} e k`. -/
def rsumK (e : Nat → R) : Nat → R
  | 0 => R.ofQ 0
  | N + 1 => rsumK e N + e N

/-- The lower part of `r`, cut at `y`. -/
def rcutLo (r : Rct) (y : Q) (h : Q.Lt r.y1 y) : Rct := ⟨r.x1, r.x2, r.y1, y, r.hx, h⟩
/-- The upper part of `r`, cut at `y`. -/
def rcutHi (r : Rct) (y : Q) (h : Q.Lt y r.y2) : Rct := ⟨r.x1, r.x2, y, r.y2, r.hx, h⟩

theorem vp_clampq {x a b a' b' q : Q} (h1 : Q.Le a q) (h2 : Q.Le q b) (h1' : Q.Le a' q) (h2' : Q.Le q b') :
    Eqv (vp x a b (R.ofQ q)) (vp x a' b' (R.ofQ q)) :=
  ⟨R.eqv_refl _, R.eqv_trans (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2))
    (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h1') (R.ofQ_le h2')))⟩

theorem vsplit_comb {B B' Ri Rl Rh T T' Tl Bh Le Ll Lh : Cx} (eB : Eqv B B') (eT : Eqv T T') (eR : Eqv Ri (Rl + Rh))
    (eL : Eqv Le (Ll + Lh)) (eM : Eqv Bh Tl) :
    Eqv (B + Ri + -T + -Le) ((B' + Rl + -Tl + -Ll) + (Bh + Rh + -T' + -Lh)) :=
  eqv_trans (add_respects (add_respects (add_respects (eqv_refl _) eR) (eqv_refl _)) (neg_respects eL))
    (eqv_trans (vsplit_alg _ _ _ _ _ _ _) (add_respects
      (add_respects (add_respects (add_respects eB (eqv_refl _)) (eqv_refl _)) (eqv_refl _))
      (add_respects (add_respects (add_respects (eqv_symm eM) (eqv_refl _)) (neg_respects eT)) (eqv_refl _))))

/-- **`∮_{∂r} F = ∮_{∂r_lo} F + ∮_{∂r_hi} F`** for a cut at height `y`. -/
theorem rint_vsplit {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (r : Rct) {y : Q}
    (h1 : Q.Lt r.y1 y) (h2 : Q.Lt y r.y2) {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)
    (hyM : Q.Le (Q.abs y) (mq M)) :
    Eqv (rint F r hF hM)
      (rint F (rcutLo r y h1) (UCS.mono (fun z hz => ⟨hz.1, hz.2.1, R.le_trans hz.2.2 (R.ofQ_le (Q.le_of_lt h2))⟩) hF)
          ⟨hM.x1, hM.x2, hM.y1, hyM⟩ +
        rint F (rcutHi r y h2) (UCS.mono (fun z hz => ⟨hz.1, R.le_trans (R.ofQ_le (Q.le_of_lt h1)) hz.2.1, hz.2.2⟩) hF)
          ⟨hM.x1, hM.x2, hyM, hM.y2⟩) := by
  have hFl : UCS (rcutLo r y h1).In F ω :=
    UCS.mono (fun z hz => ⟨hz.1, hz.2.1, R.le_trans hz.2.2 (R.ofQ_le (Q.le_of_lt h2))⟩) hF
  have hFh : UCS (rcutHi r y h2).In F ω :=
    UCS.mono (fun z hz => ⟨hz.1, R.le_trans (R.ofQ_le (Q.le_of_lt h1)) hz.2.1, hz.2.2⟩) hF
  have hge : ∀ (x : Q) (a b : Q), ∀ s t : R, R.Eqv s t → Eqv (F (vp x a b s) * cI) (F (vp x a b t) * cI) :=
    fun x a b s t h => mul_respects (hFe (vp_resp x a b h)) (eqv_refl _)
  unfold rint
  refine vsplit_comb (intI_congr _ _ _ _ _ _ fun t => eqv_refl _) (intI_congr _ _ _ _ _ _ fun t => eqv_refl _)
    ?_ ?_ (intI_congr _ _ _ _ _ _ fun t => eqv_refl _)
  · refine eqv_trans (intI_split (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M) (hge r.x2 r.y1 r.y2) hM.y1 hyM hM.y2 h1 h2)
      (add_respects ?_ ?_)
    · exact intI_congr_on _ _ _ _ _ _ (Q.le_of_lt h1) fun q hq1 hq2 =>
        mul_respects (hFe (vp_clampq hq1 (Q.le_trans hq2 (Q.le_of_lt h2)) hq1 hq2)) (eqv_refl _)
    · exact intI_congr_on _ _ _ _ _ _ (Q.le_of_lt h2) fun q hq1 hq2 =>
        mul_respects (hFe (vp_clampq (Q.le_trans (Q.le_of_lt h1) hq1) hq2 hq1 hq2)) (eqv_refl _)
  · refine eqv_trans (intI_split (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M) (hge r.x1 r.y1 r.y2) hM.y1 hyM hM.y2 h1 h2)
      (add_respects ?_ ?_)
    · exact intI_congr_on _ _ _ _ _ _ (Q.le_of_lt h1) fun q hq1 hq2 =>
        mul_respects (hFe (vp_clampq hq1 (Q.le_trans hq2 (Q.le_of_lt h2)) hq1 hq2)) (eqv_refl _)
    · exact intI_congr_on _ _ _ _ _ _ (Q.le_of_lt h2) fun q hq1 hq2 =>
        mul_respects (hFe (vp_clampq (Q.le_trans (Q.le_of_lt h1) hq1) hq2 hq1 hq2)) (eqv_refl _)

/-! ## Stacking -/

theorem rtall_lt {y : Nat → Q} (hy : ∀ k, Q.Lt (y k) (y (k + 1))) : ∀ N, Q.Lt (y 0) (y (N + 1))
  | 0 => hy 0
  | N + 1 => Q.lt_of_le_of_lt (Q.le_of_lt (rtall_lt hy N)) (hy (N + 1))

/-- The box `[x₁, x₂] × [y_k, y_{k+1}]`. -/
def rbox {x1 x2 : Q} (hx : Q.Lt x1 x2) {y : Nat → Q} (hy : ∀ k, Q.Lt (y k) (y (k + 1))) (k : Nat) : Rct :=
  ⟨x1, x2, y k, y (k + 1), hx, hy k⟩
/-- The tall rectangle `[x₁, x₂] × [y₀, y_{N+1}]`. -/
def rtall {x1 x2 : Q} (hx : Q.Lt x1 x2) {y : Nat → Q} (hy : ∀ k, Q.Lt (y k) (y (k + 1))) (N : Nat) : Rct :=
  ⟨x1, x2, y 0, y (N + 1), hx, rtall_lt hy N⟩


theorem y_mono {y : Nat → Q} (hy : ∀ k, Q.Lt (y k) (y (k + 1))) {i : Nat} : ∀ j, i ≤ j → Q.Le (y i) (y j)
  | 0, h => by rw [Nat.le_zero.1 h]; exact Q.le_refl _
  | j + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · exact Q.le_trans (y_mono hy j (Nat.le_of_lt_succ h')) (Q.le_of_lt (hy j))
    · rw [h']; exact Q.le_refl _

section
variable {x1 x2 : Q} (hx : Q.Lt x1 x2) {y : Nat → Q} (hy : ∀ k, Q.Lt (y k) (y (k + 1)))

theorem box_in_tall {k N : Nat} (hk : k ≤ N) {z : Cx} (h : (rbox hx hy k).In z) : (rtall hx hy N).In z :=
  ⟨h.1, R.le_trans (R.ofQ_le (y_mono hy k (Nat.zero_le k))) h.2.1,
    R.le_trans h.2.2 (R.ofQ_le (y_mono hy (N + 1) (Nat.succ_le_succ hk)))⟩

theorem tall_in_tall {N N' : Nat} (hN : N ≤ N') {z : Cx} (h : (rtall hx hy N).In z) : (rtall hx hy N').In z :=
  ⟨h.1, h.2.1, R.le_trans h.2.2 (R.ofQ_le (y_mono hy (N' + 1) (Nat.succ_le_succ hN)))⟩

/-- **Stacking**: errors on the boxes add up on the tall rectangle. -/
theorem rint_stack {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {Ntop : Nat} {ω : Nat → Nat}
    (hF : UCS (rtall hx hy Ntop).In F ω) {M : Nat} (hxM1 : Q.Le (Q.abs x1) (mq M)) (hxM2 : Q.Le (Q.abs x2) (mq M))
    (hyM : ∀ k, k ≤ Ntop + 1 → Q.Le (Q.abs (y k)) (mq M)) (S : Nat → Cx) (ε : Nat → R)
    (hbox : ∀ k (hk : k ≤ Ntop), R.Le (norm (rint F (rbox hx hy k) (UCS.mono (fun z h => box_in_tall hx hy hk h) hF)
      ⟨hxM1, hxM2, hyM k (Nat.le_succ_of_le hk), hyM (k + 1) (Nat.succ_le_succ hk)⟩ + -S k)) (ε k)) :
    ∀ N (hN : N ≤ Ntop), R.Le (norm (rint F (rtall hx hy N) (UCS.mono (fun z h => tall_in_tall hx hy hN h) hF)
      ⟨hxM1, hxM2, hyM 0 (Nat.zero_le _), hyM (N + 1) (Nat.succ_le_succ hN)⟩ + -csumK S (N + 1))) (rsumK ε (N + 1))
  | 0, hN => by
    have h := hbox 0 hN
    refine R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (neg_respects ?_)))) (R.le_trans h ?_)
    · exact zadd_alg (S 0)
    · exact R.le_of_eqv (RE.eqv [ε 0] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrpr)
  | N + 1, hN => by
    have ih := rint_stack hFe hF hxM1 hxM2 hyM S ε hbox N (Nat.le_of_succ_le hN)
    have hb := hbox (N + 1) hN
    have e := rint_vsplit hFe (rtall hx hy (N + 1)) (y := y (N + 1)) (rtall_lt hy N) (hy (N + 1))
      (UCS.mono (fun z h => tall_in_tall hx hy hN h) hF)
      ⟨hxM1, hxM2, hyM 0 (Nat.zero_le _), hyM (N + 1 + 1) (Nat.succ_le_succ hN)⟩ (hyM (N + 1) (Nat.le_succ_of_le hN))
    refine R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (add_respects e (eqv_refl _)) (stk_alg _ _ _ _))))
      (R.le_trans (norm_add_le _ _) (R.add_le_add ih hb))

end

end Cx

end TDLean.Constructive
