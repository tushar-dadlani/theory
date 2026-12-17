/-
  TDLean.Constructive.CxXiPiece -- **one Backlund piece of a horizontal side, compared with `ξ`**.

  The zero count lives in `w = s/2`, Backlund's pieces in `s`. Scaling by `2`: derivatives along paths
  (`Cx.HasDerivI_scale2`), uniform continuity (`Cx.uci_comp2`, `Cx.uci_cmul2`); `ζ_C` does not depend on
  its domain parameters (`Cx.zetaC_eqv2`). On the `w`-interval `[(x₀ − d)/2, (x₀ + d)/2]` at height `y`
  (`T = 2y`), the clamped `ζ` of the piece, `t ↦ ζ(2t + iT)`, is path data for `xi_side_h`, so
  **`∫ ξ'/ξ = Z + ΔL` with `|Im Z| ≤ (L + 2)π`** (`Cx.xi_piece`), `Z` being the piece's `ζ` integral.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBacklund2
import TDLean.Core.Ring

namespace TDLean.Constructive

-- (core `push_cast` on the piece centres needs a deeper recursion limit than with Mathlib)
set_option maxRecDepth 8192

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem xp_sc_alg (X : Cx) (c d : R) : Eqv ((ofR c * X) * ofR d) (X * ofR (c * d)) :=
  ⟨RE.eqv [c, X.re, X.im, d]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (.var 3)) (.neg (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))) (.const 0)))))
    (e2 := (.add (.mul (.var 1) (.mul (.var 0) (.var 3))) (.neg (.mul (.var 2) (.const 0))))) fun v => by qringc,
  RE.eqv [c, X.re, X.im, d]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (.const 0)) (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))) (.var 3))))
    (e2 := (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.mul (.var 0) (.var 3))))) fun v => by qringc⟩

theorem cm_sub_alg (c X Y : Cx) : Eqv (c * X + -(c * Y)) (c * (X + -Y)) :=
  ⟨RE.eqv [c.re, c.im, X.re, X.im, Y.re, Y.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))))) fun v => by qringc,
  RE.eqv [c.re, c.im, X.re, X.im, Y.re, Y.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4)))))) fun v => by qringc⟩

theorem cm_ass_alg (c X I : Cx) : Eqv ((c * X) * I) (c * (X * I)) :=
  ⟨RE.eqv [c.re, c.im, X.re, X.im, I.re, I.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) fun v => by qringc,
  RE.eqv [c.re, c.im, X.re, X.im, I.re, I.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) fun v => by qringc⟩

/-- `ζ_C` does not depend on its domain parameters. -/
theorem zetaC_eqv2 {j S j' S' : Nat} {s s' : Cx} (h : Eqv s s') (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) (hs' : ZStrip j' s') (hS' : R.Le (norm s') (R.ofQ (mq S')))
    (a' : Apart s' (ofR (R.ofQ 1))) : Eqv (zetaC j S s hs hS a) (zetaC j' S' s' hs' hS' a') :=
  add_respects (inv_resp (add_respects h (eqv_refl _)) _ _) (eta_eqv _ _ _ _ h)

/-- The scale `2`. -/
abbrev qtwo : Q := qr 2 0

theorem qtwo_nonneg : Q.Le 0 qtwo := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg 0)

theorem ofQ_qtwo_mul (t : Q) : R.Eqv (R.ofQ qtwo * R.ofQ t) (R.ofQ (qtwo * t)) :=
  RE.eqv [] (e1 := .mul (.const qtwo) (.const t)) (e2 := .const (qtwo * t)) fun _ => Q.eqv_refl _

theorem qtwo_le {a t : Q} (ha : Q.Le 0 a) (h : Q.Le a t) : Q.Le (qtwo * a) (qtwo * t) :=
  Q.mul_le_mul qtwo_nonneg (Q.le_refl _) ha h

theorem qtwo_step {t t' : Q} {n : Nat} (htt : Q.Le t t') (h : Q.Le (t' + -t) (invSucc (2 * n + 1))) :
    Q.Le (qtwo * t' + -(qtwo * t)) (invSucc n) := by
  have e1 : Q.Eqv (qtwo * t' + -(qtwo * t)) (qtwo * (t' + -t)) := by
    unfold Q.Eqv qtwo qr mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; first | iring | (push_cast; iring)
  have e2 : Q.Eqv (qtwo * invSucc (2 * n + 1)) (invSucc n) := by
    unfold Q.Eqv qtwo qr mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)
  exact Q.le_of_eqv_of_le (Q.eqv_symm e1) (Q.le_trans (Q.mul_le_mul qtwo_nonneg (Q.le_refl _) (Q.sub_nonneg' htt) h)
    (Q.le_of_eqv_of_le (Q.eqv_symm e2) (Q.le_refl _)))

/-- **A derivative along a path, scaled by `2`**: `t ↦ G(2t)` has the derivative `2G'(2t)`. -/
theorem HasDerivI_scale2 {G G' : R → Cx} {a b : Q} {ω : Nat → Nat} (ha0 : Q.Le 0 a)
    (hd : HasDerivI G G' (qtwo * a) (qtwo * b) ω) (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y))
    (hG'e : ∀ x y, R.Eqv x y → Eqv (G' x) (G' y)) :
    HasDerivI (fun t => G (R.ofQ qtwo * t)) (fun t => ofR (R.ofQ qtwo) * G' (R.ofQ qtwo * t)) a b
      (fun k => 2 * ω (2 * k + 1) + 1) := by
  intro k t t' hat htt htb hΔ
  have ht0 : Q.Le 0 t := Q.le_trans ha0 hat
  have d := hd (2 * k + 1) (qtwo * t) (qtwo * t') (qtwo_le ha0 hat) (qtwo_le ht0 htt) (qtwo_le (Q.le_trans ht0 htt) htb)
    (qtwo_step htt hΔ)
  have eR : R.Eqv (R.ofQ (qtwo * t') + -R.ofQ (qtwo * t)) (R.ofQ qtwo * (R.ofQ t' + -R.ofQ t)) :=
    RE.eqv [] (e1 := .add (.const (qtwo * t')) (.neg (.const (qtwo * t))))
      (e2 := .mul (.const qtwo) (.add (.const t') (.neg (.const t)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv qtwo qr mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
        first | iring | (push_cast; iring)
  have e : Eqv (G (R.ofQ qtwo * R.ofQ t') + -G (R.ofQ qtwo * R.ofQ t) +
      -((ofR (R.ofQ qtwo) * G' (R.ofQ qtwo * R.ofQ t)) * ofR (R.ofQ t' + -R.ofQ t)))
      (G (R.ofQ (qtwo * t')) + -G (R.ofQ (qtwo * t)) + -(G' (R.ofQ (qtwo * t)) * ofR (R.ofQ (qtwo * t') + -R.ofQ (qtwo * t)))) :=
    add_respects (add_respects (hGe _ _ (ofQ_qtwo_mul t')) (neg_respects (hGe _ _ (ofQ_qtwo_mul t))))
      (neg_respects (eqv_trans (xp_sc_alg _ _ _) (mul_respects (hG'e _ _ (ofQ_qtwo_mul t))
        (ofR_respects' (R.eqv_symm eR)))))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans d (R.le_of_eqv ?_))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.abs_respects eR) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_of_nonneg (R.ofQ_le qtwo_nonneg)) (R.eqv_refl _))))) ?_
  exact RE.eqv [R.abs (R.ofQ t' + -R.ofQ t)] (e1 := .mul (.const (invSucc (2 * k + 1))) (.mul (.const qtwo) (.var 0)))
    (e2 := .mul (.const (invSucc k)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv qtwo qr mq ofInt invSucc; simp only [mul_num, mul_den]
      first | iring | (push_cast; iring)

theorem abs_qtwo_mul (x : R) : R.Eqv (R.abs (R.ofQ qtwo * x)) (R.ofQ qtwo * R.abs x) :=
  R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le qtwo_nonneg)) (R.eqv_refl _))

theorem qtwo_half (n : Nat) : R.Eqv (R.ofQ qtwo * R.ofQ (invSucc (2 * n + 1))) (R.ofQ (invSucc n)) :=
  RE.eqv [] (e1 := .mul (.const qtwo) (.const (invSucc (2 * n + 1)))) (e2 := .const (invSucc n)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv qtwo qr mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)

/-- **Uniform continuity of `t ↦ g(2t)`.** -/
theorem uci_comp2 {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g (M + M) ω) :
    UCI (fun t => g (R.ofQ qtwo * t)) M (fun k => 2 * ω k + 1) := fun k x y hx hy h =>
  hg k _ _ (R.le_trans (R.le_of_eqv (abs_qtwo_mul x)) (R.le_trans (R.mul_le_mul_ofQ qtwo_nonneg hx)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const qtwo) (.const (mq M))) (e2 := .const (mq (M + M))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv qtwo qr mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))))
    (R.le_trans (R.le_of_eqv (abs_qtwo_mul y)) (R.le_trans (R.mul_le_mul_ofQ qtwo_nonneg hy)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const qtwo) (.const (mq M))) (e2 := .const (mq (M + M))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv qtwo qr mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))))
    (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
      (e1 := .add (.mul (.const qtwo) (.var 0)) (.neg (.mul (.const qtwo) (.var 1))))
      (e2 := .mul (.const qtwo) (.add (.var 0) (.neg (.var 1)))) fun v => by qringc)) (abs_qtwo_mul _)))
      (R.le_trans (R.mul_le_mul_ofQ qtwo_nonneg h) (R.le_of_eqv (qtwo_half _))))

theorem norm_qtwo : R.Eqv (norm (ofR (R.ofQ qtwo))) (R.ofQ qtwo) :=
  R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le qtwo_nonneg))

/-- **Uniform continuity of `2f`.** -/
theorem uci_cmul2 {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) :
    UCI (fun t => ofR (R.ofQ qtwo) * f t) M (fun k => ω (2 * k + 1)) := fun _ x y hx hy h =>
  R.le_of_eqv_of_le (norm_respects (cm_sub_alg _ _ _)) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg (R.le_of_eqv norm_qtwo) (norm_nonneg _)) (R.le_trans (R.mul_le_mul_ofQ qtwo_nonneg (hf _ x y hx hy h))
      (R.le_of_eqv (qtwo_half _)))))

theorem abs_two_le {a : Q} {M : Nat} (h : Q.Le (Q.abs a) (mq M)) : Q.Le (Q.abs (qtwo * a)) (mq (M + M)) := by
  refine Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_mul _ _)) (Q.le_trans (Q.mul_le_mul (Q.abs_nonneg _) (Q.le_refl _)
    (Q.abs_nonneg _) h) ?_)
  unfold Q.Le Q.abs qtwo qr mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega


/-- **`∫ₐᵇ 2G(2t) dt = ∫_{2a}^{2b} G`**, endpoints up to equality. -/
theorem scale_int2 {G : R → Cx} {M MB : Nat} {ω ωB : Nat → Nat} (hg : UCI G (M + M) ω) (hgB : UCI G MB ωB)
    (hge : ∀ x y, R.Eqv x y → Eqv (G x) (G y)) {a b a' b' : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (ha' : Q.Le (Q.abs a') (mq MB)) (hb' : Q.Le (Q.abs b') (mq MB)) (ea : Q.Eqv (qtwo * a) a') (eb : Q.Eqv (qtwo * b) b') :
    Eqv (intI (fun t => ofR (R.ofQ qtwo) * G (R.ofQ qtwo * t)) (uci_cmul2 (uci_comp2 hg)) ha hb) (intI G hgB ha' hb') :=
  eqv_trans (intI_cmul (ofR (R.ofQ qtwo)) (uci_comp2 hg) (uci_cmul2 (uci_comp2 hg)) ha hb)
    (eqv_trans (intI_scale (p := 2) (q := 0) (by omega) hg (uci_comp2 hg) hge ha hb (abs_two_le ha) (abs_two_le hb))
      (intI_endpoints hg hgB hge ea eb (abs_two_le ha) (abs_two_le hb) ha' hb'))

/-! ## One piece -/

section Piece
variable {y x0 : Q} {ST : Nat} (hT : Q.Le (mq 2) (y + y) ∨ Q.Le (mq 2) (-(y + y)))
  (hTS : Q.Le (Q.abs (y + y)) (mq ST)) (hx1 : Q.Le (invSucc 1) x0) (hx2 : Q.Le x0 (mq ST))

/-- The clamped `ζ` of the piece centred at `x₀`, height `2y`. -/
def pzT (s : Cx) : Cx := zT (invSucc_nonneg 3) (fun s hs => (seg_box2 hT hTS hx1 hx2 s hs).1) s
def pzTD (s : Cx) : Cx := zTD (invSucc_nonneg 3) (fun s hs => (seg_box2 hT hTS hx1 hx2 s hs).1) s

/-- The piece data as `HoloR`. -/
def pZH : HoloR (zrect x0 (y + y) 15) (pzT hT hTS hx1 hx2) (pzTD hT hTS hx1 hx2) :=
  zetaHolo (invSucc_nonneg 3) (fun s hs => (seg_box2 hT hTS hx1 hx2 s hs).1) hDB15

/-- The `w`-interval of the piece. -/
abbrev pa (x0 : Q) : Q := (x0 + -pd 15) * invSucc 1
abbrev pb (x0 : Q) : Q := (x0 + pd 15) * invSucc 1

theorem pa_two (x0 : Q) : Q.Eqv (qtwo * pa x0) (x0 + -pd 15) := by
  unfold Q.Eqv qtwo qr pa pd mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; first | iring | (push_cast; iring)
theorem pb_two (x0 : Q) : Q.Eqv (qtwo * pb x0) (x0 + pd 15) := by
  unfold Q.Eqv qtwo qr pb pd mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)
theorem pa_lt_pb (x0 : Q) : Q.Lt (pa x0) (pb x0) := by
  have hd : (0 : Int) < (x0.den : Int) := Int.ofNat_lt.mpr x0.den_pos
  unfold Q.Lt pa pb pd invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast
  have h1 : (x0.num * 256 + -1 * (x0.den : Int)) * 1 < (x0.num * 256 + 1 * (x0.den : Int)) * 1 := by omega
  exact Int.mul_lt_mul_of_pos_right h1 (by omega)

theorem le_of_eqv' {a b : Q} (h : Q.Eqv a b) : Q.Le b a := Q.le_of_eqv_of_le h (Q.le_refl a)
theorem le_of_eqv'' {a b : Q} (h : Q.Eqv a b) : Q.Le a b := Q.le_of_eqv_of_le (Q.eqv_symm h) (Q.le_refl b)

/-- The piece side lies in its box. -/
theorem piece_box (t : R) : Box x0 (y + y) (invSucc 3) (hp (y + y) (x0 + -pd 15) (x0 + pd 15) t) := by
  have hle := Q.le_of_lt (zrect x0 (y + y) 15).hx
  have hpd : Q.Le (pd 15) (invSucc 3) := invSucc_anti (by omega)
  refine ⟨R.le_trans (R.abs_le_of_both ?_ ?_) (R.ofQ_le hpd), R.le_trans (R.le_of_eqv (abs_self_sub _)) (R.ofQ_le (invSucc_nonneg _))⟩
  · exact R.le_trans (R.add_le_add (R.clampQ_hi hle t) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (x0 + pd 15)) (.neg (.const x0))) (e2 := .const (pd 15)) fun v => by qringc))
  · exact R.le_trans (R.le_of_eqv (RE.eqv [R.clampQ (x0 + -pd 15) (x0 + pd 15) t]
      (e1 := .neg (.add (.var 0) (.neg (.const x0)))) (e2 := .add (.const x0) (.neg (.var 0))) fun v => by qringc))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.clampQ_lo _ _ t))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const x0) (.neg (.const (x0 + -pd 15)))) (e2 := .const (pd 15)) fun v => by qringc)))

variable {c : Nat} (hlowZ : ∀ t, R.Le (R.ofQ (invSucc c))
  (norm (pzT hT hTS hx1 hx2 (hp (y + y) (x0 + -pd 15) (x0 + pd 15) t))))

/-- The integrand of the piece in `w`: `2ζ'(2t + 2iy)/ζ(2t + 2iy)`. -/
def zW_uci (M : Nat) : {ω : Nat → Nat //
    UCI (fun t => (ofR (R.ofQ qtwo) * pzTD hT hTS hx1 hx2 (hp (y + y) (x0 + -pd 15) (x0 + pd 15) (R.ofQ qtwo * t))) *
      inv (pzT hT hTS hx1 hx2 (hp (y + y) (x0 + -pd 15) (x0 + pd 15) (R.ofQ qtwo * t))) ⟨c, hlowZ _⟩) M ω} :=
  ⟨_, uci_congr (uci_cmul2 (uci_comp2 (sideU (pZH hT hTS hx1 hx2) hlowZ (M + M)).2)) fun _ => eqv_symm (cm_ass_alg _ _ _)⟩

/-- **The `ζ` integral of the piece in `w`.** -/
abbrev zW {M : Nat} (ha : Q.Le (Q.abs (pa x0)) (mq M)) (hb : Q.Le (Q.abs (pb x0)) (mq M)) : Cx :=
  intI _ (zW_uci hT hTS hx1 hx2 hlowZ M).2 ha hb

/-- **Backlund's bound for the piece in `w`**: `|Im ∫ 2ζ'(2t)/ζ(2t)| ≤ (L + 2)π`. -/
theorem zW_im {M : Nat} (ha : Q.Le (Q.abs (pa x0)) (mq M)) (hb : Q.Le (Q.abs (pb x0)) (mq M)) :
    R.Le (R.abs (zW hT hTS hx1 hx2 hlowZ ha hb).im) (R.ofQ (mq (zLg 15 (zN02 ST) c + 2)) * (R.piHalf + R.piHalf)) := by
  have hg := (sideU (pZH hT hTS hx1 hx2) hlowZ (M + M)).2
  have hgB := (sideU (pZH hT hTS hx1 hx2) hlowZ (ST + 1)).2
  have hge : ∀ x y', R.Eqv x y' → Eqv
      (pzTD hT hTS hx1 hx2 (hp (y + y) (x0 + -pd 15) (x0 + pd 15) x) * inv (pzT hT hTS hx1 hx2 (hp (y + y) (x0 + -pd 15) (x0 + pd 15) x)) ⟨c, hlowZ x⟩)
      (pzTD hT hTS hx1 hx2 (hp (y + y) (x0 + -pd 15) (x0 + pd 15) y') * inv (pzT hT hTS hx1 hx2 (hp (y + y) (x0 + -pd 15) (x0 + pd 15) y')) ⟨c, hlowZ y'⟩) :=
    fun _ _ e => mul_respects ((pZH hT hTS hx1 hx2).eF' (hp_resp _ _ _ e)) (inv_resp ((pZH hT hTS hx1 hx2).eF (hp_resp _ _ _ e)) _ _)
  have e1 := intI_congr (zW_uci hT hTS hx1 hx2 hlowZ M).2 (uci_cmul2 (uci_comp2 hg)) ha hb ha hb fun _ => cm_ass_alg _ _ _
  have bd := zrect_bd2 hTS hx1 hx2
  have e2 := scale_int2 hg hgB hge ha hb bd.x1 bd.x2 (pa_two x0) (pb_two x0)
  exact R.le_trans (R.le_of_eqv (R.abs_respects (eqv_trans e1 e2).2))
    (backlund_piece2 hT hTS hx1 hx2 hlowZ)

theorem pa_nonneg' {x : Q} (h : Q.Le (invSucc 1) x) : Q.Le 0 (pa x) :=
  Q.mul_nonneg (Q.sub_nonneg' (Q.le_trans (invSucc_anti (show 1 ≤ 2 * (8 * 15 + 7) + 1 by omega)) h)) (invSucc_nonneg 1)

/-- **One piece of a horizontal side: `∫ ξ'/ξ = Z + ΔL`**, `Z` the piece's `ζ` integral (`Cx.zW`, bounded by
  `Cx.zW_im`). -/
theorem xi_piece {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {cξ E' : Nat} (hE : 2 * (2 * cξ + 1) + 1 ≤ E')
    (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2) (hlow : ∀ t, R.Le (R.ofQ (invSucc cξ)) (norm (Xi (hp y r.x1 r.x2 t))))
    (hxa : Q.Le r.x1 (pa x0)) (hxb : Q.Le (pb x0) r.x2) (ha : Q.Le (Q.abs (pa x0)) (mq M)) (hb : Q.Le (Q.abs (pb x0)) (mq M))
    {j S k e' S' : Nat} {u ub : Cx} (hu : Eqv (ub * u) (ofR (R.ofQ 1))) (hU : R.Le (norm u) (R.ofQ (mq 1)))
    (hS1 : 1 ≤ S) (hS1' : 1 ≤ S')
    (hw : ∀ s : Q, Q.Le (pa x0) s → Q.Le s (pb x0) → FD (2 * j + 1) S k (hp y r.x1 r.x2 (R.ofQ s)))
    (hw2 : ∀ s : Q, Q.Le (pa x0) s → Q.Le s (pb x0) → LD e' S' (u * (hp y r.x1 r.x2 (R.ofQ s) + -hf)))
    (hwZ : ∀ s : Q, Q.Le (pa x0) s → Q.Le s (pb x0) → R.Le (R.ofQ (mq Z0)) (norm (hp y r.x1 r.x2 (R.ofQ s)))) :
    Eqv (intI (fun t => wF Xi Xid (E' + 1) (hp y r.x1 r.x2 t)) (hp_uci ((xiHolo hM).ucs (E' + 1)).2 hy1 hy2 M) ha hb)
      (zW hT hTS hx1 hx2 hlowZ ha hb +
        (Lxi u (hp y r.x1 r.x2 (R.ofQ (pb x0)))
            ⟨(hw (pb x0) (Q.le_of_lt (pa_lt_pb x0)) (Q.le_refl _)).1, (hw (pb x0) (Q.le_of_lt (pa_lt_pb x0)) (Q.le_refl _)).2.1⟩
            (hw2 (pb x0) (Q.le_of_lt (pa_lt_pb x0)) (Q.le_refl _)) (hwZ (pb x0) (Q.le_of_lt (pa_lt_pb x0)) (Q.le_refl _)) +
          -Lxi u (hp y r.x1 r.x2 (R.ofQ (pa x0)))
            ⟨(hw (pa x0) (Q.le_refl _) (Q.le_of_lt (pa_lt_pb x0))).1, (hw (pa x0) (Q.le_refl _) (Q.le_of_lt (pa_lt_pb x0))).2.1⟩
            (hw2 (pa x0) (Q.le_refl _) (Q.le_of_lt (pa_lt_pb x0))) (hwZ (pa x0) (Q.le_refl _) (Q.le_of_lt (pa_lt_pb x0))))) := by
  have Z := pZH hT hTS hx1 hx2
  have ha0 := pa_nonneg' hx1
  have hzr := Q.le_of_lt (zrect x0 (y + y) 15).hy
  have hd2 := HasDerivI_scale2 ha0 ((hp_derivI (pZH hT hTS hx1 hx2).der (pZH hT hTS hx1 hx2).eF (Q.le_refl _) hzr).sub
    (le_of_eqv' (pa_two x0)) (le_of_eqv'' (pb_two x0))) (fun _ _ e => (pZH hT hTS hx1 hx2).eF (hp_resp _ _ _ e))
    (fun _ _ e => (pZH hT hTS hx1 hx2).eF' (hp_resp _ _ _ e))
  have hB2' : ∀ t, R.Le (norm (ofR (R.ofQ qtwo) * pzTD hT hTS hx1 hx2 (hp (y + y) (x0 + -pd 15) (x0 + pd 15) (R.ofQ qtwo * t))))
      (R.ofQ (mq (2 * (pZH hT hTS hx1 hx2).B'))) := fun t =>
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv norm_qtwo) (norm_nonneg _))
      (R.le_trans (R.mul_le_mul_ofQ qtwo_nonneg ((pZH hT hTS hx1 hx2).bF' _ (hp_in (zrect x0 (y + y) 15) (Q.le_refl _) hzr _)))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const qtwo) (.const (mq (pZH hT hTS hx1 hx2).B')))
          (e2 := .const (mq (2 * (pZH hT hTS hx1 hx2).B'))) fun v => by
            generalize (pZH hT hTS hx1 hx2).B' = B; simp only [RE.ev]; unfold Q.Eqv qtwo qr mq ofInt invSucc
            simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))))
  refine xi_side_h hM hM1 hE hy1 hy2 hlow hxa (pa_lt_pb x0) hxb ha hb hd2
    (fun _ _ e => (pZH hT hTS hx1 hx2).eF (hp_resp _ _ _ (R.mul_respects (R.eqv_refl _) e))) (fun _ => hlowZ _)
    (fun _ => (pZH hT hTS hx1 hx2).bF _ (hp_in (zrect x0 (y + y) 15) (Q.le_refl _) hzr _)) hB2'
    (zW_uci hT hTS hx1 hx2 hlowZ M).2
    (fun _ _ e => mul_respects (mul_respects (eqv_refl _) ((pZH hT hTS hx1 hx2).eF' (hp_resp _ _ _ (R.mul_respects (R.eqv_refl _) e))))
      (inv_resp ((pZH hT hTS hx1 hx2).eF (hp_resp _ _ _ (R.mul_respects (R.eqv_refl _) e))) _ _))
    (j0 := 0) (S0 := Z0) hu hU hS1 hS1' w0_re w0_norm w0_Z hw hw2 hwZ ?_
  intro s h1 h2
  have hs1 := Q.le_trans hxa h1
  have hs2 := Q.le_trans h2 hxb
  have p1 : Q.Le (x0 + -pd 15) (qtwo * s) := Q.le_trans (le_of_eqv' (pa_two x0)) (qtwo_le ha0 h1)
  have p2 : Q.Le (qtwo * s) (x0 + pd 15) := Q.le_trans (qtwo_le (Q.le_trans ha0 h1) h2) (le_of_eqv'' (pb_two x0))
  have pt : Eqv (hp (y + y) (x0 + -pd 15) (x0 + pd 15) (R.ofQ qtwo * R.ofQ s))
      (hp y r.x1 r.x2 (R.ofQ s) + hp y r.x1 r.x2 (R.ofQ s)) :=
    ⟨R.eqv_trans (R.clampQ_respects _ _ (ofQ_qtwo_mul s)) (R.eqv_trans (clamp_self p1 p2) (R.eqv_trans
      (RE.eqv [] (e1 := .const (qtwo * s)) (e2 := .add (.const s) (.const s)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv qtwo qr mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring))
      (R.add_respects (R.eqv_symm (clamp_self hs1 hs2)) (R.eqv_symm (clamp_self hs1 hs2))))),
     R.eqv_symm R.ofQ_add⟩
  unfold pzT
  exact zetaC_eqv2 (eqv_trans (clampSq_eqv (piece_box _)) pt) _ _ _ _ _ _

end Piece

end Cx

end TDLean.Constructive
