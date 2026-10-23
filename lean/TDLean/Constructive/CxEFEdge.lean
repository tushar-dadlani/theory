/-
  TDLean.Constructive.CxEFEdge -- **EF6b: `|ζ|` bounded below on the four edges of a box in the strip**.

  For a box `r = [x₁, x₂] × [y₁, y₂]` with `0 < x₁ ≤ 1/2`, `9/8 ≤ x₂ ≤ 17/10` and `2(Z₀+1) ≤ y₁ < y₂ ≤ T′`:
  * the right edge `Re s = x₂ ≥ 9/8`: the Euler product (`Cx.zC_right`);
  * the horizontal edges, on lines where `|ζ| ≥ 1/(c+1)` for `1/2 ≤ Re s ≤ 17/10` (`Cx.HLine`, given by
    `Cx.zC_line`): directly where `Re s ≥ 1/2`, and through `ζ(1 − s)` on the conjugate line where `Re s ≤ 1/2`
    (`Cx.refl_low`), split by `R.le_cases` with no sign decision (`Cx.edge_hz`);
  * the left edge `Re s = x₁ ≤ 1/(4X+4)`: `1 − s` lies in the log⁹ zero-free region (`Cx.zeta_low_reg`), then
    `Cx.refl_low` (`Cx.edge_left`).
  **`Cx.zeta_onBd`**: `|ζ| ≥ 1/(K+1)` on `∂r`, `K` explicit.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFRefl

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- A line `Im s = y` on which `|ζ| ≥ 1/(c+1)` for `1/2 ≤ Re s ≤ 17/10`. -/
abbrev HLine (y : Q) (c : Nat) : Prop :=
  ∀ s : Cx, R.Eqv s.im (R.ofQ y) → R.Le (R.ofQ (invSucc 1)) s.re → R.Le s.re (R.ofQ s17) →
    ∀ {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))),
      R.Le (R.ofQ (invSucc c)) (norm (zetaC j S s hs hS a))

theorem HLine.mono {y : Q} {c c' : Nat} (h : HLine y c) (hc : c ≤ c') : HLine y c' :=
  fun s h1 h2 h3 _ _ hs hS a => R.le_trans (R.ofQ_le (invSucc_anti hc)) (h s h1 h2 h3 hs hS a)

/-- **The conjugate line** `Im s = −y`. -/
theorem HLine.cj {y : Q} {c : Nat} (h : HLine y c) {s : Cx} (him : R.Eqv s.im (-R.ofQ y))
    (hre1 : R.Le (R.ofQ (invSucc 1)) s.re) (hre2 : R.Le s.re (R.ofQ s17)) {j S : Nat} (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc c)) (norm (zetaC j S s hs hS a)) := by
  have hS' : R.Le (norm (conj s)) (R.ofQ (mq S)) := R.le_of_eqv_of_le (cj_norm s) hS
  have a' : Apart (conj s) (ofR (R.ofQ 1)) :=
    ⟨a.k, R.le_of_le_of_eqv a.bound (R.eqv_symm (R.eqv_trans (norm_respects (eqv_symm (cj_sub1 s))) (cj_norm _)))⟩
  have hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 15)) (s.re + R.ofQ (mq 4)) :=
    R.le_trans (cle (a := 1 + invSucc 15) (b := invSucc 1 + mq 4) (fun _ => rfl) (fun _ => rfl)
      (by unfold Q.Le invSucc mq ofInt; decide)) (R.add_le_add hre1 (R.le_refl _))
  have hc := h (conj s) (R.eqv_trans (R.neg_respects him) (RE.eqv [] (e1 := .neg (.neg (.const y))) (e2 := .const y)
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; ring)) hre1 hre2
    (j := j) (S := S) hs hS' a'
  exact R.le_of_le_of_eqv hc (zetaC_norm_conj hs hS a hs hS' a' hσ)

theorem le_mul_one {a b : Nat} (hb : 1 ≤ b) : a ≤ b * a := by
  have h := Nat.mul_le_mul_right a hb
  rwa [Nat.one_mul] at h

theorem le_RC (j S c : Nat) : c ≤ RC j S c := by
  have hGB : 1 ≤ GamB (2 * j + 1) S := by unfold GamB; omega
  have hX : 1 ≤ E1 ^ (8 * 1) * E1 ^ (2 * gK2 1 (S + 1)) := Nat.mul_pos (Nat.pow_pos E1_pos) (Nat.pow_pos E1_pos)
  unfold RC
  generalize GamB (2 * j + 1) S = B at hGB ⊢
  generalize E1 ^ (8 * 1) * E1 ^ (2 * gK2 1 (S + 1)) = X at hX ⊢
  have h1 : c + 1 ≤ (c + 1) * (c + 1) := le_mul_one (Nat.succ_pos c)
  have h2 : (c + 1) * (c + 1) ≤ 2 * ((c + 1) * (c + 1)) := le_mul_one (by decide)
  generalize 2 * ((c + 1) * (c + 1)) = P at h2 ⊢
  generalize (c + 1) * (c + 1) = C2 at h1 h2
  have h3 := le_mul_one (a := P) hX
  have h4 := le_mul_one (a := X * P) (Nat.mul_pos hGB hGB)
  generalize X * P = XP at h3 h4 ⊢
  generalize B * B * XP = N at h4 ⊢
  omega

/-- `1 − u` from `u ≡ 1 − s`: real part. -/
theorem one_sub_re {u s : Cx} (hu : Eqv u (ofR (R.ofQ 1) + -s)) : R.Eqv u.re (R.ofQ 1 + -s.re) := hu.1

theorem one_sub_im {u s : Cx} {y : Q} (hu : Eqv u (ofR (R.ofQ 1) + -s)) (him : R.Eqv s.im (R.ofQ y)) :
    R.Eqv u.im (-R.ofQ y) :=
  R.eqv_trans hu.2 (R.eqv_trans (RE.eqv [s.im] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
    fun v => by qrpr) (R.neg_respects him))

/-- `Re(1 − s) ≥ 1/2` from `Re s ≤ 1/2`. -/
theorem one_sub_half {x : R} (h : R.Le x (R.ofQ (invSucc 1))) : R.Le (R.ofQ (invSucc 1)) (R.ofQ 1 + -x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1))))
    fun v => by qrpr; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h))

/-- `Re(1 − s) ≤ 17/10` from `Re s ≥ 0`. -/
theorem one_sub_s17 {x : R} (h : R.Le (R.ofQ 0) x) : R.Le (R.ofQ 1 + -x) (R.ofQ s17) :=
  R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h)) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun v => by qrpr; decide))
    (R.ofQ_le (by unfold Q.Le s17; decide)))

/-- **A horizontal edge**: `|ζ(s)| ≥ 1/(RC+1)` on `Im s = y`, `1/(j+1) ≤ Re s ≤ 17/10`. -/
theorem edge_hz {y : Q} {c j S : Nat} (hL : HLine y c) (hy : Q.Le (mq (2 * (Z0 + 1))) y) {s : Cx}
    (him : R.Eqv s.im (R.ofQ y)) (hj : R.Le (R.ofQ (invSucc j)) s.re) (hre : R.Le s.re (R.ofQ s17))
    (hS : R.Le (norm s) (R.ofQ (mq S))) {j' S' : Nat} (hs : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S')))
    (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc (RC j S c))) (norm (zetaC j' S' s hs hS' a)) := by
  have hs0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg j)) hj
  refine R.le_cases (s.re + -R.ofQ (invSucc 1)) (fun h1 => ?_) (fun h2 => ?_)
  · have hh := le_of_sub_le0 h1
    have hY : R.Le (R.ofQ (mq (2 * (Z0 + 1)))) (R.abs s.im) :=
      R.le_trans (R.ofQ_le hy) (R.le_trans (R.le_of_eqv (R.eqv_symm him)) (R.le_abs_self' _))
    refine refl_low hj hh hS hY (fun u hu hs1 hS1 a1 => ?_) hs hS' a
    exact hL.cj (one_sub_im hu him) (R.le_trans (one_sub_half hh) (R.le_of_eqv (R.eqv_symm (one_sub_re hu))))
      (R.le_trans (R.le_of_eqv (one_sub_re hu)) (one_sub_s17 hs0)) hs1 hS1 a1
  · exact R.le_trans (R.ofQ_le (invSucc_anti (le_RC j S c))) (hL s him (ge_of_sub_ge0 h2) hre hs hS' a)

/-- **The left edge**: `|ζ(s)| ≥ 1/(RC+1)` on `Re s = x₁ ≤ 1/(4X+4)`, `2(Z₀+1) ≤ Im s ≤ T′`. -/
theorem edge_left {x1 : Q} {j S T' cL : Nat} (hc : 8 * zXT T' + 11 ≤ cL) (hj : Q.Le (invSucc j) x1) (hxh : Q.Le x1 (invSucc 1))
    (hxL : Q.Le x1 (invSucc (4 * zXT T' + 3))) (hST : S ≤ 2 * T' + 2) {s : Cx} (hre : R.Eqv s.re (R.ofQ x1))
    (hy1 : R.Le (R.ofQ (mq (2 * (Z0 + 1)))) s.im) (hy2 : R.Le s.im (R.ofQ (mq T')))
    (hS : R.Le (norm s) (R.ofQ (mq S))) {j' S' : Nat} (hs : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S')))
    (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc (RC j S cL))) (norm (zetaC j' S' s hs hS' a)) := by
  have hpos : R.Le (R.ofQ 0) s.im :=
    R.le_trans (R.ofQ_le (ofInt_nonneg _)) hy1
  have habs : R.Eqv (R.abs s.im) s.im := R.abs_of_nonneg hpos
  have hY : R.Le (R.ofQ (mq (2 * (Z0 + 1)))) (R.abs s.im) := R.le_trans hy1 (R.le_of_eqv (R.eqv_symm habs))
  refine refl_low (R.le_trans (R.ofQ_le hj) (R.le_of_eqv (R.eqv_symm hre))) (R.le_trans (R.le_of_eqv hre)
    (R.ofQ_le hxh)) hS hY (fun u hu hs1 hS1 a1 => ?_) hs hS' a
  have hau : R.Eqv (R.abs u.im) s.im :=
    R.eqv_trans (R.abs_respects hu.2) (R.eqv_trans (abs_im_one_sub s) habs)
  have ht1 : R.Le (R.ofQ 1) (R.abs u.im) :=
    R.le_trans (R.ofQ_le (Q.le_trans (show Q.Le 1 (mq 1) by unfold Q.Le mq ofInt; decide)
      (mq_le_of (show 1 ≤ 2 * (Z0 + 1) by omega))))
      (R.le_trans hy1 (R.le_of_eqv (R.eqv_symm hau)))
  have htT : R.Le (R.abs u.im) (R.ofQ (mq T')) := R.le_trans (R.le_of_eqv hau) hy2
  have hur : R.Eqv u.re (R.ofQ 1 + -R.ofQ x1) := R.eqv_trans (one_sub_re hu) (R.add_respects (R.eqv_refl _) (R.neg_respects hre))
  have hσ1 : R.Le (R.ofQ 1 + -R.ofQ (invSucc (4 * zXT T' + 3))) u.re :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hxL))) (R.le_of_eqv (R.eqv_symm hur))
  have hu1 : ZStrip 1 u :=
    R.le_trans (one_sub_half (R.ofQ_le hxh)) (R.le_of_eqv (R.eqv_symm hur))
  have huS : R.Le (norm u) (R.ofQ (mq (zS T'))) := by
    refine R.le_trans (R.le_of_eqv (norm_respects hu)) (R.le_trans (norm_add_le _ _) (R.le_trans
      (R.add_le_add norm_one_le (R.le_of_eqv_of_le (norm_neg _) hS)) (R.le_trans (R.le_of_eqv (mq_addR 1 S))
        (mq_cast_le (by unfold zS; omega)))))
  have l := zeta_low_reg T' ht1 htT hσ1 hu1 huS
  exact R.le_trans (R.ofQ_le (invSucc_anti hc)) (R.le_of_le_of_eqv l (norm_respects (zetaC_eqv2 (eqv_refl u) _ _ _ _ _ _)))

/-- Points of a box in `[0, 2] × [0, T′]` have `‖s‖ ≤ T′ + 2`. -/
theorem norm_box {r : Rct} {T' : Nat} (h0x : Q.Le 0 r.x1) (hx2 : Q.Le r.x2 (mq 2)) (h0y : Q.Le 0 r.y1)
    (hy2 : Q.Le r.y2 (mq T')) {s : Cx} (hs : r.In s) : R.Le (norm s) (R.ofQ (mq (T' + 2))) := by
  have hre := abs_btw hs.1.1 hs.1.2 (Q.le_trans (show Q.Le (-mq 2) 0 by unfold Q.Le mq ofInt; decide) h0x) hx2
  have him := abs_btw hs.2.1 hs.2.2 (Q.le_trans (show Q.Le (-mq T') 0 by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega) h0y) hy2
  have h := R.le_trans (R.add_le_add hre him) (R.le_of_eqv (mq_addR 2 T'))
  rw [Nat.add_comm] at h
  exact h

/-- The constant of `Cx.zeta_onBd`. -/
abbrev KZb (j T' c : Nat) : Nat := RC j (T' + 2) (c + (8 * zXT T' + 11)) + zK 7

/-- **`|ζ| ≥ 1/(K+1)` on the boundary of the box.** -/
theorem zeta_onBd (r : Rct) {c j T' : Nat} (hL1 : HLine r.y1 c) (hL2 : HLine r.y2 c)
    (hj : Q.Le (invSucc j) r.x1) (hxh : Q.Le r.x1 (invSucc 1)) (hxL : Q.Le r.x1 (invSucc (4 * zXT T' + 3)))
    (hx2 : Q.Le (1 + invSucc 7) r.x2) (hx2' : Q.Le r.x2 s17)
    (hy1 : Q.Le (mq (2 * (Z0 + 1))) r.y1) (hy2 : Q.Le r.y2 (mq T')) :
    OnBd r (fun x => ∀ {j' S' : Nat} (hs : ZStrip j' x) (hS : R.Le (norm x) (R.ofQ (mq S')))
      (a : Apart x (ofR (R.ofQ 1))), R.Le (R.ofQ (invSucc (KZb j T' c))) (norm (zetaC j' S' x hs hS a))) := by
  have h0x : Q.Le 0 r.x1 := Q.le_trans (invSucc_nonneg j) hj
  have hx22 : Q.Le r.x2 (mq 2) := Q.le_trans hx2' (by unfold Q.Le s17 mq ofInt; decide)
  have h0y : Q.Le 0 r.y1 := Q.le_trans (ofInt_nonneg _) hy1
  have hyy : Q.Le (mq (2 * (Z0 + 1))) r.y2 := Q.le_trans hy1 (Q.le_of_lt r.hy)
  have hK : RC j (T' + 2) (c + (8 * zXT T' + 11)) ≤ KZb j T' c := Nat.le_add_right _ _
  have hL : ∀ {y : Q}, HLine y c → Q.Le (mq (2 * (Z0 + 1))) y → ∀ (x : Cx), r.In x → R.Eqv x.im (R.ofQ y) →
      ∀ {j' S' : Nat} (hs : ZStrip j' x) (hS : R.Le (norm x) (R.ofQ (mq S'))) (a : Apart x (ofR (R.ofQ 1))),
        R.Le (R.ofQ (invSucc (KZb j T' c))) (norm (zetaC j' S' x hs hS a)) :=
    fun hLy hy x hx him _ _ hs hS a => R.le_trans (R.ofQ_le (invSucc_anti hK))
      (edge_hz (j := j) (S := T' + 2) (c := c + (8 * zXT T' + 11)) (hLy.mono (Nat.le_add_right c (8 * zXT T' + 11))) hy him
        (R.le_trans (R.ofQ_le hj) hx.1.1) (R.le_trans hx.1.2 (R.ofQ_le hx2')) (norm_box h0x hx22 h0y hy2 hx) hs hS a)
  intro t
  refine ⟨hL hL1 hy1 _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) (R.eqv_refl _),
    hL hL2 hyy _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) (R.eqv_refl _), ?_, ?_⟩
  · intro j' S' hs hS a
    have hx := vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t
    have e := edge_left (j := j) (S := T' + 2) (T' := T') (cL := c + (8 * zXT T' + 11)) (Nat.le_add_left _ c)
      hj hxh hxL (by omega) (s := vp r.x1 r.y1 r.y2 t) (R.eqv_refl _) (R.le_trans (R.ofQ_le hy1) hx.2.1)
      (R.le_trans hx.2.2 (R.ofQ_le hy2)) (norm_box h0x hx22 h0y hy2 hx) hs hS a
    exact R.le_trans (R.ofQ_le (invSucc_anti hK)) e
  · intro j' S' hs hS a
    have h78 : R.Le (R.ofQ 1 + R.ofQ (invSucc 7)) (vp r.x2 r.y1 r.y2 t).re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 7))) (e2 := .const (1 + invSucc 7))
        fun _ => Q.eqv_refl _)) (R.ofQ_le hx2)
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (zC_right h78 hs hS a)

end Cx

end TDLean.Constructive
