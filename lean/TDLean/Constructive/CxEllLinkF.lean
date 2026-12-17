/-
  TDLean.Constructive.CxEllLinkF -- **C3-4, the analytic link, part 3: the row integrals of the
  Fourier integrands are constant on strips avoiding the lattice** (step C1), choice-free.

  For `n : ℤ` let `G_n(z) = D(z)e^{−πi(2n+1)z}` (`Cx.lnkG`). On a row `Im z = y` avoiding the
  lattice (every point `u + iy` off `L` with rate `k`) the row integrand `u ↦ G_n(u + iy)` is total
  (`Cx.lnkRw`), and its integral over a period is the row integral `A_n(y)`.
  * **`G_n` is `1`-periodic** (`Cx.lnkG_add1`): `D(z + 1) = −D(z)` and `e^{−πi(2n+1)} = −1`;
  * a **strip** `y₁ ≤ Im z ≤ y₂` avoids the lattice with rate `k` when every integer translate of it
    stays `1/(k+1)` away from the real axis (`Cx.StripOK`, `Cx.la_strip`);
  * **`Cx.lnkA_const`**: for a strip `y₁ < y₂` avoiding the lattice, `A_n(y₁) = A_n(y₂)` —
    Cauchy's theorem (`Cx.rect_cauchy`) on `[0,1] × [y₁,y₂]` for the total function
    `z ↦ G_n(z₁)` with `z₁ = Re z + i·clamp(Im z)`, holomorphic there by `Cx.lnkDM_der`;
    the vertical sides cancel by periodicity.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllLinkB
import TDLean.Constructive.CxRectCauchy
import TDLean.Constructive.CxEllPer
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Periodicity of `G_n` -/

theorem lnkPh_add1 (n : Int) (z : Cx) :
    Eqv (lnkPh (-(2 * n + 1)) (z + ofR (R.ofQ 1))) (-lnkPh (-(2 * n + 1)) z) := by
  have hj : -(2 * n + 1) = 2 * (-n - 1) + 1 := by iring
  refine eqv_trans (exp_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (lnk_sc_add1 z))))
    (eqv_trans (ellPh_add _ _ _) ?_)
  rw [hj]
  refine eqv_trans (mul_respects (eqv_refl _) (lnk_ph_pi (-n - 1))) ?_
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (ofZ_negE 1) (neg_respects ofZ_one)))
    (CE.eqv [ellPh (2 * (-n - 1) + 1) (ofR R.pi * z)] (e1 := .mul (.var 0) (.neg (.const 1)))
      (e2 := .neg (.var 0)) (fun v => by cering) (fun v => by cering))

/-- **`G_n(z + 1) = G_n(z)`.** -/
theorem lnkG_add1 (n : Int) (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (z + ofR (R.ofQ 1))) :
    Eqv (lnkG n k (z + ofR (R.ofQ 1)) h1) (lnkG n k z hz) :=
  eqv_trans (mul_respects (lnkD_add1 k z hz h1) (lnkPh_add1 n z))
    (CE.eqv [lnkD k z hz, lnkPh (-(2 * n + 1)) z] (e1 := .mul (.neg (.var 0)) (.neg (.var 1)))
      (e2 := .mul (.var 0) (.var 1)) (fun v => by cering) (fun v => by cering))

/-! ## Strips avoiding the lattice -/

/-- **The strip `y₁ ≤ Im z ≤ y₂` avoids the lattice with rate `k`.** -/
def StripOK (k : Nat) (y1 y2 : Q) : Prop :=
  ∀ b : Int, Q.Le (invSucc k) (y1 + ofInt b) ∨ Q.Le (y2 + ofInt b) (-invSucc k)

theorem lnk_negq (q : Q) : R.Eqv (R.ofQ (-q)) (-R.ofQ q) :=
  RE.eqv [] (e1 := .const (-q)) (e2 := .neg (.const q)) fun v => Q.eqv_refl _

theorem la_strip {k : Nat} {y1 y2 : Q} (h : StripOK k y1 y2) {z : Cx} (h1 : R.Le (R.ofQ y1) z.im)
    (h2 : R.Le z.im (R.ofQ y2)) : LA k z := by
  intro a b
  refine R.le_trans ?_ (abs_im_le (z + lgm a b))
  show R.Le (R.ofQ (invSucc k)) (R.abs (z.im + R.ofQ (ofInt b)))
  rcases h b with hl | hr
  · exact R.le_trans (R.ofQ_le hl) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add))
      (R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_abs_self' _)))
  · have e : R.Le (z.im + R.ofQ (ofInt b)) (-R.ofQ (invSucc k)) :=
      R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_trans (R.le_of_eqv R.ofQ_add)
        (R.le_trans (R.ofQ_le hr) (R.le_of_eqv (lnk_negq _))))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc k)] (e1 := .var 0) (e2 := .neg (.neg (.var 0)))
      fun v => by qrell)) (R.le_trans (R.neg_le_neg e) (R.le_trans (R.le_abs_self' _)
        (R.le_of_eqv (R.abs_neg_eqv _))))

theorem strip_lo {k : Nat} {y1 y2 : Q} (hy : Q.Le y1 y2) (h : StripOK k y1 y2) : StripOK k y1 y1 :=
  fun b => (h b).elim Or.inl fun hr => Or.inr (Q.le_trans (Q.add_le_add hy (Q.le_refl _)) hr)

theorem strip_hi {k : Nat} {y1 y2 : Q} (hy : Q.Le y1 y2) (h : StripOK k y1 y2) : StripOK k y2 y2 :=
  fun b => (h b).elim (fun hl => Or.inl (Q.le_trans hl (Q.add_le_add hy (Q.le_refl _)))) Or.inr

/-- The row point `u + iy`. -/
abbrev rpt (y : Q) (u : R) : Cx := ⟨u, R.ofQ y⟩

theorem la_row {k : Nat} {y : Q} (h : StripOK k y y) (u : R) : LA k (rpt y u) :=
  la_strip h (R.le_refl _) (R.le_refl _)

/-- **The row integrand** `u ↦ G_n(u + iy)`. -/
def lnkRw (n : Int) (k : Nat) (y : Q) (h : StripOK k y y) (u : R) : Cx := lnkG n k (rpt y u) (la_row h u)

theorem lnkRw_respects (n : Int) {k : Nat} {y : Q} (h : StripOK k y y) {u v : R} (e : R.Eqv u v) :
    Eqv (lnkRw n k y h u) (lnkRw n k y h v) :=
  lnkG_congr n (show Eqv (rpt y u) (rpt y v) from ⟨e, R.eqv_refl _⟩) _ _

theorem lnk_rpt1 (y : Q) (u : R) : Eqv (rpt y (u + R.ofQ 1)) (rpt y u + ofR (R.ofQ 1)) := by
  refine ⟨R.eqv_refl _, ?_⟩
  show R.Eqv (R.ofQ y) (R.ofQ y + R.ofQ 0)
  exact RE.eqv [R.ofQ y] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrell

theorem lnk_rpt1_im (y : Q) (u : R) : R.Eqv (rpt y u + ofR (R.ofQ 1)).im (R.ofQ y) :=
  R.eqv_symm (lnk_rpt1 y u).2

theorem lnkRw_per (n : Int) {k : Nat} {y : Q} (h : StripOK k y y) (u : R) :
    Eqv (lnkRw n k y h (u + R.ofQ 1)) (lnkRw n k y h u) :=
  eqv_trans (lnkG_congr n (lnk_rpt1 y u) _ (la_strip h (R.le_of_eqv (R.eqv_symm (lnk_rpt1_im y u)))
    (R.le_of_eqv (lnk_rpt1_im y u)))) (lnkG_add1 n k _ _ _)

/-! ## Uniform continuity on the period strip -/

theorem lnk_ab_le {x y : R} {X Y : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq X))) (hy : R.Le (R.abs y) (R.ofQ (mq Y))) :
    R.Le (norm (⟨x, y⟩ : Cx)) (R.ofQ (mq (X + Y))) :=
  R.le_trans (R.add_le_add hx hy) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))))

theorem lnk_absq1 {y : Q} (h : Q.Le (Q.abs y) (mq 1)) : R.Le (R.abs (R.ofQ y)) (R.ofQ (mq 1)) :=
  R.ofQ_le h

/-- **The row integrand is uniformly continuous on `[−2, 2]`.** -/
theorem lnkRw_uci (n : Int) {k : Nat} {y : Q} (h : StripOK k y y) (hy : Q.Le (Q.abs y) (mq 1)) :
    ∃ ω, UCI (lnkRw n k y h) 2 ω := by
  obtain ⟨ω, hω⟩ := lnkDM_uc (lnkPEnt (-(2 * n + 1))) k (2 + 1)
  refine ⟨ω, fun j u v hu hv huv => ?_⟩
  have hu' : LAB k (2 + 1) (rpt y u) := ⟨la_row h u, lnk_ab_le hu (lnk_absq1 hy)⟩
  have hv' : LAB k (2 + 1) (rpt y v) := ⟨la_row h v, lnk_ab_le hv (lnk_absq1 hy)⟩
  refine hω j _ _ hu' hv' (R.le_trans (R.le_of_eqv ?_) huv)
  show R.Eqv (R.abs (u + -v) + R.abs (R.ofQ y + -R.ofQ y)) (R.abs (u + -v))
  exact R.eqv_trans (R.add_respects (R.eqv_refl _) (abs_self_sub y))
    (RE.eqv [R.abs (u + -v)] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrell)

theorem la_resp {k : Nat} {a b : Cx} (h : LA k a) (e : Eqv a b) : LA k b :=
  fun x y => R.le_of_le_of_eqv (h x y) (norm_respects (add_respects e (eqv_refl _)))

/-! ## The total integrand on a period rectangle -/

/-- The clamp `Re z + i·clamp_{[y₁,y₂]}(Im z)`. -/
abbrev clY (y1 y2 : Q) (z : Cx) : Cx := ⟨z.re, R.clampQ y1 y2 z.im⟩

theorem la_clY {k : Nat} {y1 y2 : Q} (hy : Q.Le y1 y2) (hs : StripOK k y1 y2) (z : Cx) :
    LA k (clY y1 y2 z) :=
  la_strip hs (R.clampQ_lo _ _ _) (R.clampQ_hi hy _)

/-- **The total integrand** `z ↦ G_n(Re z + i·clamp(Im z))`. -/
def lnkF (n : Int) (k : Nat) (y1 y2 : Q) (hy : Q.Le y1 y2) (hs : StripOK k y1 y2) (z : Cx) : Cx :=
  lnkG n k (clY y1 y2 z) (la_clY hy hs z)

theorem q_lt01 : Q.Lt (0 : Q) 1 := by unfold Q.Lt; decide

/-- The period rectangle `[0,1] × [y₁,y₂]`. -/
abbrev lnkRc (y1 y2 : Q) (hlt : Q.Lt y1 y2) : Rct := ⟨0, 1, y1, y2, q_lt01, hlt⟩

theorem clY_eqv {y1 y2 : Q} {z : Cx} (h1 : R.Le (R.ofQ y1) z.im) (h2 : R.Le z.im (R.ofQ y2)) :
    Eqv (clY y1 y2 z) z :=
  ⟨R.eqv_refl _, R.clampQ_eqv h1 h2⟩

theorem clY_resp (y1 y2 : Q) {a b : Cx} (e : Eqv a b) : Eqv (clY y1 y2 a) (clY y1 y2 b) :=
  ⟨e.1, R.clampQ_respects _ _ e.2⟩

theorem clY_dist (y1 y2 : Q) (z w : Cx) : R.Le (norm (clY y1 y2 z + -clY y1 y2 w)) (norm (z + -w)) := by
  show R.Le (R.abs (z.re + -w.re) + R.abs (R.clampQ y1 y2 z.im + -R.clampQ y1 y2 w.im))
    (R.abs (z.re + -w.re) + R.abs (z.im + -w.im))
  exact R.add_le_add (R.le_refl _) (R.abs_clampQ_sub _ _ _ _)

theorem lnk_abs_btw {c : R} {a b : Q} (h1 : R.Le (R.ofQ a) c) (h2 : R.Le c (R.ofQ b))
    (ha : Q.Le (Q.abs a) (mq 1)) (hb : Q.Le (Q.abs b) (mq 1)) : R.Le (R.abs c) (R.ofQ (mq 1)) :=
  R.abs_le_of_both (R.le_trans h2 (R.le_trans (R.le_abs_self' _) (R.ofQ_le hb)))
    (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _))
      (R.ofQ_le ha))))

theorem lnq_abs0 : Q.Le (Q.abs 0) (mq 1) := by unfold Q.Le; decide
theorem lnq_abs1 : Q.Le (Q.abs 1) (mq 1) := by unfold Q.Le; decide

section rect
variable (n : Int) {k : Nat} {y1 y2 : Q} (hlt : Q.Lt y1 y2) (hs : StripOK k y1 y2)
  (hy1 : Q.Le (Q.abs y1) (mq 1)) (hy2 : Q.Le (Q.abs y2) (mq 1))

include hs hy1 hy2 in
theorem lab_clY {z : Cx} (hz : (lnkRc y1 y2 hlt).In z) : LAB k (1 + 1) (clY y1 y2 z) :=
  ⟨la_clY (Q.le_of_lt hlt) hs z, lnk_ab_le (lnk_abs_btw hz.1.1 hz.1.2 lnq_abs0 lnq_abs1)
    (lnk_abs_btw (R.clampQ_lo _ _ _) (R.clampQ_hi (Q.le_of_lt hlt) _) hy1 hy2)⟩

include hs hy1 hy2 in
theorem lab_rc {z : Cx} (hz : (lnkRc y1 y2 hlt).In z) : LAB k (1 + 1) z :=
  ⟨la_strip hs hz.2.1 hz.2.2, lnk_ab_le (lnk_abs_btw hz.1.1 hz.1.2 lnq_abs0 lnq_abs1)
    (lnk_abs_btw hz.2.1 hz.2.2 hy1 hy2)⟩

include hs hy1 hy2 in
theorem lnkF_ucs : ∃ ω, UCS (lnkRc y1 y2 hlt).In (lnkF n k y1 y2 (Q.le_of_lt hlt) hs) ω := by
  obtain ⟨ω, hω⟩ := lnkDM_uc (lnkPEnt (-(2 * n + 1))) k (1 + 1)
  exact ⟨ω, fun j z w hz hw hzw => hω j _ _ (lab_clY hlt hs hy1 hy2 hz) (lab_clY hlt hs hy1 hy2 hw)
    (R.le_trans (clY_dist _ _ z w) hzw)⟩

include hs hy1 hy2 in
theorem lnkF_der : ∃ (G : (z : Cx) → (lnkRc y1 y2 hlt).In z → Cx) (ω : Nat → Nat),
    HasDerivOnD (lnkRc y1 y2 hlt).In (fun z _ => lnkF n k y1 y2 (Q.le_of_lt hlt) hs z) G ω := by
  obtain ⟨G', ω, _, hd, _⟩ := lnkDM_der (lnkPEnt (-(2 * n + 1))) k (1 + 1)
  refine ⟨fun z hz => G' z (lab_rc hlt hs hy1 hy2 hz), ω, fun j z h hz hzh hh => ?_⟩
  have r := hd j z h (lab_rc hlt hs hy1 hy2 hz) (lab_rc hlt hs hy1 hy2 hzh) hh
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects ?_ (neg_respects ?_)) (eqv_refl _))) r
  · exact lnkG_congr n (clY_eqv hzh.2.1 hzh.2.2) _ _
  · exact lnkG_congr n (clY_eqv hz.2.1 hz.2.2) _ _

theorem lnkF_resp {a b : Cx} (e : Eqv a b) :
    Eqv (lnkF n k y1 y2 (Q.le_of_lt hlt) hs a) (lnkF n k y1 y2 (Q.le_of_lt hlt) hs b) :=
  lnkG_congr n (clY_resp y1 y2 e) _ _

end rect

theorem lnk_rect_alg {B V T W : Cx} (h : Eqv (B + V + -T + -W) (ofR (R.ofQ 0))) (e : Eqv V W) : Eqv B T := by
  have i : Eqv B ((B + V + -T + -W) + T + (W + -V)) :=
    CE.eqv [B, V, T, W] (e1 := .var 0) (e2 := .add (.add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2)))
      (.neg (.var 3))) (.var 2)) (.add (.var 3) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering)
  refine eqv_trans i (eqv_trans (add_respects (add_respects h (eqv_refl _)) (eqv_trans (add_respects (eqv_symm e)
    (eqv_refl _)) (sub_self_zero _))) ?_)
  exact eqv_trans (eqv_symm (add_zero' _)) (zero_add' _)

theorem lnk_rpt_cl {y1 y2 : Q} (hy : Q.Le y1 y2) {q : Q} (h0 : Q.Le 0 q) (h1 : Q.Le q 1) {y : Q}
    (hy1 : Q.Le y1 y) (hy2 : Q.Le y y2) :
    Eqv (clY y1 y2 (hp y 0 1 (R.ofQ q))) (rpt y (R.ofQ q)) :=
  ⟨R.clampQ_eqv (R.ofQ_le h0) (R.ofQ_le h1), R.clampQ_eqv (R.ofQ_le hy1) (R.ofQ_le hy2)⟩

theorem lnkG_per01 (n : Int) {k : Nat} (c : R) (h0 : LA k ⟨R.ofQ 0, c⟩) (h1 : LA k ⟨R.ofQ 1, c⟩) :
    Eqv (lnkG n k ⟨R.ofQ 1, c⟩ h1) (lnkG n k ⟨R.ofQ 0, c⟩ h0) := by
  have e : Eqv (⟨R.ofQ 1, c⟩ : Cx) (⟨R.ofQ 0, c⟩ + ofR (R.ofQ 1)) := by
    refine ⟨?_, ?_⟩
    · show R.Eqv (R.ofQ 1) (R.ofQ 0 + R.ofQ 1)
      exact RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1)) fun v => by qrell
    · show R.Eqv c (c + R.ofQ 0)
      exact RE.eqv [c] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrell
  exact eqv_trans (lnkG_congr n e _ (la_resp h1 e)) (lnkG_add1 n k _ _ _)

/-- **C1: the row integrals are constant across a strip avoiding the lattice**:
  `∫₀¹ G_n(u + iy₁) du = ∫₀¹ G_n(u + iy₂) du`. -/
theorem lnkA_const (n : Int) {k : Nat} {y1 y2 : Q} (hlt : Q.Lt y1 y2) (hs : StripOK k y1 y2)
    (hy1 : Q.Le (Q.abs y1) (mq 1)) (hy2 : Q.Le (Q.abs y2) (mq 1)) {ω1 ω2 : Nat → Nat}
    (g1 : UCI (lnkRw n k y1 (strip_lo (Q.le_of_lt hlt) hs)) 2 ω1)
    (g2 : UCI (lnkRw n k y2 (strip_hi (Q.le_of_lt hlt) hs)) 2 ω2) :
    Eqv (intI _ g1 per_qa0 per_qa1) (intI _ g2 per_qa0 per_qa1) := by
  obtain ⟨ω, hF⟩ := lnkF_ucs n hlt hs hy1 hy2
  obtain ⟨G, ωd, hD⟩ := lnkF_der n hlt hs hy1 hy2
  have hM : (lnkRc y1 y2 hlt).Bd 1 := ⟨lnq_abs0, lnq_abs1, hy1, hy2⟩
  have c := rect_cauchy (fun e => lnkF_resp n hlt hs e) hF hD (Nat.le_refl 1) (lnkRc y1 y2 hlt) (fun _ h => h) hM
  unfold rint at c
  refine lnk_rect_alg (eqv_trans (add_respects (add_respects (add_respects ?_ (eqv_refl _)) (neg_respects ?_))
    (eqv_refl _)) c) ?_
  · exact eqv_symm (intI_congr_on _ _ _ _ _ _ (Q.le_of_lt q_lt01) fun q h0 h1 =>
      lnkG_congr n (lnk_rpt_cl (Q.le_of_lt hlt) h0 h1 (Q.le_refl _) (Q.le_of_lt hlt)) _ _)
  · exact eqv_symm (intI_congr_on _ _ _ _ _ _ (Q.le_of_lt q_lt01) fun q h0 h1 =>
      lnkG_congr n (lnk_rpt_cl (Q.le_of_lt hlt) h0 h1 (Q.le_of_lt hlt) (Q.le_refl _)) _ _)
  · exact intI_congr _ _ _ _ _ _ fun t => mul_respects (lnkG_per01 n _ _ _) (eqv_refl _)

/-! ## C2: the shift by `i` -/

/-- The constant `c_n = −q^{−1}e^{π(2n+1)}` of `G_n(z + i) = c_n G_{n+1}(z)`. -/
abbrev lnkC (n : Int) : Cx := -(gq (R.ofQ (invSucc 3)) (-4) * ellPh (-(2 * n + 1)) (cI * ofR R.pi))

theorem lnkPh_addI (n : Int) (z : Cx) :
    Eqv (lnkPh (-(2 * n + 1)) (z + cI)) (lnkPh (-(2 * n + 1)) z * ellPh (-(2 * n + 1)) (cI * ofR R.pi)) :=
  eqv_trans (exp_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (lnk_sc_addI z))))
    (ellPh_add _ _ _)

theorem lnk_ph_m2 (n : Int) (x : Cx) :
    Eqv (ellPh (-2) x * ellPh (-(2 * n + 1)) x) (ellPh (-(2 * (n + 1) + 1)) x) := by
  have h : -(2 * (n + 1) + 1) = -2 + -(2 * n + 1) := by iring
  rw [h]; exact eqv_symm (ellPh_addI _ _ _)

theorem lnk_addI_alg (g E2 D Ej P : Cx) :
    Eqv ((-(g * E2) * D) * (Ej * P)) (-(g * P) * (D * (E2 * Ej))) :=
  CE.eqv [g, E2, D, Ej, P] (e1 := .mul (.mul (.neg (.mul (.var 0) (.var 1))) (.var 2)) (.mul (.var 3) (.var 4)))
    (e2 := .mul (.neg (.mul (.var 0) (.var 4))) (.mul (.var 2) (.mul (.var 1) (.var 3))))
    (fun v => by cering) (fun v => by cering)

/-- **C2 (pointwise): `G_n(z + i) = c_n G_{n+1}(z)`.** -/
theorem lnkG_addI (n : Int) (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (z + cI)) :
    Eqv (lnkG n k (z + cI) h1) (lnkC n * lnkG (n + 1) k z hz) :=
  eqv_trans (mul_respects (lnkD_addI k z hz h1) (lnkPh_addI n z)) (eqv_trans (lnk_addI_alg _ _ _ _ _)
    (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (lnk_ph_m2 n _))))

theorem lnk_uci_congr {f g : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω)
    (e : ∀ t, Eqv (f t) (g t)) : UCI g M ω :=
  fun k t t' a b hh => R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (e t))
    (neg_respects (eqv_symm (e t'))))) (h k t t' a b hh)

theorem lnk_rptI (y : Q) (u : R) : Eqv (rpt (y + 1) u) (rpt y u + cI) := by
  refine ⟨?_, ?_⟩
  · show R.Eqv u (u + R.ofQ 0)
    exact RE.eqv [u] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrell
  · show R.Eqv (R.ofQ (y + 1)) (R.ofQ y + R.ofQ 1)
    exact R.eqv_symm R.ofQ_add

theorem lnkRw_addI (n : Int) {k : Nat} {y : Q} (h : StripOK k y y) (h' : StripOK k (y + 1) (y + 1)) (u : R) :
    Eqv (lnkRw n k (y + 1) h' u) (lnkC n * lnkRw (n + 1) k y h u) :=
  eqv_trans (lnkG_congr n (lnk_rptI y u) _ (la_resp (la_row h' u) (lnk_rptI y u))) (lnkG_addI n k _ _ _)

/-- **C2: `A_n(y + 1) = c_n A_{n+1}(y)`.** -/
theorem lnkA_addI (n : Int) {k : Nat} {y : Q} (h : StripOK k y y) (h' : StripOK k (y + 1) (y + 1))
    {ω1 ω2 : Nat → Nat} (g1 : UCI (lnkRw n k (y + 1) h') 2 ω1) (g2 : UCI (lnkRw (n + 1) k y h) 2 ω2) :
    Eqv (intI _ g1 per_qa0 per_qa1) (lnkC n * intI _ g2 per_qa0 per_qa1) := by
  have g3 := lnk_uci_congr g1 (lnkRw_addI n h h')
  exact eqv_trans (intI_congr g1 g3 _ _ _ _ (lnkRw_addI n h h')) (intI_cmul (lnkC n) g2 g3 _ _)

/-! ## C3: reflection -/

theorem lnkPh_neg (n : Int) (z : Cx) : Eqv (lnkPh (-(2 * n + 1)) (-z)) (lnkPh (-(2 * (-n - 1) + 1)) z) := by
  have h : -(2 * (-n - 1) + 1) = 2 * n + 1 := by iring
  rw [h]
  refine exp_respects (eqv_trans (mul_respects (ofZ_negE _) (eqv_refl _)) ?_)
  exact CE.eqv [ofZ (2 * n + 1), ofR R.pi, z] (e1 := .mul (.neg (.var 0)) (.mul .ci (.mul (.var 1) (.neg (.var 2)))))
    (e2 := .mul (.var 0) (.mul .ci (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- **C3 (pointwise): `G_n(−z) = G_{−n−1}(z)`.** -/
theorem lnkG_neg (n : Int) (k : Nat) (z : Cx) (hz : LA k z) (h1 : LA k (-z)) :
    Eqv (lnkG n k (-z) h1) (lnkG (-n - 1) k z hz) :=
  mul_respects (lnkD_neg k z hz h1) (lnkPh_neg n z)

theorem lnk_rpt_neg (y : Q) (u : R) : Eqv (-rpt (-y) u) (rpt y (R.ofQ 0 + -u)) := by
  refine ⟨?_, ?_⟩
  · show R.Eqv (-u) (R.ofQ 0 + -u)
    exact RE.eqv [u] (e1 := .neg (.var 0)) (e2 := .add (.const 0) (.neg (.var 0))) fun v => by qrell
  · show R.Eqv (-R.ofQ (-y)) (R.ofQ y)
    exact RE.eqv [] (e1 := .neg (.const (-y))) (e2 := .const y) fun v => by qrell

theorem lnkRw_neg (n : Int) {k : Nat} {y : Q} (h : StripOK k y y) (h' : StripOK k (-y) (-y)) (u : R) :
    Eqv (lnkRw (-n - 1) k (-y) h' u) (lnkRw n k y h (R.ofQ 0 + -u)) :=
  eqv_trans (eqv_symm (lnkG_neg n k _ _ (la_resp (la_row h (R.ofQ 0 + -u)) (eqv_symm (lnk_rpt_neg y u)))))
    (lnkG_congr n (lnk_rpt_neg y u) _ _)

/-- **C3: `A_{−n−1}(−y) = A_n(y)`.** -/
theorem lnkA_neg (n : Int) {k : Nat} {y : Q} (h : StripOK k y y) (h' : StripOK k (-y) (-y))
    {ω1 ω2 : Nat → Nat} (g1 : UCI (lnkRw (-n - 1) k (-y) h') 2 ω1) (g2 : UCI (lnkRw n k y h) 2 ω2) :
    Eqv (intI _ g1 per_qa0 per_qa1) (intI _ g2 per_qa0 per_qa1) := by
  have g3 := lnk_uci_congr g1 (lnkRw_neg n h h')
  exact eqv_trans (intI_congr g1 g3 _ _ _ _ (lnkRw_neg n h h'))
    (per_refl g2 (fun _ _ e => lnkRw_respects n h e) (lnkRw_per n h) g3)

end Cx

end TDLean.Constructive
