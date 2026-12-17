/-
  TDLean.Constructive.CxEFStackZ -- **EF7b: the residue formula for ζ on a tall rectangle**.

  Stack the boxes of `Cx.box_zeta_E` at heights `T₀, T₀+2, …, T₀+2N` with one left edge `1/(X+1)` and one chosen line
  at each shared height (finitely many Prop-level choices, made once, `Cx.lines_choose`). On each box boundary the
  integrand of that box agrees with one global integrand `F·G′/G`, with `η` clamped to a single square around the whole
  rectangle (`Cx.GT_agree`, `Cx.wF_agree`), so the boxes' integrals add (`Cx.rint_stack`) and

    `‖∮_{∂R} F·G′/G − 2πi Σ_k Σ_{model roots of box k inside it} F(reading)‖ ≤ Σ_k 4B·(2/(E+1))·perimeter_k`

  on the tall rectangle `R = [1/(X+1), 9/8] × [y₀, y_{N+1}]` (**`Cx.zeta_stack`**).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFStack
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem hmG_mono {kg m : Nat} (hm : 2 * kg + 2 ≤ m) :
    Q.Le (invSucc 0) (mq (m * m) * (invSucc kg * invSucc kg * invSucc 1)) :=
  Q.le_trans (hmG_q kg) (Q.mul_le_mul (ofInt_nonneg _) (mq_le_of (Nat.mul_le_mul hm hm))
    (Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _)) (Q.le_refl _))

/-- **The clamped `1/G` does not depend on the clamp** where `|G| ≥ 1/(k+1)`. -/
theorem wF_agree {G1 G1' G2 G2' : Cx → Cx} {m1 m2 kg : Nat} {x : Cx} (eG : Eqv (G1 x) (G2 x))
    (eG' : Eqv (G1' x) (G2' x)) (hlow : R.Le (R.ofQ (invSucc kg)) (norm (G1 x)))
    (hm1 : 2 * kg + 2 ≤ m1) (hm2 : 2 * kg + 2 ≤ m2) : Eqv (wF G1 G1' m1 x) (wF G2 G2' m2 x) := by
  have hlow2 : R.Le (R.ofQ (invSucc kg)) (norm (G2 x)) := R.le_trans hlow (R.le_of_eqv (norm_respects eG))
  have a1 : Apart0 (G1 x + -ctr 0 0) := ⟨kg, R.le_trans hlow (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩
  have a2 : Apart0 (G2 x + -ctr 0 0) := ⟨kg, R.le_trans hlow2 (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩
  have k1 := kern_eq_inv (dsq_of_far (invSucc_nonneg kg) hlow (hmG_mono hm1)) a1
  have k2 := kern_eq_inv (dsq_of_far (invSucc_nonneg kg) hlow2 (hmG_mono hm2)) a2
  exact mul_respects eG' (eqv_trans k1 (eqv_trans (inv_resp (add_respects eG (eqv_refl _)) _ _) (eqv_symm k2)))

section
variable {j S j' S' : Nat} {x0 y0 w x0' y0' w' : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → EDom j S s)
  (hw' : Q.Le 0 w') (hbox' : ∀ s, Box x0' y0' w' s → EDom j' S' s)

/-- **`G` and `G′` do not depend on the clamp box** at points of both boxes. -/
theorem GT_agree {x : Cx} (hx : Box x0 y0 w x) (hx' : Box x0' y0' w' x) :
    Eqv (GT hw hbox x) (GT hw' hbox' x) ∧ Eqv (GTD hw hbox x) (GTD hw' hbox' x) := by
  have e : Eqv (clampSq x0 y0 w x) (clampSq x0' y0' w' x) := eqv_trans (clampSq_eqv hx) (eqv_symm (clampSq_eqv hx'))
  have e1 : Eqv (eT hw hbox x) (eT hw' hbox' x) := eta_eqv _ _ _ _ e
  have e2 : Eqv (eTD hw hbox x) (eTD hw' hbox' x) := etaD_eqv _ _ _ _ e
  exact ⟨add_respects (eqv_refl _) (mul_respects (eqv_refl _) e1),
    add_respects e1 (mul_respects (eqv_refl _) e2)⟩

end

/-- `F · G′/G` (clamped) is uniformly continuous on a box inside the domain of `F`. -/
theorem ucs_FwF {r0 r : Rct} {F F' G G' : Cx → Cx} (H : HoloR r0 F F') (sub : ∀ z, r.In z → r0.In z)
    (HG : HoloR r G G') (m : Nat) : ∃ ω, UCS r.In (fun s => F s * wF G G' m s) ω :=
  ⟨_, ucs_mul (UCS.mono sub H.uF) (HG.ucs m).2 (fun z hz => H.bF z (sub z hz))
    (fun z hz => bd_mul (HG.bF' z hz) (kern_bd_box (pbox_of_norm (HG.bF z hz))))⟩

/-- The centre of a clamp square of half-width `W` whose left side is at `1/(2X+2)`. -/
abbrev x0G (X W : Nat) : Q := mq W + invSucc (2 * X + 1)

/-- **`η` is defined on the clamp square** `[1/(2X+2), 2W + 1/(2X+2)] × [Y₀ − W, Y₀ + W]`. -/
theorem boxG_edom (X W Y0 : Nat) :
    ∀ s, Box (x0G X W) (mq Y0) (mq W) s → EDom (2 * X + 1) (2 * W + 1 + (Y0 + W)) s := by
  intro s hs
  obtain ⟨re1, re2⟩ := coord_near (a := R.ofQ (x0G X W)) (b := s.re) (R.le_refl _) (R.le_refl _) hs.1
  obtain ⟨im1, im2⟩ := coord_near (a := R.ofQ (mq Y0)) (b := s.im) (R.le_refl _) (R.le_refl _) hs.2
  have h0 : (0 : Int) ≤ (W : Int) * X := Int.mul_nonneg (by omega) (by omega)
  refine ⟨R.le_trans (R.ofQ_le (by
    simp only [x0G, Q.Le, invSucc, mq, ofInt, add_num, add_den, neg_num, neg_den]; push_cast
    revert h0; iring_nf; intro h0; omega)) re1, ?_⟩
  show R.Le (R.abs s.re + R.abs s.im) (R.ofQ (mq (2 * W + 1 + (Y0 + W))))
  exact R.le_trans (R.add_le_add (abs_btw (c := mq (2 * W + 1)) re1 re2 (by
      simp only [x0G, Q.Le, invSucc, mq, ofInt, add_num, add_den, neg_num, neg_den]; push_cast
      revert h0; iring_nf; intro h0; omega) (by
      simp only [x0G, Q.Le, invSucc, mq, ofInt, add_num, add_den, neg_num, neg_den]; push_cast
      revert h0; iring_nf; intro h0; omega))
    (abs_btw (c := mq (Y0 + W)) im1 im2 (by qfx) (by qfx))) (R.le_of_eqv (mq_addR _ _))


theorem x0G_lo (X W : Nat) : Q.Le (-mq W) (invSucc (2 * X + 1) + -x0G X W) := by
  have h0 : (0 : Int) ≤ (W : Int) * X := Int.mul_nonneg (by omega) (by omega)
  simp only [x0G, Q.Le, invSucc, mq, ofInt, add_num, add_den, neg_num, neg_den]; push_cast
  revert h0; iring_nf; intro h0; omega

theorem x0G_hi (X W : Nat) (hW : 1 ≤ W) : Q.Le (σc + invSucc 1 + -x0G X W) (mq W) := by
  have h0 : (0 : Int) ≤ (W : Int) * X := Int.mul_nonneg (by omega) (by omega)
  have hW' : ((1 : Nat) : Int) ≤ (W : Int) := Int.ofNat_le.2 hW
  have h1 : (X : Int) * ((1 : Nat) : Int) ≤ (X : Int) * W := Int.mul_le_mul_of_nonneg_left hW' (by omega)
  simp only [x0G, σc, Q.Le, invSucc, mq, ofInt, add_num, add_den, neg_num, neg_den]; push_cast at h1 ⊢
  revert h0 h1; iring_nf; intro h0 h1; omega

/-- The margin of the tall rectangle lies in the clamp square of half-width `N + 3` around `T₀ + N + 1`. -/
theorem fatG_box {X T0 N : Nat} {y1 y2 : Q} {hy : Q.Lt y1 y2} {μ : Q} (hμ : Q.Le μ (invSucc (2 * X + 1)))
    (hy1 : Q.Le (mq T0 + -invSucc 3) y1) (hy2 : Q.Le y2 (mq (T0 + 2 * N + 2) + invSucc 3)) {v : Cx}
    (hv : Fat (boxT X y1 y2 hy) μ v) : Box (x0G X (N + 3)) (mq (T0 + N + 1)) (mq (N + 3)) v := by
  have hμ1 : Q.Le μ (invSucc 1) := Q.le_trans hμ (invSucc_anti (by omega))
  obtain ⟨re1, re2⟩ := fatT_re hμ hv
  have im1 : R.Le (R.ofQ (mq T0 + -invSucc 3 + -invSucc 1)) v.im :=
    R.le_trans (R.ofQ_le (Q.add_le_add hy1 (Q.neg_le_neg' hμ1))) hv.2.1
  have im2 : R.Le v.im (R.ofQ (mq (T0 + 2 * N + 2) + invSucc 3 + invSucc 1)) :=
    R.le_trans hv.2.2 (R.ofQ_le (Q.add_le_add hy2 hμ1))
  exact ⟨abs_subq_le re1 re2 (x0G_lo X (N + 3)) (x0G_hi X (N + 3) (by omega)),
    abs_subq_le im1 im2 (by qfx) (by qfx)⟩

/-- **A rectangle above `1/(X+1)` lies, with its margin, in the clamp square centred on the real axis.** -/
theorem fatB0 {X W : Nat} (hW : 1 ≤ W) {y1 y2 : Q} {hy : Q.Lt y1 y2} {μ : Q} (hμ : Q.Le μ (invSucc (2 * X + 1)))
    (hy1 : Q.Le (-mq W + invSucc 1) y1) (hy2 : Q.Le y2 (mq W + -invSucc 1)) {v : Cx}
    (hv : Fat (boxT X y1 y2 hy) μ v) : Box (x0G X W) (mq 0) (mq W) v := by
  have hμ1 : Q.Le μ (invSucc 1) := Q.le_trans hμ (invSucc_anti (by omega))
  obtain ⟨re1, re2⟩ := fatT_re hμ hv
  have im1 : R.Le (R.ofQ (-mq W + invSucc 1 + -invSucc 1)) v.im :=
    R.le_trans (R.ofQ_le (Q.add_le_add hy1 (Q.neg_le_neg' hμ1))) hv.2.1
  have im2 : R.Le v.im (R.ofQ (mq W + -invSucc 1 + invSucc 1)) :=
    R.le_trans hv.2.2 (R.ofQ_le (Q.add_le_add hy2 hμ1))
  exact ⟨abs_subq_le re1 re2 (x0G_lo X W) (x0G_hi X W hW), abs_subq_le im1 im2 (by qfx) (by qfx)⟩

/-! ## One choice of lines for all heights -/

/-- **Finitely many chosen lines, chosen once.** -/
theorem lines_choose (T0 : Nat) (hT0 : 5 ≤ T0) : ∀ N, ∃ f : Nat → Nat, ∀ k, k ≤ N →
    f k ≤ zKc (T0 + 2 * k) ∧ HLine (yT (T0 + 2 * k) (f k)) (clT (T0 + 2 * k))
  | 0 => by
    obtain ⟨iy, h1, h2⟩ := zC_line (T := T0 + 2 * 0) hT0
    exact ⟨fun _ => iy, fun k hk => by rw [Nat.le_zero.1 hk]; exact ⟨h1, h2⟩⟩
  | N + 1 => by
    obtain ⟨f, hf⟩ := lines_choose T0 hT0 N
    obtain ⟨iy, h1, h2⟩ := zC_line (T := T0 + 2 * (N + 1)) (Nat.le_trans hT0 (Nat.le_add_right _ _))
    refine ⟨fun k => if k = N + 1 then iy else f k, fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le hk with h | h
    · have hne : k ≠ N + 1 := Nat.ne_of_lt h
      show (if k = N + 1 then iy else f k) ≤ _ ∧ HLine (yT (T0 + 2 * k) (if k = N + 1 then iy else f k)) _
      rw [if_neg hne]; exact hf k (Nat.le_of_lt_succ h)
    · subst h
      show (if N + 1 = N + 1 then iy else f (N + 1)) ≤ _ ∧
        HLine (yT (T0 + 2 * (N + 1)) (if N + 1 = N + 1 then iy else f (N + 1))) _
      rw [if_pos rfl]; exact ⟨h1, h2⟩

/-- The line index, clamped to its range. -/
abbrev fcS (T0 : Nat) (f : Nat → Nat) (k : Nat) : Nat := min (f k) (zKc (T0 + 2 * k))
/-- The chosen heights. -/
abbrev yS (T0 : Nat) (f : Nat → Nat) (k : Nat) : Q := yT (T0 + 2 * k) (fcS T0 f k)

theorem yS_lo (T0 : Nat) (f : Nat → Nat) (k : Nat) : Q.Le (mq (T0 + 2 * k) + -invSucc 3) (yS T0 f k) :=
  Q.add_le_add (Q.le_refl _) yC_ge

theorem yS_hi (T0 : Nat) (f : Nat → Nat) (k : Nat) : Q.Le (yS T0 f k) (mq (T0 + 2 * k) + invSucc 3) :=
  Q.add_le_add (Q.le_refl _) (yC_le (zKc_pos _) (Nat.min_le_right _ _))

theorem yS_lt (T0 : Nat) (f : Nat → Nat) (k : Nat) : Q.Lt (yS T0 f k) (yS T0 f (k + 1)) := by
  have e : T0 + 2 * (k + 1) = T0 + 2 * k + 2 := by omega
  have h := yS_lo T0 f (k + 1)
  rw [e] at h
  exact Q.lt_of_le_of_lt (yS_hi T0 f k) (Q.lt_of_lt_of_le (gap_q _) h)

/-- `Σ_{k ≤ N} g k` in `Nat`. -/
def natSumK (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | N + 1 => natSumK g N + g (N + 1)

theorem one_le_natSumK (g : Nat → Nat) (h : ∀ k, 1 ≤ g k) : ∀ N, 1 ≤ natSumK g N
  | 0 => h 0
  | N + 1 => Nat.le_trans (one_le_natSumK g h N) (Nat.le_add_right _ _)

theorem le_natSumK (g : Nat → Nat) {k : Nat} : ∀ N, k ≤ N → g k ≤ natSumK g N
  | 0, h => by rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | N + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · exact Nat.le_trans (le_natSumK g N (Nat.le_of_lt_succ h')) (Nat.le_add_right _ _)
    · rw [h']; exact Nat.le_add_left _ _


/-! ## The tall rectangle -/

/-- One left edge for all boxes. -/
abbrev XS (T0 N : Nat) : Nat := natSumK (fun k => 4 * zXT (T0 + 2 * k + 3) + 3) N
/-- The line constant of box `k`. -/
abbrev cSt (T0 k : Nat) : Nat := clT (T0 + 2 * k) + clT (T0 + 2 * (k + 1))
/-- One clamp for `1/G` on all boxes. -/
abbrev kgS (T0 N : Nat) : Nat := natSumK (fun k => kgT (XS T0 N) (T0 + 2 * k) (cSt T0 k)) N

/-- **The global integrand** `F·G′/G`, with `η` clamped to one square of half-width `W` centred on the
real axis (so it also serves the reflected rectangle below) and `1/G` clamped at index `m`. -/
abbrev HZt (X W m : Nat) (F : Cx → Cx) (s : Cx) : Cx :=
  F s * wF (GT (ofInt_nonneg W) (boxG_edom X W 0)) (GTD (ofInt_nonneg W) (boxG_edom X W 0)) m s

/-- The residue sum of box `k`: its model roots, read and kept if inside. -/
abbrev SZ (T0 N : Nat) (f : Nat → Nat) (F : Cx → Cx) (E M k : Nat) : Cx :=
  c2pi * fSum F (((rootsT (zE (XS T0 N) (T0 + 2 * k) (cSt T0 k) E) (T0 + 2 * k)).map
    (rqa (nEf (XS T0 N) (T0 + 2 * k) (cSt T0 k) E M))).filter
      (inB (rbox (qlt_X (XS T0 N)) (yS_lt T0 f) k) (4 * m0E (XS T0 N) (T0 + 2 * k) (cSt T0 k) + 3)))

/-- The error of a box. -/
abbrev epsZk (B E X : Nat) (y1 y2 : Q) : R :=
  R.ofQ 4 * ((R.ofQ (mq B) * R.ofQ (invSucc E + invSucc E)) *
    (R.ofQ (Q.abs (σc - invSucc X)) + R.ofQ (Q.abs (y2 - y1))))

set_option maxHeartbeats 4000000 in
/-- **One box, against the global integrand.** -/
theorem zeta_box_k (T0 N : Nat) (hT0 : 5 ≤ T0) (f : Nat → Nat)
    (hL : ∀ k, k ≤ N + 1 → HLine (yS T0 f k) (clT (T0 + 2 * k))) {W m : Nat} (hW : T0 + 2 * N + 3 ≤ W)
    (hm : 2 * kgS T0 N + 2 ≤ m) {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') {M : Nat} (hM1 : 1 ≤ M)
    (sub : ∀ z, (rtall (qlt_X (XS T0 N)) (yS_lt T0 f) N).In z → r0.In z)
    (hxM1 : Q.Le (Q.abs (invSucc (XS T0 N))) (mq M)) (hxM2 : Q.Le (Q.abs σc) (mq M))
    (hyM : ∀ k, k ≤ N + 1 → Q.Le (Q.abs (yS T0 f k)) (mq M)) (E : Nat) {ω : Nat → Nat}
    (hH : UCS (rtall (qlt_X (XS T0 N)) (yS_lt T0 f) N).In (HZt (XS T0 N) W m F) ω) (k : Nat) (hk : k ≤ N) :
    R.Le (norm (rint (HZt (XS T0 N) W m F) (rbox (qlt_X (XS T0 N)) (yS_lt T0 f) k)
        (UCS.mono (fun z h => box_in_tall (qlt_X (XS T0 N)) (yS_lt T0 f) hk h) hH)
        ⟨hxM1, hxM2, hyM k (Nat.le_succ_of_le hk), hyM (k + 1) (Nat.succ_le_succ hk)⟩ + -SZ T0 N f F E M k))
      (epsZk H.B E (XS T0 N) (yS T0 f k) (yS T0 f (k + 1))) := by
  have hy1g : Q.Le (mq T0 + -invSucc 3) (yS T0 f 0) := yS_lo T0 f 0
  have hy2g : Q.Le (yS T0 f (N + 1)) (mq (T0 + 2 * N + 2) + invSucc 3) := by
    have h := yS_hi T0 f (N + 1)
    rw [show T0 + 2 * (N + 1) = T0 + 2 * N + 2 by omega] at h
    exact h
  have hT : 2 ≤ T0 + 2 * k := by omega
  have hX1 : 1 ≤ XS T0 N := one_le_natSumK (fun k => 4 * zXT (T0 + 2 * k + 3) + 3) (fun k => Nat.le_add_left 1 _) N
  have hXL : 4 * zXT (T0 + 2 * k + 3) + 3 ≤ XS T0 N := le_natSumK (fun k => 4 * zXT (T0 + 2 * k + 3) + 3) N hk
  have hL1 : HLine (yS T0 f k) (cSt T0 k) := HLine.mono (y := yS T0 f k) (c := clT (T0 + 2 * k)) (c' := cSt T0 k)
    (hL k (Nat.le_succ_of_le hk)) (Nat.le_add_right (clT (T0 + 2 * k)) (clT (T0 + 2 * (k + 1))))
  have hL2 : HLine (yS T0 f (k + 1)) (cSt T0 k) := HLine.mono (y := yS T0 f (k + 1))
    (c := clT (T0 + 2 * (k + 1))) (c' := cSt T0 k) (hL (k + 1) (Nat.succ_le_succ hk))
    (Nat.le_add_left (clT (T0 + 2 * (k + 1))) (clT (T0 + 2 * k)))
  have hy1 : Q.Le (mq (T0 + 2 * k) + -invSucc 3) (yS T0 f k) := yS_lo T0 f k
  have hy2 : Q.Le (yS T0 f (k + 1)) (mq (T0 + 2 * k + 2) + invSucc 3) := by
    have h := yS_hi T0 f (k + 1)
    rw [show T0 + 2 * (k + 1) = T0 + 2 * k + 2 by omega] at h
    exact h
  have hZy : Q.Le (mq (2 * 2)) (yS T0 f k) := Q.le_trans (yZ_q (Z := 1) (T := T0 + 2 * k) (by omega)) hy1
  have hy' := yS_lt T0 f k
  have subk : ∀ z, (boxT (XS T0 N) (yS T0 f k) (yS T0 f (k + 1)) hy').In z → r0.In z :=
    fun z h => sub z (box_in_tall (qlt_X (XS T0 N)) (yS_lt T0 f) hk h)
  have hMk : (boxT (XS T0 N) (yS T0 f k) (yS T0 f (k + 1)) hy').Bd M :=
    ⟨hxM1, hxM2, hyM k (Nat.le_succ_of_le hk), hyM (k + 1) (Nat.succ_le_succ hk)⟩
  obtain ⟨HGk⟩ := holoGT_r (r := boxT (XS T0 N) (yS T0 f k) (yS T0 f (k + 1)) hy') mq2_nonneg
    (boxT_edom (XS T0 N) (T0 + 2 * k))
    (fun z hz => fatT_box (μ := 0) (invSucc_nonneg _) hy1 hy2 (fat_of_near hz (self_near (Q.le_refl 0)))) hMk
    (m := 2 * mT (XS T0 N) + 1)
    (fun z hz s hs => boxT_edom _ _ s (fatT_box (mu_q _) hy1 hy2
      (fat_of_near hz (R.le_trans hs (R.ofQ_le (mar_q (mT (XS T0 N))))))))
  obtain ⟨ωk, hHk⟩ := ucs_FwF H subk HGk (2 * kgT (XS T0 N) (T0 + 2 * k) (cSt T0 k) + 2)
  have bz := box_zeta_E (X := XS T0 N) (T := T0 + 2 * k) (c := cSt T0 k) H hM1 hy' subk hMk hX1 hXL hT hL1 hL2
    hZy hy1 hy2 E hHk
  have onb := GT_onBdT (X := XS T0 N) (T := T0 + 2 * k) (c := cSt T0 k) (hy := hy') hX1 hXL hL1 hL2 hZy hy1 hy2
  have hkg : 2 * kgT (XS T0 N) (T0 + 2 * k) (cSt T0 k) + 2 ≤ 2 * kgS T0 N + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (le_natSumK (fun k => kgT (XS T0 N) (T0 + 2 * k) (cSt T0 k)) N hk)) 2
  have agree : ∀ x, (boxT (XS T0 N) (yS T0 f k) (yS T0 f (k + 1)) hy').In x →
      R.Le (R.ofQ (invSucc (kgT (XS T0 N) (T0 + 2 * k) (cSt T0 k))))
        (norm (GT mq2_nonneg (boxT_edom (XS T0 N) (T0 + 2 * k)) x)) →
      Eqv (HZt (XS T0 N) W m F x) (F x * wF (GT mq2_nonneg (boxT_edom (XS T0 N) (T0 + 2 * k)))
        (GTD mq2_nonneg (boxT_edom (XS T0 N) (T0 + 2 * k))) (2 * kgT (XS T0 N) (T0 + 2 * k) (cSt T0 k) + 2) x) := by
    intro x hx hlow
    have hxk := fatT_box (μ := 0) (invSucc_nonneg _) hy1 hy2 (fat_of_near hx (self_near (Q.le_refl 0)))
    have hxg : Box (x0G (XS T0 N) W) (mq 0) (mq W) x :=
      fatB0 (by omega) (hy := rtall_lt (yS_lt T0 f) N) (μ := 0) (invSucc_nonneg _)
        (Q.le_trans (by qfx) hy1g) (Q.le_trans hy2g (by qfx))
        (fat_of_near (r := boxT (XS T0 N) (yS T0 f 0) (yS T0 f (N + 1)) (rtall_lt (yS_lt T0 f) N))
          (box_in_tall (qlt_X (XS T0 N)) (yS_lt T0 f) hk hx) (self_near (Q.le_refl 0)))
    have e := GT_agree mq2_nonneg (boxT_edom (XS T0 N) (T0 + 2 * k)) (ofInt_nonneg W)
      (boxG_edom (XS T0 N) W 0) hxk hxg
    exact mul_respects (eqv_refl _) (eqv_symm (wF_agree e.1 e.2 hlow (Nat.le_refl _) (Nat.le_trans hkg hm)))
  have econg := rint_congr_bd (r := boxT (XS T0 N) (yS T0 f k) (yS T0 f (k + 1)) hy')
    (UCS.mono (fun z h => box_in_tall (qlt_X (XS T0 N)) (yS_lt T0 f) hk h) hH) hHk
    ⟨hxM1, hxM2, hyM k (Nat.le_succ_of_le hk), hyM (k + 1) (Nat.succ_le_succ hk)⟩ hMk
    (fun y t hyy => by
      rcases hyy with rfl | rfl
      · exact agree _ (hp_in (boxT (XS T0 N) (yS T0 f k) (yS T0 f (k + 1)) hy') (Q.le_refl _) (Q.le_of_lt hy') t)
          (onb t).1
      · exact agree _ (hp_in (boxT (XS T0 N) (yS T0 f k) (yS T0 f (k + 1)) hy') (Q.le_of_lt hy') (Q.le_refl _) t)
          (onb t).2.1)
    (fun x t hxx => by
      rcases hxx with rfl | rfl
      · exact agree _ (vp_in (boxT (XS T0 N) (yS T0 f k) (yS T0 f (k + 1)) hy') (Q.le_refl _)
          (Q.le_of_lt (qlt_X (XS T0 N))) t) (onb t).2.2.1
      · exact agree _ (vp_in (boxT (XS T0 N) (yS T0 f k) (yS T0 f (k + 1)) hy') (Q.le_of_lt (qlt_X (XS T0 N)))
          (Q.le_refl _) t) (onb t).2.2.2)
  exact R.le_trans (R.le_of_eqv (norm_respects (add_respects econg (eqv_refl _)))) bz

set_option maxHeartbeats 4000000 in
/-- **The residue formula for ζ on a tall rectangle**, heights `T₀ … T₀ + 2N + 2`, zeros as model roots. -/
theorem zeta_stack (T0 N : Nat) (hT0 : 5 ≤ T0) : ∃ f : Nat → Nat,
    (∀ k, k ≤ N + 1 → HLine (yS T0 f k) (clT (T0 + 2 * k))) ∧
    ∀ {W m : Nat} (hW : T0 + 2 * N + 3 ≤ W) (hm : 2 * kgS T0 N + 2 ≤ m)
      {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') {M : Nat} (hM1 : 1 ≤ M)
      (sub : ∀ z, (rtall (qlt_X (XS T0 N)) (yS_lt T0 f) N).In z → r0.In z)
      (hxM1 : Q.Le (Q.abs (invSucc (XS T0 N))) (mq M)) (hxM2 : Q.Le (Q.abs σc) (mq M))
      (hyM : ∀ k, k ≤ N + 1 → Q.Le (Q.abs (yS T0 f k)) (mq M)) (E : Nat) {ω : Nat → Nat}
      (hH : UCS (rtall (qlt_X (XS T0 N)) (yS_lt T0 f) N).In (HZt (XS T0 N) W m F) ω),
      R.Le (norm (rint (HZt (XS T0 N) W m F) (rtall (qlt_X (XS T0 N)) (yS_lt T0 f) N) hH
          ⟨hxM1, hxM2, hyM 0 (Nat.zero_le _), hyM (N + 1) (Nat.le_refl _)⟩ +
          -csumK (SZ T0 N f F E M) (N + 1)))
        (rsumK (fun k => epsZk H.B E (XS T0 N) (yS T0 f k) (yS T0 f (k + 1))) (N + 1)) := by
  obtain ⟨f, hf⟩ := lines_choose T0 hT0 (N + 1)
  have hL : ∀ k, k ≤ N + 1 → HLine (yS T0 f k) (clT (T0 + 2 * k)) := fun k hk => by
    show HLine (yT (T0 + 2 * k) (fcS T0 f k)) _
    rw [show fcS T0 f k = f k from Nat.min_eq_left (hf k hk).1]
    exact (hf k hk).2
  refine ⟨f, hL, fun {W m} hW hm {r0 F F'} H M hM1 sub hxM1 hxM2 hyM E ω hH => ?_⟩
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (HZt (XS T0 N) W m F a) (HZt (XS T0 N) W m F b) := fun h =>
    mul_respects (H.eF h) (mul_respects (GTD_resp _ _ h) (kern_respects 0 0 _ (GT_resp _ _ h)))
  exact rint_stack (qlt_X (XS T0 N)) (yS_lt T0 f) hFe hH hxM1 hxM2 hyM _ _
    (fun k hk => zeta_box_k T0 N hT0 f hL hW hm H hM1 sub hxM1 hxM2 hyM E hH k hk) N (Nat.le_refl N)

end Cx

end TDLean.Constructive
