/-
  TDLean.Constructive.CxZetaRegionW -- **W372: `|ζ| ≫ 1/log T` on `σ ≥ 1 − c/log T`, at every height**.

  `Cx.zeta_region_gen` (W370) with `|Im s − T₁| ≤ 11/20` instead of `≤ 1/4`, so that rounding any height to the
  nearest `T₁` covers it: the root zone is widened to `|Im a| ≤ 11/10` (`Cx.zf_model_gen_w`, W371), the reading
  threshold to `109/100`, so the roots off the zone are still `≥ 1/4` from `s₁`.
  * **`Cx.zeta_region_gen_w`**: `|(s−1)ζ(s)| ≥ g/(8(2C+1))` for `s` in the zone at height `T₁`, `|Im s − T₁| ≤ 11/20`,
    `1 − δ/4 ≤ Re s ≤ 1 + δ/4`, with `M′` taken at `L = blen(2T₁ + 16)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFWide
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `qrh2` without `push_cast` (core `push_cast` loops here). -/
local macro "qrh2N" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try unfold invSucc); simp only [add_num, add_den, neg_num,
    neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; try iring))


abbrev rZw : Q := ⟨109, 100, by decide⟩
abbrev q710 : Q := ⟨7, 10, by decide⟩

theorem big_okW16 (a b c C : Nat) {T1 : Nat} (hbig : 2 * blen (4 * CcW a b c C) + 32 ≤ blen (T1 + 8)) :
    2 * (116 + 8 * (MmW a b c (blen (2 * T1 + 16)) + 1) * (DmL a b (blen (2 * T1 + 16)) + 3)) *
        (4 * MmW a b c (blen (2 * T1 + 16)) + 12) ≤ T1 + 8 ∧
      64 * C * (4 * MmW a b c (blen (2 * T1 + 16)) + 12) ≤ T1 + 8 := by
  have hL1 : blen (T1 + 8) ≤ blen (2 * T1 + 16) := blen_mono (by omega)
  have hL2 : blen (2 * T1 + 16) ≤ blen (T1 + 8) + 1 :=
    Nat.le_trans (blen_mono (show 2 * T1 + 16 ≤ 2 * (T1 + 8) by omega)) (blen_two_mul _)
  generalize blen (2 * T1 + 16) = L at *
  have hL : 1 ≤ L := by omega
  have hM := MmL_le a b c hL
  have hMW : MmW a b c L + 1 ≤ mW a b c * L := mw_aux hM
  have b1 := big_le (D := DmL a b L) (M := MmW a b c L) hL (DmL_le a b hL) hMW
  have b1' : 64 * C * (4 * MmW a b c L + 12) ≤ 64 * C * (4 * mW a b c + 8) * (L * L * L) := b1_aux hL hMW
  have b2 := cube_le_pow (4 * CcW a b c C) L (by omega)
  have b3 : 2 ^ L = 4 * 2 ^ (L - 2) := by
    rw [show L = L - 2 + 2 by omega, Nat.pow_add]; simp only [Nat.add_sub_cancel]; iring
  have b4 : 2 ^ (L - 2) ≤ 2 ^ (blen (T1 + 8) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have b5 := pow_blen_pred (show 1 ≤ T1 + 8 by omega)
  have b6 : CcW a b c C * (L * L * L) ≤ 2 ^ (L - 2) := by
    have e : 4 * CcW a b c C * (L * L * L) = 4 * (CcW a b c C * (L * L * L)) := by iring
    rw [e, b3] at b2
    generalize CcW a b c C * (L * L * L) = P at b2 ⊢
    generalize 2 ^ (L - 2) = Q at b2 ⊢
    omega
  have hsum : CcW a b c C * (L * L * L) = 2 * (116 + 8 * mW a b c * ((a + b) + 3)) * (4 * mW a b c + 8) * (L * L * L) +
      64 * C * (4 * mW a b c + 8) * (L * L * L) := Nat.add_mul _ _ _
  exact fin_aux hsum (Nat.le_trans b6 (Nat.le_trans b4 b5)) b1 b1'

theorem quarter_of_im_hi_w {x1 a : Cx} (hx : R.Le (R.abs x1.im) (R.ofQ qH)) (ha : R.Le (R.ofQ (rZw + -invSucc 999)) a.im) :
    R.Le (R.ofQ q14) (norm (x1 + -a)) := by
  have h1 : R.Le x1.im (R.ofQ qH) := R.le_trans (R.le_abs_self' _) hx
  have h2 : R.Le (R.ofQ q14) (-(x1 + -a).im) := by
    change R.Le _ (-(x1.im + -a.im))
    refine R.le_trans (R.ofQ_le (show Q.Le q14 (rZw + -invSucc 999 + -qH) by unfold q14 rZw qH invSucc Q.Le; decide)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (rZw + -invSucc 999 + -qH))
      (e2 := .add (.const (rZw + -invSucc 999)) (.neg (.const qH))) fun _ => Q.eqv_refl _))
      (R.le_trans (R.add_le_add ha (R.neg_le_neg h1)) (R.le_of_eqv ?_))
    exact RE.eqv [x1.im, a.im] (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.var 1))))
      fun v => by qr2
  exact R.le_trans h2 (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (norm_ge_im _))

theorem quarter_of_im_lo_w {x1 a : Cx} (hx : R.Le (R.abs x1.im) (R.ofQ qH)) (ha : R.Le a.im (R.ofQ (-rZw + invSucc 999))) :
    R.Le (R.ofQ q14) (norm (x1 + -a)) := by
  have h1 : R.Le (-R.ofQ qH) x1.im := R.le_trans (R.neg_le_neg hx) (R.neg_abs_le_self' _)
  have h2 : R.Le (R.ofQ q14) (x1 + -a).im := by
    change R.Le _ (x1.im + -a.im)
    refine R.le_trans (R.ofQ_le (show Q.Le q14 (-qH + -(-rZw + invSucc 999)) by unfold q14 rZw qH invSucc Q.Le; decide)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-qH + -(-rZw + invSucc 999)))
      (e2 := .add (.neg (.const qH)) (.neg (.const (-rZw + invSucc 999)))) fun _ => Q.eqv_refl _))
      (R.add_le_add h1 (R.neg_le_neg ha))
  exact R.le_trans h2 (R.le_trans (R.le_abs_self' _) (norm_ge_im _))

theorem quarter_of_norm_w {x1 a : Cx} (hx : R.Le (norm x1) (R.ofQ q710)) (ha : R.Le (R.ofQ (q4m + -invSucc 999)) (norm a)) :
    R.Le (R.ofQ q14) (norm (x1 + -a)) := by
  have h1 : R.Le (norm a) (norm (x1 + -a) + norm x1) :=
    R.le_trans (R.le_of_eqv (norm_respects (show Eqv a (-(x1 + -a) + x1) from ghL_alg' x1 a)))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv (norm_neg _)) (R.le_refl _)))
  have h2 : R.Le (R.ofQ (q4m + -invSucc 999)) (norm (x1 + -a) + R.ofQ q710) := R.le_trans ha (R.le_trans h1
    (R.add_le_add (R.le_refl _) hx))
  refine R.le_trans (R.ofQ_le (show Q.Le q14 (q4m + -invSucc 999 + -q710) by unfold q14 q4m q710 invSucc Q.Le; decide)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (q4m + -invSucc 999 + -q710))
    (e2 := .add (.const (q4m + -invSucc 999)) (.neg (.const q710))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [norm (x1 + -a)] (e1 := .add (.add (.var 0) (.const q710)) (.neg (.const q710))) (e2 := .var 0) fun v => by qr2

/-- **The root classification**: `Re K ≥ −8` and `2h Re K ≤ θ`. -/
theorem root_K_bounds_w {x1 a K : Cx} {h : R} {q θ : Q} (hq : 0 < q.num)
    (hK : Eqv ((x1 + -a) * K) (ofR (R.ofQ 1)))
    (hcase : R.Le (R.ofQ 0) (x1 + -a).re ∨ R.Le (R.ofQ qR52) (norm (x1 + -a)))
    (hzone : R.Le (norm a) (R.ofQ (mq 4)) → R.Le (R.abs a.im) (R.ofQ qW) → R.Le (R.ofQ q) (x1 + -a).re)
    (hx1im : R.Le (R.abs x1.im) (R.ofQ qH)) (hx1n : R.Le (norm x1) (R.ofQ q710)) (hh0 : R.Le (R.ofQ 0) h)
    (hhq : R.Le (R.ofQ 2 * h * R.ofQ (Q.inv q hq)) (R.ofQ θ)) (hh8 : R.Le (R.ofQ 2 * h * R.ofQ (mq 8)) (R.ofQ θ)) :
    R.Le (-R.ofQ (mq 8)) K.re ∧ R.Le (R.ofQ 2 * h * K.re) (R.ofQ θ) := by
  have h2h : R.Le (R.ofQ 0) (R.ofQ 2 * h) := R.mul_nonneg (R.ofQ_le (by decide)) hh0
  -- `‖x₁ − a‖ ≥ r` ⇒ `|Re K| ≤ 2/r ≤ 8`
  have of_far : ∀ {r : Q} (hr : 0 < r.num), Q.Le (mq 2 * Q.inv r hr) (mq 8) → R.Le (R.ofQ r) (norm (x1 + -a)) →
      R.Le (-R.ofQ (mq 8)) K.re ∧ R.Le (R.ofQ 2 * h * K.re) (R.ofQ θ) := by
    intro r hr hr8 hd
    have hn := R.le_trans (K_far hK hr hd) (R.ofQ_le hr8)
    have ha := R.le_trans (abs_re_le K) hn
    exact ⟨R.le_trans (R.neg_le_neg ha) (R.neg_abs_le_self' _),
      R.le_trans (R.mul_le_mul_left' h2h (R.le_trans (R.le_abs_self' _) ha)) hh8⟩
  rcases hcase with hl | hf
  · have k0 := K_left hK hl
    have lo : R.Le (-R.ofQ (mq 8)) K.re := R.le_trans (R.ofQ_le (by unfold mq ofInt Q.Le; decide : Q.Le (-(mq 8)) 0)) k0
    cases (inferInstance : Decidable (Q.Le (a.im.seq 999) rZw)) with
    | isFalse n1 =>
      have := R.le_trans (R.ofQ_le (Q.add_le_add (not_le_q n1) (Q.le_refl (-invSucc 999)))) (rlo a.im)
      exact of_far (r := q14) (by decide) q14_inv8 (quarter_of_im_hi_w hx1im this)
    | isTrue y1 =>
      cases (inferInstance : Decidable (Q.Le (-rZw) (a.im.seq 999))) with
      | isFalse n2 =>
        have := R.le_trans (rhi a.im) (R.ofQ_le (Q.add_le_add (Q.le_of_lt (Q.lt_of_not_le n2)) (Q.le_refl (invSucc 999))))
        exact of_far (r := q14) (by decide) q14_inv8 (quarter_of_im_lo_w hx1im this)
      | isTrue y2 =>
        cases (inferInstance : Decidable (Q.Le ((norm a).seq 999) q4m)) with
        | isFalse n3 =>
          have := R.le_trans (R.ofQ_le (Q.add_le_add (not_le_q n3) (Q.le_refl (-invSucc 999)))) (rlo (norm a))
          exact of_far (r := q14) (by decide) q14_inv8 (quarter_of_norm_w hx1n this)
        | isTrue y3 =>
          have hn4 : R.Le (norm a) (R.ofQ (mq 4)) := R.le_trans (rhi (norm a))
            (R.ofQ_le (Q.le_trans (Q.add_le_add y3 (Q.le_refl _)) (by unfold q4m mq ofInt invSucc Q.Le; decide)))
          have hlo : R.Le (R.ofQ (-qW)) a.im := R.le_trans (R.ofQ_le (Q.le_trans
            (by unfold qW rZw invSucc Q.Le; decide : Q.Le (-qW) (-rZw + -invSucc 999)) (Q.add_le_add y2 (Q.le_refl _)))) (rlo a.im)
          have hhi : R.Le a.im (R.ofQ qW) := R.le_trans (rhi a.im) (R.ofQ_le (Q.le_trans (Q.add_le_add y1 (Q.le_refl _))
            (by unfold qW rZw invSucc Q.Le; decide)))
          have hz := hzone hn4 (abs_le_bothQ hlo hhi)
          have hk := K_zone hK hq hz
          exact ⟨lo, R.le_trans (R.mul_le_mul_left' h2h hk) hhq⟩
  · exact of_far (r := qR52) (by decide) q52_inv8 hf

/-- The shifted point: `‖⟨σ₁, y⟩ − c‖ ≤ 3/8` when `|y − T| ≤ 1/4`. -/
theorem x1_norm_w {Mm T : Nat} (hM : 7 ≤ Mm) {y : R} (hy : R.Le (R.abs (y + -R.ofQ (mq T))) (R.ofQ qH)) :
    R.Le (norm ((⟨σM Mm, y⟩ : Cx) + -zcT T)) (R.ofQ q710) := by
  change R.Le (R.abs (σM Mm + -R.ofQ σc) + R.abs (y + -R.ofQ (mq T))) _
  have h1 : R.Le (R.abs (σM Mm + -R.ofQ σc)) (R.ofQ q18) := by
    refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc Mm))) (.neg (.const σc)))
      (e2 := .const (1 + invSucc Mm + -σc)) fun _ => Q.eqv_refl _)) (abs_le_bothQ (R.ofQ_le ?_) (R.ofQ_le ?_))
    · unfold q18 σc invSucc Q.Le; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; omega
    · unfold q18 σc invSucc Q.Le; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; omega
  exact R.le_trans (R.add_le_add h1 hy) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by unfold q18 qH q710 Q.Le; decide)))

set_option maxHeartbeats 4000000 in
/-- **The precision conditions of `point_W` at the line `M′`**, past the threshold. -/
theorem pointW_conds16 (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) {T1 : Nat} (hT1 : 6 ≤ T1)
    (hbigW : 2 * blen (4 * CcW a b C0n (Cbd 34 + 1)) + 32 ≤ blen (T1 + 8)) :
    Q.Lt (mq 4 * (eM (T1 + 6 + 2) T1 * eM (T1 + 6 + 2) T1))
        (ℓx (MmW a b C0n (blen (2 * T1 + 16))) * ℓx (MmW a b C0n (blen (2 * T1 + 16)))) ∧
      Q.Le (mq (bpA (T1 + 6 + 2) (T1 + 6) - 1 + 1) * eM (T1 + 6 + 2) T1) (mq 1) ∧
      Q.Le (mq 2 * ((εd (bpA (T1 + 6 + 2) (T1 + 6) - 1) +
          qbF (T1 + 6 + 2) T1 (MmW a b C0n (blen (2 * T1 + 16))) * eM (T1 + 6 + 2) T1) *
        (εd (bpA (T1 + 6 + 2) (T1 + 6) - 1) +
          qbF (T1 + 6 + 2) T1 (MmW a b C0n (blen (2 * T1 + 16))) * eM (T1 + 6 + 2) T1)))
        ((gMz (MmW a b C0n (blen (2 * T1 + 16))) * 1) * (gMz (MmW a b C0n (blen (2 * T1 + 16))) * 1)) ∧
      2 * etaB 0 2 ≤ MmW a b C0n (blen (2 * T1 + 16)) + 1 ∧
      39 ≤ MmW a b C0n (blen (2 * T1 + 16)) ∧
      4 * (3 + C0n) + 32 * (DM (T1 + 6 + 2) T1 + 3) ≤ MmW a b C0n (blen (2 * T1 + 16)) + 1 ∧
      64 * (Cbd 34 + 1) * (4 * MmW a b C0n (blen (2 * T1 + 16)) + 12) ≤ T1 + 8 := by
  obtain ⟨hb1, hb2⟩ := big_okW16 a b C0n (Cbd 34 + 1) hbigW
  have hD1 : DM (T1 + 6 + 2) T1 ≤ DmL a b (blen (2 * T1 + 16)) := by
    have h := hdeg (T1 + 6)
    have hm : blen (T1 + 6 + 2) ≤ blen (2 * T1 + 16) := blen_mono (by omega)
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left a hm) b)
  have hA1 := bpA_ge (T1 + 6 + 2) (T1 + 6)
  generalize blen (2 * T1 + 16) = L at hb1 hb2 hD1 ⊢
  have hMm1 : MmW a b C0n L + 1 = 28 * (8 * DmL a b L + 6 * C0n + 48) := by unfold MmW MmL; omega
  generalize MmW a b C0n L = Mm at hb1 hb2 hMm1 ⊢
  generalize DmL a b L = Dm at hb1 hD1 hMm1
  have hbX : 2 * 116 * (4 * Mm + 12) ≤ T1 + 8 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_right 116 _))) hb1
  have hA1' : 1 ≤ bpA (T1 + 6 + 2) (T1 + 6) := by omega
  have hX := condX2 (A := bpA (T1 + 6 + 2) (T1 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) hA1'
    (by have := xs_cond (A := bpA (T1 + 6 + 2) (T1 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) (by omega) (by omega); omega)
  have hK := condK2 (KK := bpA (T1 + 6 + 2) (T1 + 6) - 1) hA1' (by omega)
  have hq1 : 116 + 1 * ((DM (T1 + 6 + 2) T1 + 3) * (2 * (2 * Mm + 2))) ≤ 116 + 8 * (Mm + 1) * (Dm + 3) := by
    have e : 1 * ((DM (T1 + 6 + 2) T1 + 3) * (2 * (2 * Mm + 2))) = 4 * (Mm + 1) * (DM (T1 + 6 + 2) T1 + 3) := by iring
    rw [e]
    have := Nat.mul_le_mul_left (4 * (Mm + 1)) (show DM (T1 + 6 + 2) T1 + 3 ≤ Dm + 3 by omega)
    have e2 : 8 * (Mm + 1) * (Dm + 3) = 2 * (4 * (Mm + 1) * (Dm + 3)) := by iring
    omega
  have hC := condC_core (hqb := qbF_eqv (T1 + 6 + 2) T1 Mm) (hε := one_e (bpA (T1 + 6 + 2) (T1 + 6) - 1))
    (KK := bpA (T1 + 6 + 2) (T1 + 6) - 1) (hKA := Nat.le_refl _) (hg := gMz_sq Mm) (h := by
      rw [kprod_G Mm]
      refine sq_cond (Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq1)) hb1) ?_)
      omega)
  have hB : 2 * etaB 0 2 ≤ Mm + 1 := by unfold C0n at hMm1; omega
  have h39 : 39 ≤ Mm := by omega
  have hs : 4 * (3 + C0n) + 32 * (DM (T1 + 6 + 2) T1 + 3) ≤ Mm + 1 := by omega
  exact ⟨hX, hK, hC, hB, h39, hs, hb2⟩

/-- The line `M′` at height `T₁`. -/
abbrev MmR16 (a b T1 : Nat) : Nat := MmW a b C0n (blen (2 * T1 + 16))

set_option maxHeartbeats 8000000 in
/-- **`|ζ| ≫ 1/log T` on the zero-free region**: for `s` in the zone of the model at height `T₁` (past the
threshold), with `|Im s − T₁| ≤ 1/4` and `1 − δ/4 ≤ Re s ≤ 1 + δ/4`:
**`|G(s)| = |(s−1)ζ(s)| ≥ λ = g/(8(2C + 1))`**, `g = 1/(4M′ + 12)`, `M′ = O(log T₁)`, `C = Cbd 34 + 1`. -/
theorem zeta_region_gen_w (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) {T1 : Nat} (hT1 : 6 ≤ T1)
    (hbig0 : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T1 + 8))
    (hbigW : 2 * blen (4 * CcW a b C0n (Cbd 34 + 1)) + 32 ≤ blen (T1 + 8)) {s : Cx} (hz : Zone T1 s)
    (hre1 : R.Le (R.ofQ (1 + -invSucc (MmR16 a b T1))) s.re) (hre2 : R.Le s.re (σM (MmR16 a b T1)))
    (him : R.Le (R.abs (s.im + -R.ofQ (mq T1))) (R.ofQ qH)) :
    R.Le (R.ofQ (lamR (MmR16 a b T1) (Cbd 34 + 1)))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 (T1 + 6) s hz.hs hz.hS)) := by
  obtain ⟨hX, hK, hC, hB, h39, hsum, hb2⟩ := pointW_conds16 a b hdeg hT1 hbigW
  have hγ : R.Le (R.abs (s.im + -R.ofQ (mq T1))) (R.ofQ qH) := him
  have hg : 0 < (gMz (MmR16 a b T1)).num := by unfold gMz; simp only [mul_num, invSucc]; decide
  have heg : 0 < (gMz (MmR16 a b T1) * 1).num := by
    unfold gMz; simp only [mul_num, invSucc, show (1 : Q).num = 1 from rfl]; decide
  obtain ⟨hW, hroots, hp1⟩ := point_W (T1 + 6 + 2) T1 (MmR16 a b T1) (bpA (T1 + 6 + 2) (T1 + 6) - 1) hT1
    (Nat.le_trans (by decide) h39) hB (τ := s.im) hγ hX hK hg heg hC
  -- the step `h = σ₁ − Re s ∈ [0, 2/(M′+1)]`
  have hh0 : R.Le (R.ofQ 0) (σM (MmR16 a b T1) + -s.re) := R.sub_nonneg hre2
  have hhδ : R.Le (σM (MmR16 a b T1) + -s.re) (R.ofQ (mq 2 * invSucc (MmR16 a b T1))) := by
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hre1)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc (MmR16 a b T1)))) (.neg (.const (1 + -invSucc (MmR16 a b T1)))))
      (e2 := .const (mq 2 * invSucc (MmR16 a b T1))) fun v => by qrh2N
  have hx : Eqv (((⟨σM (MmR16 a b T1), s.im⟩ : Cx) + -zcT T1) + -(s + -zcT T1)) (ofR (σM (MmR16 a b T1) + -s.re)) := by
    constructor
    · change R.Eqv ((σM (MmR16 a b T1) + -R.ofQ σc) + -(s.re + -R.ofQ σc)) (σM (MmR16 a b T1) + -s.re)
      exact RE.eqv [σM (MmR16 a b T1), s.re] (e1 := .add (.add (.var 0) (.neg (.const σc))) (.neg (.add (.var 1) (.neg (.const σc)))))
        (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qr2
    · change R.Eqv ((s.im + -R.ofQ (mq T1)) + -(s.im + -R.ofQ (mq T1))) (R.ofQ 0)
      exact RE.eqv [s.im] (e1 := .add (.add (.var 0) (.neg (.const (mq T1)))) (.neg (.add (.var 0) (.neg (.const (mq T1))))))
        (e2 := .const 0) fun v => by qr2
  have hx1n := x1_norm_w (Mm := MmR16 a b T1) (T := T1) (Nat.le_trans (by decide) h39) him
  -- the roots
  have hzone : ∀ a0, a0 ∈ (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).1 →
      R.Le (norm a0) (R.ofQ (mq 4)) → R.Le (R.abs a0.im) (R.ofQ qW) →
      R.Le (R.ofQ (mq 5 * invSucc (MmR16 a b T1))) ((((⟨σM (MmR16 a b T1), s.im⟩ : Cx) + -zcT T1) + -a0).re) := by
    intro a0 ha hza hai
    have hγ1 : R.Le (R.abs ((zcT T1 + a0).im + -R.ofQ (mq T1))) (R.ofQ qW) := by
      refine R.le_of_eqv_of_le (R.abs_respects ?_) hai
      change R.Eqv ((R.ofQ (mq T1) + a0.im) + -R.ofQ (mq T1)) a0.im
      exact RE.eqv [a0.im] (e1 := .add (.add (.const (mq T1)) (.var 0)) (.neg (.const (mq T1)))) (e2 := .var 0) fun v => by qr2
    exact zone_q (M := MmL a b C0n (blen (2 * T1 + 16))) (zf_model_gen_w a b hdeg hT1 hbig0 ha hza hγ1)
  have hbounds : ∀ a0, a0 ∈ (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).1 →
      R.Le (-R.ofQ (mq 8)) (wkn a0 (2 * MmR16 a b T1 + 2) ((⟨σM (MmR16 a b T1), s.im⟩ : Cx) + -zcT T1)).re ∧
      R.Le (R.ofQ 2 * (σM (MmR16 a b T1) + -s.re) * (wkn a0 (2 * MmR16 a b T1 + 2) ((⟨σM (MmR16 a b T1), s.im⟩ : Cx) + -zcT T1)).re)
        (R.ofQ q45) := fun a0 ha =>
    root_K_bounds_w (q5_pos _) (wkn_mul (hroots a0 ha).1) (hroots a0 ha).2 (hzone a0 ha) him hx1n hh0
      (hhq_of hh0 hhδ) (hh8_of h39 hhδ)
  -- the product over the roots
  have hlen := (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).2.1
  have hfac := (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).2.2
  have h2h : R.Le (R.ofQ 0) (R.ofQ 2 * (σM (MmR16 a b T1) + -s.re)) := R.mul_nonneg (R.ofQ_le (by decide)) hh0
  have hprod := prodLowerR_inst hx hroots hbounds h2h
  -- `Σ w ≤ 5`
  have hlin := rsumL_lin (R.ofQ 2 * (σM (MmR16 a b T1) + -s.re)) (R.ofQ 2 * (σM (MmR16 a b T1) + -s.re) * R.ofQ (mq 8))
    (2 * MmR16 a b T1 + 2) ((⟨σM (MmR16 a b T1), s.im⟩ : Cx) + -zcT T1)
    (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).1
  rw [hlen] at hlin
  have hA : R.Le (R.ofQ 2 * (σM (MmR16 a b T1) + -s.re)) (R.ofQ (mq 2 * (mq 2 * invSucc (MmR16 a b T1)))) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) hhδ) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const 2) (.const (mq 2 * invSucc (MmR16 a b T1)))) (e2 := .const (mq 2 * (mq 2 * invSucc (MmR16 a b T1))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, mq, ofInt]; push_cast; iring))
  have hs5 := R.le_of_eqv_of_le hlin (sumw_le h2h hA hW hsum)
  have hexp : R.Le (R.exp (-R.ofQ (mq 30))) (R.exp (-(R.ofQ (mq 5) *
      rsumL (fun a0 => R.ofQ 2 * (σM (MmR16 a b T1) + -s.re) * (wkn a0 (2 * MmR16 a b T1 + 2) ((⟨σM (MmR16 a b T1), s.im⟩ : Cx) + -zcT T1)).re +
        R.ofQ 2 * (σM (MmR16 a b T1) + -s.re) * R.ofQ (mq 8))
        (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).1))) :=
    R.exp_mono (R.neg_le_neg (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 5)) hs5)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 5)) (.const (mq 5))) (e2 := .const (mq 5 * mq 5))
        fun _ => Q.eqv_refl _)) (R.ofQ_le q25_30))))
  have hp30 := R.le_trans (R.mul_le_mul_left' (normSq_nonneg _) hexp) hprod
  have h2 := kp_normSq (κ := κM (T1 + 6 + 2) T1) hfac hp30
  -- `|κ p(s₁ − c)| ≥ g/2`
  have hel := e_le_lam (Mm := MmR16 a b T1) (C := Cbd 34) (bpA_ge (T1 + 6 + 2) (T1 + 6)) hb2
  have hg2 := qhalf_le (lamR_half (MmR16 a b T1) (Cbd 34 + 1)) hel
  have h1 : R.Le (R.ofQ (gMz (MmR16 a b T1) * invSucc 1)) (norm (κM (T1 + 6 + 2) T1 * peval (zpT (T1 + 6 + 2) T1)
      ((⟨σM (MmR16 a b T1), s.im⟩ : Cx) + -zcT T1))) :=
    R.le_trans (R.ofQ_le hg2) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (gMz (MmR16 a b T1) + -invSucc (bpA (T1 + 6 + 2) (T1 + 6) - 1)))
      (e2 := .add (.const (gMz (MmR16 a b T1))) (.neg (.const (invSucc (bpA (T1 + 6 + 2) (T1 + 6) - 1))))) fun _ => Q.eqv_refl _)) hp1)
  have hE : R.Le (R.ofQ 1) (R.exp (-R.ofQ (mq 30)) * R.ofQ (mq (Cbd 34 + 1))) :=
    exp_C_succ exp30_low
  have hq : 0 < (gMz (MmR16 a b T1) * invSucc 1 * invSucc (2 * (Cbd 34 + 1))).num := by
    unfold gMz; simp only [mul_num, invSucc]; decide
  have hg0 : Q.Le 0 (gMz (MmR16 a b T1) * invSucc 1) :=
    Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _)
  have hlow := low_chain hq hg0 h1 h2 hE
  -- the model at `s`
  have hm := zm_G (T1 + 6 + 2) T1 hz.hu hz.hS hz.hk hz.hσ hz.hs hz.hS
  have hfin := norm_lower_of_close hlow (R.le_of_eqv_of_le (norm_sub_comm _ _) hm)
  refine R.le_trans (R.ofQ_le (qfin_lam (lam_double (MmR16 a b T1) (Cbd 34 + 1)) hel)) (R.le_trans (R.le_of_eqv ?_) hfin)
  exact RE.eqv [] (e1 := .const (gMz (MmR16 a b T1) * invSucc 1 * invSucc (2 * (Cbd 34 + 1)) +
      -invSucc (bpA (T1 + 6 + 2) (T1 + 6) - 1)))
    (e2 := .add (.const (gMz (MmR16 a b T1) * invSucc 1 * invSucc (2 * (Cbd 34 + 1))))
      (.neg (.const (invSucc (bpA (T1 + 6 + 2) (T1 + 6) - 1))))) fun _ => Q.eqv_refl _

end Cx

end TDLean.Constructive
