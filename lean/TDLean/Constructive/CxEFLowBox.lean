/-
  TDLean.Constructive.CxEFLowBox -- **EF7c-d: no residues in the strip below height 5**.

  The low box `r = [1/(X+1), 9/8] × [−y, y]`, `y ≤ 6`, with its margin `8/(m+1)`: there `|G| ≥ 1/(K+1)` with `K`
  independent of `X` (`Cx.low_apart`): from the certificate away from `s = 1` (`Cx.G_low_cert`), and from the log⁹
  region `Cx.zrg_apart` near `Re s = 1`, split at `Re s = 1 − 1/(E+1)` by `R.le_cases`. So the margin is a zero-free
  region in the strip (`Cx.zLow`), `G′/G` is holomorphic there (`Cx.fam_rLD`), and for `F` holomorphic near `r`:

    **`∮_{∂r} F·G′/G = 0`** (`Cx.low_cauchy`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFLowG
import TDLean.Constructive.CxEFHoloJ
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem inv_den_le {d : Q} (h : 1 ≤ d.num) : Q.Le (invSucc d.den) d := by
  have h1 := Int.mul_le_mul_of_nonneg_right h (show (0 : Int) ≤ ((d.den : Int) + 1) by omega)
  unfold Q.Le invSucc; simp only; push_cast
  revert h1; iring_nf; intro h1; omega

/-- The constant of the low box: independent of `X`. -/
abbrev KLow (T : Nat) : Nat := CGX 9 9 + zrK (T + 3)

/-- The reading index separating the certificate from the log⁹ region. -/
abbrev ELow (T : Nat) : Nat := (zdT T).den

section
variable {X : Nat} {y : Q} {hy : Q.Lt (-y) y} (hy6 : Q.Le y (mq 6)) {μ : Q} (hμ : Q.Le μ (invSucc (2 * X + 1)))
include hy6 hμ

theorem lowIm {s : Cx} (hs : Fat (boxT X (-y) y hy) μ s) : R.Le (R.abs s.im) (R.ofQ (mq 7)) := by
  have hμ1 : Q.Le μ (invSucc 1) := Q.le_trans hμ (invSucc_anti (by omega))
  have i1 : R.Le (R.ofQ (-mq 6 + -invSucc 1)) s.im :=
    R.le_trans (R.ofQ_le (Q.add_le_add (Q.neg_le_neg' hy6) (Q.neg_le_neg' hμ1))) hs.2.1
  have i2 : R.Le s.im (R.ofQ (mq 6 + invSucc 1)) := R.le_trans hs.2.2 (R.ofQ_le (Q.add_le_add hy6 hμ1))
  exact abs_btw i1 i2 (by unfold Q.Le mq ofInt invSucc; decide) (by unfold Q.Le mq ofInt invSucc; decide)

theorem lowNorm {s : Cx} (hs : Fat (boxT X (-y) y hy) μ s) : R.Le (norm s) (R.ofQ (mq 9)) := by
  obtain ⟨re1, re2⟩ := fatT_re hμ hs
  have hre := abs_btw (c := mq 2) re1 re2 (by qfx) (by qfx)
  show R.Le (R.abs s.re + R.abs s.im) _
  exact R.le_trans (R.add_le_add hre (lowIm hy6 hμ hs)) (R.le_of_eqv (mq_addR 2 7))

/-- **`|G| ≥ 1/(K+1)` on the margin of the low box.** -/
theorem low_apart {T : Nat} (hT : 4 ≤ T) {s : Cx} (hs : Fat (boxT X (-y) y hy) μ s) {j' S' : Nat} (hs' : ZStrip j' s)
    (hS' : R.Le (norm s) (R.ofQ (mq S'))) :
    R.Le (R.ofQ (invSucc (KLow T))) (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j' S' s hs' hS')) := by
  obtain ⟨re1, re2⟩ := fatT_re hμ hs
  have him := lowIm hy6 hμ hs
  refine R.le_cases (s.re + -R.ofQ (1 + -invSucc (ELow T))) (fun h1 => ?_) (fun h2 => ?_)
  · exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right (CGX 9 9) (zrK (T + 3)))))
      (G_low_cert (j := 2 * X + 1) (S := 9) (E := ELow T) re1 (le_of_sub_le0 h1) him (lowNorm hy6 hμ hs) hs' hS')
  · have hr : R.Le (R.ofQ (1 + -zδ (T + 3))) s.re :=
      R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_refl 1) (Q.neg_le_neg' (inv_den_le (zdT_num T))))) (ge_of_sub_ge0 h2)
    have hz : ZRg (T + 3) s := ⟨⟨hr, R.le_trans re2 (R.ofQ_le (by qfx))⟩,
      R.le_trans him (mq_cast_le (by omega))⟩
    have a := zrg_apart (T + 3) s hz
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left (zrK (T + 3)) (CGX 9 9)))) (R.le_of_le_of_eqv a (norm_respects
      (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eta_eqv _ _ _ _ (eqv_refl s))))))

theorem fatL_box {s : Cx} (hs : Fat (boxT X (-y) y hy) μ s) : Box (x0G X 8) (mq 0) (mq 8) s := by
  obtain ⟨re1, re2⟩ := fatT_re hμ hs
  have him := lowIm hy6 hμ hs
  refine ⟨abs_subq_le re1 re2 (x0G_lo X 8) (x0G_hi X 8 (by decide)), ?_⟩
  exact R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.im] (e1 := .add (.var 0) (.neg (.const (mq 0))))
    (e2 := .var 0) fun v => by qrpr))) (R.le_trans him (mq_cast_le (by decide)))

end

/-- **The low region as a zero-free region in the strip.** -/
def zLow (T X : Nat) (hT : 4 ≤ T) (y : Q) (hy : Q.Lt (-y) y) (hy6 : Q.Le y (mq 6)) : ZRegJ :=
  ⟨Fat (boxT X (-y) y hy) (mq 8 * rho (mT X)), 2 * X + 1, 2 * 8 + 1 + (0 + 8), KLow T,
    fun s hs => boxG_edom X 8 0 s (fatL_box hy6 (mu_q X) hs),
    fun s hs => low_apart hy6 (mu_q X) hT hs _ _⟩


theorem abs_tri_q (a b : R) (q : Q) : R.Le (R.abs (a + -b)) (R.abs (a + -R.ofQ q) + R.abs (b + -R.ofQ q)) :=
  R.le_of_eqv_of_le (R.abs_respects (RE.eqv [a, b] (e1 := .add (.var 0) (.neg (.var 1)))
    (e2 := .add (.add (.var 0) (.neg (.const q))) (.neg (.add (.var 1) (.neg (.const q))))) fun v => by qrpr))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_neg_eqv _))))

theorem lowmar_q (m : Nat) :
    Q.Le (mq 4 * rho (2 * m + 1) + invSucc (32 * (2 * m + 1) + 31) + (mq 4 * rho (2 * m + 1) + invSucc (32 * (2 * m + 1) + 31)))
      (mq 8 * rho m) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [add_num, add_den, mul_num, mul_den]
  have h0 : (0 : Int) ≤ (m : Int) * m := Int.mul_nonneg (by omega) (by omega)
  have h1 : (0 : Int) ≤ (m : Int) * m * m := Int.mul_nonneg h0 (by omega)
  have h2 : (0 : Int) ≤ (m : Int) * m * m * m := Int.mul_nonneg h1 (by omega)
  have h3 : (0 : Int) ≤ (m : Int) * m * m * m * m := Int.mul_nonneg h2 (by omega)
  push_cast; revert h0 h1 h2 h3; iring_nf; intro h0 h1 h2 h3; omega

section
variable {T X : Nat} (hT : 4 ≤ T) {y : Q} {hy : Q.Lt (-y) y} (hy6 : Q.Le y (mq 6))

/-- **The cover of the low box**: a rational centre whose box lies in the margin. -/
theorem lowCover {z : Cx} (hz : (boxT X (-y) y hy).In z) :
    (∀ s, Box (z.re.seq (32 * (2 * mT X + 1) + 31)) (z.im.seq (32 * (2 * mT X + 1) + 31)) (mq 4 * rho (2 * mT X + 1)) s →
      Fat (boxT X (-y) y hy) (mq 8 * rho (mT X)) s) ∧
    R.Le (norm (z + -ctr (z.re.seq (32 * (2 * mT X + 1) + 31)) (z.im.seq (32 * (2 * mT X + 1) + 31))))
      (R.ofQ (invSucc (16 * (2 * mT X + 1) + 15))) := by
  have ea := R.abs_sub_seq z.re (32 * (2 * mT X + 1) + 31)
  have eb := R.abs_sub_seq z.im (32 * (2 * mT X + 1) + 31)
  refine ⟨fun s hb => fat_of_near hz ?_, ?_⟩
  · show R.Le (R.abs (s.re + -z.re) + R.abs (s.im + -z.im)) _
    exact R.le_trans (R.add_le_add (R.le_trans (abs_tri_q _ _ _) (R.add_le_add hb.1 ea))
      (R.le_trans (abs_tri_q _ _ _) (R.add_le_add hb.2 eb))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.add (.const (mq 4 * rho (2 * mT X + 1))) (.const (invSucc (32 * (2 * mT X + 1) + 31))))
          (.add (.const (mq 4 * rho (2 * mT X + 1))) (.const (invSucc (32 * (2 * mT X + 1) + 31)))))
        (e2 := .const (mq 4 * rho (2 * mT X + 1) + invSucc (32 * (2 * mT X + 1) + 31) +
          (mq 4 * rho (2 * mT X + 1) + invSucc (32 * (2 * mT X + 1) + 31)))) fun _ => Q.eqv_refl _))
        (R.ofQ_le (lowmar_q (mT X))))
  · show R.Le (R.abs (z.re + -R.ofQ (z.re.seq (32 * (2 * mT X + 1) + 31))) +
      R.abs (z.im + -R.ofQ (z.im.seq (32 * (2 * mT X + 1) + 31)))) _
    exact R.le_trans (R.add_le_add ea eb) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (32 * (2 * mT X + 1) + 31))) (.const (invSucc (32 * (2 * mT X + 1) + 31))))
      (e2 := .const (invSucc (16 * (2 * mT X + 1) + 15))) fun v => by qrpr))

/-- The centre for a point of the low box. -/
def idxL (z : Cx) (hz : (boxT X (-y) y hy).In z) :
    RCtrJ (zLow T X hT y hy hy6) (w := mq 4 * rho (2 * mT X + 1)) :=
  ⟨(z.re.seq (32 * (2 * mT X + 1) + 31), z.im.seq (32 * (2 * mT X + 1) + 31)), (lowCover hz).1⟩

theorem idxL_mem (z : Cx) (hz : (boxT X (-y) y hy).In z) :
    RDiskJ (zLow T X hT y hy hy6) (m := 2 * mT X + 1) (idxL hT hy6 z hz) z :=
  R.le_trans (lowCover hz).2 (R.ofQ_le (invSucc_anti (by omega)))

theorem idxL_mem2 (z h : Cx) (hz : (boxT X (-y) y hy).In z)
    (hh : R.Le (norm h) (R.ofQ (invSucc (16 * (2 * mT X + 1) + 15)))) :
    RDiskJ (zLow T X hT y hy hy6) (m := 2 * mT X + 1) (idxL hT hy6 z hz) (z + h) :=
  R.le_of_eqv_of_le (norm_respects (sh_alg _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (lowCover hz).2 hh) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (16 * (2 * mT X + 1) + 15))) (.const (invSucc (16 * (2 * mT X + 1) + 15))))
      (e2 := .const (invSucc (8 * (2 * mT X + 1) + 7))) fun v => by qrpr))))

/-- **The global integrand of the low box** `F·G′/G`, with `η` clamped to `[1/(2X+2), 16 + 1/(2X+2)] × [−8, 8]`. -/
abbrev HL (T X : Nat) (F : Cx → Cx) (s : Cx) : Cx :=
  F s * wF (GT (ofInt_nonneg 8) (boxG_edom X 8 0)) (GTD (ofInt_nonneg 8) (boxG_edom X 8 0)) (2 * KLow T + 2) s

theorem hl_eq (F : Cx → Cx) (s : Cx) (h : (zLow T X hT y hy hy6).D s) :
    Eqv (HL T X F s) (F s * rLD (zLow T X hT y hy hy6) s h) := by
  have hb := fatL_box hy6 (mu_q X) h
  have e1 : Eqv (eT (ofInt_nonneg 8) (boxG_edom X 8 0) s)
      (eta (2 * X + 1) (2 * 8 + 1 + (0 + 8)) s ((zLow T X hT y hy hy6).edom s h).1 ((zLow T X hT y hy hy6).edom s h).2) :=
    eta_eqv _ _ _ _ (clampSq_eqv hb)
  have e2 : Eqv (eTD (ofInt_nonneg 8) (boxG_edom X 8 0) s)
      (etaD (2 * X + 1) (2 * 8 + 1 + (0 + 8)) s ((zLow T X hT y hy hy6).edom s h).1 ((zLow T X hT y hy hy6).edom s h).2) :=
    etaD_eqv _ _ _ _ (clampSq_eqv hb)
  have eG : Eqv (GT (ofInt_nonneg 8) (boxG_edom X 8 0) s)
      (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta (2 * X + 1) (2 * 8 + 1 + (0 + 8)) s
        ((zLow T X hT y hy hy6).edom s h).1 ((zLow T X hT y hy hy6).edom s h).2) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) e1)
  have hlow : R.Le (R.ofQ (invSucc (KLow T))) (norm (GT (ofInt_nonneg 8) (boxG_edom X 8 0) s)) :=
    R.le_of_le_of_eqv ((zLow T X hT y hy hy6).apart s h) (norm_respects (eqv_symm eG))
  have a1 : Apart0 (GT (ofInt_nonneg 8) (boxG_edom X 8 0) s + -ctr 0 0) :=
    ⟨KLow T, R.le_trans hlow (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩
  have k1 := kern_eq_inv (dsq_of_far (invSucc_nonneg (KLow T)) hlow (hmG_mono (Nat.le_refl _))) a1
  refine mul_respects (eqv_refl _) (mul_respects (add_respects e1 (mul_respects (eqv_refl _) e2))
    (eqv_trans k1 (inv_resp (eqv_trans (wsub0 _) eG) _ _)))

end


section
variable {T X : Nat} (hT : 4 ≤ T) {y : Q} {hy : Q.Lt (-y) y} (hy6 : Q.Le y (mq 6))

include hT hy6 in
/-- **`F·G′/G` has a derivative on the low box**, one modulus. -/
theorem low_deriv {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F')
    (hsub : ∀ s, Fat (boxT X (-y) y hy) (mq 8 * rho (mT X)) s → r0.In s) :
    ∃ (G : (z : Cx) → (boxT X (-y) y hy).In z → Cx) (ω : Nat → Nat) (B' : Nat),
      HasDerivOnD (boxT X (-y) y hy).In (fun z _ => HL T X F z) G ω ∧ ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq B')) := by
  have hw : Q.Le 0 (mq 4 * rho (2 * mT X + 1)) := Q.mul_nonneg (ofInt_nonneg 4) (invSucc_nonneg _)
  have hDB : Q.Le (mq 4 * rho (2 * mT X + 1)) (mq 4 * rho (2 * mT X + 1)) := Q.le_refl _
  have hD8 : ∀ (i : RCtrJ (zLow T X hT y hy hy6) (w := mq 4 * rho (2 * mT X + 1))) (z : Cx),
      RDiskJ (zLow T X hT y hy hy6) (m := 2 * mT X + 1) i z → r0.In z :=
    fun i z hz => hsub z (show Fat (boxT X (-y) y hy) (mq 8 * rho (mT X)) z from
      i.2 z (DB_box hDB (D8_DB hz)))
  have t1 := fun (i : RCtrJ (zLow T X hT y hy hy6) (w := mq 4 * rho (2 * mT X + 1))) =>
    hasDerivOnD_mono (D := r0.In) (hD8 i) H.der
  have fF : HoloFam (RDiskJ (zLow T X hT y hy hy6) (w := mq 4 * rho (2 * mT X + 1)) (m := 2 * mT X + 1))
      (fun _ z _ => F z) :=
    ⟨fun _ z _ => F' z, H.ωd, H.B, H.B', fun i => ⟨t1 i, fun z hz => H.bF z (hD8 i z hz),
      fun z hz => H.bF' z (hD8 i z hz)⟩⟩
  obtain ⟨Gf, ω, B, B', hf⟩ := fam_mul fF (fam_rLD (zLow T X hT y hy hy6) hw hDB)
  refine ⟨fun z hz => Gf (idxL hT hy6 z hz) z (idxL_mem hT hy6 z hz), fun k => ω k + (16 * (2 * mT X + 1) + 15), B', ?_,
    fun z hz => (hf (idxL hT hy6 z hz)).2.2 z (idxL_mem hT hy6 z hz)⟩
  intro k z h hz hzh hh
  have hh1 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_right (ω k) _)))
  have hh2 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left _ (ω k))))
  have r := (hf (idxL hT hy6 z hz)).1 k z h (idxL_mem hT hy6 z hz) (idxL_mem2 hT hy6 z h hz hh2) hh1
  have e1 := hl_eq hT hy6 F (z + h) (rnd8J _ hDB (idxL hT hy6 z hz) (idxL_mem2 hT hy6 z h hz hh2))
  have e0 := hl_eq hT hy6 F z (rnd8J _ hDB (idxL hT hy6 z hz) (idxL_mem hT hy6 z hz))
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects e1 (neg_respects e0)) (eqv_refl _))) r

theorem hl_respects {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') {a b : Cx} (h : Eqv a b) :
    Eqv (HL T X F a) (HL T X F b) :=
  mul_respects (H.eF h) (mul_respects (GTD_resp _ _ h) (kern_respects 0 0 _ (GT_resp _ _ h)))

include hT hy6 in
/-- **`∮` over the low box of `F·G′/G` vanishes.** -/
theorem low_cauchy {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F')
    (hsub : ∀ s, Fat (boxT X (-y) y hy) (mq 8 * rho (mT X)) s → r0.In s) {ω : Nat → Nat}
    (hH : UCS (boxT X (-y) y hy).In (HL T X F) ω) {M : Nat} (hM1 : 1 ≤ M) (hM : (boxT X (-y) y hy).Bd M) :
    Eqv (rint (HL T X F) (boxT X (-y) y hy) hH hM) (ofR (R.ofQ 0)) := by
  obtain ⟨G, ω', B', hd, hb⟩ := low_deriv hT hy6 H hsub
  exact rect_cauchy (fun h => hl_respects H h) hH hd hM1 (boxT X (-y) y hy) (fun _ h => h) hM

include hT hy6 in
/-- The integrand is uniformly continuous on the low box. -/
theorem low_ucs {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F')
    (hsub : ∀ s, Fat (boxT X (-y) y hy) (mq 8 * rho (mT X)) s → r0.In s) :
    ∃ ω, UCS (boxT X (-y) y hy).In (HL T X F) ω := by
  obtain ⟨G, ω', B', hd, hb⟩ := low_deriv hT hy6 H hsub
  exact ⟨_, ucs_of_deriv (fun h ha => Rct.In_respects h ha) (fun h => hl_respects H h) hd hb⟩

end

end Cx

end TDLean.Constructive
