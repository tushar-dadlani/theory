/-
  TDLean.Constructive.CxEFTopLine -- **W354: EF11m, `G′/G` along the whole top line `x₁ ≤ Re s ≤ 9/8`**.

  * `Cx.zeta_from_GT`: a lower bound and a `G′/G` bound at `w` give `|ζ(w)| ≥ 1/((K+1)B)` and
    `‖ζ′/ζ(w)‖ ≤ L + 2` for every parameter choice (`Cx.GT_zeta`, `Cx.apart_div`, `Cx.GT_logd`);
  * `Cx.line_hline_of_H`: the line is an `HLine` (`|ζ| ≥ 1/(c+1)` on `½ ≤ Re s ≤ 17/10`, from `|G|` and `G = (s−1)ζ`
    left of `9/8`, `Cx.zC_right` right of it); **`Cx.top_line_full`**: one line with both properties;
  * **`Cx.top_line_logd`**: on the Landau line of `Cx.logd_lowL` at height `T`, for `1/(X+1) ≤ Re s ≤ 9/8`:
    `2‖G′/G(s)‖ ≤ 2(e + q_L) + (4 + 2‖log π‖ + Ψ(S₀+1) + Ψ(S₀+2) + 2(e + q_L + 2))`: directly for `Re s ≥ ½`, and for
    `Re s ≤ ½` through `s̄` (`Cx.GT_conj`) and `Cx.left_gen`, whose input at `1 − s̄` lies on the same line.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFLeftGen
import TDLean.Constructive.CxZetaLogdL
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem gsub_alg (g u z : Cx) : Eqv (u + z + -u) (z) :=
  ⟨RE.eqv [(u).re, (u).im, (z).re, (z).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0))))
      (e2 := (.var 2))
      fun v => by qr2,
   RE.eqv [(u).re, (u).im, (z).re, (z).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1))))
      (e2 := (.var 3))
      fun v => by qr2⟩

theorem tri2_alg (a b c : Cx) : Eqv (a + -c) (a + -b + (b + -c)) :=
  ⟨RE.eqv [(a).re, (a).im, (c).re, (c).im, (b).re, (b).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 4) (.neg (.var 2)))))
      fun v => by qr2,
   RE.eqv [(a).re, (a).im, (c).re, (c).im, (b).re, (b).im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 5) (.neg (.var 3)))))
      fun v => by qr2⟩

theorem conj1_alg (s : Cx) : Eqv (ofR (R.ofQ 1) + -s + -ofR (R.ofQ 1)) (-s) :=
  ⟨RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.const 1) (.neg (.var 0))) (.neg (.const 1))))
      (e2 := (.neg (.var 0)))
      fun v => by qr2,
   RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.const 0) (.neg (.var 1))) (.neg (.const 0))))
      (e2 := (.neg (.var 1)))
      fun v => by qr2⟩


/-- `5/8`. -/
abbrev q58 : Q := ⟨5, 8, by decide⟩

theorem yl_hi {B iy : Nat} (hiy : iy ≤ B) : Q.Le (y0c + mq iy * invSucc (2 * B + 1)) (invSucc 3) := by
  unfold Q.Le y0c mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega

theorem yl_lo (B iy : Nat) : Q.Le y0c (y0c + mq iy * invSucc (2 * B + 1)) :=
  Q.le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))

/-- `|x| ≤ c` from `−c ≤ x ≤ c`. -/
theorem abs_le_both {x : R} {c : Q} (h1 : R.Le (R.ofQ (-c)) x) (h2 : R.Le x (R.ofQ c)) : R.Le (R.abs x) (R.ofQ c) :=
  R.abs_le_of_both h2 (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-c))) (e2 := .const c)
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))

section
variable {j S : Nat} {x0 y0 w0 : Q} (hw : Q.Le 0 w0) (hbox : ∀ s, Box x0 y0 w0 s → EDom j S s)

/-- **From `G` to `ζ`**: lower bound and logarithmic derivative, for every parameter choice. -/
theorem zeta_from_GT {w : Cx} (hb : Box x0 y0 w0 w) {Bw Kg : Nat}
    (hwB : R.Le (norm (w + -ofR (R.ofQ 1))) (R.ofQ (mq Bw))) (hP : PDom 0 w)
    (hg : R.Le (R.ofQ (invSucc Kg)) (norm (GT hw hbox w))) {L : R}
    (hL : ∀ aG : Apart0 (GT hw hbox w), R.Le (norm (GTD hw hbox w * inv _ aG)) L) :
    (∀ {j' S' k' : Nat} (h : CDom j' S' k' w),
      R.Le (R.ofQ (invSucc ((Kg + 1) * Bw))) (norm (zetaC j' S' w h.1.1 h.1.2 ⟨k', h.2⟩))) ∧
    (∀ {j' S' k' : Nat} (h : CDom j' S' k' w) (a : Apart0 (zetaC j' S' w h.1.1 h.1.2 ⟨k', h.2⟩)),
      R.Le (norm (zetaCD j' S' k' w h * inv _ a)) (L + R.ofQ (mq (2 * (0 + 1))))) := by
  let aG : Apart0 (GT hw hbox w) := ⟨Kg, hg⟩
  let aZ0 : Apart0 (zetaC j S w (hbox w hb).1 (hbox w hb).2 ⟨0, hP⟩) :=
    apart_div hwB (aG.congr (GT_zeta hw hbox hb ⟨0, hP⟩))
  refine ⟨fun h => R.le_trans aZ0.bound (R.le_of_eqv (norm_respects (zetaC_eqv2 (eqv_refl w) _ _ _ _ _ _))), ?_⟩
  intro j' S' k' h a
  have e := GT_logd hw hbox hb hP aZ0 aG
  have e2 : Eqv (zetaCD j' S' k' w h * inv _ a) (GTD hw hbox w * inv _ aG + -pinv 0 w hP) :=
    eqv_trans (mul_respects (zetaCD_gen (eqv_refl w) _ _) (inv_resp (zetaC_eqv2 (eqv_refl w) _ _ _ _ _ _) a aZ0))
      (eqv_trans (eqv_symm (gsub_alg (pinv 0 w hP) (pinv 0 w hP) _)) (add_respects (eqv_symm e) (eqv_refl _)))
  exact R.le_of_eqv_of_le (norm_respects e2) (R.le_trans (norm_add_le _ _) (R.add_le_add (hL aG)
    (R.le_of_eqv_of_le (norm_neg _) (inv_bdK (K := 0) _ rfl))))

end

section
variable {j S : Nat} {x0 w0 : Q} (hw : Q.Le 0 w0) (hbox : ∀ s, Box x0 (mq 0) w0 s → EDom j S s)

/-- **The Landau line, pointwise on `½ ≤ Re ≤ 9/8`**: lower bound and `G′/G` bound at every point. -/
theorem landau_core {T X iy : Nat} (hT : 5 ≤ T) (hX : 3 ≤ X) (hiy : iy ≤ bpB (zK 7) (T + 6))
    (hBoxL : ∀ v : Cx, R.Le (R.ofQ (invSucc X)) v.re → R.Le v.re (R.ofQ (mq 2)) →
      R.Le (R.abs v.im) (R.ofQ (mq (T + 1))) → Box x0 (mq 0) w0 v)
    (H : ∀ x : Cx, R.Eqv x.im (R.ofQ (y0c + mq iy * invSucc (ShL T))) → R.Le (norm x) (R.ofQ q910 * R.ofQ 1) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      ∀ {m : Nat}, (∀ v, R.Le (norm (v + -(zcT T + x))) (R.ofQ (mq 8 * rho m)) → ZoneJ T v ∧ Box x0 (mq 0) w0 v) →
        R.Le (R.ofQ (eML T * invSucc 7)) (norm (GT hw hbox (zcT T + x))) ∧
        ∀ a : Apart0 (GT hw hbox (zcT T + x)),
          R.Le (norm (GTD hw hbox (zcT T + x) * inv (GT hw hbox (zcT T + x)) a))
            (R.ofQ (mq (eoL m T)) + R.ofQ (mq (qLL T))))
    {v : Cx} (hvim : R.Eqv v.im (R.ofQ (mq T + (y0c + mq iy * invSucc (ShL T)))))
    (hv1 : R.Le (R.ofQ (invSucc 1)) v.re) (hv2 : R.Le v.re (R.ofQ σc)) :
    R.Le (R.ofQ (eML T * invSucc 7)) (norm (GT hw hbox v)) ∧
      ∀ a : Apart0 (GT hw hbox v), R.Le (norm (GTD hw hbox v * inv _ a)) (R.ofQ (mq (eoL 31 T)) + R.ofQ (mq (qLL T))) := by
  have hyl1 := yl_lo (bpB (zK 7) (T + 6)) iy
  have hyl2 := yl_hi hiy
  have hSh : ShL T = 2 * bpB (zK 7) (T + 6) + 1 := rfl
  rw [hSh] at hvim H
  -- `x = v − c`
  have hxim : R.Eqv (v + -zcT T).im (R.ofQ (y0c + mq iy * invSucc (2 * bpB (zK 7) (T + 6) + 1))) :=
    R.eqv_trans (R.add_respects hvim (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const (mq T +
      (y0c + mq iy * invSucc (2 * bpB (zK 7) (T + 6) + 1)))) (.neg (.const (mq T))))
      (e2 := .const (y0c + mq iy * invSucc (2 * bpB (zK 7) (T + 6) + 1))) fun v => by qrpr)
  have hxre1 : R.Le (R.ofQ (-q58)) (v + -zcT T).re := by
    show R.Le _ (v.re + -R.ofQ σc)
    refine R.le_trans ?_ (R.add_le_add hv1 (R.le_refl _))
    exact R.le_of_eqv (RE.eqv [] (e1 := .const (-q58)) (e2 := .add (.const (invSucc 1)) (.neg (.const σc)))
      fun v => by simp only [RE.ev]; unfold σc invSucc; decide)
  have hxre2 : R.Le (v + -zcT T).re (R.ofQ q58) := by
    show R.Le (v.re + -R.ofQ σc) _
    refine R.le_trans (R.add_le_add hv2 (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const σc)
      (.neg (.const σc))) (e2 := .const 0) fun v => by simp only [RE.ev]; unfold σc; decide)) (R.ofQ_le (by decide)))
  have hxi1 : R.Le (R.ofQ (-invSucc 3)) (v + -zcT T).im :=
    R.le_trans (R.ofQ_le (Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv y0c invSucc; decide)) hyl1)) (R.le_of_eqv (R.eqv_symm hxim))
  have hxi2 : R.Le (v + -zcT T).im (R.ofQ (invSucc 3)) := R.le_trans (R.le_of_eqv hxim) (R.ofQ_le hyl2)
  have hxn : R.Le (norm (v + -zcT T)) (R.ofQ q58 + R.ofQ (invSucc 3)) :=
    R.add_le_add (abs_le_both hxre1 hxre2) (abs_le_both hxi1 hxi2)
  have c78 : R.Le (R.ofQ q58 + R.ofQ (invSucc 3)) (R.ofQ q910 * R.ofQ 1) :=
    cle (a := q58 + invSucc 3) (b := q910 * 1) (fun _ => rfl) (fun _ => rfl) (by unfold q58 q910 invSucc Q.Le; decide)
  have hxn' := R.le_trans hxn c78
  have hxq : R.Le (R.ofQ (mq 2) * normSq (v + -zcT T)) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) := by
    have h0 : R.Le (R.ofQ 0) (R.ofQ q58 + R.ofQ (invSucc 3)) := R.le_trans (norm_nonneg _) hxn
    refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg 2) (R.le_trans (normSq_le_norm_sq _) (rmul_le2 hxn hxn h0
      (norm_nonneg _)))) ?_
    exact cle (a := mq 2 * ((q58 + invSucc 3) * (q58 + invSucc 3))) (b := q910 * q910 * cfc) (fun _ => rfl) (fun _ => rfl)
      (by unfold q58 q910 cfc invSucc Q.Le mq ofInt; decide)
  have ex : Eqv (zcT T + (v + -zcT T)) v := ca_alg _ _
  -- `|Im v|` between `T − 1/4` and `T + 1/4`
  have hvi1 : R.Le (R.ofQ (mq T + -invSucc 3)) v.im :=
    R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_refl _) (Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv y0c invSucc; decide)) hyl1)))
      (R.le_of_eqv (R.eqv_symm hvim))
  have hvi0 : R.Le (R.ofQ 0) v.im := R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den,
    neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)) hvi1
  have hvabs : R.Eqv (R.abs v.im) v.im := R.abs_of_nonneg hvi0
  have hvi2 : R.Le v.im (R.ofQ (mq T + invSucc 3)) := R.le_trans (R.le_of_eqv hvim) (R.ofQ_le (Q.add_le_add (Q.le_refl _) hyl2))
  have hvn : R.Le (norm v) (R.ofQ (mq (T + 3))) := by
    refine R.le_of_eqv_of_le (norm_respects (eqv_symm ex)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.add_le_add (abs_ofQ_le (M := 2) (by unfold σc Q.abs Q.Le mq ofInt; decide)) (abs_ofQ_mq T))
      (R.le_trans hxn c78)) (cle (a := mq 2 + mq T + q910 * 1) (b := mq (T + 3)) (fun _ => rfl) (fun _ => rfl) ?_)))
    unfold q910 Q.Le mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hxD : ∀ v', R.Le (norm (v' + -(zcT T + (v + -zcT T)))) (R.ofQ (mq 8 * rho 31)) → ZoneJ T v' ∧ Box x0 (mq 0) w0 v' := by
    intro v' hv'
    have hd : R.Le (norm (v' + -v)) (R.ofQ (invSucc 3)) :=
      R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm ex)))))
        (R.le_trans hv' (R.ofQ_le (by unfold Q.Le mq ofInt rho invSucc; decide)))
    have hd' : R.Le (norm (v + -v')) (R.ofQ (invSucc 3)) := R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) hd
    have hre' := re_near hd
    have hre'' := re_near hd'
    have him' := im_near hd
    have him'' := im_near hd'
    have hre0 : R.Le (R.ofQ (invSucc 3)) v'.re := R.le_trans (R.le_trans (cle (a := invSucc 3) (b := invSucc 1 + -invSucc 3)
      (fun _ => rfl) (fun _ => rfl) (by unfold invSucc Q.Le; decide)) (R.add_le_add hv1 (R.le_refl _))) hre'
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hBoxL v' (R.le_trans (R.ofQ_le (invSucc_anti (show 3 ≤ X from hX))) hre0) ?_ ?_⟩
    · refine R.le_of_eqv_of_le (norm_respects (tri2_alg v' v (zcT T))) (R.le_trans (norm_add_le _ _) (R.le_trans
        (R.add_le_add hd (R.le_trans hxn c78)) (cle (a := invSucc 3 + q910 * 1) (b := mq 4) (fun _ => rfl) (fun _ => rfl)
          (by unfold q910 invSucc Q.Le mq ofInt; decide))))
    · refine R.le_trans (norm_near hd) (R.le_trans (R.add_le_add hvn (R.ofQ_le (invSucc_le_one 3)))
        (cle (a := mq (T + 3) + 1) (b := mq (T + 6)) (fun _ => rfl) (fun _ => rfl) ?_))
      unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      push_cast; omega
    · refine one_le_of_two (R.le_trans ?_ (norm_sub_real_ge v' (R.ofQ 1)))
      refine R.le_trans ?_ him'
      refine R.le_trans ?_ (R.add_le_add (R.le_trans hvi1 (R.le_of_eqv (R.eqv_symm hvabs))) (R.le_refl _))
      refine cle (a := mq 2) (b := mq T + -invSucc 3 + -invSucc 3) (fun _ => rfl) (fun _ => rfl) ?_
      unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega
    · refine R.le_trans ?_ (R.add_le_add hre0 (R.le_refl _))
      exact cle (a := 1 + invSucc 15 + invSucc 15) (b := invSucc 3 + mq 4) (fun _ => rfl) (fun _ => rfl)
        (by unfold invSucc Q.Le mq ofInt; decide)
    · have hu := R.le_trans (R.le_of_eqv (RE.eqv [v'.re, v.re] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.neg (.const (invSucc 3)))) (.const (invSucc 3))) fun v => by qrpr))
        (R.add_le_add hre'' (R.le_refl _))
      exact R.le_trans hu (R.le_trans (R.add_le_add hv2 (R.le_refl _)) (cle (a := σc + invSucc 3) (b := mq 2)
        (fun _ => rfl) (fun _ => rfl) (by unfold σc invSucc Q.Le mq ofInt; decide)))
    · have hu := R.le_trans (R.le_of_eqv (RE.eqv [R.abs v'.im] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.neg (.const (invSucc 3)))) (.const (invSucc 3))) fun v => by qrpr))
        (R.add_le_add him'' (R.le_refl _))
      refine R.le_trans hu (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv hvabs) hvi2) (R.le_refl _))
        (cle (a := mq T + invSucc 3 + invSucc 3) (b := mq (T + 1)) (fun _ => rfl) (fun _ => rfl) ?_))
      unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega
  obtain ⟨lo, lg⟩ := H (v + -zcT T) hxim hxn' hxq (m := 31) hxD
  refine ⟨R.le_trans lo (R.le_of_eqv (norm_respects (GT_resp hw hbox ex))), fun a => ?_⟩
  have a' := a.congr (GT_resp hw hbox (eqv_symm ex))
  exact R.le_of_eqv_of_le (norm_respects (mul_respects (GTD_resp hw hbox (eqv_symm ex)) (inv_resp (GT_resp hw hbox
    (eqv_symm ex)) a a'))) (lg a')

end

theorem PsiB_nonneg (S N : Nat) : R.Le (R.ofQ 0) (PsiB S N) := by
  have q0 : ∀ n, R.Le (R.ofQ 0) (R.ofQ (mq n)) := fun n => R.ofQ_le (ofInt_nonneg _)
  have h2 : R.Le (R.ofQ 0) (R.ofQ 2) := R.ofQ_le (by unfold Q.Le; decide)
  unfold PsiB
  exact R.add_nn (R.add_nn (R.add_nn (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
    (invSucc_nonneg _)) (ofInt_nonneg _))) (R.add_nn (R.add_nn (R.add_nn (R.add_nn (R.lnat_nonneg _) (R.lnat_nonneg _)) h2)
      (R.add_nn (q0 _) (q0 _))) (q0 _))) (q0 _)) (q0 _)

/-- The bound of `Cx.top_line_logd`. -/
abbrev TopB (T S0 N : Nat) : R :=
  R.ofQ 2 * R.ofQ (mq (2 * (0 + 1))) + (norm (ofR (R.ofQ 1) * ofR R.lpi) + PsiB (S0 + 1) N +
    (norm (ofR (R.ofQ 1) * ofR R.lpi) + PsiB (S0 + 2) N +
      R.ofQ 2 * ((R.ofQ (mq (eoL 31 T)) + R.ofQ (mq (qLL T))) + R.ofQ (mq (2 * (0 + 1))))))

theorem TopB_ge (T S0 N : Nat) :
    R.Le (R.ofQ 2 * (R.ofQ (mq (eoL 31 T)) + R.ofQ (mq (qLL T)))) (TopB T S0 N) := by
  have q0 : ∀ n, R.Le (R.ofQ 0) (R.ofQ (mq n)) := fun n => R.ofQ_le (ofInt_nonneg _)
  have h2 : R.Le (R.ofQ 0) (R.ofQ 2) := R.ofQ_le (by unfold Q.Le; decide)
  have hA : R.Le (R.ofQ 0) (R.ofQ 2 * R.ofQ (mq (2 * (0 + 1))) + (norm (ofR (R.ofQ 1) * ofR R.lpi) + PsiB (S0 + 1) N +
      (norm (ofR (R.ofQ 1) * ofR R.lpi) + PsiB (S0 + 2) N))) :=
    R.add_nn (R.mul_nonneg h2 (q0 _)) (R.add_nn (R.add_nn (norm_nonneg _) (PsiB_nonneg _ _))
      (R.add_nn (norm_nonneg _) (PsiB_nonneg _ _)))
  have hE : R.Le (R.ofQ (mq (eoL 31 T)) + R.ofQ (mq (qLL T)))
      (R.ofQ (mq (eoL 31 T)) + R.ofQ (mq (qLL T)) + R.ofQ (mq (2 * (0 + 1)))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (eoL 31 T)) + R.ofQ (mq (qLL T))] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrpr)) (R.add_le_add (R.le_refl _) (q0 _))
  have k := R.add_le_add hA (R.mul_le_mul_ofQ (q := 2) (by unfold Q.Le; decide) hE)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (eoL 31 T)) + R.ofQ (mq (qLL T))]
    (e1 := .mul (.const 2) (.var 0)) (e2 := .add (.const 0) (.mul (.const 2) (.var 0))) fun v => by qrpr))
    (R.le_trans k (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ 2 * R.ofQ (mq (2 * (0 + 1))), norm (ofR (R.ofQ 1) * ofR R.lpi), PsiB (S0 + 1) N, PsiB (S0 + 2) N,
      R.ofQ (mq (eoL 31 T)) + R.ofQ (mq (qLL T)) + R.ofQ (mq (2 * (0 + 1)))]
    (e1 := .add (.add (.var 0) (.add (.add (.var 1) (.var 2)) (.add (.var 1) (.var 3)))) (.mul (.const 2) (.var 4)))
    (e2 := .add (.var 0) (.add (.add (.var 1) (.var 2)) (.add (.add (.var 1) (.var 3)) (.mul (.const 2) (.var 4)))))
    fun v => by qrpr

theorem kg_eqv (A : Nat) : Q.Eqv (invSucc A * invSucc 7) (invSucc (8 * A + 7)) := by
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring

section
variable {j S : Nat} {x0 w0 : Q} (hw : Q.Le 0 w0) (hbox : ∀ s, Box x0 (mq 0) w0 s → EDom j S s)

/-- `G′/G` along the top line, given the line of `Cx.logd_lowL`. `1/(X+1) ≤ Re s ≤ 9/8` of a Landau line at height `T`. -/
theorem top_line_of_H {T X S0 N iy : Nat} (hT : 5 ≤ T) (hN : Z0 + 1 ≤ N) (hX : 3 ≤ X) (hS0 : T + 3 ≤ S0)
    (hBoxL : ∀ v : Cx, R.Le (R.ofQ (invSucc X)) v.re → R.Le v.re (R.ofQ (mq 2)) →
      R.Le (R.abs v.im) (R.ofQ (mq (T + 1))) → Box x0 (mq 0) w0 v) (hiy : iy ≤ bpB (zK 7) (T + 6))
    (H : ∀ x : Cx, R.Eqv x.im (R.ofQ (y0c + mq iy * invSucc (ShL T))) → R.Le (norm x) (R.ofQ q910 * R.ofQ 1) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      ∀ {m : Nat}, (∀ v, R.Le (norm (v + -(zcT T + x))) (R.ofQ (mq 8 * rho m)) → ZoneJ T v ∧ Box x0 (mq 0) w0 v) →
        R.Le (R.ofQ (eML T * invSucc 7)) (norm (GT hw hbox (zcT T + x))) ∧
        ∀ a : Apart0 (GT hw hbox (zcT T + x)),
          R.Le (norm (GTD hw hbox (zcT T + x) * inv (GT hw hbox (zcT T + x)) a))
            (R.ofQ (mq (eoL m T)) + R.ofQ (mq (qLL T)))) :
    ∀ s : Cx, R.Eqv s.im (R.ofQ (mq T + (y0c + mq iy * invSucc (ShL T)))) →
      R.Le (R.ofQ (invSucc X)) s.re → R.Le s.re (R.ofQ σc) → ∀ aG : Apart0 (GT hw hbox s),
        R.Le (R.ofQ 2 * norm (GTD hw hbox s * inv _ aG)) (TopB T S0 N) := by
  intro s hsim hre1 hre2 aG
  have hyl1 := yl_lo (bpB (zK 7) (T + 6)) iy
  have hyl2 := yl_hi hiy
  have hSh : ShL T = 2 * bpB (zK 7) (T + 6) + 1 := rfl
  have hvi1 : R.Le (R.ofQ (mq T + -invSucc 3)) s.im :=
    R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_refl _) (Q.le_trans (Q.le_of_eqv (show Q.Eqv (-invSucc 3) y0c by
      unfold Q.Eqv y0c invSucc; decide)) (by rw [hSh]; exact hyl1)))) (R.le_of_eqv (R.eqv_symm hsim))
  have hvi0 : R.Le (R.ofQ 0) s.im := R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den,
    neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)) hvi1
  have hvabs : R.Eqv (R.abs s.im) s.im := R.abs_of_nonneg hvi0
  have hvi2 : R.Le s.im (R.ofQ (mq T + invSucc 3)) :=
    R.le_trans (R.le_of_eqv hsim) (R.ofQ_le (Q.add_le_add (Q.le_refl _) (by rw [hSh]; exact hyl2)))
  have hsT : R.Le (R.abs s.im) (R.ofQ (mq (T + 1))) := R.le_trans (R.le_of_eqv hvabs) (R.le_trans hvi2 (R.ofQ_le (by
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega)))
  have hs4 : R.Le (R.ofQ (mq 4)) (R.abs s.im) := R.le_trans (R.le_trans (R.ofQ_le (by
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega)) hvi1)
    (R.le_of_eqv (R.eqv_symm hvabs))
  have hre2' : R.Le s.re (R.ofQ (mq 2)) := R.le_trans hre2 (R.ofQ_le (by unfold σc Q.Le mq ofInt; decide))
  have hsB : Box x0 (mq 0) w0 s := hBoxL s hre1 hre2' hsT
  refine R.le_cases (s.re + -R.ofQ (invSucc 1)) (fun h1 => ?_) (fun h2 => ?_)
  · have hre2h : R.Le s.re (R.ofQ (invSucc 1)) := le_of_sub_le0 h1
    have hcT : R.Le (R.abs (conj s).im) (R.ofQ (mq (T + 1))) := R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) hsT
    have hcB : Box x0 (mq 0) w0 (conj s) := hBoxL (conj s) hre1 hre2' hcT
    have gc := GT_conj hw hbox hsB hcB
    have hwim : R.Eqv (ofR (R.ofQ 1) + -conj s).im (R.ofQ (mq T + (y0c + mq iy * invSucc (ShL T)))) :=
      R.eqv_trans (RE.eqv [s.im] (e1 := .add (.const 0) (.neg (.neg (.var 0)))) (e2 := .var 0) fun v => by qrpr) hsim
    have hw1 : R.Le (R.ofQ (invSucc 1)) (ofR (R.ofQ 1) + -conj s).re := by
      show R.Le _ (R.ofQ 1 + -s.re)
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1))))
        fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg hre2h))
    have hs0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hre1
    have hw2 : R.Le (ofR (R.ofQ 1) + -conj s).re (R.ofQ σc) := by
      show R.Le (R.ofQ 1 + -s.re) _
      exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hs0)) (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun v => by simp only [RE.ev]; decide)
        (R.ofQ_le (by unfold σc Q.Le; decide)))
    have core := landau_core hw hbox hT hX hiy hBoxL H hwim hw1 hw2
    have hsn : R.Le (norm s) (R.ofQ (mq (T + 3))) := by
      have hr : R.Le (R.abs s.re) (R.ofQ (invSucc 1)) := R.abs_of_nonneg hs0 |> fun e => R.le_trans (R.le_of_eqv e) hre2h
      exact R.le_trans (R.add_le_add hr hsT) (cle (a := invSucc 1 + mq (T + 1)) (b := mq (T + 3)) (fun _ => rfl)
        (fun _ => rfl) (by unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega))
    have hwB : R.Le (norm (ofR (R.ofQ 1) + -conj s + -ofR (R.ofQ 1))) (R.ofQ (mq (T + 3))) :=
      R.le_of_eqv_of_le (R.eqv_trans (norm_respects (conj1_alg _)) (R.eqv_trans (norm_neg _) (cj_norm _))) hsn
    have hw4 : R.Le (R.ofQ (mq 4)) (R.abs (ofR (R.ofQ 1) + -conj s).im) :=
      R.le_trans hs4 (R.le_of_eqv (R.abs_respects (R.eqv_symm (R.eqv_trans hwim (R.eqv_symm hsim)))))
    have hwP : PDom 0 (ofR (R.ofQ 1) + -conj s) :=
      one_le_of_two (R.le_trans (R.le_trans (R.ofQ_le (show Q.Le (mq 2) (mq 4) by unfold Q.Le mq ofInt; decide)) hw4)
        (norm_sub_real_ge _ (R.ofQ 1)))
    have hwBox : Box x0 (mq 0) w0 (ofR (R.ofQ 1) + -conj s) :=
      hBoxL _ (R.le_trans (R.ofQ_le (invSucc_anti (show 1 ≤ X by omega))) hw1)
        (R.le_trans hw2 (R.ofQ_le (by unfold σc Q.Le mq ofInt; decide)))
        (R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_trans hwim (R.eqv_symm hsim)))) hsT)
    have hwg : R.Le (R.ofQ (invSucc (8 * (bqA (FL T) (zK 7) (T + 6) - 1) + 7))) (norm (GT hw hbox (ofR (R.ofQ 1) + -conj s))) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_eqv (kg_eqv _)))) core.1
    have zf := zeta_from_GT hw hbox hwBox hwB hwP hwg core.2
    have aG'' : Apart0 (conj (GT hw hbox s)) := ⟨aG.k, R.le_trans aG.bound (R.le_of_eqv (R.eqv_symm (cj_norm _)))⟩
    have aG' : Apart0 (GT hw hbox (conj s)) := aG''.congr (eqv_symm gc.1)
    have L := left_gen hw hbox hN hX (s := conj s) hcB hre1 hre2h (R.le_trans hs4 (R.le_of_eqv (R.eqv_symm
      (R.abs_neg_eqv _)))) (R.le_trans (R.le_of_eqv (cj_norm _)) (R.le_trans hsn (mq_cast_le hS0))) zf.1 zf.2 aG'
    have eq : Eqv (GTD hw hbox (conj s) * inv _ aG') (conj (GTD hw hbox s * inv _ aG)) :=
      eqv_trans (mul_respects gc.2 (inv_resp gc.1 aG' aG'')) (eqv_trans (mul_respects (eqv_refl _)
        (eqv_symm (cj_inv _ aG aG''))) (eqv_symm (cj_mul _ _)))
    exact R.le_trans (R.mul_le_mul_ofQ (by unfold Q.Le; decide) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (cj_norm _))
      (norm_respects (eqv_symm eq))))) L
  · have c := landau_core hw hbox hT hX hiy hBoxL H hsim (ge_of_sub_ge0 h2) hre2
    exact R.le_trans (R.mul_le_mul_ofQ (by unfold Q.Le; decide) (c.2 aG)) (TopB_ge T S0 N)

/-- The lower-bound constant of the Landau line. -/
abbrev cLand (T : Nat) : Nat := (8 * (bqA (FL T) (zK 7) (T + 6) - 1) + 7 + 1) * (T + 4) + zK 7

/-- **The Landau line is an `HLine`**: `|ζ| ≥ 1/(c+1)` on `½ ≤ Re s ≤ 17/10`. -/
theorem line_hline_of_H {T X iy : Nat} (hT : 5 ≤ T) (hX : 3 ≤ X)
    (hBoxL : ∀ v : Cx, R.Le (R.ofQ (invSucc X)) v.re → R.Le v.re (R.ofQ (mq 2)) →
      R.Le (R.abs v.im) (R.ofQ (mq (T + 1))) → Box x0 (mq 0) w0 v) (hiy : iy ≤ bpB (zK 7) (T + 6))
    (H : ∀ x : Cx, R.Eqv x.im (R.ofQ (y0c + mq iy * invSucc (ShL T))) → R.Le (norm x) (R.ofQ q910 * R.ofQ 1) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      ∀ {m : Nat}, (∀ v, R.Le (norm (v + -(zcT T + x))) (R.ofQ (mq 8 * rho m)) → ZoneJ T v ∧ Box x0 (mq 0) w0 v) →
        R.Le (R.ofQ (eML T * invSucc 7)) (norm (GT hw hbox (zcT T + x))) ∧
        ∀ a : Apart0 (GT hw hbox (zcT T + x)),
          R.Le (norm (GTD hw hbox (zcT T + x) * inv (GT hw hbox (zcT T + x)) a))
            (R.ofQ (mq (eoL m T)) + R.ofQ (mq (qLL T)))) :
    HLine (mq T + (y0c + mq iy * invSucc (ShL T))) (cLand T) := by
  intro s hsim hre1 hre2 j' S' hs hS a
  have hyl2 := yl_hi hiy
  have hSh : ShL T = 2 * bpB (zK 7) (T + 6) + 1 := rfl
  have hvi2 : R.Le s.im (R.ofQ (mq T + invSucc 3)) :=
    R.le_trans (R.le_of_eqv hsim) (R.ofQ_le (Q.add_le_add (Q.le_refl _) (by rw [hSh]; exact hyl2)))
  have hyl1 := yl_lo (bpB (zK 7) (T + 6)) iy
  have hvi1 : R.Le (R.ofQ (mq T + -invSucc 3)) s.im :=
    R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_refl _) (Q.le_trans (Q.le_of_eqv (show Q.Eqv (-invSucc 3) y0c by
      unfold Q.Eqv y0c invSucc; decide)) (by rw [hSh]; exact hyl1)))) (R.le_of_eqv (R.eqv_symm hsim))
  have hvi0 : R.Le (R.ofQ 0) s.im := R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den,
    neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)) hvi1
  have hvabs : R.Eqv (R.abs s.im) s.im := R.abs_of_nonneg hvi0
  have hsT : R.Le (R.abs s.im) (R.ofQ (mq (T + 1))) := R.le_trans (R.le_of_eqv hvabs) (R.le_trans hvi2 (R.ofQ_le (by
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega)))
  have hs0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg 1)) hre1
  refine R.le_cases (s.re + -R.ofQ (1 + invSucc 7)) (fun h1 => ?_) (fun h2 => ?_)
  · have hre9 : R.Le s.re (R.ofQ σc) := R.le_trans (le_of_sub_le0 h1) (R.ofQ_le (by unfold σc invSucc Q.Le; decide))
    have core := landau_core hw hbox hT hX hiy hBoxL H hsim hre1 hre9
    have hB : Box x0 (mq 0) w0 s := hBoxL s (R.le_trans (R.ofQ_le (invSucc_anti (show 1 ≤ X by omega))) hre1)
      (R.le_trans hre9 (R.ofQ_le (by unfold σc Q.Le mq ofInt; decide))) hsT
    have hlow : R.Le (R.ofQ (invSucc (8 * (bqA (FL T) (zK 7) (T + 6) - 1) + 7))) (norm (GT hw hbox s)) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_eqv (kg_eqv _)))) core.1
    have hsn : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (T + 4))) := by
      have hr : R.Le (R.abs s.re) (R.ofQ σc) := R.le_trans (R.le_of_eqv (R.abs_of_nonneg hs0)) hre9
      refine R.le_trans (bd_add (R.le_trans (R.add_le_add hr hsT) (cle (a := σc + mq (T + 1)) (b := mq (T + 3))
        (fun _ => rfl) (fun _ => rfl) ?_)) norm_mone_le) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (T + 3 + 1)))
          (e2 := .const (mq (T + 4))) fun v => by qrpr))
      unfold σc Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega
    let aZ := apart_div hsn ((⟨_, hlow⟩ : Apart0 (GT hw hbox s)).congr (GT_zeta hw hbox hB a))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (R.le_trans aZ.bound
      (R.le_of_eqv (norm_respects (zetaC_eqv2 (eqv_refl s) _ _ _ _ _ _))))
  · exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (zC_right (R.le_trans (R.le_of_eqv
      (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 7))) (e2 := .const (1 + invSucc 7)) fun v => Q.eqv_refl _))
      (ge_of_sub_ge0 h2)) hs hS a)

/-- **`G′/G` along the whole top line** `1/(X+1) ≤ Re s ≤ 9/8` of a Landau line at height `T`. -/
theorem top_line_logd {T X S0 N : Nat} (hT : 5 ≤ T) (hN : Z0 + 1 ≤ N) (hX : 3 ≤ X) (hS0 : T + 3 ≤ S0)
    (hBoxL : ∀ v : Cx, R.Le (R.ofQ (invSucc X)) v.re → R.Le v.re (R.ofQ (mq 2)) →
      R.Le (R.abs v.im) (R.ofQ (mq (T + 1))) → Box x0 (mq 0) w0 v) :
    ∃ iy, iy ≤ bpB (zK 7) (T + 6) ∧ ∀ s : Cx, R.Eqv s.im (R.ofQ (mq T + (y0c + mq iy * invSucc (ShL T)))) →
      R.Le (R.ofQ (invSucc X)) s.re → R.Le s.re (R.ofQ σc) → ∀ aG : Apart0 (GT hw hbox s),
        R.Le (R.ofQ 2 * norm (GTD hw hbox s * inv _ aG)) (TopB T S0 N) := by
  obtain ⟨iy, hiy, H⟩ := logd_lowL T hw hbox (D := fun v => ZoneJ T v ∧ Box x0 (mq 0) w0 v) (fun _ h => h.1)
    (fun _ h => h.2) hT
  exact ⟨iy, hiy, top_line_of_H hw hbox hT hN hX hS0 hBoxL hiy H⟩


/-- **The top line**: one Landau line at height `T` which is an `HLine` and carries the `G′/G` bound. -/
theorem top_line_full {T X S0 N : Nat} (hT : 5 ≤ T) (hN : Z0 + 1 ≤ N) (hX : 3 ≤ X) (hS0 : T + 3 ≤ S0)
    (hBoxL : ∀ v : Cx, R.Le (R.ofQ (invSucc X)) v.re → R.Le v.re (R.ofQ (mq 2)) →
      R.Le (R.abs v.im) (R.ofQ (mq (T + 1))) → Box x0 (mq 0) w0 v) :
    ∃ iy, iy ≤ bpB (zK 7) (T + 6) ∧ HLine (mq T + (y0c + mq iy * invSucc (ShL T))) (cLand T) ∧
      ∀ s : Cx, R.Eqv s.im (R.ofQ (mq T + (y0c + mq iy * invSucc (ShL T)))) →
        R.Le (R.ofQ (invSucc X)) s.re → R.Le s.re (R.ofQ σc) → ∀ aG : Apart0 (GT hw hbox s),
          R.Le (R.ofQ 2 * norm (GTD hw hbox s * inv _ aG)) (TopB T S0 N) := by
  obtain ⟨iy, hiy, H⟩ := logd_lowL T hw hbox (D := fun v => ZoneJ T v ∧ Box x0 (mq 0) w0 v) (fun _ h => h.1)
    (fun _ h => h.2) hT
  exact ⟨iy, hiy, line_hline_of_H hw hbox hT hX hBoxL hiy H, top_line_of_H hw hbox hT hN hX hS0 hBoxL hiy H⟩

end

end Cx

end TDLean.Constructive
