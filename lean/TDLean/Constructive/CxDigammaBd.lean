/-
  TDLean.Constructive.CxDigammaBd -- **W345: EF11d, `|ψ(w)| = O(log |w| + 1/Re w)` at every height**.

  * `Cx.lgD_log_bd`: `‖log w‖ ≤ log(S+1) + log(e+1) + 2` on `Re w ≥ 1/(e+1)`, `‖w‖ ≤ S` (the real part through `exp`,
    the imaginary part by `|arctan| ≤ π/2`), sharpening the Lipschitz bound `lgD_bdN`;
  * `Cx.phDD_log_bd`: `‖φ′(w)‖ ≤ log(S+1) + log(2j+2) + O(j)`;
  * `Cx.psi_step`, **`Cx.psi_shiftA`**: `ψ(s+N) = ψ(s) + Σ_{k<N} 1/(s+k)` on `Re s ≥ 1/4` (any witnesses; `Γ` apart from
    `0` there by `Cx.gam_low_all`);
  * **`Cx.psi_all`**: for `Re w ≥ 1/(j+1)`, `‖w‖ ≤ S` and `N ≥ Z₀ + 1`:
    `‖ψ(w)‖ ≤ C + log(S+N+3) + O(1) + 8N + 2(j+1)`: one step to `w + 1`, `N` steps to Stirling's region
    (`Cx.box_SD`), `Cx.psi_stir` there. The bound grows like `log S`, at every height.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDigammaStir

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem wi_alg (w i h : Cx) : Eqv ((w + -h) * i) (w * i + -(h * i)) :=
  ⟨RE.eqv [(w).re, (w).im, (h).re, (h).im, (i).re, (i).im]
      (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))))
      (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      fun v => by qr2,
   RE.eqv [(w).re, (w).im, (h).re, (h).im, (i).re, (i).im]
      (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))))
      (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      fun v => by qr2⟩


theorem log_re_hi {q : R} (pb : R.PosBound q) {S : Nat} (h : R.Le q (R.ofQ (mq (S + 1)) * R.ofQ (mq (S + 1)))) :
    R.Le (R.log q pb) (R.lnat S + R.lnat S) :=
  R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.exp_log q pb)) (R.le_trans h (R.le_of_eqv (R.eqv_symm
    (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_lnat S) (R.exp_lnat S)))))))

theorem log_re_lo {q : R} (pb : R.PosBound q) {e : Nat} (h : R.Le (R.ofQ (invSucc e) * R.ofQ (invSucc e)) q) :
    R.Le (-R.lnat e + -R.lnat e) (R.log q pb) :=
  R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.exp_neg_lnat e) (R.exp_neg_lnat e)))) (R.le_trans h (R.le_of_eqv (R.eqv_symm (R.exp_log q pb)))))

/-- **`‖log w‖ ≤ log(S+1) + log(e+1) + 2`.** -/
theorem lgD_log_bd {e S : Nat} {w : Cx} (hw : LD e S w) :
    R.Le (norm (lgD e S w hw)) (R.lnat S + R.lnat e + R.ofQ 2) := by
  have hx0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg e)) hw.1
  have hq : R.Le (w.re * w.re + w.im * w.im) (R.ofQ (mq (S + 1)) * R.ofQ (mq (S + 1))) :=
    R.le_trans (normSq_le_norm_sq w) (rmul_le2 (R.le_trans hw.2 (mq_cast_le (Nat.le_succ S)))
      (R.le_trans hw.2 (mq_cast_le (Nat.le_succ S))) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have hq' : R.Le (R.ofQ (invSucc e) * R.ofQ (invSucc e)) (w.re * w.re + w.im * w.im) :=
    R.le_trans (rmul_le2 hw.1 hw.1 hx0 (R.ofQ_le (invSucc_nonneg e))) (R.le_trans (R.le_of_eqv (RE.eqv [w.re * w.re]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _)))
  have hi := log_re_hi ((R.posBound_of_ge e hw.1).sumSq w.im) hq
  have lo := log_re_lo ((R.posBound_of_ge e hw.1).sumSq w.im) hq'
  have hS0 := R.lnat_nonneg S
  have he0 := R.lnat_nonneg e
  change R.Le (R.abs (R.ofQ qhalf * R.log (w.re * w.re + w.im * w.im) ((R.posBound_of_ge e hw.1).sumSq w.im)) +
    R.abs (R.arctan (w.im * R.inv w.re (R.posBound_of_ge e hw.1)))) _
  refine R.add_le_add (R.abs_le_of_both ?_ ?_) (R.le_trans (R.abs_arctan_le_piHalf _) R.piHalf_le_two)
  · refine R.le_trans (R.mul_le_mul_ofQ (by unfold qhalf Q.Le; decide) hi) (R.le_trans (R.le_of_eqv (RE.eqv [R.lnat S]
      (e1 := .mul (.const qhalf) (.add (.var 0) (.var 0))) (e2 := .add (.var 0) (.const 0)) fun v => by
        unfold qhalf; qrpr)) (R.add_le_add (R.le_refl _) he0))
  · refine R.le_trans (R.le_of_eqv (RE.eqv [R.log (w.re * w.re + w.im * w.im) ((R.posBound_of_ge e hw.1).sumSq w.im)]
      (e1 := .neg (.mul (.const qhalf) (.var 0))) (e2 := .mul (.const qhalf) (.neg (.var 0))) fun v => by
        unfold qhalf; qrpr)) (R.le_trans (R.mul_le_mul_ofQ (by unfold qhalf Q.Le; decide) (R.neg_le_neg lo)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.lnat e] (e1 := .mul (.const qhalf) (.neg (.add (.neg (.var 0)) (.neg (.var 0)))))
      (e2 := .add (.const 0) (.var 0)) fun v => by unfold qhalf; qrpr)) (R.add_le_add hS0 (R.le_refl _))

/-- `‖(w − ½)/w‖ ≤ 1 + ‖1/w‖`. -/
theorem phq_bd {w : Cx} (a : Apart0 w) :
    R.Le (norm ((w + -ofR (R.ofQ qhalf)) * inv w a)) (R.ofQ (mq 1) + norm (inv w a)) := by
  refine R.le_of_eqv_of_le (norm_respects (wi_alg _ _ _)) (R.le_trans (norm_add_le _ _) (R.add_le_add
    (R.le_of_eqv (R.eqv_trans (norm_respects (mul_inv w a)) (R.eqv_trans (norm_ofR _)
      (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))))) ?_))
  exact R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hf_bd
    (norm_nonneg _)) (R.le_of_eqv (RE.eqv [norm (inv w a)] (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0)
      fun v => by qrpr))))

/-- `‖φ′(w)‖ ≤ log(S+1) + log(2j+2) + 2 + 1 + 2(2j+2) + 1`. -/
theorem phDD_log_bd {j S : Nat} {w : Cx} (hw : SD j S w) :
    R.Le (norm (phDD j S w hw)) (R.lnat S + R.lnat (2 * j + 1) + R.ofQ 2 + (R.ofQ (mq 1) +
      R.ofQ (mq (2 * (2 * j + 1 + 1)))) + R.ofQ (mq 1)) := by
  refine R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add ?_
    (R.le_trans (phq_bd _) (R.add_le_add (R.le_refl _) (inv_bdK _ rfl))))) (R.le_of_eqv_of_le (norm_neg _) one_bd1))
  exact R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg one_bd1 (norm_nonneg _)) (R.le_trans
    (R.le_of_eqv (RE.eqv [norm (lgD (2 * j + 1) S w hw.1)] (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0)
      fun v => by qrpr)) (lgD_log_bd hw.1)))
theorem as3_alg (Y A i : Cx) : Eqv (Y + A + i) (Y + (A + i)) :=
  ⟨RE.eqv [(Y).re, (Y).im, (A).re, (A).im, (i).re, (i).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.var 4)))
      (e2 := (.add (.var 0) (.add (.var 2) (.var 4))))
      fun v => by qr2,
   RE.eqv [(Y).re, (Y).im, (A).re, (A).im, (i).re, (i).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.var 5)))
      (e2 := (.add (.var 1) (.add (.var 3) (.var 5))))
      fun v => by qr2⟩


theorem shN_alg (s : Cx) (N : Nat) : Eqv (s + ofR (R.ofQ (mq N)) + ofR (R.ofQ 1)) (s + ofR (R.ofQ (mq (N + 1)))) :=
  ⟨RE.eqv [s.re] (e1 := .add (.add (.var 0) (.const (mq N))) (.const 1)) (e2 := .add (.var 0) (.const (mq (N + 1))))
      fun v => by qrpr,
    RE.eqv [s.im] (e1 := .add (.add (.var 0) (.const 0)) (.const 0)) (e2 := .add (.var 0) (.const 0)) fun v => by qrpr⟩

theorem norm_mq_le (N : Nat) : R.Le (norm (ofR (R.ofQ (mq N)))) (R.ofQ (mq N)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))

/-- **The digamma step with any witnesses.** -/
theorem psi_step {j S S1 : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs1 : ZStrip j (s + ofR (R.ofQ 1))) (hS1 : R.Le (norm (s + ofR (R.ofQ 1))) (R.ofQ (mq S1)))
    (a : Apart0 (Gam j S s hs hS)) (b : Apart0 (Gam j S1 (s + ofR (R.ofQ 1)) hs1 hS1)) (c : Apart0 s) :
    Eqv (GamD j S1 (s + ofR (R.ofQ 1)) hs1 hS1 * inv _ b) (GamD j S s hs hS * inv _ a + inv s c) := by
  have hS' := R.le_trans hS (mq_cast_le (Nat.le_succ S))
  have hS2 := bd_add hS' one_bd1
  have ea := Gam_resp (eqv_refl s) hs hS hs hS'
  have eb := Gam_resp (eqv_refl _) hs1 hS1 (zs_one hs) hS2
  have p := psi_succ (S := S) hs hS (a.congr ea) (b.congr eb) c
  refine eqv_trans (mul_respects (GamD_resp (eqv_refl _) _ _ _ _) (inv_resp eb b _)) (eqv_trans p ?_)
  exact add_respects (mul_respects (GamD_resp (eqv_refl _) _ _ _ _) (inv_resp (eqv_symm ea) _ a)) (eqv_refl _)

/-- `Γ` apart from `0` on `Re s ≥ 1/4` (`Cx.gam_low_all`). -/
def gaA {S : Nat} {s : Cx} (hs : ZStrip 3 s) (hS : R.Le (norm s) (R.ofQ (mq S))) : Apart0 (Gam 3 S s hs hS) :=
  ⟨GLA S, norm_ge_of_normSq (gam_low_all hs hS)⟩

/-- `Σ_{k<N} 1/(s+k)`. -/
def sumI {s : Cx} (hs : ZStrip 3 s) : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | N + 1 => sumI hs N + inv (s + ofR (R.ofQ (mq N))) (apart_of_re (zs_shift hs (ofInt_nonneg N)))

/-- **`ψ(s+N) = ψ(s) + Σ_{k<N} 1/(s+k)`** on `Re s ≥ 1/4`. -/
theorem psi_shiftA {S S0 : Nat} {s : Cx} (hs : ZStrip 3 s) (hS0 : R.Le (norm s) (R.ofQ (mq S0))) :
    ∀ N (hN : S0 + N ≤ S),
      Eqv (GamD 3 S (s + ofR (R.ofQ (mq N))) (zs_shift hs (ofInt_nonneg N))
          (R.le_trans (bd_add hS0 (norm_mq_le N)) (mq_cast_le hN)) *
          inv _ (gaA (zs_shift hs (ofInt_nonneg N)) (R.le_trans (bd_add hS0 (norm_mq_le N)) (mq_cast_le hN))))
        (GamD 3 S s hs (R.le_trans hS0 (mq_cast_le (Nat.le_trans (Nat.le_add_right S0 N) hN))) *
          inv _ (gaA hs (R.le_trans hS0 (mq_cast_le (Nat.le_trans (Nat.le_add_right S0 N) hN)))) + sumI hs N)
  | 0, hN => by
    have e : Eqv (s + ofR (R.ofQ (mq 0))) s := wk_zero s
    exact eqv_trans (mul_respects (GamD_resp e _ _ _ _) (inv_resp (Gam_resp e _ _ _ _) _ _)) (add_zero' _)
  | N + 1, hN => by
    have hN' : S0 + N ≤ S := Nat.le_trans (Nat.le_succ _) hN
    have ih := psi_shiftA hs hS0 N hN'
    have hsN := zs_shift hs (ofInt_nonneg N)
    have hSN := R.le_trans (bd_add hS0 (norm_mq_le N)) (mq_cast_le hN')
    have e := shN_alg s N
    have st := psi_step hsN hSN (zs_one hsN) (R.le_trans (bd_add hSN one_bd1) (R.ofQ_le (Q.le_refl _)))
      (gaA hsN hSN) ((gaA (zs_shift hs (ofInt_nonneg (N + 1))) (R.le_trans (bd_add hS0 (norm_mq_le (N + 1)))
        (mq_cast_le hN))).congr (Gam_resp (eqv_symm e) _ _ _ _))
      (apart_of_re (zs_shift hs (ofInt_nonneg N)))
    refine eqv_trans (mul_respects (GamD_resp (eqv_symm e) _ _ _ _) (inv_resp (Gam_resp (eqv_symm e) _ _ _ _) _ _))
      (eqv_trans st (eqv_trans (add_respects (eqv_trans ih (add_respects (mul_respects (GamD_resp (eqv_refl _) _ _ _ _)
        (inv_resp (Gam_resp (eqv_refl _) _ _ _ _) _ _)) (eqv_refl _))) (eqv_refl _)) (as3_alg _ _ _)))
theorem dgtri_alg (s z c : Cx) : Eqv (s + -z) (s + -c + (c + -z)) :=
  ⟨RE.eqv [(s).re, (s).im, (z).re, (z).im, (c).re, (c).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 4) (.neg (.var 2)))))
      fun v => by qr2,
   RE.eqv [(s).re, (s).im, (z).re, (z).im, (c).re, (c).im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 5) (.neg (.var 3)))))
      fun v => by qr2⟩

theorem dgas_alg (X i : Cx) : Eqv (X + i + -i) (X) :=
  ⟨RE.eqv [(X).re, (X).im, (i).re, (i).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 2))))
      (e2 := (.var 0))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im, (i).re, (i).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 3))))
      (e2 := (.var 1))
      fun v => by qr2⟩


theorem sz_alg (s z : Cx) : Eqv (s) (s + -z + z) :=
  ⟨RE.eqv [(s).re, (s).im, (z).re, (z).im]
      (e1 := (.var 0))
      (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.var 2)))
      fun v => by qr2,
   RE.eqv [(s).re, (s).im, (z).re, (z).im]
      (e1 := (.var 1))
      (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.var 3)))
      fun v => by qr2⟩


theorem ns_le' (K : Nat) : Q.Le (invSucc K * mq K) 1 := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega

/-- **`‖e^{−z}‖ ≥ 1/(2e^B + 1)`** for `‖z‖ ≤ B`. -/
theorem exp_neg_low {B : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq B))) :
    R.Le (R.ofQ (invSucc (2 * eB B))) (norm (exp (-z))) := by
  have h1 : R.Le (R.ofQ 1) (norm (exp (-z)) * R.ofQ (mq (2 * eB B))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects (exp_neg_mul z))
      (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))))))
      (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) (norm_exp_ball hz)))
  have h2 := R.mul_le_mul_ofQ (invSucc_nonneg (2 * eB B)) h1
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * eB B)))
    (e2 := .mul (.const (invSucc (2 * eB B))) (.const 1)) fun v => by qrpr)) (R.le_trans h2 ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (exp (-z))] (e1 := .mul (.const (invSucc (2 * eB B)))
    (.mul (.var 0) (.const (mq (2 * eB B))))) (e2 := .mul (.const (invSucc (2 * eB B) * mq (2 * eB B))) (.var 0))
    fun v => by qrpr)) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (ns_le' _)) (norm_nonneg _)) (R.le_of_eqv
      (RE.eqv [norm (exp (-z))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrpr)))

theorem box_near {m : Nat} {z s : Cx} (hb : Box (rqa (32 * m + 31) z).1 (rqa (32 * m + 31) z).2 (mq 4 * rho m) s) :
    R.Le (norm (s + -z)) (R.ofQ (mq 4 * rho m) + R.ofQ (mq 4 * rho m) +
      R.ofQ (invSucc (32 * m + 31) + invSucc (32 * m + 31))) := by
  have h1 : R.Le (norm (s + -ctr (rqa (32 * m + 31) z).1 (rqa (32 * m + 31) z).2))
      (R.ofQ (mq 4 * rho m) + R.ofQ (mq 4 * rho m)) := R.add_le_add hb.1 hb.2
  have h2 := R.le_of_eqv_of_le (norm_sub_comm _ _) (norm_qa (32 * m + 31) z)
  exact R.le_of_eqv_of_le (norm_respects (dgtri_alg _ _ _)) (R.le_trans (norm_add_le _ _) (R.add_le_add h1 h2))

theorem sumI_bd {s : Cx} (hs : ZStrip 3 s) : ∀ N, R.Le (norm (sumI hs N)) (R.ofQ (mq (8 * N)))
  | 0 => norm_zero_le0
  | N + 1 => by
    have h := bd_add (sumI_bd hs N) (inv_bdK (K := 3) (apart_of_re (zs_shift hs (ofInt_nonneg N))) rfl)
    exact R.le_trans h (mq_cast_le (by omega))

/-- The box around `z = w + 1 + N` lies in Stirling's region. -/
theorem box_SD {N S : Nat} (hN : Z0 + 1 ≤ N) {w : Cx} (hw0 : R.Le (R.ofQ 0) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    ∀ s, Box (rqa (32 * 15 + 31) (w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N)))).1
      (rqa (32 * 15 + 31) (w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N)))).2 (mq 4 * rho 15) s → SD 1 (S + N + 2) s := by
  intro s hb
  have hd := R.le_trans (box_near hb) (R.ofQ_le (show Q.Le (mq 4 * rho 15 + mq 4 * rho 15 +
    (invSucc (32 * 15 + 31) + invSucc (32 * 15 + 31))) 1 by unfold Q.Le mq ofInt rho invSucc; decide))
  -- `Re s ≥ N`
  have hre : R.Le (R.ofQ (mq N)) s.re := by
    have ha := R.le_trans (R.le_trans (R.le_abs_self' (-(s + -(w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N)))).re))
      (R.le_of_eqv (R.abs_neg_eqv _))) (R.le_trans (abs_re_le _) hd)
    refine R.le_trans ?_ (R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add hw0 (R.le_refl (R.ofQ 1)))
      (R.le_refl (R.ofQ (mq N)))) (R.neg_le_neg ha)) (R.le_of_eqv ?_))
    · exact R.le_of_eqv (RE.eqv [] (e1 := .const (mq N)) (e2 := .add (.add (.add (.const 0) (.const 1))
        (.const (mq N))) (.neg (.const 1))) fun v => by qrpr)
    · exact RE.eqv [s.re, w.re] (e1 := .add (.add (.add (.var 1) (.const 1)) (.const (mq N)))
        (.neg (.neg (.add (.var 0) (.neg (.add (.add (.var 1) (.const 1)) (.const (mq N))))))))
        (e2 := .var 0) fun v => by qrpr
  have hN1 : Q.Le (invSucc (2 * 1 + 1)) (mq N) := Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
  refine ⟨⟨R.le_trans (R.ofQ_le hN1) hre, ?_⟩, R.le_trans (mq_cast_le (Nat.le_trans (Nat.le_succ _) hN))
    (R.le_trans hre (R.le_trans (R.le_abs_self' _) (abs_re_le s)))⟩
  have hz : R.Le (norm (w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N)))) (R.ofQ (mq (S + 1 + N))) :=
    bd_add (bd_add hS one_bd1) (norm_mq_le N)
  exact R.le_trans (R.le_of_eqv_of_le (norm_respects (sz_alg s _)) (norm_add_le _ _)) (R.le_trans (R.add_le_add hd hz)
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (mq (S + 1 + N)))) (e2 := .const (mq (S + N + 2)))
      fun v => by qrpr)))

/-- **The digamma function at every height**: for `Re w ≥ 1/(j+1)`, `‖w‖ ≤ S`, any `N ≥ Z₀ + 1`,
  `‖ψ(w)‖ ≤ C_stir + ‖φ′(w+1+N)‖ + 8N + 2(j+1)`, with `‖φ′(w+1+N)‖ ≤ log(S+N+3) + const` (`Cx.phDD_log_bd`). -/
theorem psi_all {j S N : Nat} (hN : Z0 + 1 ≤ N) {w : Cx} (hw : ZStrip j w) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (a : Apart0 (Gam j S w hw hS)) :
    R.Le (norm (GamD j S w hw hS * inv _ a))
      (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (15 + 1)) * invSucc 0 * mq (NSt 1 + 1)) +
        (R.lnat (S + N + 2) + R.lnat (2 * 1 + 1) + R.ofQ 2 + (R.ofQ (mq 1) + R.ofQ (mq (2 * (2 * 1 + 1 + 1)))) +
          R.ofQ (mq 1)) + R.ofQ (mq (8 * N)) + R.ofQ (mq (2 * (j + 1)))) := by
  have hw0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg j)) hw
  have h1 : R.Le (norm (w + ofR (R.ofQ 1))) (R.ofQ (mq (S + 1))) := bd_add hS one_bd1
  have hs3 : ZStrip 3 (w + ofR (R.ofQ 1)) := by
    show R.Le _ (w.re + R.ofQ 1)
    exact R.le_trans (R.ofQ_le (invSucc_le_one 3)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
      (e2 := .add (.const 0) (.const 1)) fun v => by simp only [RE.ev]; decide)) (R.add_le_add hw0 (R.le_refl _)))
  have hS' : S + 1 + N ≤ S + N + 2 := by omega
  have hS3 : R.Le (norm (w + ofR (R.ofQ 1))) (R.ofQ (mq (S + N + 2))) := R.le_trans h1 (mq_cast_le (by omega))
  have b := (gaA hs3 hS3).congr (Gam_resp (eqv_refl _) hs3 hS3 (zs_one hw) h1)
  have st := psi_step hw hS (zs_one hw) h1 a b (apart_of_re hw)
  have sh := psi_shiftA (S := S + N + 2) (S0 := S + 1) hs3 h1 N hS'
  have hz := box_SD hN hw0 hS _ (box_self 15 (w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N))))
  have hS1 : 1 ≤ S + N + 2 := by omega
  have ag : Apart0 (Gam (2 * 1 + 1) (S + N + 2) (w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) hz.1.1 hz.1.2) :=
    (gaA (zs_shift hs3 (ofInt_nonneg N)) (R.le_trans (bd_add h1 (norm_mq_le N)) (mq_cast_le hS'))).congr
      (Gam_resp (eqv_refl _) _ _ _ _)
  have ps := psi_stir (j := 1) (m := 15) hz (box_SD hN hw0 hS) ag
    ⟨2 * eB (phB 1 (S + N + 2)), exp_neg_low (phD_bd 1 (S + N + 2) hS1 _ hz)⟩ hS1
  have pb := phDD_log_bd hz
  -- `ψ(w) = ψ(z) − Σ − 1/w`
  have eA : Eqv (GamD j (S + 1) (w + ofR (R.ofQ 1)) (zs_one hw) h1 * inv _ b)
      (GamD 3 (S + N + 2) (w + ofR (R.ofQ 1)) hs3 (R.le_trans h1 (mq_cast_le (Nat.le_trans (Nat.le_add_right (S + 1) N) hS'))) *
        inv _ (gaA hs3 (R.le_trans h1 (mq_cast_le (Nat.le_trans (Nat.le_add_right (S + 1) N) hS'))))) :=
    mul_respects (GamD_resp (eqv_refl _) _ _ _ _) (inv_resp (Gam_resp (eqv_refl _) _ _ _ _) _ _)
  have eP : Eqv (GamD 3 (S + N + 2) (w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) (zs_shift hs3 (ofInt_nonneg N))
        (R.le_trans (bd_add h1 (norm_mq_le N)) (mq_cast_le hS')) *
        inv _ (gaA (zs_shift hs3 (ofInt_nonneg N)) (R.le_trans (bd_add h1 (norm_mq_le N)) (mq_cast_le hS'))))
      (GamD (2 * 1 + 1) (S + N + 2) (w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) hz.1.1 hz.1.2 * inv _ ag) :=
    mul_respects (GamD_resp (eqv_refl _) _ _ _ _) (inv_resp (Gam_resp (eqv_refl _) _ _ _ _) _ _)
  have ew : Eqv (GamD j S w hw hS * inv _ a)
      ((GamD (2 * 1 + 1) (S + N + 2) (w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) hz.1.1 hz.1.2 * inv _ ag +
        -sumI hs3 N) + -inv w (apart_of_re hw)) := by
    refine eqv_trans (eqv_symm (dgas_alg _ (inv w (apart_of_re hw)))) (add_respects (eqv_trans (eqv_symm st)
      (eqv_trans eA ?_)) (eqv_refl _))
    exact eqv_trans (eqv_symm (dgas_alg _ (sumI hs3 N))) (add_respects (eqv_trans (eqv_symm sh) eP) (eqv_refl _))
  refine R.le_of_eqv_of_le (norm_respects ew) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _)
    (R.add_le_add ?_ (R.le_of_eqv_of_le (norm_neg _) (sumI_bd hs3 N)))) (R.le_of_eqv_of_le (norm_neg _)
      (inv_bdK (K := j) _ rfl))))
  exact R.le_trans (R.le_of_eqv_of_le (norm_respects (sz_alg _ (phDD 1 (S + N + 2) _ hz))) (norm_add_le _ _))
    (R.add_le_add ps pb)


/-- `‖1/w‖ ≤ 2` for `‖w‖ ≥ 1`. -/
theorem inv_le2 {w : Cx} (hw1 : R.Le (R.ofQ (mq 1)) (norm w)) (a : Apart0 w) : R.Le (norm (inv w a)) (R.ofQ (mq 2)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [norm (inv w a)] (e1 := .var 0) (e2 := .mul (.const (mq 1)) (.var 0)) fun v => by qrpr))
    (R.le_trans (R.mul_le_mul_nonneg hw1 (norm_nonneg _)) (norm_mul_norm_inv w a))

/-- `Cx.psi_all` with `‖1/w‖ ≤ 2` for `‖w‖ ≥ 1` in place of `2(j+1)`: no dependence on the strip width.
  The digamma function at every height: for `Re w ≥ 1/(j+1)`, `‖w‖ ≤ S`, any `N ≥ Z₀ + 1`,
  `‖ψ(w)‖ ≤ C_stir + ‖φ′(w+1+N)‖ + 8N + 2(j+1)`, with `‖φ′(w+1+N)‖ ≤ log(S+N+3) + const` (`Cx.phDD_log_bd`). -/
theorem psi_all2 {j S N : Nat} (hN : Z0 + 1 ≤ N) {w : Cx} (hw : ZStrip j w) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (a : Apart0 (Gam j S w hw hS)) (hw1 : R.Le (R.ofQ (mq 1)) (norm w)) :
    R.Le (norm (GamD j S w hw hS * inv _ a))
      (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (15 + 1)) * invSucc 0 * mq (NSt 1 + 1)) +
        (R.lnat (S + N + 2) + R.lnat (2 * 1 + 1) + R.ofQ 2 + (R.ofQ (mq 1) + R.ofQ (mq (2 * (2 * 1 + 1 + 1)))) +
          R.ofQ (mq 1)) + R.ofQ (mq (8 * N)) + R.ofQ (mq 2)) := by
  have hw0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg j)) hw
  have h1 : R.Le (norm (w + ofR (R.ofQ 1))) (R.ofQ (mq (S + 1))) := bd_add hS one_bd1
  have hs3 : ZStrip 3 (w + ofR (R.ofQ 1)) := by
    show R.Le _ (w.re + R.ofQ 1)
    exact R.le_trans (R.ofQ_le (invSucc_le_one 3)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
      (e2 := .add (.const 0) (.const 1)) fun v => by simp only [RE.ev]; decide)) (R.add_le_add hw0 (R.le_refl _)))
  have hS' : S + 1 + N ≤ S + N + 2 := by omega
  have hS3 : R.Le (norm (w + ofR (R.ofQ 1))) (R.ofQ (mq (S + N + 2))) := R.le_trans h1 (mq_cast_le (by omega))
  have b := (gaA hs3 hS3).congr (Gam_resp (eqv_refl _) hs3 hS3 (zs_one hw) h1)
  have st := psi_step hw hS (zs_one hw) h1 a b (apart_of_re hw)
  have sh := psi_shiftA (S := S + N + 2) (S0 := S + 1) hs3 h1 N hS'
  have hz := box_SD hN hw0 hS _ (box_self 15 (w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N))))
  have hS1 : 1 ≤ S + N + 2 := by omega
  have ag : Apart0 (Gam (2 * 1 + 1) (S + N + 2) (w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) hz.1.1 hz.1.2) :=
    (gaA (zs_shift hs3 (ofInt_nonneg N)) (R.le_trans (bd_add h1 (norm_mq_le N)) (mq_cast_le hS'))).congr
      (Gam_resp (eqv_refl _) _ _ _ _)
  have ps := psi_stir (j := 1) (m := 15) hz (box_SD hN hw0 hS) ag
    ⟨2 * eB (phB 1 (S + N + 2)), exp_neg_low (phD_bd 1 (S + N + 2) hS1 _ hz)⟩ hS1
  have pb := phDD_log_bd hz
  -- `ψ(w) = ψ(z) − Σ − 1/w`
  have eA : Eqv (GamD j (S + 1) (w + ofR (R.ofQ 1)) (zs_one hw) h1 * inv _ b)
      (GamD 3 (S + N + 2) (w + ofR (R.ofQ 1)) hs3 (R.le_trans h1 (mq_cast_le (Nat.le_trans (Nat.le_add_right (S + 1) N) hS'))) *
        inv _ (gaA hs3 (R.le_trans h1 (mq_cast_le (Nat.le_trans (Nat.le_add_right (S + 1) N) hS'))))) :=
    mul_respects (GamD_resp (eqv_refl _) _ _ _ _) (inv_resp (Gam_resp (eqv_refl _) _ _ _ _) _ _)
  have eP : Eqv (GamD 3 (S + N + 2) (w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) (zs_shift hs3 (ofInt_nonneg N))
        (R.le_trans (bd_add h1 (norm_mq_le N)) (mq_cast_le hS')) *
        inv _ (gaA (zs_shift hs3 (ofInt_nonneg N)) (R.le_trans (bd_add h1 (norm_mq_le N)) (mq_cast_le hS'))))
      (GamD (2 * 1 + 1) (S + N + 2) (w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) hz.1.1 hz.1.2 * inv _ ag) :=
    mul_respects (GamD_resp (eqv_refl _) _ _ _ _) (inv_resp (Gam_resp (eqv_refl _) _ _ _ _) _ _)
  have ew : Eqv (GamD j S w hw hS * inv _ a)
      ((GamD (2 * 1 + 1) (S + N + 2) (w + ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) hz.1.1 hz.1.2 * inv _ ag +
        -sumI hs3 N) + -inv w (apart_of_re hw)) := by
    refine eqv_trans (eqv_symm (dgas_alg _ (inv w (apart_of_re hw)))) (add_respects (eqv_trans (eqv_symm st)
      (eqv_trans eA ?_)) (eqv_refl _))
    exact eqv_trans (eqv_symm (dgas_alg _ (sumI hs3 N))) (add_respects (eqv_trans (eqv_symm sh) eP) (eqv_refl _))
  refine R.le_of_eqv_of_le (norm_respects ew) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _)
    (R.add_le_add ?_ (R.le_of_eqv_of_le (norm_neg _) (sumI_bd hs3 N)))) (R.le_of_eqv_of_le (norm_neg _)
      (inv_le2 hw1 _))))
  exact R.le_trans (R.le_of_eqv_of_le (norm_respects (sz_alg _ (phDD 1 (S + N + 2) _ hz))) (norm_add_le _ _))
    (R.add_le_add ps pb)

end Cx

end TDLean.Constructive
