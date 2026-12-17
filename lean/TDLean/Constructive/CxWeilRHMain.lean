/-
  TDLean.Constructive.CxWeilRHMain -- **W879: RH ⇒ Weil positivity for the test function** (Move 7, stage 4, route M
  step 6, end).

  * `Cx.count_le`: the number of readings is bounded independently of the model accuracy: from `Cx.box_xi` with the
    weight `1`, `2π·|L| ≤ ‖∮ ξ′/ξ‖ + 1 ≤ 16·W₁·M + 1`.
  * **`Cx.rh_windW_small`**: under RH, `Im ∮_{∂R} tfW ξ′/ξ ≥ −1/(n+1)` on every Weil rectangle `R = rWk G`, every `n`:
    the readings of `Cx.box_xi` sit within `1/(E+1)` of points where `|ξ|` is below the RH bound off the line
    (`Cx.rh_xi_off`), so `Re tfW ≥ −1/(k+1)` there (`Cx.rh_read_pos`), and there are at most `L_c` of them.
  * **`Cx.rh_windW_pos`**: under RH, `Im windW G ≥ 0`, i.e. `Re (1/2πi)∮ tfW ξ′/ξ ≥ 0`.
  * **`Cx.rh_weil_nonneg`**: **under RH, `Re WArith ≥ 0`** — with `Cx.weil_explicit` (`windW → 2i·WArith` along good
    heights). `WArith = wPole + wLogPi + wPsi − 2 Σ_{m ≤ 6} wPrimeT m` is the arithmetic side of Weil's explicit
    formula for the test function `g = f ∗ f̃` (`f` the hat function on `[−1, 1]`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilRHPos
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Rational bookkeeping -/

theorem perim_le {r : Rct} {M : Nat} (hM : r.Bd M) : Q.Le (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)) (mq (4 * M)) := by
  have hx : Q.Le (Q.abs (r.x2 - r.x1)) (mq M + mq M) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hM.x2 (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) hM.x1))
  have hy : Q.Le (Q.abs (r.y2 - r.y1)) (mq M + mq M) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hM.y2 (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) hM.y1))
  refine Q.le_trans (Q.add_le_add hx hy) (Q.le_of_eqv ?_)
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring

theorem err_q {B P E n : Nat} (hE : 8 * B * P * (2 * n + 1 + 1) ≤ E + 1) :
    Q.Le (mq 4 * (mq B * (invSucc E + invSucc E)) * mq P) (invSucc (2 * n + 1)) := by
  refine Q.le_of_eqv_of_le ?_ (qmi_le hE)
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

/-- The error term of `Cx.box_xi` is at most `1/(2n+2)` once `8·B·P·(2n+2) ≤ E + 1`, `P` a perimeter bound. -/
theorem err_le {r : Rct} {M B E n : Nat} (hM : r.Bd M) (hE : 8 * B * (4 * M) * (2 * n + 1 + 1) ≤ E + 1) :
    R.Le (R.ofQ 4 * ((R.ofQ (mq B) * R.ofQ (invSucc E + invSucc E)) *
      (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1))))) (R.ofQ (invSucc (2 * n + 1))) := by
  have hP := perim_le hM
  have h0 : Q.Le 0 (mq 4 * (mq B * (invSucc E + invSucc E))) :=
    Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (eps2_nonneg E))
  have h1 := Q.mul_le_mul h0 (Q.le_refl _) (Q.le_of_eqv_of_le (by unfold Q.Eqv; decide)
    (Q.add_le_add (Q.abs_nonneg (r.x2 - r.x1)) (Q.abs_nonneg (r.y2 - r.y1)))) hP
  have eX : Q.Eqv (4 * ((mq B * (invSucc E + invSucc E)) * (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1))))
      (mq 4 * (mq B * (invSucc E + invSucc E)) * (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1))) := by
    generalize mq B * (invSucc E + invSucc E) = u
    generalize Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1) = v
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]
    push_cast; iring
  refine R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (Q.le_of_eqv_of_le (Q.eqv_symm eX) (Q.le_trans h1 (err_q hE))))
  exact RE.eqv [] (e1 := .mul (.const 4) (.mul (.mul (.const (mq B)) (.const (invSucc E + invSucc E)))
      (.add (.const (Q.abs (r.x2 - r.x1))) (.const (Q.abs (r.y2 - r.y1))))))
    (e2 := .const (4 * ((mq B * (invSucc E + invSucc E)) * (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)))))
    fun _ => Q.eqv_refl _

/-- `Im A ≥ Im B − ‖A − B‖`. -/
theorem im_ge_sub (A B : Cx) : R.Le (B.im + -norm (A + -B)) A.im := by
  have h1 : R.Le (-norm (A + -B)) (A + -B).im :=
    R.le_trans (R.neg_le_neg (R.le_trans (R.neg_le_abs _) (abs_im_le (A + -B))))
      (R.le_of_eqv (RE.eqv [(A + -B).im] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrc))
  refine R.le_trans (R.add_le_add (R.le_refl _) h1) (R.le_of_eqv ?_)
  exact RE.eqv [A.im, B.im] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (e2 := .var 0) fun v => by qrc

/-! ## The number of readings -/

theorem cnt_q (W1 M : Nat) : Q.Eqv (mq 4 * mq W1 * mq (4 * M) + 1) (mq (4 * W1 * (4 * M) + 1)) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **The number of readings is bounded by the winding integral**: `|L| ≤ 16·W₁·M + 1`, where `‖ξ′·kern(ξ)‖ ≤ W₁`
  on `r`, whenever the residue formula with the weight `1` holds to within `1`. -/
theorem count_le {r : Rct} {M : Nat} (hM : r.Bd M) {kg W1 : Nat}
    (hW1 : ∀ z, r.In z → R.Le (norm (wF Xi Xid (2 * kg + 2) z)) (R.ofQ (mq W1))) (L : List (Q × Q)) {ω : Nat → Nat}
    (hU : UCS r.In (fun z => ofR (R.ofQ 1) * wF Xi Xid (2 * kg + 2) z) ω)
    (h : R.Le (norm (rint (fun z => ofR (R.ofQ 1) * wF Xi Xid (2 * kg + 2) z) r hU hM +
      -(c2pi * fSum (fun _ => ofR (R.ofQ 1)) L))) (R.ofQ 1)) :
    Q.Le (mq L.length) (mq (4 * W1 * (4 * M) + 1)) := by
  have hI := rint_bound hU hM (e := mq W1) (ofInt_nonneg _)
    (fun z hz => R.le_of_eqv_of_le (norm_respects (one_mul_eqv _)) (hW1 z hz))
  have hI' : R.Le (norm (rint (fun z => ofR (R.ofQ 1) * wF Xi Xid (2 * kg + 2) z) r hU hM))
      (R.ofQ (mq 4 * mq W1 * mq (4 * M))) :=
    R.le_trans hI (R.ofQ_le (Q.mul_le_mul_left' (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) (perim_le hM)))
  have hre : R.Le (R.ofQ (-(mq L.length * -1))) (fSum (fun _ => ofR (R.ofQ 1)) L).re :=
    fSum_re_lb (F := fun _ => ofR (R.ofQ 1)) (a := -1) L (fun _ _ => R.ofQ_le (by decide))
  have hre' : R.Le (R.ofQ (mq L.length)) (fSum (fun _ => ofR (R.ofQ 1)) L).re :=
    R.le_trans (R.ofQ_le (Q.le_of_eqv (by unfold Q.Eqv mq ofInt; simp only [neg_num, neg_den, mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))) hre
  have hpi0 : R.Le (R.ofQ 0) (R.ofQ 2 * R.pi) :=
    R.mul_nonneg (R.ofQ_le (by decide)) (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi)
  have hpi1 : R.Le (R.ofQ 1) (R.ofQ 2 * R.pi) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 2) (.const (1 * invSucc 1)))
      fun _ => by simp only [RE.ev]; decide)) (R.mul_le_mul_left' (R.ofQ_le (by decide))
        (R.le_trans (R.ofQ_le (by decide)) R.two_le_pi))
  have hlo : R.Le (R.ofQ (mq L.length)) (c2pi * fSum (fun _ => ofR (R.ofQ 1)) L).im := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (im_c2pi_eqv _)))
    refine R.le_trans ?_ (R.mul_le_mul_left' hpi0 hre')
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq L.length)) (e2 := .mul (.const 1) (.const (mq L.length)))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring)) (R.mul_le_mul_nonneg hpi1 (R.ofQ_le (ofInt_nonneg _)))
  have hup : R.Le (c2pi * fSum (fun _ => ofR (R.ofQ 1)) L).im (R.ofQ (mq 4 * mq W1 * mq (4 * M)) + R.ofQ 1) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (abs_im_le _) (R.le_trans (norm_split_le _
      (rint (fun z => ofR (R.ofQ 1) * wF Xi Xid (2 * kg + 2) z) r hU hM)) (R.add_le_add hI'
        (R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) h))))
  exact R.ofQ_le_reflect (R.le_trans hlo (R.le_trans hup (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (cnt_q W1 M))))))

/-! ## Positivity on one rectangle -/

/-- The precision of the readings. -/
abbrev EWr (B M n d : Nat) : Nat := 8 * B * (4 * M) * (2 * n + 1 + 1) + 8 * 1 * (4 * M) * (2 * n + 1 + 1) + d

theorem EWr_ge (B M n d : Nat) : 8 * B * (4 * M) * (2 * n + 1 + 1) ≤ EWr B M n d + 1 ∧
    8 * 1 * (4 * M) * (2 * n + 1 + 1) ≤ EWr B M n d + 1 ∧ d ≤ EWr B M n d := by
  unfold EWr; refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The closeness index of `tfW_near`. -/
abbrev kkW (Lc n : Nat) : Nat := 8 * Lc * (2 * n + 1 + 1)

theorem kkW_q {len Lc : Nat} (n : Nat) (hl : Q.Le (mq len) (mq Lc)) :
    Q.Le (mq 8 * (mq len * invSucc (kkW Lc n))) (invSucc (2 * n + 1)) := by
  have h1 : Q.Le (mq 8 * (mq len * invSucc (kkW Lc n))) (mq 8 * (mq Lc * invSucc (kkW Lc n))) :=
    Q.mul_le_mul_left' (ofInt_nonneg _) (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv
      (Q.mul_le_mul_left' (invSucc_nonneg _) hl) (Q.mul_comm _ _)))
  refine Q.le_trans h1 (Q.le_of_eqv_of_le ?_ (qmi_le (a := 8 * Lc) (b := kkW Lc n) (c := 2 * n + 1) (Nat.le_succ _)))
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem inv_succ_lt (c : Nat) : Q.Lt (invSucc (c + 1)) (invSucc c) := by
  unfold Q.Lt invSucc; simp only; push_cast; omega

theorem neg_half_eqv (n : Nat) :
    R.Eqv (-(R.ofQ (invSucc n))) (R.ofQ (-invSucc (2 * n + 1)) + -R.ofQ (invSucc (2 * n + 1))) :=
  RE.eqv [] (e1 := .neg (.const (invSucc n))) (e2 := .add (.const (-invSucc (2 * n + 1))) (.neg (.const (invSucc (2 * n + 1)))))
    fun _ => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [neg_num, neg_den, add_num, add_den]; push_cast; iring

/-- **Under RH, `Im ∮ tfW ξ′/ξ ≥ −1/(n+1)` on every Weil rectangle, for every `n`.** -/
theorem rh_windW_small (hRH : RiemannHypothesis) {k Kg : Nat} (G : WSide k Kg) (n : Nat) :
    R.Le (-(R.ofQ (invSucc n))) (windW G).im := by
  have hM := rWk_bd G
  have hM1 : 1 ≤ k + 2 := Nat.le_add_left 1 (k + 1)
  have hlow := windW_low G
  have hW1 : ∀ z, (rWk G).In z → R.Le (norm (wF Xi Xid (2 * cWk G + 2) z))
      (R.ofQ (mq ((xiHolo hM).B' * (2 * (xiHolo hM).B * ((2 * cWk G + 2) * (2 * cWk G + 2)))))) :=
    fun z hz => wF_bd_r (xiHolo hM) _ hz
  obtain ⟨c, hc⟩ := rh_xi_off hRH (2 * (k + 2) + 1)
    (2 * ωT (2 * (k + 2) + 1) (kkW (4 * ((xiHolo hM).B' * (2 * (xiHolo hM).B * ((2 * cWk G + 2) * (2 * cWk G + 2)))) *
      (4 * (k + 2)) + 1) n) + 1)
  have hE := EWr_ge (tfWEnt.holo hM).B (k + 2) n
    (2 * ωT (2 * (k + 2) + 1) (kkW (4 * ((xiHolo hM).B' * (2 * (xiHolo hM).B * ((2 * cWk G + 2) * (2 * cWk G + 2)))) *
      (4 * (k + 2)) + 1) n) + 1)
  obtain ⟨L, hL1, hL2⟩ := box_xi hM hM1 hlow (EWr (tfWEnt.holo hM).B (k + 2) n
    (2 * ωT (2 * (k + 2) + 1) (kkW (4 * ((xiHolo hM).B' * (2 * (xiHolo hM).B * ((2 * cWk G + 2) * (2 * cWk G + 2)))) *
      (4 * (k + 2)) + 1) n) + 1)) (c + 1)
  obtain ⟨ω1, U1⟩ := ucs_FwF (holoOne (rWk G)) (fun z hz => hz) (xiHolo hM) (2 * cWk G + 2)
  obtain ⟨ω2, U2⟩ := ucs_FwF (tfWEnt.holo hM) (fun z hz => hz) (xiHolo hM) (2 * cWk G + 2)
  have hcnt := R.le_trans (hL2 (holoOne (rWk G)) (fun z hz => hz) U1)
    (R.le_trans (err_le hM (B := 1) hE.2.1) (R.ofQ_le (invSucc_le_one _)))
  have hlen := count_le hM hW1 L U1 hcnt
  have htf := R.le_trans (hL2 (tfWEnt.holo hM) (fun z hz => hz) U2) (err_le hM hE.1)
  have hre : ∀ q ∈ L, R.Le (R.ofQ (-invSucc (kkW (4 * ((xiHolo hM).B' * (2 * (xiHolo hM).B *
      ((2 * cWk G + 2) * (2 * cWk G + 2)))) * (4 * (k + 2)) + 1) n))) (tfW (ctr q.1 q.2)).re := fun q hq =>
    match hL1 q hq with
    | ⟨hin, z, hz, hzq⟩ => rh_read_pos hc (inv_succ_lt c) hE.2.2 (ball_rin hM hin) hz hzq
  have hsum := fSum_re_lb L hre
  have him := im_c2pi_lb (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) hsum
  have him2 := R.le_trans (R.ofQ_le (Q.neg_le_neg' (kkW_q n hlen))) him
  have hn1 : R.Le (norm (windW G + -(c2pi * fSum tfW L))) (R.ofQ (invSucc (2 * n + 1))) :=
    R.le_of_eqv_of_le (norm_respects (add_respects (windW_eqk G U2) (eqv_refl _))) htf
  exact R.le_trans (R.le_of_eqv (neg_half_eqv n)) (R.le_trans (R.add_le_add him2 (R.neg_le_neg hn1))
    (im_ge_sub _ _))

/-- **Under RH, `Im ∮_{∂R} tfW ξ′/ξ ≥ 0` on every Weil rectangle**, i.e. `Re (1/2πi)∮ tfW ξ′/ξ ≥ 0`. -/
theorem rh_windW_pos (hRH : RiemannHypothesis) {k Kg : Nat} (G : WSide k Kg) : R.Le (R.ofQ 0) (windW G).im :=
  R.le_of_le_add_small (c := 1) fun n => R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 0) (e2 := .add (.neg (.const (invSucc n))) (.const (ofInt ((1 : Nat) : Int) * invSucc n)))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))
    (R.add_le_add (rh_windW_small hRH G n) (R.le_refl _))

theorem im_2cI (W : Cx) : R.Eqv (cI * W + cI * W).im (W.re + W.re) :=
  RE.eqv [W.re, W.im] (e1 := .add (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))
      (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))) (e2 := .add (.var 0) (.var 0)) fun v => by qrc

theorem half_nonnegW {y x : R} (hx : R.Le (R.ofQ 0) x) (h : R.Le (R.ofQ 0) (y + y + x)) : R.Le (R.ofQ 0) (y + x) := by
  have h2 : R.Le (R.ofQ 0) ((y + x) + (y + x)) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
      simp only [RE.ev]; decide)) (R.add_le_add h hx)) (R.le_of_eqv (RE.eqv [y, x]
        (e1 := .add (.add (.add (.var 0) (.var 0)) (.var 1)) (.var 1))
        (e2 := .add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun v => by qrc))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .mul (.const (invSucc 1)) (.const 0)) fun _ => by
    simp only [RE.ev]; decide)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h2) (R.le_of_eqv ?_))
  exact RE.eqv [y + x] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by qrc

/-- Positivity of the arithmetic side from positivity of the contour integrals and the explicit formula. -/
theorem weil_nonneg_of {C : Nat}
    (hK : ∀ n, ∃ k Kg, ∃ G : WSide k Kg, R.Le (norm (windW G + -(cI * WArith + cI * WArith))) (R.ofQ (mq C * invSucc n)))
    (hpos : ∀ k Kg (G : WSide k Kg), R.Le (R.ofQ 0) (windW G).im) : R.Le (R.ofQ 0) WArith.re := by
  refine R.le_of_le_add_small (c := C) fun n => ?_
  obtain ⟨k, Kg, G, hG⟩ := hK n
  have hp := hpos k Kg G
  have hx0 : R.Le (R.ofQ 0) (R.ofQ (ofInt (C : Int) * invSucc n)) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have hg := im_ge_sub (cI * WArith + cI * WArith) (windW G)
  have hn : R.Le (norm (cI * WArith + cI * WArith + -windW G)) (R.ofQ (ofInt (C : Int) * invSucc n)) :=
    R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) hG
  have h1 : R.Le (R.ofQ 0) (WArith.re + WArith.re + R.ofQ (ofInt (C : Int) * invSucc n)) :=
    R.le_trans hp (R.le_trans (R.le_of_eqv (RE.eqv [(windW G).im, norm (cI * WArith + cI * WArith + -windW G)]
      (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qrc))
      (R.add_le_add (R.le_trans hg (R.le_of_eqv (im_2cI _))) hn))
  exact half_nonnegW hx0 h1

/-- **Weil positivity under RH**: if the Riemann Hypothesis holds, then `Re WArith ≥ 0`, where
  `WArith = wPole + wLogPi + wPsi − 2 Σ_{m ≤ 6} wPrimeT m` is the arithmetic side of Weil's explicit formula for the test
  function `g = f ∗ f̃` (`f` the hat function on `[−1, 1]`; `(1/2πi)∮ tfW ξ′/ξ → WArith/π` along good heights). -/
theorem rh_weil_nonneg (hRH : RiemannHypothesis) : R.Le (R.ofQ 0) WArith.re :=
  match weil_explicit with
  | ⟨K, hK⟩ => weil_nonneg_of (C := 8 + 16 * edgeF_dec.1 + 4 * (CW * KZw K))
      (fun n => ⟨kW n, KZw K, hK n (kW n) (Nat.le_refl _)⟩) (fun _ _ G => rh_windW_pos hRH G)

end Cx

end TDLean.Constructive
