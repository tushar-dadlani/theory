/-
  TDLean.Constructive.CxZetaFarDecay -- **the far part of a horizontal side with a decaying bound** (W686, practical
  Turing constants, part 35).

  `Cx.side_zfar_bd7` bounds `|log|ζ(σ + ih)||` on `σ ∈ [17/10, 2x₂]` by the flat `lg 49 + lg 128 = 14` (per unit of
  `t = σ/2`), so the far term of Turing's criterion grows like `14 x₂` (≈ 660 per copy at `x₂ = 48`). But `ζ → 1`:
  `|ζ(s) − 1| ≤ 2·2^{2−σ}` for `σ ≥ 2` (`Cx.zeta_near_exp`), and `|log|g|| ≤ C(ε)` whenever `|g − 1| ≤ ε < 1`
  (`Cx.logAbsU_near`, `C ≈ ε`). Splitting `t ∈ [17/20, x₂]` at `2, 3, 4, 8`:
  `14·23/20 + 3/2 + 1/6 + 4/30 + (x₂ − 8)/8000 = 179/10 + (x₂ − 8)/8000` (**`Cx.side_zfar_dec`**), each piece by the
  local bound `Cx.R.integral_abs_le_on` (pointwise bound only at the rational points of the piece).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringAt
import TDLean.Constructive.CxArgSmall
import TDLean.Constructive.CxNTLog
import TDLean.Constructive.CxThetaDeriv
import TDLean.Constructive.CxFELeftBd
import TDLean.Constructive.CxFELeftT
import TDLean.Constructive.CxKnDesc
import TDLean.Constructive.CxLog1pSharp
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## A local bound for the integral -/

theorem total_eqvC (N : Nat) (C : Q) (a b : Q) :
    Q.Eqv (ofInt ((N + 1 : Nat) : Int) * (C * Q.abs (R.step a b N))) (C * Q.abs (b - a)) := by
  have e : Q.Eqv (Q.abs (R.step a b N)) (Q.abs (b - a) * invSucc N) :=
    Q.eqv_trans (abs_mul _ _) (Q.mul_respects (Q.eqv_refl _) (abs_invSucc N))
  refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _) e)) ?_
  generalize Q.abs (b - a) = A
  unfold Q.Eqv; simp only [mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]; push_cast; iring

/-- **`|∫ₚ^q f| ≤ C (q − p)`** when `|f| ≤ C` at the rational points of `[p, q]` only. -/
theorem R.integral_abs_le_on {f : R → R} {M : Nat} {ω : Nat → Nat} {C : Q} (hC : Q.Le 0 C) (hf : R.UCOn f M ω)
    {p q : Q} (hpq : Q.Le p q) (hB : ∀ r : Q, Q.Le p r → Q.Le r q → R.Le (R.abs (f (R.ofQ r))) (R.ofQ C))
    (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) :
    R.Le (R.abs (R.integral hf hp hq)) (R.ofQ (C * Q.abs (q - p))) :=
  R.le_of_le_add_all fun i => by
    have sp := R.integral_spec hf hp hq (ceilQ (Q.abs (q - p)) * (i + 1))
      (ceilQ (Q.abs (q - p)) * (ω (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1))
      (mesh_le p q (Nat.le_succ _))
    generalize ceilQ (Q.abs (q - p)) * (ω (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1) = N
      at sp
    have hRS : R.Le (R.abs (R.RS f p q N)) (R.ofQ (C * Q.abs (q - p))) := by
      refine R.le_trans (R.abs_sumR_le _ N) (R.le_trans (R.sumR_le
        (c := fun _ => R.ofQ (C * Q.abs (R.step p q N))) fun i hi => ?_)
        (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N) (R.ofQ_eqv (total_eqvC N C p q)))))
      refine R.le_trans (R.abs_mul_le_of hC
        (hB _ (R.pt_mem hpq hi).1 (R.pt_mem hpq hi).2)) (R.le_of_eqv ?_)
      exact RE.eqv [] (e1 := .mul (.const C) (.abs (.const (R.step p q N))))
        (e2 := .const (C * Q.abs (R.step p q N))) fun _ => Q.eqv_refl _
    generalize R.integral hf hp hq = I at sp ⊢
    generalize R.RS f p q N = S at sp hRS
    have e : R.Eqv I ((I + -S) + S) :=
      RE.eqv [I, S] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
        fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul]; iring
    refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add sp hRS) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le ?_))))
    have hc : Q.Le (Q.abs (q - p)) (ofInt ((ceilQ (Q.abs (q - p)) : Nat) : Int)) := Q.le_ceil _
    have t : Q.Le (invSucc (ceilQ (Q.abs (q - p)) * (i + 1)) * Q.abs (q - p)) (invSucc i) :=
      Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg _) hc) (Q.le_trans (Q.le_of_eqv
        (Q.mul_comm _ _)) (ofInt_mul_invSucc_le (Nat.le_succ _)))
    exact Q.le_of_le_of_eqv (Q.add_le_add t (Q.le_refl _)) (Q.add_comm _ _)

/-! ## `log |g|` near `1` -/

theorem norm_one_R : R.Eqv (norm (ofR (R.ofQ 1))) (R.ofQ 1) :=
  RE.eqv [] (e1 := .add (.abs (.const 1)) (.abs (.const 0))) (e2 := .const 1) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv; decide

/-- **`|log |g|| ≤ C`** where `|g − 1| ≤ ε < 1`, as soon as `½((1+ε)² − 1) ≤ C` and `1 − (1−ε)² ≤ 2C(1−ε)²` (and the
  clamp `1/(c₂+1)` sits below `(1−ε)²`). -/
theorem logAbsU_near {g : R → Cx} {c : Nat} {ε C : Q} {x : R}
    (hg : R.Le (norm (g x + -ofR (R.ofQ 1))) (R.ofQ ε)) (hε1 : Q.Le ε 1)
    (hc : Q.Le (invSucc (c2i c)) ((1 + -ε) * (1 + -ε)))
    (hCu : Q.Le (qhalf * Q.abs ((1 + ε) * (1 + ε) + -1)) C)
    (hCl : Q.Le (1 + -((1 + -ε) * (1 + -ε))) ((1 + -ε) * (1 + -ε) * (C + C))) :
    R.Le (R.abs (logAbsU g c x)) (R.ofQ C) := by
  have hε0 : Q.Le 0 ε := R.ofQ_le_reflect (R.le_trans (norm_nonneg _) hg)
  have h1e : Q.Le 0 (1 + -ε) := Q.sub_nonneg' hε1
  -- the real part
  have hre : R.Le (R.ofQ (1 + -ε)) (g x).re := by
    have ha : R.Le (R.abs (g x + -ofR (R.ofQ 1)).re) (R.ofQ ε) := R.le_trans (abs_re_le _) hg
    have hl0 : R.Le (-R.ofQ ε) (g x + -ofR (R.ofQ 1)).re := R.le_trans (R.neg_le_neg ha) (R.neg_abs_le_self' _)
    have hl : R.Le (-R.ofQ ε) ((g x).re + -R.ofQ 1) := hl0
    refine R.le_trans (R.le_of_eqv (ofQ_sub 1 ε)) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ 1)) hl) (R.le_of_eqv ?_))
    exact RE.eqv [(g x).re] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0) fun v => by qringc
  have hre0 : R.Le (R.ofQ 0) (g x).re := R.le_trans (R.ofQ_le h1e) hre
  have h1pe : Q.Le 0 (1 + ε) := add_nonneg (by unfold Q.Le; decide) hε0
  have hY1 : R.Le (R.ofQ ((1 + -ε) * (1 + -ε))) (normSq (g x)) :=
    R.le_trans (R.le_of_eqv (Cx.ofQ_mul2 _ _)) (R.le_trans (rmul_le2 hre hre hre0 (R.ofQ_le h1e)) (normSq_ge_re _))
  have hn : R.Le (norm (g x)) (R.ofQ (1 + ε)) := by
    have e : Eqv (g x) (ofR (R.ofQ 1) + (g x + -ofR (R.ofQ 1))) :=
      CE.eqv [g x, ofR (R.ofQ 1)] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
        (fun v => by cering) (fun v => by cering)
    exact R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_of_eqv norm_one_R) hg) (R.le_of_eqv R.ofQ_add)))
  have hY2 : R.Le (normSq (g x)) (R.ofQ ((1 + ε) * (1 + ε))) :=
    R.le_trans (normSq_le_norm_sq _) (R.le_trans (rmul_le2 hn hn (R.ofQ_le h1pe) (norm_nonneg _))
      (R.le_of_eqv (R.eqv_symm (Cx.ofQ_mul2 _ _))))
  have hK : R.Le (R.ofQ (invSucc (c2i c))) (normSq (g x)) := R.le_trans (R.ofQ_le hc) hY1
  have pbY := R.posBound_of_ge _ hK
  have pbLo := R.posBound_of_ge (c2i c) (R.ofQ_le hc)
  have pbHi := R.posBound_of_ge (c2i c) (R.le_trans (R.ofQ_le hc) (R.le_trans hY1 hY2))
  have e : R.Eqv (R.logC (c2i c) (normSq (g x))) (R.log (normSq (g x)) pbY) := R.log_respects _ _ (R.clamp_eqv hK)
  -- above
  have hU : R.Le (R.log (normSq (g x)) pbY) (R.ofQ (Q.abs ((1 + ε) * (1 + ε) + -1))) :=
    R.le_trans (R.log_mono pbHi pbY hY2) (R.le_trans (R.log_le_abs_sub pbHi)
      (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_symm (ofQ_sub _ _))) (R.abs_ofQ_eqv _))))
  -- below
  have pb1 : R.PosBound (R.ofQ 1) := R.posBound_of_ge 0 (R.ofQ_le (by unfold Q.Le invSucc; decide))
  have h1e1 : R.Le (R.ofQ (1 + -ε)) (R.ofQ 1) :=
    R.ofQ_le (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl 1) (Q.neg_le_neg' hε0)) (by unfold Q.Eqv; decide))
  have hlo1 : R.Le (R.ofQ ((1 + -ε) * (1 + -ε))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (Cx.ofQ_mul2 _ _)) (R.le_trans (rmul_le2 h1e1 h1e1 (R.ofQ_le (by unfold Q.Le; decide)) (R.ofQ_le h1e))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; decide)))
  have gap := (log_gap pb1 pbLo hlo1 (R.ofQ_le (Q.mul_nonneg h1e h1e))).2
  have hg2 : R.Le (R.ofQ ((1 + -ε) * (1 + -ε)) * (R.log (R.ofQ 1) pb1 + -R.log _ pbLo))
      (R.ofQ ((1 + -ε) * (1 + -ε)) * R.ofQ (C + C)) :=
    R.le_trans gap (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_sub _ _))) (R.le_trans (R.ofQ_le hCl)
      (R.le_of_eqv (Cx.ofQ_mul2 _ _))))
  have hL := R.le_of_mul_le_mul_pos pbLo hg2
  have hL2 : R.Le (-R.log (normSq (g x)) pbY) (R.ofQ (C + C)) := by
    refine R.le_trans (R.neg_le_neg (R.log_mono pbY pbLo hY1)) (R.le_trans ?_ hL)
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_of_eqv (R.eqv_symm (R.log_one pb1))) (R.le_refl _))
    exact RE.eqv [R.log _ pbLo] (e1 := .neg (.var 0)) (e2 := .add (.const 0) (.neg (.var 0))) fun v => by qringc
  have hq : Q.Le 0 qhalf := by unfold qhalf Q.Le; decide
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.mul_le_mul_ofQ hq (R.le_trans (R.le_of_eqv e) hU)) (R.le_trans (R.le_of_eqv
      (R.eqv_symm (Cx.ofQ_mul2 _ _))) (R.ofQ_le hCu))
  · refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_ofQ hq hL2) (R.le_of_eqv ?_))
    · exact R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) e))
        (RE.eqv [R.log _ pbY] (e1 := .neg (.mul (.const qhalf) (.var 0))) (e2 := .mul (.const qhalf) (.neg (.var 0)))
          fun v => by qringc)
    · exact RE.eqv [] (e1 := .mul (.const qhalf) (.const (C + C))) (e2 := .const C) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

/-! ## `ζ` near `1` on the far segment -/

/-- `2·2^{−(σ−2)} ≤ 2/2^k` for `σ ≥ k + 2`. -/
theorem zNc_le {σ : R} {k : Nat} (h : R.Le (R.ofQ (mq (k + 2))) σ) :
    R.Le (zNc σ) (R.ofQ (mq 2 * invSucc (2 ^ k - 1))) := by
  have hk : R.Le (R.ofQ (mq k)) (σ + -R.ofQ (mq 2)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq k)) (e2 := .add (.const (mq (k + 2))) (.neg (.const (mq 2))))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
      (R.add_le_add h (R.le_refl _))
  have hr : R.Le (R.rpowNeg (σ + -R.ofQ (mq 2)) 1) (R.rpowNeg (R.ofQ (mq k)) 1) :=
    R.exp_mono (R.neg_le_neg (R.mul_le_mul_nonneg hk (R.lnat_nonneg 1)))
  exact R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans hr (rpowNeg_two_pow k)))
    (R.le_of_eqv (R.eqv_symm (Cx.ofQ_mul2 _ _)))

section FarDec
variable {h b : Q} {H Bb : Nat} (hb : Q.Le s17 b) (hbB : Q.Le (Q.abs b) (mq Bb)) (hhH : Q.Le (Q.abs h) (mq H))

include hb hbB hhH in
/-- **`|ζ − 1| ≤ 2/2^k` on the far segment where `σ ≥ k + 2`** (`Cx.zeta_near_exp`). -/
theorem zfar_near {k : Nat} (x : R) (hk : R.Le (R.ofQ (mq (k + 2))) (zfp h b x).re) :
    R.Le (norm (zfar h b H Bb hb hbB hhH x + -ofR (R.ofQ 1))) (R.ofQ (mq 2 * invSucc (2 ^ k - 1))) := by
  have h2 : R.Le (R.ofQ (mq 2)) (zfp h b x).re :=
    R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show ((1 : Nat) : Int) = 1 from rfl]; push_cast; omega)) hk
  exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (zeta_eqv_zetaC (zfp_ZH1 x) _ _ _)) (eqv_refl _)))
    (R.le_trans (zeta_near_exp (zfp_ZH1 x) h2) (zNc_le hk))

end FarDec

/-- **One piece**: at a rational `r ∈ [17/20, x₂]` with `2r ≥ k + 2`, `|log|ζ(2r + ih)|| ≤ C` for any `C` that
  `Cx.logAbsU_near` accepts at `ε = 2/2^k`. -/
theorem far_piece {hS x2 : Q} {H Bb : Nat} (hb : Q.Le s17 (qr 2 0 * x2)) (hbB : Q.Le (Q.abs (qr 2 0 * x2)) (mq Bb))
    (hhH : Q.Le (Q.abs hS) (mq H)) {k : Nat} {C : Q} (hε1 : Q.Le (mq 2 * invSucc (2 ^ k - 1)) 1)
    (hc : Q.Le (invSucc (c2i 7)) ((1 + -(mq 2 * invSucc (2 ^ k - 1))) * (1 + -(mq 2 * invSucc (2 ^ k - 1)))))
    (hCu : Q.Le (qhalf * Q.abs ((1 + mq 2 * invSucc (2 ^ k - 1)) * (1 + mq 2 * invSucc (2 ^ k - 1)) + -1)) C)
    (hCl : Q.Le (1 + -((1 + -(mq 2 * invSucc (2 ^ k - 1))) * (1 + -(mq 2 * invSucc (2 ^ k - 1)))))
      ((1 + -(mq 2 * invSucc (2 ^ k - 1))) * (1 + -(mq 2 * invSucc (2 ^ k - 1))) * (C + C)))
    (r : Q) (hr1 : Q.Le (qr 17 19) r) (hr2 : Q.Le r x2) (hk : Q.Le (mq (k + 2)) (qr 2 0 * r)) :
    R.Le (R.abs (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * R.ofQ r))) (R.ofQ C) := by
  have h0 : Q.Le 0 (qr 2 0) := qr_nonneg 2 0
  have e2 : R.Eqv (R.ofQ (qr 2 0) * R.ofQ r) (R.ofQ (qr 2 0 * r)) := R.eqv_symm (Cx.ofQ_mul2 _ _)
  have hlo : Q.Le s17 (qr 2 0 * r) :=
    Q.le_of_eqv_of_le s17_eqv (Q.mul_le_mul_left' h0 hr1)
  have hhi : Q.Le (qr 2 0 * r) (qr 2 0 * x2) := Q.mul_le_mul_left' h0 hr2
  have hre : R.Eqv (zfp hS (qr 2 0 * x2) (R.ofQ (qr 2 0) * R.ofQ r)).re (R.ofQ (qr 2 0 * r)) :=
    R.eqv_trans (R.clampQ_eqv (R.le_of_le_of_eqv (R.ofQ_le hlo) (R.eqv_symm e2))
      (R.le_of_eqv_of_le e2 (R.ofQ_le hhi))) e2
  exact logAbsU_near (zfar_near hb hbB hhH _ (R.le_of_le_of_eqv (R.ofQ_le hk) (R.eqv_symm hre))) hε1 hc hCu hCl

/-! ## The far integral -/

theorem abs_mq_leX {j M : Nat} {x : Q} (hj : Q.Le (mq j) x) (h : Q.Le (Q.abs x) (mq M)) : Q.Le (Q.abs (mq j)) (mq M) :=
  Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv Q.abs mq ofInt; simp)) (Q.le_trans hj (Q.le_trans (le_abs_self x) h))

theorem two_mul_le {j : Nat} {r : Q} (h : Q.Le (mq j) r) : Q.Le (mq (2 * j)) (qr 2 0 * r) :=
  Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv qr mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring))
    (Q.mul_le_mul_left' (qr_nonneg 2 0) h)

theorem mq_lt_mq {i j : Nat} (h : i < j) : Q.Lt (mq i) (mq j) := by
  unfold Q.Lt mq ofInt; simp only [show ((1 : Nat) : Int) = 1 from rfl]; push_cast; omega

/-- **`|∫_{17/20}^{x₂} log|ζ(2t + ih)| dt| ≤ 179/10 + (x₂ − 8)/8000`** for `x₂ > 8`, at every height: the flat bound
  `14` on `σ ∈ [17/10, 4]`, then `|ζ − 1| ≤ 2^{3−σ}` on `[4, 6]`, `[6, 8]`, `[8, 16]`, `[16, 2x₂]` (`ε = ½, ⅛, 1/32,
  1/8192`; `C = 3/2, 1/6, 1/30, 1/8000`). Was `7 (2x₂ − 17/10)` (`Cx.side_zfar_bd7`), ≈ 660 at `x₂ = 48`. -/
theorem side_zfar_dec {hS x2 : Q} {H Bb : Nat} (hb : Q.Le s17 (qr 2 0 * x2)) (hbB : Q.Le (Q.abs (qr 2 0 * x2)) (mq Bb))
    (hhH : Q.Le (Q.abs hS) (mq H)) {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh)
    (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs x2) (mq M)) (h8 : Q.Lt (mq 8) x2)
    (hagree : ∀ q, Q.Le (qr 17 19) q → Q.Le q x2 →
      R.Eqv (h (R.ofQ q)) (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * R.ofQ q))) :
    R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ (qr 179 9 + invSucc 7999 * Q.abs (x2 - mq 8))) := by
  have hlow := zfar_low7 hb hbB hhH
  have hup := zfar_up hb hbB hhH
  have hU := fun N => logAbsU_ucOn hlow hup (zfar_uc hb hbB hhH) N
  have hfe : ∀ x y, R.Eqv x y → R.Eqv (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 x)
      (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 y) := fun x y e =>
    R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects (zetaC_resp (zfp_cdom hb hbB hhH x)
      (zfp_cdom hb hbB hhH y) ⟨R.clampQ_respects _ _ e, R.eqv_refl _⟩)))
  have hfe2 : ∀ x y, R.Eqv x y → R.Eqv (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * x))
      (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * y)) := fun x y e =>
    hfe _ _ (R.mul_respects (R.eqv_refl _) e)
  have hg := R.ucOn_double (hU (2 * M))
  have h8' : Q.Le (mq 8) x2 := Q.le_of_lt h8
  have hx : Q.Le (qr 17 19) x2 := Q.le_trans (by unfold Q.Le qr mq ofInt invSucc; decide) h8'
  have hc : R.Eqv (R.integral hh h1 h2) (R.integral hg h1 h2) :=
    R.integral_unique (R.integral_spec hh h1 h2)
      (R.IsIntegralOn_congr_on (f := fun x => logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7
        (R.ofQ (qr 2 0) * x)) (g := h) hx (fun q hq1 hq2 => R.eqv_symm (hagree q hq1 hq2)) (R.integral_spec hg h1 h2))
  have hm : ∀ j, j ≤ 8 → Q.Le (mq j) x2 := fun j hj => Q.le_trans (mq_le_of hj) h8'
  have hM2 := abs_mq_leX (hm 2 (by decide)) h2
  have hM3 := abs_mq_leX (hm 3 (by decide)) h2
  have hM4 := abs_mq_leX (hm 4 (by decide)) h2
  have hM8 := abs_mq_leX (hm 8 (by decide)) h2
  have s1 := R.integral_add hg hfe2 h1 hM2 h2 (by unfold Q.Lt qr mq ofInt invSucc; decide)
    (Q.lt_of_lt_of_le (mq_lt_mq (by decide : 2 < 8)) h8')
  have s2 := R.integral_add hg hfe2 hM2 hM3 h2 (mq_lt_mq (by decide)) (Q.lt_of_lt_of_le (mq_lt_mq (by decide : 3 < 8)) h8')
  have s3 := R.integral_add hg hfe2 hM3 hM4 h2 (mq_lt_mq (by decide)) (Q.lt_of_lt_of_le (mq_lt_mq (by decide : 4 < 8)) h8')
  have s4 := R.integral_add hg hfe2 hM4 hM8 h2 (mq_lt_mq (by decide)) h8
  have q17 : Q.Le (qr 17 19) (mq 2) := by unfold Q.Le qr mq ofInt invSucc; decide
  -- the pieces
  have b0 := R.integral_abs_le_on (C := mq (lg2N (7 * 7) + lg2N (c2i 7 + 1))) (ofInt_nonneg _) hg q17
    (fun r _ _ => logAbsU_bd hlow hup _) h1 hM2
  have b1 := R.integral_abs_le_on (C := qr 3 1) (qr_nonneg 3 1) hg (Q.le_of_lt (mq_lt_mq (by decide : 2 < 3)))
    (fun r hr1 hr2 => far_piece hb hbB hhH (k := 2) (by unfold Q.Le; decide) (by unfold Q.Le; decide)
      (by unfold Q.Le; decide) (by unfold Q.Le; decide) r (Q.le_trans q17 hr1) (Q.le_trans hr2 (hm 3 (by decide)))
      (two_mul_le hr1)) hM2 hM3
  have b2 := R.integral_abs_le_on (C := invSucc 5) (invSucc_nonneg 5) hg (Q.le_of_lt (mq_lt_mq (by decide : 3 < 4)))
    (fun r hr1 hr2 => far_piece hb hbB hhH (k := 4) (by unfold Q.Le; decide) (by unfold Q.Le; decide)
      (by unfold Q.Le; decide) (by unfold Q.Le; decide) r (Q.le_trans (Q.le_trans q17 (mq_le_of (by decide))) hr1)
      (Q.le_trans hr2 (hm 4 (by decide))) (two_mul_le hr1)) hM3 hM4
  have b3 := R.integral_abs_le_on (C := invSucc 29) (invSucc_nonneg 29) hg (Q.le_of_lt (mq_lt_mq (by decide : 4 < 8)))
    (fun r hr1 hr2 => far_piece hb hbB hhH (k := 6) (by unfold Q.Le; decide) (by unfold Q.Le; decide)
      (by unfold Q.Le; decide) (by unfold Q.Le; decide) r (Q.le_trans (Q.le_trans q17 (mq_le_of (by decide))) hr1)
      (Q.le_trans hr2 (hm 8 (by decide))) (two_mul_le hr1)) hM4 hM8
  have b4 := R.integral_abs_le_on (C := invSucc 7999) (invSucc_nonneg 7999) hg h8'
    (fun r hr1 hr2 => far_piece hb hbB hhH (k := 14) (by unfold Q.Le; decide) (by unfold Q.Le; decide)
      (by unfold Q.Le; decide) (by unfold Q.Le; decide) r (Q.le_trans (Q.le_trans q17 (mq_le_of (by decide))) hr1)
      hr2 (two_mul_le hr1)) hM8 h2
  generalize R.integral hg h1 h2 = I at hc s1
  generalize R.integral hg h1 hM2 = I0 at s1 b0
  generalize R.integral hg hM2 h2 = J1 at s1 s2
  generalize R.integral hg hM2 hM3 = I1 at s2 b1
  generalize R.integral hg hM3 h2 = J2 at s2 s3
  generalize R.integral hg hM3 hM4 = I2 at s3 b2
  generalize R.integral hg hM4 h2 = J3 at s3 s4
  generalize R.integral hg hM4 hM8 = I3 at s4 b3
  generalize R.integral hg hM8 h2 = I4 at s4 b4
  generalize R.integral hh h1 h2 = Ih at hc ⊢
  have eI : R.Eqv Ih (I0 + (I1 + (I2 + (I3 + I4)))) :=
    R.eqv_trans hc (R.eqv_trans s1 (R.add_respects (R.eqv_refl _) (R.eqv_trans s2 (R.add_respects (R.eqv_refl _)
      (R.eqv_trans s3 (R.add_respects (R.eqv_refl _) s4))))))
  refine R.le_trans (R.le_of_eqv (R.abs_respects eI)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add b0
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add b1 (R.le_trans (R.abs_add_le _ _) (R.add_le_add b2
      (R.le_trans (R.abs_add_le _ _) (R.add_le_add b3 b4))))))) ?_))
  have hK : Q.Eqv (mq (lg2N (7 * 7) + lg2N (c2i 7 + 1)) * Q.abs (mq 2 - qr 17 19) + (qr 3 1 * Q.abs (mq 3 - mq 2) +
      (invSucc 5 * Q.abs (mq 4 - mq 3) + invSucc 29 * Q.abs (mq 8 - mq 4)))) (qr 179 9) := by unfold Q.Eqv; decide
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (lg2N (7 * 7) + lg2N (c2i 7 + 1)) * Q.abs (mq 2 - qr 17 19)))
      (.add (.const (qr 3 1 * Q.abs (mq 3 - mq 2))) (.add (.const (invSucc 5 * Q.abs (mq 4 - mq 3)))
        (.add (.const (invSucc 29 * Q.abs (mq 8 - mq 4))) (.const (invSucc 7999 * Q.abs (x2 - mq 8)))))))
    (e2 := .add (.const (mq (lg2N (7 * 7) + lg2N (c2i 7 + 1)) * Q.abs (mq 2 - qr 17 19) + (qr 3 1 * Q.abs (mq 3 - mq 2) +
      (invSucc 5 * Q.abs (mq 4 - mq 3) + invSucc 29 * Q.abs (mq 8 - mq 4)))))
      (.const (invSucc 7999 * Q.abs (x2 - mq 8)))) fun _ => by
      simp only [RE.ev]; generalize invSucc 7999 * Q.abs (x2 - mq 8) = Z
      generalize mq (lg2N (7 * 7) + lg2N (c2i 7 + 1)) * Q.abs (mq 2 - qr 17 19) = A
      generalize qr 3 1 * Q.abs (mq 3 - mq 2) = B
      generalize invSucc 5 * Q.abs (mq 4 - mq 3) = C
      generalize invSucc 29 * Q.abs (mq 8 - mq 4) = D
      unfold Q.Eqv; simp only [add_num, add_den]; push_cast; iring)) (R.ofQ_le (Q.le_of_eqv (Q.add_respects hK (Q.eqv_refl _))))

end Cx

end TDLean.Constructive
