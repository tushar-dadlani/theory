/-
  TDLean.PureReal.CZetaFarDecay308 -- **H237: local bounds for `log |ζ|` on the far segment, with no axioms at all**
  (the parts of `TDLean.Constructive.CxZetaFarDecay` the height-308 chain uses): `|∫ₚ^q f| ≤ C (q − p)` from a bound at
  the rational points of `[p, q]` only (`R.integral_abs_le_on`); `|log |g|| ≤ C` where `|g − 1| ≤ ε < 1`
  (`C.logAbsU_near`); `|ζ − 1| ≤ 2/2^k` on the far segment where `σ ≥ k + 2` (`C.zfar_near`), and one piece of the
  far integral (`C.far_piece`).

  Guards: `TDLean/Audit/PureRealWave277.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CSideZLog308
import TDLean.PureReal.CZetaRight308
import TDLean.PureReal.CArgSmall308
import TDLean.PureReal.CMisc308
import TDLean.PureReal.CLog1p

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem R.le_of_mul_le_mul_pos {E P Q : R} (hE : R.PosBound E) (h : R.Le (E * P) (E * Q)) : R.Le P Q := by
  have hi := C.R.inv_nonneg hE
  have h1 := R.mul_le_mul_left' hi h
  have e : ∀ X : R, R.Eqv (R.inv E hE * (E * X)) X := fun X =>
    R.eqv_trans (RE.eqv [R.inv E hE, E, X] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun v => by pring)
      (R.eqv_trans (R.mul_respects (R.mul_inv E hE) (R.eqv_refl _))
      (RE.eqv [X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by pring))
  exact R.le_of_eqv_of_le (R.eqv_symm (e P)) (R.le_of_le_of_eqv h1 (e Q))

theorem R.log_one' (pb1 : R.PosBound (R.ofQ 1)) : R.Eqv (R.log (R.ofQ 1) pb1) (R.ofQ 0) :=
  R.eqv_of_exp_eqv (R.eqv_trans (R.exp_log _ _) (R.eqv_symm R.exp_zero))

theorem total_eqvC (N : Nat) (C : Q) (a b : Q) :
    Q.Eqv (qn (N + 1) * (C * Q.abs (R.step a b N))) (C * Q.abs (b - a)) := by
  refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _) (abs_step a b N))) ?_
  generalize Q.abs (b - a) = A
  pring

/-- **`|∫ₚ^q f| ≤ C (q − p)`** when `|f| ≤ C` at the rational points of `[p, q]` only. -/
theorem R.integral_abs_le_on {f : R → R} {M : Nat} {ω : Nat → Nat} {C : Q} (hC : Q.Le 0 C)
    (hf : R.UCOn f M ω) {p q : Q} (hpq : Q.Le p q)
    (hB : ∀ r : Q, Q.Le p r → Q.Le r q → R.Le (R.abs (f (R.ofQ r))) (R.ofQ C))
    (hp : Q.Le (Q.abs p) (qn M)) (hq : Q.Le (Q.abs q) (qn M)) :
    R.Le (R.abs (R.integral hf hp hq)) (R.ofQ (C * Q.abs (q - p))) := by
  refine R.le_of_le_add_small (c := 1) fun i => ?_
  have sp := R.integral_spec hf hp hq (Q.ceilQ (Q.abs (q - p)) * (i + 1))
    (Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1)) (mesh_le p q (Nat.le_succ _))
  generalize Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1) = N at sp
  have hRS : R.Le (R.abs (R.RS f p q N)) (R.ofQ (C * Q.abs (q - p))) := by
    refine R.le_trans (R.abs_sumR_le _ N) (R.le_trans (R.sumR_le (c := fun _ => R.ofQ (C * Q.abs (R.step p q N)))
      fun j hj => ?_) (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N) (R.ofQ_eqv (total_eqvC N C p q)))))
    refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_right_r
      (hB _ (R.pt_mem hpq hj).1 (R.pt_mem hpq hj).2) (R.abs_nonneg _)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const C) (.abs (.const (R.step p q N)))) (e2 := .const (C * Q.abs (R.step p q N)))
      fun _ => Q.eqv_refl' _
  generalize R.integral hf hp hq = I at sp ⊢
  generalize R.RS f p q N = S at sp hRS
  have e : R.Eqv I ((I + -S) + S) := RE.eqv [I, S] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    fun v => by
    show Q.Eqv (v 0) (v 0 + -v 1 + v 1)
    generalize v 0 = a; generalize v 1 = b; pring
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add sp hRS)
    (R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm R.ofQ_add))))))
  have hc : Q.Le (Q.abs (q - p)) (qn (Q.ceilQ (Q.abs (q - p)))) := Q.le_ceil _
  have t : Q.Le (invSucc (Q.ceilQ (Q.abs (q - p)) * (i + 1)) * Q.abs (q - p)) (qn 1 * invSucc i) :=
    Q.le_trans (Q.mul_le_mul_left' (Q.invSucc_nonneg _) hc) (Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _))
      (Q.le_trans (Q.ofNat_mul_invSucc_le (Nat.le_succ _)) (Q.le_of_eqv (show Q.Eqv (invSucc i) (qn 1 * invSucc i) by
        generalize invSucc i = x; pring))))
  exact Q.le_of_le_of_eqv (Q.add_le_add t (Q.le_refl _)) (Q.add_comm _ _)

namespace C

/-! ## `log |g|` near `1` -/

theorem n1_one_R : R.Eqv (n1 (ofR (R.ofQ 1))) (R.ofQ 1) :=
  R.eqv_trans (R.add_respects (R.abs_ofQ_eqv 1) (R.abs_ofQ_eqv 0)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide)))

theorem normSq_ge_re (u : C) : R.Le (u.re * u.re) (normSq u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [u.re * u.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by pring))
    (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))

theorem fd_q1 (ε : Q) : Q.Eqv (1 + (ε + -1)) ε := by pring

/-- **`|log |g|| ≤ C`** where `|g − 1| ≤ ε < 1`, as soon as `½((1+ε)² − 1) ≤ C` and `1 − (1−ε)² ≤ 2C(1−ε)²` (and the
  clamp `1/(c₂+1)` sits below `(1−ε)²`). -/
theorem logAbsU_near {g : R → C} {c : Nat} {ε C : Q} {x : R}
    (hg : R.Le (n1 (g x + -ofR (R.ofQ 1))) (R.ofQ ε)) (hε1 : Q.Le ε 1)
    (hc : Q.Le (invSucc (c2i c)) ((1 + -ε) * (1 + -ε)))
    (hCu : Q.Le (invSucc 1 * Q.abs ((1 + ε) * (1 + ε) + -1)) C)
    (hCl : Q.Le (1 + -((1 + -ε) * (1 + -ε))) ((1 + -ε) * (1 + -ε) * (C + C))) :
    R.Le (R.abs (logAbsU g c x)) (R.ofQ C) := by
  have hε0 : Q.Le 0 ε := R.le_of_ofQ_le (R.le_trans (n1_nonneg _) hg)
  have h1e : Q.Le 0 (1 + -ε) := Q.sub_nonneg' hε1
  have hre : R.Le (R.ofQ (1 + -ε)) (g x).re := by
    have ha : R.Le (R.abs (g x + -ofR (R.ofQ 1)).re) (R.ofQ ε) := R.le_trans (abs_re_le _) hg
    have hl : R.Le (-R.ofQ ε) ((g x).re + -R.ofQ 1) := R.le_trans (R.neg_le_neg ha) (R.neg_abs_le_self' _)
    refine R.le_trans (R.le_of_eqv (ofQ_sub 1 ε)) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ 1)) hl) (R.le_of_eqv ?_))
    exact RE.eqv [(g x).re] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0) fun v => by pring
  have h1pe : Q.Le 0 (1 + ε) := Q.add_nonneg (by decide) hε0
  have hY1 : R.Le (R.ofQ ((1 + -ε) * (1 + -ε))) (normSq (g x)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (R.le_trans (R.mul_le_mul_both (R.ofQ_le h1e) hre
      (R.ofQ_le h1e) hre) (normSq_ge_re _))
  have hn : R.Le (n1 (g x)) (R.ofQ (1 + ε)) := by
    have e : Eqv (g x) (ofR (R.ofQ 1) + (g x + -ofR (R.ofQ 1))) :=
      CE.eqvQ [g x, ofR (R.ofQ 1)] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
        (by decide +kernel) (by decide +kernel)
    exact R.le_trans (R.le_of_eqv (n1_respects e)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_of_eqv n1_one_R) hg) (R.le_of_eqv R.ofQ_add)))
  have hY2 : R.Le (normSq (g x)) (R.ofQ ((1 + ε) * (1 + ε))) :=
    R.le_trans (normSq_le_of_n1 hn) (R.le_of_eqv (R.ofQ_mulE _ _))
  have hK : R.Le (R.ofQ (invSucc (c2i c))) (normSq (g x)) := R.le_trans (R.ofQ_le hc) hY1
  have pbY := R.posBound_of_ge _ hK
  have pbLo := R.posBound_of_ge (c2i c) (R.ofQ_le hc)
  have pbHi := R.posBound_of_ge (c2i c) (R.le_trans (R.ofQ_le hc) (R.le_trans hY1 hY2))
  have e : R.Eqv (R.logC (c2i c) (normSq (g x))) (R.log (normSq (g x)) pbY) := R.logC_eqv pbY hK
  have hU : R.Le (R.log (normSq (g x)) pbY) (R.ofQ (Q.abs ((1 + ε) * (1 + ε) + -1))) :=
    R.le_trans (R.log_mono pbHi pbY hY2) (R.le_trans (R.log_le_abs_sub pbHi)
      (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_symm (ofQ_sub _ _))) (R.abs_ofQ_eqv _))))
  have pb1 : R.PosBound (R.ofQ 1) := R.posBound_of_ge 0 (R.ofQ_le (by decide))
  have h1e1 : R.Le (R.ofQ (1 + -ε)) (R.ofQ 1) :=
    R.ofQ_le (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl 1) (Q.neg_le_neg' hε0)) (by decide))
  have hlo1 : R.Le (R.ofQ ((1 + -ε) * (1 + -ε))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (R.le_trans (R.mul_le_mul_both (R.ofQ_le h1e) h1e1
      (R.ofQ_le h1e) h1e1) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by decide)))))
  have gap := (log_gap pb1 pbLo hlo1 (R.ofQ_le (Q.mul_nonneg h1e h1e))).2
  have hg2 : R.Le (R.ofQ ((1 + -ε) * (1 + -ε)) * (R.log (R.ofQ 1) pb1 + -R.log _ pbLo))
      (R.ofQ ((1 + -ε) * (1 + -ε)) * R.ofQ (C + C)) :=
    R.le_trans gap (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_sub _ _))) (R.le_trans (R.ofQ_le hCl)
      (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _)))))
  have hL := R.le_of_mul_le_mul_pos pbLo hg2
  have hL2 : R.Le (-R.log (normSq (g x)) pbY) (R.ofQ (C + C)) := by
    refine R.le_trans (R.neg_le_neg (R.log_mono pbY pbLo hY1)) (R.le_trans ?_ hL)
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_of_eqv (R.eqv_symm (R.log_one' pb1))) (R.le_refl _))
    exact RE.eqv [R.log _ pbLo] (e1 := .neg (.var 0)) (e2 := .add (.const 0) (.neg (.var 0))) fun v => by pring
  have hq : Q.Le 0 (invSucc 1) := Q.invSucc_nonneg 1
  have hup : R.Le (logAbsU g c x) (R.ofQ C) :=
    R.le_trans (R.mul_le_mul_ofQ hq (R.le_trans (R.le_of_eqv e) hU)) (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _))
      (R.ofQ_le hCu))
  have hdn : R.Le (-logAbsU g c x) (R.ofQ C) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_ofQ hq hL2) (R.le_of_eqv ?_))
    · exact R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) e))
        (RE.eqv [R.log _ pbY] (e1 := .neg (.mul (.const (invSucc 1)) (.var 0)))
          (e2 := .mul (.const (invSucc 1)) (.neg (.var 0))) fun v => by pring)
    · exact R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by pring))
  refine R.abs_le_of_two ?_ hup
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-C)) (e2 := .neg (.const C)) fun _ => Q.eqv_refl' _))
    (R.le_trans (R.neg_le_neg hdn) (R.le_of_eqv (RE.eqv [logAbsU g c x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
      fun v => by pring)))

/-! ## `ζ` near `1` on the far segment -/

theorem fd_q2 (k : Nat) : Q.Eqv (qn k) (qn (k + 2) + -qn 2) := by pring

/-- `2·2^{−(σ−2)} ≤ 2/2^k` for `σ ≥ k + 2`. -/
theorem zNc_le {σ : R} {k : Nat} (h : R.Le (R.ofQ (qn (k + 2))) σ) :
    R.Le (zNc σ) (R.ofQ (qn 2 * invSucc (2 ^ k - 1))) := by
  have hk : R.Le (R.ofQ (qn k)) (σ + -R.ofQ (qn 2)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (fd_q2 k)) (ofQ_sub _ _))) (R.add_le_add h (R.le_refl _))
  have hr : R.Le (R.rpowNeg (σ + -R.ofQ (qn 2)) 1) (R.rpowNeg (R.ofQ (qn k)) 1) :=
    R.exp_mono (R.neg_le_neg (R.mul_le_mul_right_r hk (R.lnat_nonneg 1)))
  exact R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.le_trans hr (rpowNeg_two_pow k))) (R.le_of_eqv (R.ofQ_mulE _ _))

section FarDec
variable {h b : Q} {H Bb : Nat} (hb : Q.Le s17 b) (hbB : Q.Le (Q.abs b) (qn Bb)) (hhH : Q.Le (Q.abs h) (qn H))

include hb hbB hhH in
/-- **`|ζ − 1| ≤ 2/2^k` on the far segment where `σ ≥ k + 2`** (`C.zeta_near_exp`). -/
theorem zfar_near {k : Nat} (x : R) (hk : R.Le (R.ofQ (qn (k + 2))) (zfp h b x).re) :
    R.Le (n1 (zfar h b H Bb hb hbB hhH x + -ofR (R.ofQ 1))) (R.ofQ (qn 2 * invSucc (2 ^ k - 1))) := by
  have h2 : R.Le (R.ofQ (qn 2)) (zfp h b x).re :=
    R.le_trans (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left 2 k)))) hk
  exact R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm (zeta_eqv_zetaC (zfp_ZH1 x) _ _ _)) (eqv_refl _)))
    (R.le_trans (zeta_near_exp (zfp_ZH1 x) h2) (zNc_le hk))

end FarDec

/-- **One piece**: at a rational `r ∈ [17/20, x₂]` with `2r ≥ k + 2`, `|log|ζ(2r + ih)|| ≤ C` for any `C` that
  `C.logAbsU_near` accepts at `ε = 2/2^k`. -/
theorem far_piece {hS x2 : Q} {H Bb : Nat} (hb : Q.Le s17 (qr 2 0 * x2)) (hbB : Q.Le (Q.abs (qr 2 0 * x2)) (qn Bb))
    (hhH : Q.Le (Q.abs hS) (qn H)) {k : Nat} {C : Q} (hε1 : Q.Le (qn 2 * invSucc (2 ^ k - 1)) 1)
    (hc : Q.Le (invSucc (c2i 7)) ((1 + -(qn 2 * invSucc (2 ^ k - 1))) * (1 + -(qn 2 * invSucc (2 ^ k - 1)))))
    (hCu : Q.Le (invSucc 1 * Q.abs ((1 + qn 2 * invSucc (2 ^ k - 1)) * (1 + qn 2 * invSucc (2 ^ k - 1)) + -1)) C)
    (hCl : Q.Le (1 + -((1 + -(qn 2 * invSucc (2 ^ k - 1))) * (1 + -(qn 2 * invSucc (2 ^ k - 1)))))
      ((1 + -(qn 2 * invSucc (2 ^ k - 1))) * (1 + -(qn 2 * invSucc (2 ^ k - 1))) * (C + C)))
    (r : Q) (hr1 : Q.Le (qr 17 19) r) (hr2 : Q.Le r x2) (hk : Q.Le (qn (k + 2)) (qr 2 0 * r)) :
    R.Le (R.abs (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * R.ofQ r))) (R.ofQ C) := by
  have h0 : Q.Le 0 (qr 2 0) := qr_nonneg 2 0
  have e2 : R.Eqv (R.ofQ (qr 2 0) * R.ofQ r) (R.ofQ (qr 2 0 * r)) := R.ofQ_mulE _ _
  have hlo : Q.Le s17 (qr 2 0 * r) := Q.le_of_eqv_of_le s17_eqv (Q.mul_le_mul_left' h0 hr1)
  have hhi : Q.Le (qr 2 0 * r) (qr 2 0 * x2) := Q.mul_le_mul_left' h0 hr2
  have hre : R.Eqv (zfp hS (qr 2 0 * x2) (R.ofQ (qr 2 0) * R.ofQ r)).re (R.ofQ (qr 2 0 * r)) :=
    R.eqv_trans (R.clampQ_eqv (R.le_of_le_of_eqv (R.ofQ_le hlo) (R.eqv_symm e2))
      (R.le_of_eqv_of_le e2 (R.ofQ_le hhi))) e2
  exact logAbsU_near (zfar_near hb hbB hhH _ (R.le_of_le_of_eqv (R.ofQ_le hk) (R.eqv_symm hre))) hε1 hc hCu hCl

/-! ## The far integral -/

theorem abs_mq_leX {j M : Nat} {x : Q} (hj : Q.Le (qn j) x) (h : Q.Le (Q.abs x) (qn M)) : Q.Le (Q.abs (qn j)) (qn M) :=
  Q.le_trans (Q.le_of_eqv' (Q.abs_of_nonneg (Q.ofNat_nonneg j))) (Q.le_trans hj (Q.le_trans (Q.le_abs_self x) h))

theorem fd_q3 (j : Nat) : Q.Eqv (qn (2 * j)) (qr 2 0 * qn j) := by pring

theorem two_mul_le {j : Nat} {r : Q} (h : Q.Le (qn j) r) : Q.Le (qn (2 * j)) (qr 2 0 * r) :=
  Q.le_trans (Q.le_of_eqv' (fd_q3 j)) (Q.mul_le_mul_left' (qr_nonneg 2 0) h)

theorem mq_lt_mq {i j : Nat} (h : i < j) : Q.Lt (qn i) (qn j) := by
  show i * 1 + 0 * 0 + (j * 0 + 1 * 0) < j * 1 + 0 * 0 + (i * 0 + 1 * 0)
  have e1 : i * 1 + 0 * 0 + (j * 0 + 1 * 0) = i := by
    rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero]; rfl
  have e2 : j * 1 + 0 * 0 + (i * 0 + 1 * 0) = j := by
    rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero]; rfl
  rw [e1, e2]; exact h

end C

end TDLean.PureReal
