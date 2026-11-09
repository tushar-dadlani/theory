/-
  TDLean.PureReal.CSideZLog308 -- **H236: `ζ` along the far part of a horizontal side, with no axioms at all** (the
  parts of `TDLean.Constructive.CxSideZLog` the height-308 chain uses): `f(2x)` uniformly continuous when `f` is
  (`R.ucOn_double`); the far segment point `σ + ih`, `σ ∈ [17/10, b]` clamped (`C.zfp`), and `ζ` there (`C.zfar`):
  uniformly continuous (`C.zfar_uc`), `|ζ| ≤ 7` (`C.zfar_up`) and `|ζ| ≥ 1/8` (`C.zfar_low7`) at every height.

  Guards: `TDLean/Audit/PureRealWave276.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaLogInt308
import TDLean.PureReal.CMuSeries
import TDLean.PureReal.CScale

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem qr2_nonneg : R.Le (R.ofQ 0) (R.ofQ (qr 2 0)) := R.ofQ_le (qr_nonneg 2 0)

theorem abs_qr2_mul (z : R) : R.Eqv (R.abs (R.ofQ (qr 2 0) * z)) (R.ofQ (qr 2 0) * R.abs z) :=
  R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' qr2_nonneg) (R.eqv_refl _))

theorem szl_q1 (M : Nat) : Q.Eqv (qr 2 0 * qn M) (qn (2 * M)) := by pring
theorem szl_q2 (w : Nat) : Q.Eqv (qr 2 0 * invSucc (2 * w + 1)) (invSucc w) := by pring

/-- `f(2x)` is uniformly continuous on `[−M, M]` when `f` is on `[−2M, 2M]`. -/
theorem R.ucOn_double {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f (2 * M) ω) :
    R.UCOn (fun x => f (R.ofQ (qr 2 0) * x)) M (fun k => 2 * ω k + 1) := by
  intro k x y hx hy hxy
  have h2 : ∀ z : R, R.Le (R.abs z) (R.ofQ (qn M)) → R.Le (R.abs (R.ofQ (qr 2 0) * z)) (R.ofQ (qn (2 * M))) := fun z hz =>
    R.le_trans (R.le_of_eqv (abs_qr2_mul z)) (R.le_trans (R.mul_le_mul_left' qr2_nonneg hz)
      (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (szl_q1 M)))))
  refine hf k _ _ (h2 x hx) (h2 y hy) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
    (e1 := .add (.mul (.const (qr 2 0)) (.var 0)) (.neg (.mul (.const (qr 2 0)) (.var 1))))
    (e2 := .mul (.const (qr 2 0)) (.add (.var 0) (.neg (.var 1)))) fun v => by pring)) (abs_qr2_mul _)))
    (R.le_trans (R.mul_le_mul_left' qr2_nonneg hxy) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _)
      (R.ofQ_eqv (szl_q2 (ω k))))))

section Far
variable {h b : Q} {H Bb : Nat} (hb : Q.Le s17 b) (hbB : Q.Le (Q.abs b) (qn Bb)) (hhH : Q.Le (Q.abs h) (qn H))

/-- The segment point `σ + ih`, `σ` clamped to `[17/10, b]`. -/
abbrev zfp (h b : Q) (x : R) : C := hp h s17 b x

theorem zfp_re (x : R) : R.Le (R.ofQ s17) (zfp h b x).re := R.clampQ_lo _ _ x

theorem zfp_strip (x : R) : ZStrip 1 (zfp h b x) :=
  R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 1) s17)) (zfp_re x)

theorem zfp_ZH1 (x : R) : ZHalf 1 (zfp h b x) :=
  R.le_trans (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by decide : Q.Le (1 + invSucc 1) s17))) (zfp_re x)

include hb hbB hhH in
theorem zfp_norm (x : R) : R.Le (n1 (zfp h b x)) (R.ofQ (qn (Bb + H))) := by
  have hc1 := R.clampQ_lo s17 b x
  have hc2 := R.clampQ_hi hb x
  have h0 : Q.Le 0 (qn Bb) := Q.ofNat_nonneg _
  have habs : R.Le (R.abs (R.clampQ s17 b x)) (R.ofQ (qn Bb)) :=
    R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.le_trans (Q.le_trans (Q.neg_le_neg' (Q.ofNat_nonneg Bb)) (Q.le_of_eqv' (show Q.Eqv (-0) 0 by decide))) (by decide : Q.Le 0 s17))) hc1)
      (R.le_trans hc2 (R.le_trans (R.le_abs_self' _) (R.abs_ofQ_le hbB)))
  exact R.le_trans (R.add_le_add habs (R.abs_ofQ_le hhH)) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by pring))))

theorem zfp_far (x : R) : R.Le (R.ofQ (invSucc 1)) (n1 (zfp h b x + -ofR (R.ofQ 1))) := by
  refine R.le_trans ?_ (abs_re_le _)
  refine R.le_trans ?_ (R.le_abs_self' _)
  exact R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 1) (s17 + -1)))
    (R.le_of_eqv (RE.eqv [] (e1 := .const (s17 + -1)) (e2 := .add (.const s17) (.neg (.const 1))) fun _ => by pring)))
    (R.add_le_add (zfp_re x) (R.le_refl _))

/-- **`ζ(σ + ih)` along the far segment**, `σ` clamped to `[17/10, b]`. -/
def zfar (h b : Q) (H Bb : Nat) (hb : Q.Le s17 b) (hbB : Q.Le (Q.abs b) (qn Bb)) (hhH : Q.Le (Q.abs h) (qn H))
    (x : R) : C :=
  zetaC 1 (Bb + H) (zfp h b x) (zfp_strip x) (zfp_norm hb hbB hhH x) ⟨1, zfp_far x⟩

include hb hbB hhH in
theorem zfp_cdom (x : R) : CDom 1 (Bb + H) 1 (zfp h b x) := ⟨⟨zfp_strip x, zfp_norm hb hbB hhH x⟩, zfp_far x⟩

include hb hbB hhH in
/-- `|ζ| ≤ 7` on the far segment, at every height. -/
theorem zfar_up (x : R) : R.Le (n1 (zfar h b H Bb hb hbB hhH x)) (R.ofQ (qn 7)) :=
  R.le_of_eqv_of_le (n1_respects (eqv_symm (zeta_eqv_zetaC (zfp_ZH1 x) _ _ _))) (zeta_n1_le (zfp_ZH1 x))

include hb hbB hhH in
/-- `|ζ| ≥ 1/8` on the far segment, at every height. -/
theorem zfar_low7 (x : R) : R.Le (R.ofQ (invSucc 7)) (n1 (zfar h b H Bb hb hbB hhH x)) :=
  R.le_of_le_of_eqv (zeta_lower_mu (zfp_ZH1 x)) (n1_respects (zeta_eqv_zetaC (zfp_ZH1 x) _ _ _))

include hb hbB hhH in
/-- **`ζ` is uniformly continuous along the far segment.** -/
theorem zfar_uc : ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (zLip 1 (Bb + H) 1 * (k + 1) + 7))) →
    R.Le (n1 (zfar h b H Bb hb hbB hhH x + -zfar h b H Bb hb hbB hhH y)) (R.ofQ (invSucc k)) := fun k x y hxy => by
  have hs := zfp_cdom hb hbB hhH y
  have e : Eqv (zfp h b y + (zfp h b x + -zfp h b y)) (zfp h b x) :=
    CE.eqvQ [zfp h b y, zfp h b x] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1)
      (by decide +kernel) (by decide +kernel)
  have hs' : CDom 1 (Bb + H) 1 (zfp h b y + (zfp h b x + -zfp h b y)) :=
    ⟨⟨R.le_of_le_of_eqv (zfp_strip x) (R.eqv_symm e.1), R.le_of_eqv_of_le (n1_respects e) (zfp_norm hb hbB hhH x)⟩,
     R.le_of_le_of_eqv (zfp_far x) (R.eqv_symm (n1_respects (add_respects e (eqv_refl _))))⟩
  have hd : R.Le (n1 (zfp h b x + -zfp h b y)) (R.abs (x + -y)) := n1_hp_sub _ _ _ x y
  have h7 : R.Le (n1 (zfp h b x + -zfp h b y)) (R.ofQ (invSucc (4 * 1 + 3))) :=
    R.le_trans hd (R.le_trans hxy (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
  have hL := zetaC_lip hs hs' h7
  have er := zetaC_resp hs' (zfp_cdom hb hbB hhH x) e
  refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm er) (eqv_refl _))) (R.le_trans hL ?_)
  refine R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.le_trans hd hxy)) ?_
  refine R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le ?_)
  exact Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) (Q.invSucc_nonneg _)
    (Q.invSucc_anti (Nat.le_add_right _ _))) (Q.ofNat_mul_invSucc_le (Nat.le_succ _))

end Far

theorem s17_eqv : Q.Eqv (qr 2 0 * qr 17 19) s17 := by decide

end C

end TDLean.PureReal
