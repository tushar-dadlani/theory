/-
  TDLean.Constructive.CxGamSharp -- **`|π^{−w}Γ(w)|` on the critical line, from below, with a sane constant**
  (W716, Selberg constants C2).

  `Cx.zgam_nsq` bounded `|π^{−w}Γ(w)|²` below by `E₁^{−n_G}(T+1)^{−1/2}e^{−π|t|/2}` with `n_G ≈ 2.3·10⁶⁷`: Stirling
  relative to a reference point, a crude bound on `‖Sx(w₀)‖` and a non-decaying remainder bound. Here Stirling is used
  in absolute form, `π^{−w}Γ(w) = C·e^{E(t)}` (`Cx.zGam_phase`), with the certified constant `C ≥ 2.5064`
  (`Cx.stir_bracket`) and the decaying remainder `|Re ρ(w)| ≤ ρ_{46} ≈ 0.0036` for `Im w ≥ 47` (`Cx.rhoA_re_bd`).
  With `Re φ(w) ≥ −¼ log(T+1) − (π/2)(t/2) − ¼` (`Cx.phk_re_lb`, `Cx.lre_le`) and `Re(w log π) ≤ 1`:
  **`|π^{−w}Γ(w)|² ≥ ⅛·(T+1)^{−1/2}·e^{−πt/2}`** (`Cx.zgam_nsq8`) and **`‖π^{−w}Γ(w)‖ ≥ ⅛·(T+1)^{−1/4}·e^{−πt/4}`**
  (`Cx.zgam_norm8`) for `0 ≤ t ≤ T`, `t/2 ≥ 47`. So Selberg's `G` becomes `8` (`Cx.kapG`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStirConst1000
import TDLean.Constructive.CxGamLine
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- Selberg's main-term constant after W716: `‖π^{−w}Γ(w)‖ ≥ (1/G)(T+1)^{−1/4}e^{−πt/4}` with `G = 8`. -/
abbrev kapG : Nat := 8

/-- **`Re φ(w) ≥ (Re w − ½)·Re log w − |Im w|·π/2 − Re w`.** -/
theorem phk_re_lb {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    R.Le (((wk w 0).re + -R.ofQ qhalf) * (lzk w hd 0).re + -(R.abs (wk w 0).im * R.piHalf) + -(wk w 0).re)
      (phk w hd 0).re := by
  have hi : R.Le ((wk w 0).im * (lzk w hd 0).im) (R.abs (wk w 0).im * R.piHalf) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_mul_eqv _ _)
      (R.mul_le_mul_left' (R.abs_nonneg _) (log_im_bd _ _)))
  have e : R.Eqv (phk w hd 0).re
      (((wk w 0).re + -R.ofQ qhalf) * (lzk w hd 0).re + -(((wk w 0).im + -R.ofQ 0) * (lzk w hd 0).im) + -(wk w 0).re) :=
    R.eqv_refl _
  have hb : R.Le (((wk w 0).im + -R.ofQ 0) * (lzk w hd 0).im) (R.abs (wk w 0).im * R.piHalf) :=
    R.le_trans (R.le_of_eqv (R.mul_respects (RE.eqv [(wk w 0).im] (e1 := .add (.var 0) (.neg (.const 0)))
      (e2 := .var 0) fun _ => by qringc) (R.eqv_refl _))) hi
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  exact R.add_le_add (R.add_le_add (R.le_refl _) (R.neg_le_neg hb)) (R.le_refl _)

/-- `e^q ≤ c + 1` gives `e^{−q} ≥ 1/(c+1)`. -/
theorem exp_neg_ge_inv {q : Q} {c : Nat} (h : R.Le (R.exp (R.ofQ q)) (R.ofQ (mq (c + 1)))) :
    R.Le (R.ofQ (invSucc c)) (R.exp (-R.ofQ q)) := by
  have hm := R.exp_mul_exp_neg (R.ofQ q)
  refine R.le_cancel (c := 0) (X := R.ofQ (mq (c + 1))) (R.ofQ_le ?_) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.le_of_eqv
    (R.eqv_symm hm)) (R.mul_le_mul_nonneg h (R.exp_nonneg _))))
  · unfold Q.Le invSucc mq ofInt; simp only; push_cast; omega
  · refine R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_)
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- The exponent constant `5/2 + 2ρ₄₆`. -/
abbrev qGE : Q := mq 2 + invSucc 1 + (rhoBd 46 + rhoBd 46)

set_option maxRecDepth 100000 in
/-- **`e^{5/2 + 2ρ₄₆} ≤ 13`.** -/
theorem exp_qGE_le : R.Le (R.exp (R.ofQ qGE)) (R.ofQ (mq (12 + 1))) :=
  R.le_trans (R.exp_ofQ_le _ (K := 40) (by decide)) (R.ofQ_le (by decide +kernel))

/-- **`⅛ ≤ C²·e^{−(5/2 + 2ρ₄₆)}`.** -/
theorem stir_c8 : R.Le (R.ofQ (invSucc 7)) (cStir * cStir * R.exp (-R.ofQ qGE)) := by
  have h1 := stir_bracket.1
  generalize cStir = c at h1 ⊢
  have hc1 : R.Le (R.ofQ 0) (R.ofQ ⟨25064, 10000, by decide⟩) := R.ofQ_le (by decide)
  have hcc : R.Le (R.ofQ ⟨25064, 10000, by decide⟩ * R.ofQ ⟨25064, 10000, by decide⟩) (c * c) :=
    rmul_le2 h1 h1 (R.le_trans hc1 h1) hc1
  have he := exp_neg_ge_inv exp_qGE_le
  have hcc0 : R.Le (R.ofQ 0) (R.ofQ ⟨25064, 10000, by decide⟩ * R.ofQ ⟨25064, 10000, by decide⟩) := R.mul_nonneg hc1 hc1
  refine R.le_trans ?_ (rmul_le2 hcc he (R.le_trans hcc0 hcc) (R.ofQ_le (invSucc_nonneg _)))
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _))
    (ofQ_mulE _ _))))
  decide

/-- The exponent bookkeeping, generic (so the kernel never sees `π` or `C` inside `RE`). -/
theorem gs_arith {L P a b c : R}
    (p1 : R.Le (-R.ofQ 2) (a + a))
    (p2 : R.Le (-(R.ofQ (invSucc 3) * L) + -(R.ofQ (invSucc 1) * P) + -R.ofQ (invSucc 3)) b)
    (p3 : R.Le (-R.ofQ (rhoBd 46)) c) :
    R.Le (-(R.ofQ (invSucc 1) * L + P) + -R.ofQ qGE) ((a + (b + c)) + (a + (b + c))) := by
  have hs := R.add_le_add p1 (R.add_le_add (R.add_le_add p2 p3) (R.add_le_add p2 p3))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hs (R.le_of_eqv ?_))
  · exact RE.eqv [L, P]
      (e1 := .add (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.var 1))) (.neg (.const qGE)))
      (e2 := .add (.neg (.const 2)) (.add
        (.add (.add (.add (.neg (.mul (.const (invSucc 3)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.const (invSucc 3)))) (.neg (.const (rhoBd 46))))
        (.add (.add (.add (.neg (.mul (.const (invSucc 3)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.const (invSucc 3)))) (.neg (.const (rhoBd 46))))))
      fun _ => by
        simp only [RE.ev]; unfold Q.Eqv qGE rhoBd; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
          invSucc, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring
  · exact RE.eqv [a, b, c]
      (e1 := .add (.add (.var 0) (.var 0)) (.add (.add (.var 1) (.var 2)) (.add (.var 1) (.var 2))))
      (e2 := .add (.add (.var 0) (.add (.var 1) (.var 2))) (.add (.var 0) (.add (.var 1) (.var 2)))) fun _ => by qringc

/-- The final product, generic. -/
theorem gs_final {c Y Z : R} {q : Q} (hc : R.Le (R.ofQ (invSucc 7)) (c * c * R.exp (-R.ofQ q)))
    (hE : R.Le (R.exp (Y + -R.ofQ q)) (R.exp Z)) : R.Le (R.ofQ (invSucc 7) * R.exp Y) (c * c * R.exp Z) := by
  have hc0 : R.Le (R.ofQ 0) (c * c) := R.mul_self_nonneg _
  refine R.le_trans (R.mul_le_mul_nonneg hc (R.exp_nonneg _)) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' hc0 hE))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _)))
  exact RE.eqv [c * c, R.exp (-R.ofQ q), R.exp Y]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 2) (.var 1))) fun _ => by qringc

/-- **`|π^{−w}Γ(w)|² ≥ ⅛·(T+1)^{−1/2}·e^{−π|t|/2}`** on `w = ¼ + it/2`, for `0 ≤ t ≤ T`, `t/2 ≥ 47`. -/
theorem zgam_nsq8 (t : R) {T : Nat} (ht0 : R.Le (R.ofQ 0) t) (ht : R.Le t (R.ofQ (mq T)))
    (hIm : R.Le (R.ofQ (mq 47)) (wLine t).im) :
    R.Le (R.ofQ (invSucc 7) * R.exp (-(R.ofQ (invSucc 1) * R.lnat T + R.piHalf * R.abs t))) (normSq (zGam t)) := by
  have habs : R.Eqv (R.abs t) t := R.abs_of_nonneg ht0
  have hd := wLine_hd t
  have hL := lre_le t (R.le_of_eqv_of_le habs ht) hd
  -- the pieces of the exponent
  have p1 : R.Le (-R.ofQ 2) ((-(wLine t * ofR R.lpi)).re + (-(wLine t * ofR R.lpi)).re) := by
    refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [R.lpi, t] (e1 := .neg (.mul (.const 2) (.mul (.const (invSucc 3)) (.var 0))))
      (e2 := .add (.neg (.add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 1)) (.const 0)))))
        (.neg (.add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 1)) (.const 0))))))
      fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; push_cast; iring))
    refine R.neg_le_neg (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3))
      R.lpi_le4)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const 2) (.mul (.const (invSucc 3)) (.const (mq 4)))) (e2 := .const 2) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, mq, ofInt,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; first | (push_cast; iring) | push_cast
  have hre : R.Eqv ((wk (wLine t) 0).re + -R.ofQ qhalf) (-R.ofQ (invSucc 3)) :=
    RE.eqv [] (e1 := .add (.add (.const (invSucc 3)) (.const (mq 0))) (.neg (.const qhalf))) (e2 := .neg (.const (invSucc 3)))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt, invSucc]; decide
  have him : R.Eqv (R.abs (wk (wLine t) 0).im) (R.ofQ (invSucc 1) * R.abs t) :=
    R.eqv_trans (R.abs_respects (RE.eqv [t] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.const 0))
      (e2 := .mul (.const (invSucc 1)) (.var 0)) fun _ => by qringc)) (R.eqv_trans (R.abs_mul_eqv _ _)
        (R.mul_respects (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))) (R.eqv_refl _)))
  have p2 : R.Le (-(R.ofQ (invSucc 3) * R.lnat T) + -(R.ofQ (invSucc 1) * (R.piHalf * R.abs t)) + -R.ofQ (invSucc 3))
      (phk (wLine t) hd 0).re := by
    refine R.le_trans ?_ (phk_re_lb hd)
    refine R.add_le_add (R.add_le_add ?_ ?_) ?_
    · refine R.le_trans (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) hL)) (R.le_of_eqv ?_)
      refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm hre) (R.eqv_refl _))
      exact RE.eqv [(lzk (wLine t) hd 0).re] (e1 := .neg (.mul (.const (invSucc 3)) (.var 0)))
        (e2 := .mul (.neg (.const (invSucc 3))) (.var 0)) fun _ => by qringc
    · refine R.neg_le_neg (R.le_of_eqv ?_)
      refine R.eqv_trans (R.mul_respects him (R.eqv_refl _)) ?_
      exact RE.eqv [R.abs t, R.piHalf] (e1 := .mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1))
        (e2 := .mul (.const (invSucc 1)) (.mul (.var 1) (.var 0))) fun _ => by qringc
    · exact R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (invSucc 3))) (e2 := .neg (.add (.const (invSucc 3)) (.const (mq 0))))
        fun _ => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt, invSucc]; decide)
  have p3 : R.Le (-R.ofQ (rhoBd 46)) (rhoA hd).re :=
    R.le_trans (R.neg_le_neg (rhoA_re_bd hd hIm)) (R.neg_abs_le_self' _)
  -- `2 Re E ≥ −(½ log(T+1) + π|t|/2) − (5/2 + 2ρ₄₆)`
  have hX : R.Le (-(R.ofQ (invSucc 1) * R.lnat T + R.piHalf * R.abs t) + -R.ofQ qGE) ((phE t).re + (phE t).re) :=
    gs_arith p1 p2 p3
  -- `|π^{−w}Γ(w)|² = C² e^{2 Re E}`
  have eZ : R.Eqv (normSq (zGam t)) (cStir * cStir * R.exp ((phE t).re + (phE t).re)) :=
    R.eqv_trans (normSq_respects (zGam_phase t)) (R.eqv_trans (normSq_ofR_mul _ _)
      (R.mul_respects (R.eqv_refl _) (normSq_exp _)))
  exact R.le_trans (gs_final stir_c8 (R.exp_mono hX)) (R.le_of_eqv (R.eqv_symm eZ))

/-- **From `|z|²` to `‖z‖`**: `|z|² ≥ (1/(a+1))e^{−(½L + P)}` gives `‖z‖ ≥ (1/(a+1))e^{−(¼L + ½P)}` (generic). -/
theorem norm_of_nsq {a : Nat} {z : Cx} {L P : R}
    (hn : R.Le (R.ofQ (invSucc a) * R.exp (-(R.ofQ (invSucc 1) * L + P))) (normSq z)) :
    R.Le (R.ofQ (invSucc a) * R.exp (-(R.ofQ (invSucc 3) * L + R.ofQ (invSucc 1) * P))) (norm z) := by
  have hb := (R.expPosBound (-(R.ofQ (invSucc 3) * L + R.ofQ (invSucc 1) * (P)))).ge
  generalize (R.expPosBound (-(R.ofQ (invSucc 3) * L + R.ofQ (invSucc 1) * (P)))).c = b at hb
  refine ge_of_sq_ge (e := a * b + a + b) ?_ (norm_nonneg _) (R.le_trans ?_ (R.le_trans hn (normSq_le_norm_sq _)))
  · exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (invS_mul a b)) (R.eqv_symm (ofQ_mulE _ _))))
      (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg a)) hb)
  · have e2 : R.Eqv (R.exp (-(R.ofQ (invSucc 3) * L + R.ofQ (invSucc 1) * (P))) *
        R.exp (-(R.ofQ (invSucc 3) * L + R.ofQ (invSucc 1) * (P))))
        (R.exp (-(R.ofQ (invSucc 1) * L + P))) :=
      R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [L, P]
        (e1 := .add (.neg (.add (.mul (.const (invSucc 3)) (.var 0)) (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.add (.mul (.const (invSucc 3)) (.var 0)) (.mul (.const (invSucc 1)) (.var 1)))))
        (e2 := .neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.var 1))) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc]
          push_cast; iring))
    generalize R.exp (-(R.ofQ (invSucc 3) * L + R.ofQ (invSucc 1) * (P))) = X at e2 hb ⊢
    generalize R.exp (-(R.ofQ (invSucc 1) * L + P)) = Y at e2 hn ⊢
    have hX0 : R.Le (R.ofQ 0) X := R.le_trans (R.ofQ_le (invSucc_nonneg b)) hb
    have hc1 : R.Le (R.ofQ (invSucc a)) (R.ofQ 1) := R.ofQ_le (invSucc_le_one a)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc a), X] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.var 0) (.mul (.var 0) (.mul (.var 1) (.var 1)))) fun _ => by qringc)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg a)) (R.mul_le_mul_nonneg hc1 (R.mul_nonneg hX0 hX0))) ?_
    exact R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg a)) (R.le_of_eqv (R.eqv_trans (RE.eqv [X * X] (e1 := .mul (.const 1) (.var 0))
      (e2 := .var 0) fun _ => by qringc) e2))


/-- **`‖π^{−w}Γ(w)‖ ≥ ⅛·(T+1)^{−1/4}·e^{−π|t|/4}`** on `w = ¼ + it/2`, for `0 ≤ t ≤ T`, `t/2 ≥ 47`. -/
theorem zgam_norm8 (t : R) {T : Nat} (ht0 : R.Le (R.ofQ 0) t) (ht : R.Le t (R.ofQ (mq T)))
    (hIm : R.Le (R.ofQ (mq 47)) (wLine t).im) :
    R.Le (R.ofQ (invSucc 7) * R.exp (-(R.ofQ (invSucc 3) * R.lnat T + R.ofQ (invSucc 1) * (R.piHalf * R.abs t))))
      (norm (zGam t)) :=
  norm_of_nsq (zgam_nsq8 t ht0 ht hIm)

/-- **`Im w ≥ 47`** from `‖w‖ ≥ Z₀ = 48` on the line, `t ≥ 0`. -/
theorem wLine_im47 {t : R} (ht0 : R.Le (R.ofQ 0) t) (hZ : R.Le (R.ofQ (mq Z0)) (norm (wLine t))) :
    R.Le (R.ofQ (mq 47)) (wLine t).im := by
  have h48 : Z0 = 48 := by decide
  rw [h48] at hZ
  have hZ' : R.Le (R.ofQ (mq 48)) (R.abs (R.ofQ (invSucc 3)) + R.abs (R.ofQ (invSucc 1) * t)) := hZ
  have him0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * t) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) ht0
  have e : R.Eqv (R.abs (R.ofQ (invSucc 3)) + R.abs (R.ofQ (invSucc 1) * t)) (R.ofQ (invSucc 3) + R.ofQ (invSucc 1) * t) :=
    R.add_respects (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))) (R.abs_of_nonneg him0)
  have h1 := R.add_le_add (R.le_trans hZ' (R.le_of_eqv e)) (R.le_refl (-R.ofQ (invSucc 3)))
  show R.Le (R.ofQ (mq 47)) (R.ofQ (invSucc 1) * t)
  refine R.le_trans ?_ (R.le_trans h1 (R.le_of_eqv (RE.eqv [R.ofQ (invSucc 1) * t]
    (e1 := .add (.add (.const (invSucc 3)) (.var 0)) (.neg (.const (invSucc 3)))) (e2 := .var 0) fun _ => by qringc)))
  refine R.le_trans (R.ofQ_le (show Q.Le (mq 47) (mq 48 + -invSucc 3) by
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; decide)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .const (mq 48 + -invSucc 3)) (e2 := .add (.const (mq 48)) (.neg (.const (invSucc 3))))
    fun _ => Q.eqv_refl _
end Cx

end TDLean.Constructive
