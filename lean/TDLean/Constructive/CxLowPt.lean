/-
  TDLean.Constructive.CxLowPt -- **L4a (Selberg): the pointwise pieces of the lower bound**.

  * `y ≤ x` from `y² ≤ x²`, `x, y ≥ 0` (`Cx.le_of_sq_le_nn`), and in the `ℓ¹` norm **`‖ab‖ ≥ ½‖a‖‖b‖`** (`Cx.norm_mul_ge`).
  * **`|Re ∫_0^∞ H(x)e^{itx/2}dx| ≥ ¼‖π^{−w}Γ(w)‖·‖ζ(½+it)‖`** (`Cx.hint_lb`), from `Ξ(t) = (¼+t²)·Re∫H e^{itx/2}`
    (`Cx.xi_HlF`) and `Ξ = −(⅛ + t²/2)π^{−w}Γ(w)ζ` (`Cx.Xi_zGam`).
  * **`ζ-head × φ² = G₃`** (`Cx.g3_eq`): `Σ_{n≤N₀}(n+1)^{−s}·φ(½+it)²` is the triple Dirichlet polynomial of W540 with
    `x_n = (n+1)^{−½}`, `y_a = β_a(a+1)^{−½}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFirstMom
import TDLean.Constructive.CxGamLine
import TDLean.Constructive.CxHardyXi
import TDLean.Constructive.CxLambdaSeries
import TDLean.Constructive.CxHardyBX
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`y ≤ x` from `y² ≤ x²`** for `x, y ≥ 0`. -/
theorem le_of_sq_le_nn {x y : R} (hx : R.Le (R.ofQ 0) x) (hy : R.Le (R.ofQ 0) y) (h : R.Le (y * y) (x * x)) : R.Le y x := by
  refine R.le_of_le_add_small (c := 1) fun n => ?_
  have hε : R.Le (R.ofQ 0) (R.ofQ (ofInt ((1 : Nat) : Int) * invSucc n)) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 1) (invSucc_nonneg n))
  have hpos : R.Le (R.ofQ (invSucc n)) (x + R.ofQ (ofInt ((1 : Nat) : Int) * invSucc n)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc n)) (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc n)))
      fun _ => by qfm)) (R.add_le_add hx (R.le_refl _))
  refine R.le_of_sq_le_pos (R.posBound_of_ge n hpos) hy (R.le_trans h ?_)
  generalize R.ofQ (ofInt ((1 : Nat) : Int) * invSucc n) = e at hε ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [x * x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by qfm))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.add_nonneg' (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) hx) hε)
      (R.mul_nonneg hε hε))) (R.le_of_eqv ?_))
  exact RE.eqv [x, e] (e1 := .add (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) (.mul (.var 1) (.var 1))))
    (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun _ => by qfm

/-- `‖z‖² ≤ 2|z|²`. -/
theorem nsq_ge_half (z : Cx) : R.Le (norm z * norm z) (R.ofQ (mq 2) * normSq z) :=
  R.le_trans (normsq_le z) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_of_eqv (mulconj_re z)))

/-- **`‖ab‖ ≥ ½‖a‖‖b‖`** in the `ℓ¹` norm. -/
theorem norm_mul_ge (a b : Cx) : R.Le (R.ofQ (invSucc 1) * (norm a * norm b)) (norm (a * b)) := by
  refine le_of_sq_le_nn (norm_nonneg _) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.mul_nonneg (norm_nonneg _) (norm_nonneg _))) ?_
  refine R.le_trans ?_ (normSq_le_norm_sq _)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (normSq_mul a b)))
  have ha := nsq_ge_half a
  have hb := nsq_ge_half b
  have h2 := rmul_le2 ha hb (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (normSq_nonneg _)) (R.mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg 3) (invSucc_nonneg 0))) h2)
    (R.le_of_eqv ?_))
  · exact RE.eqv [norm a, norm b] (e1 := .mul (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 1))) (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 1))))
      (e2 := .mul (.const (invSucc 3 * invSucc 0)) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) fun _ => by qfm
  · exact RE.eqv [normSq a, normSq b] (e1 := .mul (.const (invSucc 3 * invSucc 0)) (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 1))))
      (e2 := .mul (.var 0) (.var 1)) fun _ => by qfm

/-- Cancelling a factor `c ≥ ¼`. -/
theorem cancel_pos {c X Y : R} (hc : R.Le (R.ofQ (invSucc 3)) c) (h : R.Le (c * Y) (c * X)) : R.Le Y X := by
  have h3 : R.Le (R.ofQ 0) ((X + -Y) * c) := by
    refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [X, Y, c] (e1 := .add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 2) (.var 1))))
      (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) fun _ => by qfm))
    refine R.le_trans (R.le_of_eqv (RE.eqv [c * Y] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun _ => by qfm))
      (R.add_le_add h (R.le_refl _))
  have h4 := R.nonneg_of_mul_pos (R.posBound_of_ge 3 hc) h3
  refine R.le_trans (R.le_of_eqv (RE.eqv [Y] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun _ => by qfm))
    (R.le_trans (R.add_le_add h4 (R.le_refl Y)) (R.le_of_eqv ?_))
  exact RE.eqv [X, Y] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (e2 := .var 0) fun _ => by qfm

theorem hint_alg (t g : R) :
    R.Eqv ((R.ofQ (invSucc 3) + t * t) * (R.ofQ (invSucc 3) * g)) ((R.ofQ (invSucc 7) + R.ofQ (invSucc 1) * (t * t)) * (R.ofQ (invSucc 1) * g)) :=
  RE.eqv [t, g] (e1 := .mul (.add (.const (invSucc 3)) (.mul (.var 0) (.var 0))) (.mul (.const (invSucc 3)) (.var 1)))
    (e2 := .mul (.add (.const (invSucc 7)) (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 0)))) (.mul (.const (invSucc 1)) (.var 1)))
    fun _ => by qfm

/-- **`|Re ∫_0^∞ H(x)e^{itx/2}dx| ≥ ¼‖π^{−w}Γ(w)‖·‖ζ(½+it)‖`.** -/
theorem hint_lb (t : R) {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (HlF t) ω) (hD : RDecay (HlF t) K) :
    R.Le (R.ofQ (invSucc 3) * (norm (zGam t) * norm (zLine t))) (R.abs (HInt (HlF t) hU hD).re) := by
  have hx := xi_HlF t hU hD
  generalize (HInt (HlF t) hU hD).re = H at hx ⊢
  have hc := quarterT_le t
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 3) + t * t) := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hc
  have hp0 : R.Le (R.ofQ 0) (pT t) := R.le_trans (R.ofQ_le (invSucc_nonneg 7)) (pT_ge t)
  -- `|Ξ| ≥ pT·½‖Γ‖‖ζ‖`
  have h1 : R.Le ((R.ofQ (invSucc 3) + t * t) * (R.ofQ (invSucc 3) * (norm (zGam t) * norm (zLine t)))) (R.abs (RXi t)) := by
    have eX : R.Eqv (norm (Xi (wLine t))) (R.abs (RXi t)) := R.eqv_trans (norm_respects (Xi_line t)) (norm_ofR _)
    have eP : R.Eqv (norm (Xi (wLine t))) (pT t * norm (zGam t * zLine t)) :=
      R.eqv_trans (norm_respects (Xi_zGam t)) (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects
        (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg hp0)) (R.eqv_refl _)))
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_trans (R.eqv_symm eP) eX))
    refine R.le_trans ?_ (R.mul_le_mul_left' hp0 (norm_mul_ge _ _))
    exact R.le_of_eqv (hint_alg t _)
  have h2 : R.Eqv (R.abs (RXi t)) ((R.ofQ (invSucc 3) + t * t) * R.abs H) :=
    R.eqv_trans (R.abs_respects hx) (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg hc0) (R.eqv_refl _)))
  exact cancel_pos hc (R.le_trans h1 (R.le_of_eqv h2))

/-- `x_n = (n+1)^{−½}`. -/
abbrev xH (n : Nat) : R := R.rpowNeg (R.ofQ (invSucc 1)) n

/-- `y_a = β_a (a+1)^{−½}`. -/
abbrev yH (β : Nat → R) (a : Nat) : R := β a * xH a

theorem npow_phs (t : R) (n : Nat) : Eqv (npow (sL t) n) (ofR (xH n) * phs (-R.lnat n) t) := by
  have e1 : Eqv (exp (-(sL t * ofR (R.lnat n))))
      (exp (ofR (-(R.ofQ (invSucc 1) * R.lnat n)) + (⟨R.ofQ 0, -R.lnat n⟩ : Cx) * ofR t)) :=
    exp_respects ⟨RE.eqv [t, R.lnat n] (e1 := .neg (.add (.mul (.const (invSucc 1)) (.var 1)) (.neg (.mul (.var 0) (.const 0)))))
        (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 1))) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.neg (.var 1)) (.const 0)))))
        fun _ => by qfm,
      RE.eqv [t, R.lnat n] (e1 := .neg (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.var 0) (.var 1))))
        (e2 := .add (.const 0) (.add (.mul (.const 0) (.const 0)) (.mul (.neg (.var 1)) (.var 0)))) fun _ => by qfm⟩
  have e2 : Eqv (exp (ofR (-(R.ofQ (invSucc 1) * R.lnat n)) + (⟨R.ofQ 0, -R.lnat n⟩ : Cx) * ofR t))
      (exp (ofR (-(R.ofQ (invSucc 1) * R.lnat n))) * phs (-R.lnat n) t) := exp_add _ _
  have e3 : Eqv (exp (ofR (-(R.ofQ (invSucc 1) * R.lnat n)))) (ofR (xH n)) := exp_ofR _
  exact eqv_trans e1 (eqv_trans e2 (mul_respects e3 (eqv_refl _)))

theorem zsum_dp (t : R) : ∀ N0, Eqv (zsum (sL t) N0) (dsum (fun n => ofR (xH n) * phs (-R.lnat n) t) N0)
  | 0 => npow_phs t 0
  | N0 + 1 => add_respects (zsum_dp t N0) (npow_phs t (N0 + 1))

theorem molL_dp (β : Nat → R) (N : Nat) (t : R) :
    Eqv (molL β N t) (dsum (fun a => ofR (yH β a) * phs (-R.lnat a) t) N) :=
  dsum_congr_le N fun a _ => eqv_trans (mul_respects (eqv_refl _) (npow_phs t a)) (ofR_mul_assoc _ _ _)

theorem quad_alg3 (x ya yb : R) (P Q S : Cx) :
    Eqv ((ofR x * P) * ((ofR ya * Q) * (ofR yb * S))) (ofR (x * (ya * yb)) * (P * (Q * S))) := by
  refine eqv_trans (mul_respects (eqv_refl _) (swap4C _ _ _ _)) (eqv_trans (swap4C _ _ _ _) (mul_respects ?_ (eqv_refl _)))
  exact eqv_trans (mul_respects (eqv_refl _) (ofR_mul_real _ _ |> eqv_symm)) (eqv_symm (ofR_mul_real _ _))

/-- **`ζ-head × φ² = G₃`** on the line. -/
theorem g3_eq (β : Nat → R) (N0 N : Nat) (t : R) :
    Eqv (zsum (wLine t + wLine t) N0 * (molL β N t * molL β N t)) (G3 xH (yH β) N0 N t) := by
  have h0 : Eqv (zsum (wLine t + wLine t) N0 * (molL β N t * molL β N t))
      (dsum (fun n => ofR (xH n) * phs (-R.lnat n) t) N0 *
        (dsum (fun a => ofR (yH β a) * phs (-R.lnat a) t) N * dsum (fun a => ofR (yH β a) * phs (-R.lnat a) t) N)) :=
    mul_respects (eqv_trans (zsum_respects (wLine_two t) N0) (zsum_dp t N0)) (mul_respects (molL_dp β N t) (molL_dp β N t))
  have h1 := dsum_prod (fun a => ofR (yH β a) * phs (-R.lnat a) t) (fun a => ofR (yH β a) * phs (-R.lnat a) t) N N
  have h2 := dsum_prod (fun n => ofR (xH n) * phs (-R.lnat n) t)
    (fun a => dsum (fun b => (ofR (yH β a) * phs (-R.lnat a) t) * (ofR (yH β b) * phs (-R.lnat b) t)) N) N0 N
  refine eqv_trans h0 (eqv_trans (mul_respects (eqv_refl _) h1) (eqv_trans h2 (dsum_congr_le N0 fun n _ => dsum_congr_le N fun a _ => ?_)))
  refine eqv_trans (eqv_symm (dsum_cmul (ofR (xH n) * phs (-R.lnat n) t)
    (fun b => (ofR (yH β a) * phs (-R.lnat a) t) * (ofR (yH β b) * phs (-R.lnat b) t)) N)) (dsum_congr_le N fun b _ => ?_)
  refine eqv_trans (quad_alg3 _ _ _ _ _ _) (mul_respects (eqv_refl _) ?_)
  have hp1 := phs_mul (-R.lnat a) (-R.lnat b) t
  have hp2 := phs_mul (-R.lnat n) (-R.lnat a + -R.lnat b) t
  have hr : R.Eqv (-R.lnat n + (-R.lnat a + -R.lnat b)) (th3 n a b) :=
    RE.eqv [R.lnat n, R.lnat a, R.lnat b] (e1 := .add (.neg (.var 0)) (.add (.neg (.var 1)) (.neg (.var 2))))
      (e2 := .neg (.add (.add (.var 0) (.var 1)) (.var 2))) fun _ => by qfm
  exact eqv_trans (mul_respects (eqv_refl _) hp1) (eqv_trans hp2 (phs_resp' hr t))

/-- **The pointwise chain, abstractly**: `|Re F_K − 2PE·H| ≤ ε₁ + PE(ε₂ + ε₃)`. -/
theorem low_alg {FK Ft Top Bot : Cx} {P E Ei Hre e1 e2 e3 : R} (hP : R.Le (R.ofQ 0) P) (hE : R.Le (R.ofQ 0) E)
    (hEEi : R.Eqv (E * Ei) (R.ofQ 1)) (h1 : R.Le (norm (FK + -Ft)) e1) (h2 : Eqv Ft (ofR P * Top))
    (h3 : R.Le (norm (ofR Ei * Top + -Bot)) e2) (h4 : R.Le (R.abs (Bot.re + -(Hre + Hre))) e3) :
    R.Le (R.abs (FK.re + -(P * E * (Hre + Hre)))) (e1 + P * E * (e2 + e3)) := by
  have hPE : R.Le (R.ofQ 0) (P * E) := R.mul_nonneg hP hE
  -- `Re F_t = P·E·Re(e^{−ty/2}Top)`
  have eT : R.Eqv Ft.re (P * E * (ofR Ei * Top).re) := by
    refine R.eqv_trans h2.1 ?_
    have e0 : R.Eqv Top.re (E * (ofR Ei * Top).re) := by
      refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ofR_mul_re Ei Top)))
      refine R.eqv_trans ?_ (RE.eqv [E, Ei, Top.re] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        fun _ => by qfm)
      exact R.eqv_trans (RE.eqv [Top.re] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun _ => by qfm)
        (R.mul_respects (R.eqv_symm hEEi) (R.eqv_refl _))
    refine R.eqv_trans (ofR_mul_re P Top) (R.eqv_trans (R.mul_respects (R.eqv_refl _) e0) ?_)
    exact RE.eqv [P, E, (ofR Ei * Top).re] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      fun _ => by qfm
  have hd2 : R.Le (R.abs ((ofR Ei * Top).re + -Bot.re)) e2 := R.le_trans (R.le_of_eqv (R.abs_respects (re_sub _ _))) (R.le_trans (abs_re_le _) h3)
  have hd : R.Le (R.abs ((ofR Ei * Top).re + -(Hre + Hre))) (e2 + e3) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [(ofR Ei * Top).re, Bot.re, Hre + Hre]
      (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun _ => by qfm)))
      (R.le_trans (R.abs_add_le _ _) (R.add_le_add hd2 h4))
  have hF : R.Le (R.abs (FK.re + -Ft.re)) e1 := R.le_trans (R.le_of_eqv (R.abs_respects (re_sub _ _))) (R.le_trans (abs_re_le _) h1)
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [FK.re, Ft.re, P * E, (ofR Ei * Top).re, Hre + Hre]
    (e1 := .add (.var 0) (.neg (.mul (.var 2) (.var 4))))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.mul (.var 2) (.var 4))))) fun _ => by qfm)))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add hF ?_))
  refine R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects eT (R.eqv_refl _)))) ?_
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [P * E, (ofR Ei * Top).re, Hre + Hre]
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) fun _ => by qfm))) ?_
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg hPE) (R.eqv_refl _))))
    (R.mul_le_mul_left' hPE hd)

/-- **From `|a − b| ≤ e` to `|a| ≥ |b| − e`.** -/
theorem abs_lb {a b e : R} (h : R.Le (R.abs (a + -b)) e) : R.Le (R.abs b + -e) (R.abs a) := by
  have h1 : R.Le (R.abs b) (R.abs a + R.abs (a + -b)) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a, b] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
      fun _ => by qfm))) (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_neg_eqv _))))
  refine R.le_trans (R.add_le_add h1 (R.neg_le_neg h)) (R.le_trans (R.add_le_add (R.le_refl _) (R.le_refl _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs a, R.abs (a + -b)] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
    (e2 := .var 0) fun _ => by qfm)) (R.le_refl _)

/-- **The pointwise lower bound**: `|Re F_K(t)| ≥ ¼κ₀·|G₃(t)| − (ε₁ + B_φE(ε₂+ε₃) + ½κ₀B_φE_z)`, from the kernel identity
  (`h1`–`h4`), `|Re∫H e^{itx/2}| ≥ ¼‖Γ‖‖ζ‖` (`h5`), Stirling (`h6`), the ζ-head (`h7`) and size bounds (`h8`, `h9`). -/
theorem low_pt (β : Nat → R) (N0 N : Nat) (t : R) {FK Ft Top Bot : Cx} {Hre e1 e2 e3 κ0 Ez Bφ Em yr : R}
    (h1 : R.Le (norm (FK + -Ft)) e1) (h2 : Eqv Ft (ofR (normSq (molL β N t)) * Top))
    (h3 : R.Le (norm (ofR (R.exp (-(R.ofQ (invSucc 1) * t * yr))) * Top + -Bot)) e2) (h4 : R.Le (R.abs (Bot.re + -(Hre + Hre))) e3)
    (h5 : R.Le (R.ofQ (invSucc 3) * (norm (zGam t) * norm (zLine t))) (R.abs Hre))
    (hκ : R.Le (R.ofQ 0) κ0) (h6 : R.Le κ0 (R.exp (R.ofQ (invSucc 1) * t * yr) * norm (zGam t)))
    (h7 : R.Le (norm (zLine t + -zsum (wLine t + wLine t) N0)) Ez)
    (h8 : R.Le (normSq (molL β N t)) Bφ) (h9 : R.Le (R.exp (R.ofQ (invSucc 1) * t * yr)) Em)
    (he2 : R.Le (R.ofQ 0) (e2 + e3)) (hEz : R.Le (R.ofQ 0) Ez) :
    R.Le (R.ofQ (invSucc 3) * κ0 * norm (G3 xH (yH β) N0 N t) + -(e1 + Bφ * Em * (e2 + e3) + R.ofQ (invSucc 1) * κ0 * (Bφ * Ez)))
      (R.abs FK.re) := by
  iset P := normSq (molL β N t) with hPdef
  iset E := R.exp (R.ofQ (invSucc 1) * t * yr) with hEdef
  have hP : R.Le (R.ofQ 0) P := normSq_nonneg _
  have hE : R.Le (R.ofQ 0) E := R.exp_nonneg _
  have hEEi : R.Eqv (E * R.exp (-(R.ofQ (invSucc 1) * t * yr))) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ (invSucc 1) * t * yr]
      (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun _ => by qfm)) R.exp_zero)
  have hA := low_alg hP hE hEEi h1 h2 h3 h4
  have hB := abs_lb hA
  -- `|2PE·H| ≥ ½κ₀·P·‖ζ‖`
  have hnZ0 : R.Le (R.ofQ 0) (norm (zLine t)) := norm_nonneg _
  have hc1 : R.Le (R.ofQ (invSucc 1) * κ0 * (P * norm (zLine t))) (R.abs (P * E * (Hre + Hre))) := by
    have e : R.Eqv (R.abs (P * E * (Hre + Hre))) (P * E * (R.abs Hre + R.abs Hre)) := by
      refine R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.mul_nonneg hP hE)) ?_)
      exact R.eqv_trans (R.abs_respects (RE.eqv [Hre] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun _ => by qfm))
        (R.eqv_trans (R.abs_mul_eqv _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide)))
          (R.eqv_refl _)) (RE.eqv [R.abs Hre] (e1 := .mul (.const (mq 2)) (.var 0)) (e2 := .add (.var 0) (.var 0)) fun _ => by qfm)))
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
    have hH2 := R.add_le_add h5 h5
    refine R.le_trans ?_ (R.mul_le_mul_left' (R.mul_nonneg hP hE) hH2)
    have hk := R.mul_le_mul_left' (R.mul_nonneg hP hnZ0) h6
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hk) (R.le_of_eqv ?_))
    · exact RE.eqv [κ0, P, norm (zLine t)] (e1 := .mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.var 1) (.var 2)) (.var 0))) fun _ => by qfm
    · exact RE.eqv [P, norm (zLine t), E, norm (zGam t)]
        (e1 := .mul (.const (invSucc 1)) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))
        (e2 := .mul (.mul (.var 0) (.var 2)) (.add (.mul (.const (invSucc 3)) (.mul (.var 3) (.var 1))) (.mul (.const (invSucc 3)) (.mul (.var 3) (.var 1)))))
        fun _ => by qfm
  -- `P‖ζ‖ ≥ ½|G₃| − P·E_z`
  have hzs : R.Le (norm (zsum (wLine t + wLine t) N0) + -Ez) (norm (zLine t)) := by
    have hq : R.Le (norm (zsum (wLine t + wLine t) N0)) (norm (zLine t) + norm (zLine t + -zsum (wLine t + wLine t) N0)) := by
      refine R.le_trans (R.le_of_eqv (norm_respects (show Eqv (zsum (wLine t + wLine t) N0)
        (zLine t + -(zLine t + -zsum (wLine t + wLine t) N0)) from ⟨RE.eqv [(zLine t).re, (zsum (wLine t + wLine t) N0).re]
          (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun _ => by qfm,
          RE.eqv [(zLine t).im, (zsum (wLine t + wLine t) N0).im]
          (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun _ => by qfm⟩)))
        (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _))))
    refine R.le_trans (R.add_le_add hq (R.neg_le_neg h7)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_refl _))) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (zLine t), norm (zLine t + -zsum (wLine t + wLine t) N0)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun _ => by qfm)) (R.le_refl _)
  have hG : R.Le (norm (G3 xH (yH β) N0 N t)) (R.ofQ (mq 2) * (P * norm (zsum (wLine t + wLine t) N0))) := by
    refine R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (g3_eq β N0 N t)))) (R.le_trans (norm_mul_le _ _) ?_)
    refine R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (R.le_trans (norm_mul_le _ _) (nsq_ge_half _))) (R.le_of_eqv ?_)
    exact RE.eqv [norm (zsum (wLine t + wLine t) N0), P] (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1)))
      (e2 := .mul (.const (mq 2)) (.mul (.var 1) (.var 0))) fun _ => by qfm
  have hPz : R.Le (R.ofQ (invSucc 1) * norm (G3 xH (yH β) N0 N t) + -(Bφ * Ez)) (P * norm (zLine t)) := by
    refine R.le_trans (R.add_le_add (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hG) (R.le_of_eqv
      (RE.eqv [P * norm (zsum (wLine t + wLine t) N0)] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0)
        fun _ => by qfm))) (R.neg_le_neg (R.mul_le_mul_nonneg h8 hEz))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [P, norm (zsum (wLine t + wLine t) N0), Ez]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2))))
      fun _ => by qfm)) (R.mul_le_mul_left' hP hzs)
  -- assemble
  have hPE : R.Le (P * E * (e2 + e3)) (Bφ * Em * (e2 + e3)) :=
    R.mul_le_mul_nonneg (rmul_le2 h8 h9 (R.le_trans hP h8) hE) he2
  refine R.le_trans ?_ hB
  refine R.le_trans ?_ (R.add_le_add (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hκ) hPz) hc1)
    (R.neg_le_neg (R.add_le_add (R.le_refl e1) hPE)))
  exact R.le_of_eqv (RE.eqv [κ0, norm (G3 xH (yH β) N0 N t), Bφ * Ez, e1, Bφ * Em * (e2 + e3)]
    (e1 := .add (.mul (.mul (.const (invSucc 3)) (.var 0)) (.var 1)) (.neg (.add (.add (.var 3) (.var 4)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 2)))))
    (e2 := .add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.add (.mul (.const (invSucc 1)) (.var 1)) (.neg (.var 2)))) (.neg (.add (.var 3) (.var 4))))
    fun _ => by qfm)

end Cx

end TDLean.Constructive
