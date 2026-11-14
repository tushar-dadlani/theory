/-
  TDLean.Constructive.CxHoleConvB -- **convexity in a hole from a hole certificate**: the polynomial model of a
  `Cx.HoleCert` bounds `ξ′` from below and `ξ`, `ξ″` from above on a small disc, and one Boolean check then gives the
  convexity expression `Re (ξ″·conj ξ) + |ξ′|² ≥ 0` there, hence every zero in the disc is on the line
  (no hypothesis beyond the certificate; RH stays open).

  * `Cx.pderQ`, **`Cx.pderQ_spec`**: the formal derivative on rational coefficient lists, evaluated like the formal
    derivative `Cx.pder` of the complex list. `Cx.lowP`, `Cx.lowP_spec`: a lower bound of a polynomial on a ball.
  * `Cx.HoleCert.model`: `‖ξ(w) − P(w − c)‖ ≤ 1/K` on `‖w − c‖ ≤ 1/4`, from `Cx.HoleCert.FE_small`.
  * **`Cx.cauchy_step`** (generic): a model `‖G − p(· − c)‖ ≤ 1/(A+1)` on `‖w − c‖ ≤ R₀` gives
    `‖G′ − p′(· − c)‖ ≤ 384/(A+1)` on `‖x − c‖ ≤ R₀ − dbR 47` (Cauchy's estimate `Cx.deriv_err_pt` at index 47).
  * `Cx.HoleCert.dmodel`, `Cx.HoleCert.ddmodel`: the models of `ξ′` and of `ξ″` (`Cx.xidEnt`), from two steps.
  * **`Cx.holeConvChk H ρ`**, **`Cx.HoleCert.conv_hole`**, **`Cx.HoleCert.conv_line`**: the check
    `2·U₂·U₀ ≤ L²` with `L = lowPQ ρ (P′) − 384/K`, `U₀ = bndP ρ P + 1/K`, `U₂ = bndP ρ (P″) + 384²/K` gives convexity
    on `‖z − c‖ ≤ ρ` (`Cx.conv_of_bounds`) and so every zero of `ξ` in that disc is on the line
    (`Cx.hole_conv_line`, W806). This replaces injectivity (`Cx.inj_line`) by convexity as the hole argument.

  Measured (2026-11-14), for the hole certificate `Cx.H1` of the first zero (`CxXiLine`, radius `rH ≈ 0.0127`):
  `lowPQ rH P′ ≈ 2.68·10⁻³`, `bndP rH P ≈ 3.6·10⁻⁵`, `bndP rH P″ ≈ 6.5·10⁻³`, but `K = 48000`, so the Cauchy loss
  `384/K ≈ 8·10⁻³` exceeds `‖ξ′‖` and **the check fails**. The model allows `K` up to about `8·10⁴` only. With
  optimal Cauchy constants (`‖e′‖ ≤ E/R`, `‖e″‖ ≤ 2E/R²`) the check would pass with a margin of about 8; the
  constants of `Cx.deriv_err_pt` and of the Taylor coefficients (`(m+1)ⁿ` for a disc of radius `3/(m+1)`) lose a
  factor of about 24 per derivative. So no instance is proved here.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHoleConv
import TDLean.Constructive.CxXiHole
import TDLean.Constructive.CxZetaTileD

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Rational derivatives and lower bounds -/

/-- **The formal derivative of a rational coefficient list**: `(c + x P)' = P + x P'`. -/
def pderQ : List CQ → List CQ
  | [] => []
  | _ :: P => addP P (qc0 :: pderQ P)

theorem pderQ_spec : ∀ (p : List CQ) (v : Cx), Eqv (peval (pder (p.map cqc)) v) (evalP (pderQ p) v)
  | [], _ => eqv_refl _
  | a :: P, v => by
    have e1 := peval_padd (P.map cqc) (ofR (R.ofQ 0) :: pder (P.map cqc)) v
    have e2 := evalP_add P (qc0 :: pderQ P) v
    have e3 := evalP_zcons (pderQ P) v
    have ih := pderQ_spec P v
    refine eqv_trans e1 (eqv_trans ?_ (eqv_symm (eqv_trans e2 (add_respects (eqv_refl _) e3))))
    exact add_respects (eqv_symm (evalP_peval P v)) (eqv_trans (zadd_alg _) (mul_respects (eqv_refl _) ih))

/-- A lower bound of `‖p(v)‖` on `‖v‖ ≤ r`. -/
def lowPQ (r : Q) : List CQ → Q
  | [] => 0
  | c :: cs => qcNrm c + -(r * bndP r cs)

theorem lowPQ_spec {r : Q} {v : Cx} (hv : R.Le (norm v) (R.ofQ r)) :
    ∀ p : List CQ, R.Le (R.ofQ (lowPQ r p)) (norm (evalP p v))
  | [] => norm_nonneg _
  | c :: cs => evalP_lower hv c cs

/-! ## Cauchy's estimate against a polynomial model -/

/-- The radius lost in one step: `dbR 47 = 1/12 + 2/1536`. -/
abbrev hcR : Q := dbR 47

/-- **One Cauchy step against a model**: `‖G − p(· − c)‖ ≤ 1/(A+1)` on `‖w − c‖ ≤ R₀ ≤ 1` gives
  `‖G′ − p′(· − c)‖ ≤ 384/(A+1)` on `‖x − c‖ ≤ ρ` when `ρ + dbR 47 ≤ R₀`. -/
theorem cauchy_step {G G' : Cx → Cx} {S : Nat} {ω : Nat → Nat}
    (hD : HasDerivOnD (Ball S) (fun w _ => G w) (fun w _ => G' w) ω)
    (hGe : ∀ {a b : Cx}, Eqv a b → Eqv (G a) (G b)) (hG'e : ∀ {a b : Cx}, Eqv a b → Eqv (G' a) (G' b))
    {BG BG' : Nat} (hBG : ∀ z, Ball S z → R.Le (norm (G z)) (R.ofQ (mq BG)))
    (hBG' : ∀ z, Ball S z → R.Le (norm (G' z)) (R.ofQ (mq BG')))
    {c : Cx} (hball : ∀ z, R.Le (norm (z + -c)) (R.ofQ 1) → Ball S z)
    (p : List Cx) {A : Nat} {R0 ρ : Q} (hR0 : Q.Le R0 1) (hρ : Q.Le (ρ + hcR) R0)
    (herr : ∀ w, R.Le (norm (w + -c)) (R.ofQ R0) → R.Le (norm (G w + -peval p (w + -c))) (R.ofQ (invSucc A)))
    {x : Cx} (hx : R.Le (norm (x + -c)) (R.ofQ ρ)) :
    R.Le (norm (G' x + -peval (pder p) (x + -c))) (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (47 + 1)) * invSucc A)) := by
  have hnear : ∀ z, DB (ctr (rqa (32 * 47 + 31) x).1 (rqa (32 * 47 + 31) x).2) 47 z →
      R.Le (norm (z + -c)) (R.ofQ R0) := fun z hz =>
    R.le_trans (R.le_of_eqv (norm_respects (CE.eqv [z, x, c] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering)
        (fun v => by cering)))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (db_near hz) hx)
          (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (Q.le_of_eqv_of_le (Q.add_comm _ _) hρ)))))
  have hsub : ∀ z, DB (ctr (rqa (32 * 47 + 31) x).1 (rqa (32 * 47 + 31) x).2) 47 z → Ball S z :=
    fun z hz => hball z (R.le_trans (hnear z hz) (R.ofQ_le hR0))
  have hG := hasDerivOnD_mono (D := Ball S) (D' := DB (ctr (rqa (32 * 47 + 31) x).1 (rqa (32 * 47 + 31) x).2) 47)
    hsub hD
  have key := deriv_err_pt (x := x) hG (fun e => hGe e) (fun e => hG'e e)
    (fun z hz => hBG z (hsub z hz)) (fun z hz => hBG' z (hsub z hz)) c (Rc := 1)
    (fun z hz => R.le_trans (hnear z hz) (R.ofQ_le (Q.le_trans hR0 (by decide))))
    (κ := ofR (R.ofQ 1)) (Cκ := 1) one_bd1 p (A := A)
    (fun w hw => R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (one_mul_eqv' _))))
      (herr w (hnear w (DS_sub _ _ hw))))
  exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (one_mul_eqv' _))))) key

/-! ## The models of `ξ`, `ξ′`, `ξ″` in a hole -/

/-- **The model of `ξ`**: `‖ξ(w) − P(w − c)‖ ≤ 1/(k+1)` on `‖w − c‖ ≤ 1/4`, for `K = k + 1`. -/
theorem HoleCert.model (H : HoleCert) {k : Nat} (hk : H.K = k + 1) {w : Cx}
    (hw : R.Le (norm (w + -H.c)) (R.ofQ (invSucc 3))) :
    R.Le (norm (Xi w + -peval H.PL (w + -H.c))) (R.ofQ (invSucc k)) := by
  have hds : DS H.c 11 w := R.le_trans hw (R.ofQ_le (by unfold Q.Le mq ofInt rho invSucc; decide))
  have h1 := H.FE_small w hds
  have e : R.Eqv (norm (H.FE w)) (R.ofQ (mq H.K) * norm (Xi w + -peval H.PL (w + -H.c))) :=
    R.eqv_trans (H.normK _) (R.mul_respects (R.eqv_refl _) (norm_respects (cm1_alg _ _)))
  have h2 : R.Le (R.ofQ (mq H.K) * norm (Xi w + -peval H.PL (w + -H.c))) (R.ofQ (mq 1)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm e)) h1
  rw [hk] at h2
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (Xi w + -peval H.PL (w + -H.c))] (e1 := .var 0)
    (e2 := .mul (.const (invSucc k)) (.mul (.const (mq (k + 1))) (.var 0))) fun v => by simp only [RE.ev]; qeq))
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg k) h2) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc k)) (.const (mq 1))) (e2 := .const (invSucc k)) fun v => by
        simp only [RE.ev]; qeq)))

theorem HoleCert.ball1 (H : HoleCert) {z : Cx} (hz : R.Le (norm (z + -H.c)) (R.ofQ 1)) : Ball (H.T0 + 1) z :=
  ball_of_near H.zC_ball (R.le_trans hz (R.ofQ_le (by decide)))

/-- The radius of the model of `ξ′`. -/
abbrev hrho1 : Q := invSucc 3 + -hcR
/-- The radius of the model of `ξ″`. -/
abbrev hrho2 : Q := hrho1 + -hcR

/-- **The model of `ξ′`**: `‖ξ′(x) − P′(x − c)‖ ≤ 384/(k+1)` on `‖x − c‖ ≤ ρ₁`. -/
theorem HoleCert.dmodel (H : HoleCert) {k : Nat} (hk : H.K = k + 1) {x : Cx}
    (hx : R.Le (norm (x + -H.c)) (R.ofQ hrho1)) :
    R.Le (norm (Xid x + -evalP (pderQ H.Qs) (x + -H.c))) (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (47 + 1)) * invSucc k)) := by
  have h := cauchy_step (Xi_hasDeriv (H.T0 + 1)).2 (fun e => Xi_respects e) (fun e => Xid_respects e)
    (fun z hz => Xi_bd hz) (fun z hz => Xid_bd hz) (fun z hz => H.ball1 hz) H.PL (by decide)
    (Q.le_of_eqv (show Q.Eqv (hrho1 + hcR) (invSucc 3) by unfold hrho1; qeq)) (fun w hw => H.model hk hw) hx
  exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (pderQ_spec _ _))))) h

/-- `384/(k+1) ≤ 1/(k/384)` for `k + 1 ≥ 384`, written with `j = k/384 − 1`. -/
theorem q384_le (k j : Nat) (hj : 384 * (j + 1) ≤ k + 1) :
    Q.Le (mq (2 * (1 * 2)) * mq (2 * (47 + 1)) * invSucc k) (invSucc j) := by
  unfold Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den]
  push_cast
  omega

/-- **The model of `ξ″`**: `‖ξ″(x) − P″(x − c)‖ ≤ 384/(j+1)` on `‖x − c‖ ≤ ρ₂`, with `384(j+1) ≤ K`. -/
theorem HoleCert.ddmodel (H : HoleCert) {k j : Nat} (hk : H.K = k + 1) (hj : 384 * (j + 1) ≤ k + 1) {x : Cx}
    (hx : R.Le (norm (x + -H.c)) (R.ofQ hrho2)) :
    R.Le (norm (Xidd x + -evalP (pderQ (pderQ H.Qs)) (x + -H.c)))
      (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (47 + 1)) * invSucc j)) := by
  have herr : ∀ w, R.Le (norm (w + -H.c)) (R.ofQ hrho1) →
      R.Le (norm (Xid w + -peval ((pderQ H.Qs).map cqc) (w + -H.c))) (R.ofQ (invSucc j)) := fun w hw =>
    R.le_trans (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl (Xid w))
      (neg_respects (eqv_symm (evalP_peval (pderQ H.Qs) (w + -H.c)))))) (H.dmodel hk hw)) (R.ofQ_le (q384_le k j hj))
  have h := cauchy_step (xidEnt.der (H.T0 + 1)) (fun e => Xid_respects e) (fun e => Xidd_respects e)
    (fun z hz => xidEnt.bF _ z hz) (fun z hz => xidEnt.bF' _ z hz) (fun z hz => H.ball1 hz) ((pderQ H.Qs).map cqc)
    (by decide) (Q.le_of_eqv (show Q.Eqv (hrho2 + hcR) hrho1 by unfold hrho2; qeq)) herr hx
  exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (pderQ_spec _ _))))) h

/-! ## The check and the hole -/

/-- `384/(k+1)` as a rational. -/
abbrev e1Q (k : Nat) : Q := mq (2 * (1 * 2)) * mq (2 * (47 + 1)) * invSucc k

/-- **The convexity check of a hole** of radius `ρ`, for `K = k + 1` and `384(j+1) ≤ k + 1`. -/
def holeConvChk (H : HoleCert) (k j : Nat) (ρ : Q) : Bool :=
  decide (H.K = k + 1) && decide (384 * (j + 1) ≤ k + 1) && decide (Q.Le 0 ρ) && decide (Q.Le ρ hrho2) &&
  decide (Q.Le 0 (lowPQ ρ (pderQ H.Qs) + -e1Q k)) &&
  decide (Q.Le (mq 2 * (bndP ρ (pderQ (pderQ H.Qs)) + e1Q j) * (bndP ρ H.Qs + invSucc k))
    ((lowPQ ρ (pderQ H.Qs) + -e1Q k) * (lowPQ ρ (pderQ H.Qs) + -e1Q k)))

theorem lower_sub {X P : Cx} {a e : Q} (hP : R.Le (R.ofQ a) (norm P)) (he : R.Le (norm (X + -P)) (R.ofQ e)) :
    R.Le (R.ofQ (a + -e)) (norm X) := by
  have t : R.Le (norm P) (norm X + norm (X + -P)) :=
    R.le_trans (R.le_of_eqv (norm_respects (CE.eqv [P, X] (e1 := .var 0)
      (e2 := .add (.var 1) (.neg (.add (.var 1) (.neg (.var 0))))) (fun v => by cering) (fun v => by cering))))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _))))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.le_trans (R.add_le_add hP (R.le_refl _)) ?_)
  refine R.le_trans (R.add_le_add t (R.neg_le_neg he)) (R.le_of_eqv ?_)
  exact RE.eqv [norm X, norm (X + -P), R.ofQ e] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
    (e2 := .var 0) fun v => by simp only [RE.ev]; qeq

theorem upper_add {X P : Cx} {b e : Q} (hP : R.Le (norm P) (R.ofQ b)) (he : R.Le (norm (X + -P)) (R.ofQ e)) :
    R.Le (norm X) (R.ofQ (b + e)) :=
  R.le_trans (R.le_of_eqv (norm_respects (CE.eqv [X, P] (e1 := .var 0)
    (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering))))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hP he) (R.le_of_eqv R.ofQ_add)))

/-- **Convexity in the hole**: under the check, `Re (ξ″·conj ξ) + |ξ′|² ≥ 0` on `‖z − c‖ ≤ ρ`. -/
theorem HoleCert.conv_hole (H : HoleCert) {k j : Nat} {ρ : Q} (hchk : holeConvChk H k j ρ = true) (z : Cx)
    (hz : R.Le (norm (z + -H.c)) (R.ofQ ρ)) :
    R.Le (R.ofQ 0) ((Xidd z * conj (Xi z)).re + normSq (Xid z)) := by
  simp only [holeConvChk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hk, hj⟩, hρ0⟩, hρ2⟩, hL0⟩, hc⟩ := hchk
  have hz2 : R.Le (norm (z + -H.c)) (R.ofQ hrho2) := R.le_trans hz (R.ofQ_le hρ2)
  have hz1 : R.Le (norm (z + -H.c)) (R.ofQ hrho1) :=
    R.le_trans hz2 (R.ofQ_le (Q.le_trans (by decide : Q.Le hrho2 hrho1) (Q.le_refl _)))
  have hz0 : R.Le (norm (z + -H.c)) (R.ofQ (invSucc 3)) := R.le_trans hz1 (R.ofQ_le (by decide))
  have hL : R.Le (R.ofQ (lowPQ ρ (pderQ H.Qs) + -e1Q k)) (norm (Xid z)) :=
    lower_sub (lowPQ_spec hz (pderQ H.Qs)) (H.dmodel hk hz1)
  have hU0 : R.Le (norm (Xi z)) (R.ofQ (bndP ρ H.Qs + invSucc k)) :=
    upper_add (R.le_of_eqv_of_le (norm_respects (eqv_symm (evalP_peval _ _))) (evalP_bound hz H.Qs)) (H.model hk hz0)
  have hU2 : R.Le (norm (Xidd z)) (R.ofQ (bndP ρ (pderQ (pderQ H.Qs)) + e1Q j)) :=
    upper_add (evalP_bound hz _) (H.ddmodel hk hj hz2)
  exact conv_of_bounds hL0 hL hU0 hU2 hc

/-- **The hole by convexity**: under the check, every zero of `ξ` with `‖w − c‖ ≤ ρ` has `Re w = 1/4`. -/
theorem HoleCert.conv_line (H : HoleCert) {k j : Nat} {ρ : Q} (hchk : holeConvChk H k j ρ = true) {w : Cx}
    (hw : R.Le (norm (w + -H.c)) (R.ofQ ρ)) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) :=
  hole_conv_line H.c_re (fun z _ hz => H.conv_hole hchk z hz) hw h0

end Cx

end TDLean.Constructive
