/-
  TDLean.Constructive.CxLExpl5 -- **W1368: `Λ′/Λ = log(N/π) + ψ(w) − 2 Σ χ(n)Λ(n)n^{−2w}` on the right half-plane**
  (move 21, explicit formula, step E4).

  UNCONDITIONAL. For an even real character `χ` mod `N = P + 1` (the hypotheses of `Cx.LamChi_eq`), on
  `Cx.LDr j S`: `Re w ≥ 1/2 + 1/(2j+2) + 1/(2j+2)`, `‖w‖ ≤ S`:
  * `Cx.expc_der`: `w ↦ e^{−wc}` has derivative `−c e^{−wc}` (as for `π^{−w}`, `Cx.Ex_holo`);
  * `Cx.lz_der`: `w ↦ L(2w, χ)` (`Cx.lchS` at `2w`) has derivative `2L′(2w, χ)` (`Cx.lch_hasDeriv`, `Cx.dblD`);
  * `Cx.PL`/`Cx.PLD`: `P(w) = e^{−w(log π − log N)} Γ(w) L(2w, χ)` and its product-rule derivative
    (`Cx.PL_der`, with `Cx.Gam_hasDeriv`);
  * `Cx.lamE_PL`: the entire data `Λ` (`Cx.lamEnt`) equals `P` on `LD` (`Cx.LamChi_eq`), so by uniqueness of
    derivatives **`Λ′ = P′`** there (`Cx.lamE'_PL`, `Cx.deriv_agree`);
  * **`Cx.lam_logd_right`**: `Λ′/Λ(w) = −(log π − log N) + Γ′/Γ(w) + 2·L′/L(2w, χ)`, and with W1367
    **`Cx.lam_logd_arith`**: `Λ′/Λ(w) = log(N/π) + ψ(w) − 2 Σ χ(n)Λ(n)n^{−2w}`, given that `e^{−wc}`, `Γ(w)` and
    `L(2w, χ)` are apart from `0` (as they are on this half-plane).
  This is the right edge of the explicit-formula contour written through the arithmetic data.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl4
import TDLean.Constructive.CxLExpl2
import TDLean.Constructive.CxXiLogd
import TDLean.Constructive.CxLMellin4

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The domain -/

/-- `Re w ≥ 1/2 + 1/(2j+2) + 1/(2j+2)`, `‖w‖ ≤ S`. -/
abbrev LDr (j S : Nat) (w : Cx) : Prop :=
  R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re ∧ R.Le (norm w) (R.ofQ (mq S))

theorem LDr_respects {j S : Nat} {a b : Cx} (e : Eqv a b) (ha : LDr j S a) : LDr j S b :=
  ⟨R.le_trans ha.1 (R.le_of_eqv e.1), R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha.2⟩

theorem LDr_gd {j S : Nat} {w : Cx} (h : LDr j S w) : GD 1 S w := ⟨zstrip_of h.1, h.2⟩

/-! ## `e^{−wc}` -/

theorem expc_der (c : Cx) (S : Nat) : ∃ ω, HasDerivOnD (fun z => R.Le (norm z) (R.ofQ (mq S)))
    (fun z _ => exp (-(z * c))) (fun z _ => exp (-(z * c)) * -(ofR (R.ofQ 1) * c)) ω := by
  have hKE : ∀ z (hz : R.Le (norm z) (R.ofQ (mq S))), R.Le (norm (-((z + ofR (R.ofQ 0)) * c)))
      (R.ofQ (mq ((S + cxM (ofR (R.ofQ 0))) * cxM c))) := fun z hz =>
    bd_neg (bd_mul (bd_add hz (norm_le_cxM _)) (norm_le_cxM _))
  have h0 := compD (D := fun z => R.Le (norm z) (R.ofQ (mq S)))
    (E := fun z => R.Le (norm z) (R.ofQ (mq ((S + cxM (ofR (R.ofQ 0))) * cxM c))))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (exp_hasDerivOnD _)
    (fun e => exp_respects e) (affcD (ofR (R.ofQ 0)) c) hKE
    (B := 2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM c) + cxM (-(ofR (R.ofQ 1) * c)))
    (fun z hz => R.le_mq_up (norm_exp_ball (hKE z hz)) (Nat.le_add_right _ _))
    (fun _ _ => R.le_mq_up (norm_le_cxM _) (Nat.le_add_left _ _))
  exact ⟨_, hasDerivOnD_congrG (hasDerivOnD_congr h0 (fun z _ => exp_respects (sh_ex_alg z _)))
    (G' := fun z _ => exp (-(z * c)) * -(ofR (R.ofQ 1) * c))
    (fun z _ => mul_respects (exp_respects (sh_ex_alg z _)) (eqv_refl _))⟩

abbrev expcB (c : Cx) (S : Nat) : Nat := 2 * eB ((S + cxM (ofR (R.ofQ 0))) * cxM c)

theorem expc_bd (c : Cx) {S : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq S))) :
    R.Le (norm (exp (-(z * c)))) (R.ofQ (mq (expcB c S))) :=
  R.le_of_eqv_of_le (norm_respects (exp_respects (eqv_symm (sh_ex_alg z _))))
    (norm_exp_ball (bd_neg (bd_mul (bd_add hz (norm_le_cxM _)) (norm_le_cxM _))))

/-! ## `L(2w, χ)` -/

section
variable {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (j : Nat)

theorem lchS_resp : ∀ x y (hx : ZHalf j x) (hy : ZHalf j y), Eqv x y → Eqv (lchS ha j x hx) (lchS ha j y hy) :=
  fun _ _ _ _ e => dLim_congr _ _ fun n => mul_respects (eqv_refl _) (npow_respects e n)

theorem lchS'_resp : ∀ x y (hx : ZHalf j x) (hy : ZHalf j y), Eqv x y →
    Eqv (lchS' ha j x hx) (lchS' ha j y hy) :=
  fun _ _ _ _ e => dLim_congr _ _ fun n => mul_respects (eqv_refl _) (gterm_respects e n)

theorem lz_der (S : Nat) : ∃ ω, HasDerivOnD (LDr j S) (fun w hw => lchS ha j (w + w) (zhalf_of hw.1))
    (fun w hw => lchS' ha j (w + w) (zhalf_of hw.1) * ofR (R.ofQ 2)) ω :=
  ⟨_, dblD (D := LDr j S) (E := ZHalf j) (fun e ha => R.le_trans ha (R.le_of_eqv e.1))
    (fun w hw => zhalf_of hw.1) (lch_hasDeriv ha j) (lchS_resp ha j)⟩

abbrev lzB (j : Nat) : Nat := (1 * 2) * (2 * j + 1 + 2) + 2
abbrev lzB' (j : Nat) : Nat := ((2 * (8 * j + 8)) * (2 * j + 1 + 2) + 2) * 2

theorem lz_bd {s : Cx} (hs : ZHalf j s) : R.Le (norm (lchS ha j s hs)) (R.ofQ (mq (lzB j))) := dLim_bd _

theorem lz'_bd {s : Cx} (hs : ZHalf j s) :
    R.Le (norm (lchS' ha j s hs * ofR (R.ofQ 2))) (R.ofQ (mq (lzB' j))) :=
  bd_mul (dLim_bd _) norm_two_le

/-! ## The product `P(w) = e^{−wc} Γ(w) L(2w)` and its derivative -/

/-- `P(w) = e^{−wc} (Γ(w) L(2w))`. -/
abbrev PL (c : Cx) (S : Nat) (w : Cx) (hw : LDr j S w) : Cx :=
  exp (-(w * c)) * (Gam 1 S w (LDr_gd hw).1 (LDr_gd hw).2 * lchS ha j (w + w) (zhalf_of hw.1))

/-- `P′(w)` by the product rule. -/
abbrev PLD (c : Cx) (S : Nat) (w : Cx) (hw : LDr j S w) : Cx :=
  exp (-(w * c)) * -(ofR (R.ofQ 1) * c) * (Gam 1 S w (LDr_gd hw).1 (LDr_gd hw).2 * lchS ha j (w + w) (zhalf_of hw.1)) +
    exp (-(w * c)) * (GamD 1 S w (LDr_gd hw).1 (LDr_gd hw).2 * lchS ha j (w + w) (zhalf_of hw.1) +
      Gam 1 S w (LDr_gd hw).1 (LDr_gd hw).2 * (lchS' ha j (w + w) (zhalf_of hw.1) * ofR (R.ofQ 2)))

theorem PL_der (c : Cx) (S : Nat) : ∃ ω, HasDerivOnD (LDr j S) (PL ha j c S) (PLD ha j c S) ω := by
  obtain ⟨ωE, hE0⟩ := expc_der c S
  have hE := hasDerivOnD_mono (D := fun z => R.Le (norm z) (R.ofQ (mq S))) (D' := LDr j S) (fun _ h => h.2) hE0
  have hG := hasDerivOnD_mono (D := GD 1 S) (D' := LDr j S) (fun _ hw => LDr_gd hw) (Gam_hasDeriv 1 S)
  obtain ⟨ωZ, hZ⟩ := lz_der ha j S
  have hGZ := mulD hG hZ (BF := GamB 1 S) (BF' := GamDB 1 S) (BG := lzB j) (BG' := lzB' j)
    (fun z hz => Gam_le _ _) (fun z hz => GamD_le _ _) (fun z hz => lz_bd ha j _) (fun z hz => lz'_bd ha j _)
  have h := mulD hE hGZ (BF := expcB c S) (BF' := expcB c S * cxM (-(ofR (R.ofQ 1) * c)))
    (BG := GamB 1 S * lzB j) (BG' := GamDB 1 S * lzB j + GamB 1 S * lzB' j)
    (fun z hz => expc_bd c hz.2) (fun z hz => bd_mul (expc_bd c hz.2) (norm_le_cxM _))
    (fun z hz => bd_mul (Gam_le _ _) (lz_bd ha j _))
    (fun z hz => bd_add (bd_mul (GamD_le _ _) (lz_bd ha j _)) (bd_mul (Gam_le _ _) (lz'_bd ha j _)))
  exact ⟨_, h⟩

/-! ## The logarithmic derivative of `P` -/

theorem pl1_alg (E c G g Z z x y u : Cx) :
    Eqv ((E * -(ofR (R.ofQ 1) * c) * (G * Z) + E * (g * Z + G * (z * ofR (R.ofQ 2)))) * (x * (y * u)))
      (E * x * (G * y) * (Z * u) * -(ofR (R.ofQ 1) * c) + E * x * (Z * u) * (g * y) +
        E * x * (G * y) * (z * u) * ofR (R.ofQ 2)) :=
  CE.eqv [E, c, G, g, Z, z, x, y, u]
    (e1 := .mul (.add (.mul (.mul (.var 0) (.neg (.mul (.const 1) (.var 1)))) (.mul (.var 2) (.var 4)))
        (.mul (.var 0) (.add (.mul (.var 3) (.var 4)) (.mul (.var 2) (.mul (.var 5) (.const 2))))))
      (.mul (.var 6) (.mul (.var 7) (.var 8))))
    (e2 := .add (.add (.mul (.mul (.mul (.mul (.var 0) (.var 6)) (.mul (.var 2) (.var 7))) (.mul (.var 4) (.var 8)))
        (.neg (.mul (.const 1) (.var 1))))
      (.mul (.mul (.mul (.var 0) (.var 6)) (.mul (.var 4) (.var 8))) (.mul (.var 3) (.var 7))))
      (.mul (.mul (.mul (.mul (.var 0) (.var 6)) (.mul (.var 2) (.var 7))) (.mul (.var 5) (.var 8))) (.const 2)))
    (fun v => by cering) (fun v => by cering)

theorem pl2_alg (c g z y u : Cx) :
    Eqv (ofR (R.ofQ 1) * ofR (R.ofQ 1) * ofR (R.ofQ 1) * -(ofR (R.ofQ 1) * c) +
        ofR (R.ofQ 1) * ofR (R.ofQ 1) * (g * y) + ofR (R.ofQ 1) * ofR (R.ofQ 1) * (z * u) * ofR (R.ofQ 2))
      (-(ofR (R.ofQ 1) * c) + g * y + z * u * ofR (R.ofQ 2)) :=
  CE.eqv [c, g, z, y, u]
    (e1 := .add (.add (.mul (.mul (.mul (.const 1) (.const 1)) (.const 1)) (.neg (.mul (.const 1) (.var 0))))
        (.mul (.mul (.const 1) (.const 1)) (.mul (.var 1) (.var 3))))
      (.mul (.mul (.mul (.const 1) (.const 1)) (.mul (.var 2) (.var 4))) (.const 2)))
    (e2 := .add (.add (.neg (.mul (.const 1) (.var 0))) (.mul (.var 1) (.var 3))) (.mul (.mul (.var 2) (.var 4))
      (.const 2)))
    (fun v => by cering) (fun v => by cering)

theorem pl3_alg (E G Z x y u : Cx) : Eqv (E * (G * Z) * (x * (y * u))) (E * x * (G * y) * (Z * u)) :=
  CE.eqv [E, G, Z, x, y, u] (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.mul (.var 4)
      (.var 5))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
    (fun v => by cering) (fun v => by cering)

theorem PL_inv (c : Cx) (S : Nat) {w : Cx} (hw : LDr j S w) (aE : Apart0 (exp (-(w * c))))
    (aG : Apart0 (Gam 1 S w (LDr_gd hw).1 (LDr_gd hw).2)) (aZ : Apart0 (lchS ha j (w + w) (zhalf_of hw.1))) :
    Eqv (PL ha j c S w hw * (inv _ aE * (inv _ aG * inv _ aZ))) (ofR (R.ofQ 1)) :=
  eqv_trans (pl3_alg _ _ _ _ _ _) (eqv_trans (mul_respects (mul_respects (mul_inv _ aE) (mul_inv _ aG))
    (mul_inv _ aZ)) (eqv_trans (mul_respects (one_mul_eqv' _) (eqv_refl _)) (one_mul_eqv' _)))

theorem PLD_div (c : Cx) (S : Nat) {w : Cx} (hw : LDr j S w) (aE : Apart0 (exp (-(w * c))))
    (aG : Apart0 (Gam 1 S w (LDr_gd hw).1 (LDr_gd hw).2)) (aZ : Apart0 (lchS ha j (w + w) (zhalf_of hw.1))) :
    Eqv (PLD ha j c S w hw * (inv _ aE * (inv _ aG * inv _ aZ)))
      (-(ofR (R.ofQ 1) * c) + GamD 1 S w (LDr_gd hw).1 (LDr_gd hw).2 * inv _ aG +
        lchS' ha j (w + w) (zhalf_of hw.1) * inv _ aZ * ofR (R.ofQ 2)) :=
  eqv_trans (pl1_alg _ _ _ _ _ _ _ _ _) (eqv_trans (add_respects (add_respects
    (mul_respects (mul_respects (mul_respects (mul_inv _ aE) (mul_inv _ aG)) (mul_inv _ aZ)) (eqv_refl _))
    (mul_respects (mul_respects (mul_inv _ aE) (mul_inv _ aZ)) (eqv_refl _)))
    (mul_respects (mul_respects (mul_respects (mul_inv _ aE) (mul_inv _ aG)) (eqv_refl _)) (eqv_refl _)))
    (pl2_alg _ _ _ _ _))

end

/-! ## `Λ = P` on the right half-plane, hence `Λ′ = P′` -/

/-- The exponent `c = log π − log N`. -/
abbrev cPN (P : Nat) : Cx := ofR R.lpi + -ofR (R.lnat P)

theorem ex2_alg (w L p : Cx) : Eqv (w * L + -(w * p)) (-(w * (p + -L))) :=
  CE.eqv [w, L, p] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .neg (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))) (fun v => by cering) (fun v => by cering)

theorem ex3_alg (A B G Z : Cx) : Eqv (A * ((B * G) * Z)) ((A * B) * (G * Z)) :=
  CE.eqv [A, B, G, Z] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun v => by cering) (fun v => by cering)

section Chi

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)

/-- The coefficients `χ(n)` (shifted: `a(m) = χ(m+1)`). -/
abbrev aN (m : Nat) : Cx := ofZ (vN P v (m + 1))

include hb in
theorem aN_bd : ∀ n, R.Le (norm (aN P v n)) (R.ofQ (mq 1)) :=
  fun n => ofZ_le1 (vN_bd' P v hb (n + 1)).1 (vN_bd' P v hb (n + 1)).2

include h0 hz hev hfib hneg in
/-- **`Λ = P`** on `LDr j S`. -/
theorem lamE_PL {j S : Nat} {w : Cx} (hw : LDr j S w) :
    Eqv (LamE P v hb w) (PL (aN_bd P v hb) j (cPN P) S w hw) := by
  refine eqv_trans (lamE_eq P v hb w hw.2) (eqv_trans (eqv_symm (LamChi_eq P v hb h0 hz hev hfib hneg hw.1 hw.2)) ?_)
  refine eqv_trans (ex3_alg _ _ _ _) (mul_respects ?_ (mul_respects (eqv_refl _) ?_))
  · exact eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (ex2_alg _ _ _))
  · exact dLim_congr _ _ fun _ => eqv_refl _

include h0 hz hev hfib hneg in
/-- **`Λ′ = P′`** on `LDr j (S+1)` at points with `‖w‖ ≤ S`, by uniqueness of derivatives. -/
theorem lamE'_PL {j S : Nat} {w : Cx} (hw : LDr j (S + 1) w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamE' P v hb w) (PLD (aN_bd P v hb) j (cPN P) (S + 1) w hw) := by
  obtain ⟨ω, hPD⟩ := PL_der (aN_bd P v hb) j (cPN P) (S + 1)
  have hL := hasDerivOnD_mono (D := Ball (S + 1)) (D' := LDr j (S + 1)) (fun _ h => h.2) ((lamEnt P v hb).der (S + 1))
  have hsh : ∀ M, 0 ≤ M → LDr j (S + 1) (w + ofR (R.ofQ (invSucc M))) := fun M _ =>
    ⟨R.le_trans hw.1 (R.le_of_eqv_of_le (R.eqv_symm (R.add_zero0 _)) (R.add_le_add (R.le_refl _)
      (R.ofQ_le (invSucc_nonneg M)))), bd_add hS (R.le_of_eqv_of_le (norm_ofR _)
        (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))) (R.ofQ_le (invS_le1 M))))⟩
  exact deriv_agree hL hPD (fun z hzd => lamE_PL P v hb h0 hz hev hfib hneg hzd) hw hsh

include h0 hz hev hfib hneg in
/-- **`Λ′/Λ(w) = −(log π − log N) + Γ′/Γ(w) + 2 L′/L(2w, χ)`** on the right half-plane. -/
theorem lam_logd_right {j S : Nat} {w : Cx} (hw : LDr j (S + 1) w) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (aL : Apart0 (LamE P v hb w)) (aE : Apart0 (exp (-(w * cPN P))))
    (aG : Apart0 (Gam 1 (S + 1) w (LDr_gd hw).1 (LDr_gd hw).2))
    (aZ : Apart0 (lchS (aN_bd P v hb) j (w + w) (zhalf_of hw.1))) :
    Eqv (LamE' P v hb w * inv _ aL)
      (-(ofR (R.ofQ 1) * cPN P) + GamD 1 (S + 1) w (LDr_gd hw).1 (LDr_gd hw).2 * inv _ aG +
        lchS' (aN_bd P v hb) j (w + w) (zhalf_of hw.1) * inv _ aZ * ofR (R.ofQ 2)) := by
  have hY : Eqv (inv _ aL) (inv _ aE * (inv _ aG * inv _ aZ)) :=
    inv_unique (mul_inv _ aL) (eqv_trans (mul_respects (lamE_PL P v hb h0 hz hev hfib hneg hw) (eqv_refl _))
      (PL_inv (aN_bd P v hb) j (cPN P) (S + 1) hw aE aG aZ))
  exact eqv_trans (mul_respects (lamE'_PL P v hb h0 hz hev hfib hneg hw hS) hY)
    (PLD_div (aN_bd P v hb) j (cPN P) (S + 1) hw aE aG aZ)

theorem arith_alg (c g X i : Cx) (h : Eqv X (-(i))) :
    Eqv (c + g + X * ofR (R.ofQ 2)) (c + g + -(i * ofR (R.ofQ 2))) :=
  add_respects (eqv_refl _) (eqv_trans (mul_respects h (eqv_refl _))
    (CE.eqv [i] (e1 := .mul (.neg (.var 0)) (.const 2)) (e2 := .neg (.mul (.var 0) (.const 2)))
      (fun v => by cering) (fun v => by cering)))

theorem neg_of_negmul {Y L : Cx} (h : Eqv Y (-L)) : Eqv L (-Y) :=
  eqv_trans (eqv_symm (negL_alg _)) (neg_respects (eqv_symm h))

include h0 hz hev hfib hneg in
/-- **`Λ′/Λ(w) = log(N/π) + ψ(w) − 2 Σ χ(n)Λ(n)n^{−2w}`** on the right half-plane (`ψ = Γ′/Γ`), for completely
multiplicative `χ`. -/
theorem lam_logd_arith (hcm : LchCM (aN P v)) {j S : Nat} {w : Cx} (hw : LDr j (S + 1) w)
    (hS : R.Le (norm w) (R.ofQ (mq S)))
    (aL : Apart0 (LamE P v hb w)) (aE : Apart0 (exp (-(w * cPN P))))
    (aG : Apart0 (Gam 1 (S + 1) w (LDr_gd hw).1 (LDr_gd hw).2))
    (aZ : Apart0 (lchS (aN_bd P v hb) j (w + w) (zhalf_of hw.1))) :
    Eqv (LamE' P v hb w * inv _ aL)
      (-(ofR (R.ofQ 1) * cPN P) + GamD 1 (S + 1) w (LDr_gd hw).1 (LDr_gd hw).2 * inv _ aG +
        -(dLim (lamTa (aN P v) (w + w)) (lamTa_bound (aN_bd P v hb) (zhalf_of hw.1)) * ofR (R.ofQ 2))) := by
  have hD := lamChi_logd_div (aN_bd P v hb) hcm (zhalf_of hw.1) aZ
  have hX : Eqv (lchS' (aN_bd P v hb) j (w + w) (zhalf_of hw.1) * inv _ aZ)
      (-(dLim (lamTa (aN P v) (w + w)) (lamTa_bound (aN_bd P v hb) (zhalf_of hw.1)))) :=
    eqv_trans (eqv_symm (negL_alg _)) (neg_respects (eqv_trans (eqv_symm (xl4_alg _ _)) (eqv_symm hD)))
  exact eqv_trans (lam_logd_right P v hb h0 hz hev hfib hneg hw hS aL aE aG aZ) (arith_alg _ _ _ _ hX)

end Chi

/-- **`Λ′/Λ(w) = log(5/π) + ψ(w) − 2 Σ χ₅(n)Λ(n)n^{−2w}`** for the Legendre symbol mod 5. -/
theorem lam_logd_chi5 {j S : Nat} {w : Cx} (hw : LDr j (S + 1) w) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (aL : Apart0 (LamE 4 chi5v chi5_bd w)) (aE : Apart0 (exp (-(w * cPN 4))))
    (aG : Apart0 (Gam 1 (S + 1) w (LDr_gd hw).1 (LDr_gd hw).2))
    (aZ : Apart0 (lchS (aN_bd 4 chi5v chi5_bd) j (w + w) (zhalf_of hw.1))) :
    Eqv (LamE' 4 chi5v chi5_bd w * inv _ aL)
      (-(ofR (R.ofQ 1) * cPN 4) + GamD 1 (S + 1) w (LDr_gd hw).1 (LDr_gd hw).2 * inv _ aG +
        -(dLim (lamTa (aN 4 chi5v) (w + w)) (lamTa_bound (aN_bd 4 chi5v chi5_bd) (zhalf_of hw.1)) *
          ofR (R.ofQ 2))) :=
  lam_logd_arith 4 chi5v chi5_bd (by decide) (by decide) (by decide) chi5_gauss (by decide) chi5_char.cm hw hS
    aL aE aG aZ

end Cx

end TDLean.Constructive
