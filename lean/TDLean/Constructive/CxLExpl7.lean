/-
  TDLean.Constructive.CxLExpl7 -- **W1370: the right-edge formula for an odd real character** (move 21, explicit
  formula, step E4c).

  UNCONDITIONAL. For an odd real character `χ` mod `N = P + 1` (the hypotheses of `Cx.LamO_eq`), on `Cx.LDo j S`:
  `Re w ≥ 1 + 1/(2j+2) + 1/(2j+2)`, `‖w‖ ≤ S`, with `s = 2w − 1`:
  * `Cx.shiftDc`: a derivative survives a translation of the variable; with `Cx.dblD`, `w ↦ L(2w − 1, χ)` has
    derivative `2L′(2w − 1, χ)` (`Cx.lzo_der`);
  * `Cx.PLo_der`: the product rule for `P(w) = e^{−w(log π − log N)} Γ(w) L(2w − 1, χ)`;
  * `Cx.lamOE_PL`, `Cx.lamOE'_PL`: the entire data `Λ` (`Cx.lamOEnt`) equals `P` there, so `Λ′ = P′`;
  * **`Cx.lamOE_apart`** and **`Cx.lamO_logd_unc`**: `Λ(w)` is apart from `0` and
    **`Λ′/Λ(w) = log(N/π) + ψ(w) − 2 Σ χ(n)Λ(n)n^{−(2w−1)}`**, unconditionally; instance mod 3
    (`Cx.lamO_logd_unc_chi3`).
  With W1369 the right edge is now in arithmetic form for every real character in the tower (mod 3, 4, 5, 8).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl6

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem sh_comm (z h c : Cx) : Eqv (z + h + c) (z + c + h) :=
  CE.eqv [z, h, c] (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.add (.var 0) (.var 2)) (.var 1))
    (fun v => by cering) (fun v => by cering)

/-- **A derivative survives translating the variable.** -/
theorem shiftDc {E : Cx → Prop} (hEe : ∀ {a b : Cx}, Eqv a b → E a → E b) (c : Cx)
    {F G : (z : Cx) → E z → Cx} {ω : Nat → Nat} (hF : HasDerivOnD E F G ω)
    (hFe : ∀ a b (ha : E a) (hb : E b), Eqv a b → Eqv (F a ha) (F b hb)) :
    HasDerivOnD (fun z => E (z + c)) (fun z hz => F (z + c) hz) (fun z hz => G (z + c) hz) ω := by
  intro k z h hz hzh hh
  have hE : E (z + c + h) := hEe (sh_comm z h c) hzh
  have d := hF k (z + c) h hz hE hh
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe _ _ _ _ (sh_comm z h c))
    (eqv_refl _)) (eqv_refl _))) d

/-! ## The domain -/

/-- `Re w ≥ 1 + 1/(2j+2) + 1/(2j+2)`, `‖w‖ ≤ S`. -/
abbrev LDo (j S : Nat) (w : Cx) : Prop := R.Le (R.ofQ (SigO j)) w.re ∧ R.Le (norm w) (R.ofQ (mq S))

theorem LDo_gd {j S : Nat} {w : Cx} (h : LDo j S w) : GD 1 S w := ⟨zstrip_of (sigO_base h.1), h.2⟩

/-- `−1`. -/
abbrev m1c : Cx := -ofR (R.ofQ 1)

section
variable {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (j : Nat)

theorem lzo_der (S : Nat) : ∃ ω, HasDerivOnD (LDo j S) (fun w hw => lchS ha j (w + w + m1c) (zhalf_odd hw.1))
    (fun w hw => lchS' ha j (w + w + m1c) (zhalf_odd hw.1) * ofR (R.ofQ 2)) ω := by
  have hS : HasDerivOnD (fun z => ZHalf j (z + m1c)) (fun z hz => lchS ha j (z + m1c) hz)
      (fun z hz => lchS' ha j (z + m1c) hz) _ :=
    shiftDc (E := ZHalf j) (F := fun s hs => lchS ha j s hs) (G := fun s hs => lchS' ha j s hs)
      (fun e ha => R.le_trans ha (R.le_of_eqv e.1)) m1c (lch_hasDeriv ha j) (lchS_resp ha j)
  have hD := dblD (D := LDo j S) (E := fun z => ZHalf j (z + m1c))
    (F := fun z hz => lchS ha j (z + m1c) hz) (G := fun z hz => lchS' ha j (z + m1c) hz)
    (fun e ha => R.le_trans ha (R.le_of_eqv (add_respects e (eqv_refl _)).1))
    (fun w hw => zhalf_odd hw.1) hS (fun x y hx hy e => lchS_resp ha j _ _ hx hy (add_respects e (eqv_refl _)))
  exact ⟨_, hD⟩

/-- `P(w) = e^{−wc} (Γ(w) L(2w − 1))`. -/
abbrev PLo (c : Cx) (S : Nat) (w : Cx) (hw : LDo j S w) : Cx :=
  exp (-(w * c)) * (Gam 1 S w (LDo_gd hw).1 (LDo_gd hw).2 * lchS ha j (w + w + m1c) (zhalf_odd hw.1))

/-- `P′(w)`. -/
abbrev PLoD (c : Cx) (S : Nat) (w : Cx) (hw : LDo j S w) : Cx :=
  exp (-(w * c)) * -(ofR (R.ofQ 1) * c) *
      (Gam 1 S w (LDo_gd hw).1 (LDo_gd hw).2 * lchS ha j (w + w + m1c) (zhalf_odd hw.1)) +
    exp (-(w * c)) * (GamD 1 S w (LDo_gd hw).1 (LDo_gd hw).2 * lchS ha j (w + w + m1c) (zhalf_odd hw.1) +
      Gam 1 S w (LDo_gd hw).1 (LDo_gd hw).2 * (lchS' ha j (w + w + m1c) (zhalf_odd hw.1) * ofR (R.ofQ 2)))

theorem PLo_der (c : Cx) (S : Nat) : ∃ ω, HasDerivOnD (LDo j S) (PLo ha j c S) (PLoD ha j c S) ω := by
  obtain ⟨ωE, hE0⟩ := expc_der c S
  have hE := hasDerivOnD_mono (D := fun z => R.Le (norm z) (R.ofQ (mq S))) (D' := LDo j S) (fun _ h => h.2) hE0
  have hG := hasDerivOnD_mono (D := GD 1 S) (D' := LDo j S) (fun _ hw => LDo_gd hw) (Gam_hasDeriv 1 S)
  obtain ⟨ωZ, hZ⟩ := lzo_der ha j S
  have hGZ := mulD hG hZ (BF := GamB 1 S) (BF' := GamDB 1 S) (BG := lzB j) (BG' := lzB' j)
    (fun z hz => Gam_le _ _) (fun z hz => GamD_le _ _) (fun z hz => lz_bd ha j _) (fun z hz => lz'_bd ha j _)
  have h := mulD hE hGZ (BF := expcB c S) (BF' := expcB c S * cxM (-(ofR (R.ofQ 1) * c)))
    (BG := GamB 1 S * lzB j) (BG' := GamDB 1 S * lzB j + GamB 1 S * lzB' j)
    (fun z hz => expc_bd c hz.2) (fun z hz => bd_mul (expc_bd c hz.2) (norm_le_cxM _))
    (fun z hz => bd_mul (Gam_le _ _) (lz_bd ha j _))
    (fun z hz => bd_add (bd_mul (GamD_le _ _) (lz_bd ha j _)) (bd_mul (Gam_le _ _) (lz'_bd ha j _)))
  exact ⟨_, h⟩

theorem PLo_inv (c : Cx) (S : Nat) {w : Cx} (hw : LDo j S w) (aE : Apart0 (exp (-(w * c))))
    (aG : Apart0 (Gam 1 S w (LDo_gd hw).1 (LDo_gd hw).2))
    (aZ : Apart0 (lchS ha j (w + w + m1c) (zhalf_odd hw.1))) :
    Eqv (PLo ha j c S w hw * (inv _ aE * (inv _ aG * inv _ aZ))) (ofR (R.ofQ 1)) :=
  eqv_trans (pl3_alg _ _ _ _ _ _) (eqv_trans (mul_respects (mul_respects (mul_inv _ aE) (mul_inv _ aG))
    (mul_inv _ aZ)) (eqv_trans (mul_respects (one_mul_eqv' _) (eqv_refl _)) (one_mul_eqv' _)))

theorem PLoD_div (c : Cx) (S : Nat) {w : Cx} (hw : LDo j S w) (aE : Apart0 (exp (-(w * c))))
    (aG : Apart0 (Gam 1 S w (LDo_gd hw).1 (LDo_gd hw).2))
    (aZ : Apart0 (lchS ha j (w + w + m1c) (zhalf_odd hw.1))) :
    Eqv (PLoD ha j c S w hw * (inv _ aE * (inv _ aG * inv _ aZ)))
      (-(ofR (R.ofQ 1) * c) + GamD 1 S w (LDo_gd hw).1 (LDo_gd hw).2 * inv _ aG +
        lchS' ha j (w + w + m1c) (zhalf_odd hw.1) * inv _ aZ * ofR (R.ofQ 2)) :=
  eqv_trans (pl1_alg _ _ _ _ _ _ _ _ _) (eqv_trans (add_respects (add_respects
    (mul_respects (mul_respects (mul_respects (mul_inv _ aE) (mul_inv _ aG)) (mul_inv _ aZ)) (eqv_refl _))
    (mul_respects (mul_respects (mul_inv _ aE) (mul_inv _ aZ)) (eqv_refl _)))
    (mul_respects (mul_respects (mul_respects (mul_inv _ aE) (mul_inv _ aG)) (eqv_refl _)) (eqv_refl _)))
    (pl2_alg _ _ _ _ _))

end

section Chi

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1)))

include h0 hodd hfib hnegO in
/-- **`Λ = P`** on `LDo j S` (odd `χ`). -/
theorem lamOE_PL {j S : Nat} {w : Cx} (hw : LDo j S w) :
    Eqv (LamOE P v hb w) (PLo (aN_bd P v hb) j (cPN P) S w hw) := by
  refine eqv_trans (lamOE_eq P v hb w hw.2) (eqv_trans (eqv_symm (LamO_eq P v hb h0 hodd hfib hnegO hw.1 hw.2)) ?_)
  refine eqv_trans (ex3_alg _ _ _ _) (mul_respects ?_ (mul_respects (eqv_refl _) ?_))
  · exact eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (ex2_alg _ _ _))
  · exact dLim_congr _ _ fun _ => eqv_refl _

include h0 hodd hfib hnegO in
/-- **`Λ′ = P′`** on `LDo j (S+1)` at points with `‖w‖ ≤ S`. -/
theorem lamOE'_PL {j S : Nat} {w : Cx} (hw : LDo j (S + 1) w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamOE' P v hb w) (PLoD (aN_bd P v hb) j (cPN P) (S + 1) w hw) := by
  obtain ⟨ω, hPD⟩ := PLo_der (aN_bd P v hb) j (cPN P) (S + 1)
  have hL := hasDerivOnD_mono (D := Ball (S + 1)) (D' := LDo j (S + 1)) (fun _ h => h.2)
    ((lamOEnt P v hb).der (S + 1))
  have hsh : ∀ M, 0 ≤ M → LDo j (S + 1) (w + ofR (R.ofQ (invSucc M))) := fun M _ =>
    ⟨R.le_trans hw.1 (R.le_of_eqv_of_le (R.eqv_symm (R.add_zero0 _)) (R.add_le_add (R.le_refl _)
      (R.ofQ_le (invSucc_nonneg M)))), bd_add hS (R.le_of_eqv_of_le (norm_ofR _)
        (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))) (R.ofQ_le (invS_le1 M))))⟩
  exact deriv_agree hL hPD (fun z hzd => lamOE_PL P v hb h0 hodd hfib hnegO hzd) hw hsh

/-- The explicit witnesses on `LDo j (S+1)`. -/
abbrev lamWEo {j S : Nat} {w : Cx} (hw : LDo j (S + 1) w) : Apart0 (exp (-(w * cPN P))) := ex_apart (cPN P) hw.2

abbrev lamWGo {j S : Nat} {w : Cx} (hw : LDo j (S + 1) w) :
    Apart0 (Gam 1 (S + 1) w (LDo_gd hw).1 (LDo_gd hw).2) := gaJL (LDo_gd hw).1 (LDo_gd hw).2

abbrev lamWZo {j S : Nat} {w : Cx} (hw : LDo j (S + 1) w) :
    Apart0 (lchS (aN_bd P v hb) j (w + w + m1c) (zhalf_odd hw.1)) :=
  lz_apart (aN_bd P v hb) hcm h1 j (zhalf_odd hw.1)

include h0 hodd hfib hnegO in
/-- **`Λ(w)` is apart from `0`** on `LDo j (S+1)` (odd `χ`). -/
def lamOE_apart {j S : Nat} {w : Cx} (hw : LDo j (S + 1) w) : Apart0 (LamOE P v hb w) :=
  (apart_of_inv (PLo_inv (aN_bd P v hb) j (cPN P) (S + 1) hw (lamWEo P hw) (lamWGo hw) (lamWZo P v hb hcm h1 hw))
    (inv3_bd _ _ _ (lamWEo P hw) (lamWGo hw) (lamWZo P v hb hcm h1 hw))).congr
    (eqv_symm (lamOE_PL P v hb h0 hodd hfib hnegO hw))

include h0 hodd hfib hnegO in
/-- **`Λ′/Λ(w) = log(N/π) + ψ(w) − 2 Σ χ(n)Λ(n)n^{−(2w−1)}`** for an odd real character, unconditionally. -/
theorem lamO_logd_unc {j S : Nat} {w : Cx} (hw : LDo j (S + 1) w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamOE' P v hb w * inv _ (lamOE_apart P v hb h0 hodd hfib hnegO hcm h1 hw))
      (-(ofR (R.ofQ 1) * cPN P) + GamD 1 (S + 1) w (LDo_gd hw).1 (LDo_gd hw).2 * inv _ (lamWGo hw) +
        -(dLim (lamTa (aN P v) (w + w + m1c)) (lamTa_bound (aN_bd P v hb) (zhalf_odd hw.1)) * ofR (R.ofQ 2))) := by
  have aL := lamOE_apart P v hb h0 hodd hfib hnegO hcm h1 hw
  have hY : Eqv (inv _ (lamOE_apart P v hb h0 hodd hfib hnegO hcm h1 hw))
      (inv _ (lamWEo P hw) * (inv _ (lamWGo hw) * inv _ (lamWZo P v hb hcm h1 hw))) :=
    inv_unique (mul_inv _ _) (eqv_trans (mul_respects (lamOE_PL P v hb h0 hodd hfib hnegO hw) (eqv_refl _))
      (PLo_inv (aN_bd P v hb) j (cPN P) (S + 1) hw _ _ _))
  have hR := eqv_trans (mul_respects (lamOE'_PL P v hb h0 hodd hfib hnegO hw hS) hY)
    (PLoD_div (aN_bd P v hb) j (cPN P) (S + 1) hw (lamWEo P hw) (lamWGo hw) (lamWZo P v hb hcm h1 hw))
  have hD := lamChi_logd_div (aN_bd P v hb) hcm (zhalf_odd hw.1) (lamWZo P v hb hcm h1 hw)
  have hX : Eqv (lchS' (aN_bd P v hb) j (w + w + m1c) (zhalf_odd hw.1) * inv _ (lamWZo P v hb hcm h1 hw))
      (-(dLim (lamTa (aN P v) (w + w + m1c)) (lamTa_bound (aN_bd P v hb) (zhalf_odd hw.1)))) :=
    eqv_trans (eqv_symm (negL_alg _)) (neg_respects (eqv_trans (eqv_symm (xl4_alg _ _)) (eqv_symm hD)))
  exact eqv_trans hR (arith_alg _ _ _ _ hX)

end Chi

theorem chi3_one : Eqv (aN 2 chi3v 0) (ofR (R.ofQ 1)) := ofZ_one

/-- **The right-edge formula for `χ` mod 3, unconditionally.** -/
theorem lamO_logd_unc_chi3 {j S : Nat} {w : Cx} (hw : LDo j (S + 1) w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamOE' 2 chi3v chi3_bd w * inv _ (lamOE_apart 2 chi3v chi3_bd (by decide) (by decide) chi3_gauss
        (by decide) chi3_char.cm chi3_one hw))
      (-(ofR (R.ofQ 1) * cPN 2) + GamD 1 (S + 1) w (LDo_gd hw).1 (LDo_gd hw).2 * inv _ (lamWGo hw) +
        -(dLim (lamTa (aN 2 chi3v) (w + w + m1c)) (lamTa_bound (aN_bd 2 chi3v chi3_bd) (zhalf_odd hw.1)) *
          ofR (R.ofQ 2))) :=
  lamO_logd_unc 2 chi3v chi3_bd (by decide) (by decide) chi3_gauss (by decide) chi3_char.cm chi3_one hw hS

end Cx

end TDLean.Constructive
