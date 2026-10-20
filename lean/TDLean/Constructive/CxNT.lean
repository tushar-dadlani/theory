/-
  TDLean.Constructive.CxNT -- **`N(T)`: the zero count of `ξ` with its main term**.

  On the symmetric rectangle `[1/2 − x₂, x₂] × [−Y, Y]` in `w = s/2` (`|Im s| < T = 2Y`), with `|ξ| ≥ 1/(c+1)` on
  the boundary and `|ζ| ≥ 1/(c'+1)` along the lines `Im s = ±T`:
  * the count is an integer, `(1/2πi) ∮ ξ'/ξ = n` (`Cx.xi_count_int`), and
  * **`|2πn − 2(2Y log|P₃| − 2Y − 2Y log π)| ≤ 2B`**, `P₃ = 1/4 + iY`, with the explicit
    `B = (2(m+1)(L₀+2) + 6)π + 2‖ρ‖_∞`, `L₀ = O(log T + log c')` from Backlund's pieces (**`Cx.N_T`**).
  The proof (`Cx.N_im`) splits the right half of the contour into the main corner difference
  (`Cx.Lxi_conj`), the two horizontal sides (`Cx.side_im`), the right side (`Cx.xi_rgt_far`, `Cx.zlogR_im_bd`) and
  the two remaining corners (`Cx.Lxi_rot`) -- `n = (T/π) log(T/2πe) + O(log T)`, i.e. `N(T) = (T/2π) log(T/2πe) + O(log T)`
  for the zeros with `0 < Im s < T` once the count is halved.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMainTerm

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem asm_core (B T LB0 LB1 LR1 LR2 LT2 LT3 Z : Cx) : Eqv (((B + ((LR2 + -LR1) + Z)) + -T) + -(LT3 + -LB0)) (((((B + -(LB1 + -LB0)) + -(T + -(LT2 + -LT3))) + Z) + (LB1 + -LR1)) + (LR2 + -LT2)) :=
  ⟨RE.eqv [B.re, B.im, T.re, T.im, LB0.re, LB0.im, LB1.re, LB1.im, LR1.re, LR1.im, LR2.re, LR2.im, LT2.re, LT2.im, LT3.re, LT3.im, Z.re, Z.im]
    (e1 := (.add (.add (.add (.var 0) (.add (.add (.var 10) (.neg (.var 8))) (.var 16))) (.neg (.var 2))) (.neg (.add (.var 14) (.neg (.var 4))))))
    (e2 := (.add (.add (.add (.add (.add (.var 0) (.neg (.add (.var 6) (.neg (.var 4))))) (.neg (.add (.var 2) (.neg (.add (.var 12) (.neg (.var 14))))))) (.var 16)) (.add (.var 6) (.neg (.var 8)))) (.add (.var 10) (.neg (.var 12))))) fun v => by qringc,
  RE.eqv [B.re, B.im, T.re, T.im, LB0.re, LB0.im, LB1.re, LB1.im, LR1.re, LR1.im, LR2.re, LR2.im, LT2.re, LT2.im, LT3.re, LT3.im, Z.re, Z.im]
    (e1 := (.add (.add (.add (.var 1) (.add (.add (.var 11) (.neg (.var 9))) (.var 17))) (.neg (.var 3))) (.neg (.add (.var 15) (.neg (.var 5))))))
    (e2 := (.add (.add (.add (.add (.add (.var 1) (.neg (.add (.var 7) (.neg (.var 5))))) (.neg (.add (.var 3) (.neg (.add (.var 13) (.neg (.var 15))))))) (.var 17)) (.add (.var 7) (.neg (.var 9)))) (.add (.var 11) (.neg (.var 13))))) fun v => by qringc⟩

theorem nt_asm_alg {B R T LB0 LB1 LR1 LR2 LT2 LT3 Z : Cx} (hR : Eqv R ((LR2 + -LR1) + Z)) :
    Eqv (((B + R) + -T) + -(LT3 + -LB0))
      (((((B + -(LB1 + -LB0)) + -(T + -(LT2 + -LT3))) + Z) + (LB1 + -LR1)) + (LR2 + -LT2)) :=
  eqv_trans (add_respects (add_respects (add_respects (eqv_refl _) hR) (eqv_refl _)) (eqv_refl _)) (asm_core _ _ _ _ _ _ _ _ _)

/-- `|Im(X − A)| + |Im A − m| ≥ |Im X − m|`. -/
theorem im_split_bd {X A : Cx} {m b1 b2 : R} (h1 : R.Le (R.abs (X + -A).im) b1) (h2 : R.Le (R.abs (A.im + -m)) b2) :
    R.Le (R.abs (X.im + -m)) (b1 + b2) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [X.im, A.im, m] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun v => by qringc)))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add h1 h2))

theorem im5_bd {a b c d e : Cx} {A B C D E : R} (ha : R.Le (R.abs a.im) A) (hb : R.Le (R.abs b.im) B)
    (hc : R.Le (R.abs c.im) C) (hd : R.Le (R.abs d.im) D) (he : R.Le (R.abs e.im) E) :
    R.Le (R.abs ((((a + -b) + c) + d) + e).im) ((((A + B) + C) + D) + E) :=
  R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add ha (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) hb))) hc)) hd)) he)

/-- The main term `2Y log|P₃| − 2Y − 2Y log π`, `P₃ = 1/4 + iY`, `Y = y₂`. -/
abbrev Mn (r : Rct) : R :=
  ((((hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))).im + (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))).im) *
      (lzk (j := 1) (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))) (R.clampQ_lo _ _ _) 0).re) +
    -((hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))).im + (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))).im)) +
    -(((hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))).im + (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))).im) * R.lpi)

/-- **The right half of the contour against the main term.** -/
theorem N_im {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (c : Nat) (hlow : BdLowF r Xi c)
    (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h1s : Q.Lt r.x1 (invSucc 3)) (h2 : Q.Lt (invSucc 3) r.x2)
    (hy : Q.Eqv (r.y1 + r.y2) 0)
    {kB kT kR e' : Nat} (hkB : Q.Le (invSucc kB) (Q.abs r.y1)) (heB : Q.Le (invSucc e') (-r.y1))
    (hZB : Q.Le (mq Z0) (Q.abs r.y1)) (hkT : Q.Le (invSucc kT) (Q.abs r.y2)) (heT : Q.Le (invSucc e') r.y2)
    (hZT : Q.Le (mq Z0) (Q.abs r.y2)) (hkR : Q.Le (invSucc kR) (r.x2 + -invSucc 1))
    (heR : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZR : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))
    {ST m c' : Nat} (hTB : Q.Le (mq 2) (r.y1 + r.y1) ∨ Q.Le (mq 2) (-(r.y1 + r.y1))) (hTSB : Q.Le (Q.abs (r.y1 + r.y1)) (mq ST))
    (hTT : Q.Le (mq 2) (r.y2 + r.y2) ∨ Q.Le (mq 2) (-(r.y2 + r.y2))) (hTST : Q.Le (Q.abs (r.y2 + r.y2)) (mq ST))
    (hmST : 2 * m + 1 + 128 ≤ 256 * ST) (hend : Q.Eqv (tp (m + 1)) r.x2)
    (hlowZB : ∀ (i : Nat) (hi : i ≤ m) (t : R), R.Le (R.ofQ (invSucc c'))
      (norm (pzT hTB hTSB (xc_ok2 (xi_ok hi hmST)).1 (xc_ok2 (xi_ok hi hmST)).2 (hp (r.y1 + r.y1) (xc i + -pd 15) (xc i + pd 15) t))))
    (hlowZT : ∀ (i : Nat) (hi : i ≤ m) (t : R), R.Le (R.ofQ (invSucc c'))
      (norm (pzT hTT hTST (xc_ok2 (xi_ok hi hmST)).1 (xc_ok2 (xi_ok hi hmST)).2 (hp (r.y2 + r.y2) (xc i + -pd 15) (xc i + pd 15) t)))) :
    R.Le (R.abs (((rBotR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc + rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM) +
        -rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc).im + -Mn r))
      ((((((R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf) +
        R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
          (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
        (R.ofQ (mq 3) * (R.piHalf + R.piHalf) + R.ofQ (mq ((rhoK 1 * 2 + 2) + (rhoK 1 * 2 + 2)))))) := by
  have h4x := Q.le_of_lt h2
  have h14 := Q.le_of_lt h1s
  have hS1 : 1 ≤ M + M := by omega
  have hS1' : 1 ≤ M + M + 1 := by omega
  have FB := hpc_FD hM hM.y1 hkB hc h4x
  have LB := hpc_LDi hM hM.y1 heB hc h4x
  have ZB := fun t => hpc_Z (a := invSucc 3) (b := r.x2) hZB t
  have FT := hpc_FD hM hM.y2 hkT hc h4x
  have LT := hpc_LDmi hM hM.y2 heT hc h4x
  have ZT := fun t => hpc_Z (a := invSucc 3) (b := r.x2) hZT t
  -- the two horizontal sides
  have sB := side_im hM hM1 (Nat.le_refl _) (Q.le_refl r.y1) (Q.le_of_lt r.hy) (fun t => (hlow t).1) h14 unit_i_alg
    norm_cI_le1 hS1 hS1' FB LB ZB hTB hTSB hmST hend hlowZB hc
  have sT := side_im hM hM1 (Nat.le_refl _) (Q.le_of_lt r.hy) (Q.le_refl r.y2) (fun t => (hlow t).2.1) h14 unit_mi_alg
    norm_mcI_le1 hS1 hS1' FT LT ZT hTT hTST hmST hend hlowZT hc
  -- the right side
  have hR := xi_rgt_far hM hM1 (Nat.le_refl _) (fun t => (hlow t).2.2.2) h4x hkR heR hZR hσ
  have hZr := zlogR_im_bd hM h4x hkR hσ
  -- the corner `P₁ = x₂ + iy₁`
  have p1 : Eqv (vp r.x2 r.y1 r.y2 (R.ofQ r.y1)) (hp r.y1 (invSucc 3) r.x2 (R.ofQ r.x2)) :=
    ⟨R.eqv_symm (clamp_self h4x (Q.le_refl _)), clamp_self (Q.le_refl _) (Q.le_of_lt r.hy)⟩
  have p2 : Eqv (vp r.x2 r.y1 r.y2 (R.ofQ r.y2)) (hp r.y2 (invSucc 3) r.x2 (R.ofQ r.x2)) :=
    ⟨R.eqv_symm (clamp_self h4x (Q.le_refl _)), clamp_self (Q.le_of_lt r.hy) (Q.le_refl _)⟩
  have F1 := vp_FD hM hM.x2 h4x hkR (Q.le_refl _) (Q.le_of_lt r.hy)
  have F2 := vp_FD hM hM.x2 h4x hkR (Q.le_of_lt r.hy) (Q.le_refl _)
  have D1 := vp_LD1 hM hM.x2 heR (Q.le_refl _) (Q.le_of_lt r.hy)
  have D2 := vp_LD1 hM hM.x2 heR (Q.le_of_lt r.hy) (Q.le_refl _)
  have e1 := Lxi_respects (u := ofR (R.ofQ 1)) p1 ⟨F1.1, F1.2.1⟩ ⟨(FB (R.ofQ r.x2)).1, (FB (R.ofQ r.x2)).2.1⟩ D1
    (LD_respects (mul_respects (eqv_refl _) (add_respects p1 (eqv_refl _))) D1) (vp_Z hZR) (ZB _)
  have e2 := Lxi_respects (u := ofR (R.ofQ 1)) p2 ⟨F2.1, F2.2.1⟩ ⟨(FT (R.ofQ r.x2)).1, (FT (R.ofQ r.x2)).2.1⟩ D2
    (LD_respects (mul_respects (eqv_refl _) (add_respects p2 (eqv_refl _))) D2) (vp_Z hZR) (ZT _)
  have r1 := Lxi_rot ⟨(FB (R.ofQ r.x2)).1, (FB (R.ofQ r.x2)).2.1⟩ (LB _)
    (LD_respects (mul_respects (eqv_refl _) (add_respects p1 (eqv_refl _))) D1) (ZB _)
  have r2 := Lxi_rot ⟨(FT (R.ofQ r.x2)).1, (FT (R.ofQ r.x2)).2.1⟩
    (LD_respects (mul_respects (eqv_refl _) (add_respects p2 (eqv_refl _))) D2) (LT _) (ZT _)
  have r1' : R.Le (R.abs (Lc FB LB ZB (R.ofQ r.x2) + -Lxi (ofR (R.ofQ 1)) (vp r.x2 r.y1 r.y2 (R.ofQ r.y1)) ⟨F1.1, F1.2.1⟩ D1
      (vp_Z hZR)).im) (R.piHalf + R.piHalf) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (add_respects (eqv_refl _) (neg_respects e1)).2)) r1
  have r2' : R.Le (R.abs (Lxi (ofR (R.ofQ 1)) (vp r.x2 r.y1 r.y2 (R.ofQ r.y2)) ⟨F2.1, F2.2.1⟩ D2 (vp_Z hZR) +
      -Lc FT LT ZT (R.ofQ r.x2)).im) (R.piHalf + R.piHalf) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (add_respects e2 (eqv_refl _)).2)) r2
  -- the main corner difference
  have hre3 : R.Eqv (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))).re (R.ofQ (invSucc 3)) := clamp_self (Q.le_refl _) h4x
  have hre0 : R.Eqv (hp r.y1 (invSucc 3) r.x2 (R.ofQ (invSucc 3))).re (R.ofQ (invSucc 3)) := clamp_self (Q.le_refl _) h4x
  have him : R.Eqv (hp r.y1 (invSucc 3) r.x2 (R.ofQ (invSucc 3))).im (-(hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))).im) :=
    R.eqv_trans (RE.eqv [] (e1 := .const r.y1) (e2 := .add (.add (.const r.y1) (.const r.y2)) (.neg (.const r.y2)))
      fun v => by qringc) (R.eqv_trans (R.add_respects (R.eqv_trans R.ofQ_add (R.ofQ_eqv hy)) (R.eqv_refl _))
        (RE.eqv [] (e1 := .add (.const 0) (.neg (.const r.y2))) (e2 := .neg (.const r.y2)) fun v => by qringc))
  have cj := Lxi_conj ⟨(FT (R.ofQ (invSucc 3))).1, (FT (R.ofQ (invSucc 3))).2.1⟩ (LT _) (ZT _)
    ⟨(FB (R.ofQ (invSucc 3))).1, (FB (R.ofQ (invSucc 3))).2.1⟩ (LB _) (ZB _) hre3 hre0 him
  -- assemble
  have A := nt_asm_alg (B := rBotR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc)
    (T := rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc)
    (LB0 := Lc FB LB ZB (R.ofQ (invSucc 3))) (LB1 := Lc FB LB ZB (R.ofQ r.x2)) (LT2 := Lc FT LT ZT (R.ofQ r.x2))
    (LT3 := Lc FT LT ZT (R.ofQ (invSucc 3))) hR
  have hX := im5_bd sB sT hZr r1' r2'
  have h1 : R.Le (R.abs ((((rBotR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc +
      rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM) + -rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc) +
      -(Lc FT LT ZT (R.ofQ (invSucc 3)) + -Lc FB LB ZB (R.ofQ (invSucc 3)))).im)) _ :=
    R.le_of_eqv_of_le (R.abs_respects A.2) hX
  exact im_split_bd h1 cj

theorem c2pi_im (x : R) : R.Eqv (c2pi * ofR x).im ((R.ofQ 2 * R.pi) * x) :=
  RE.eqv [R.pi, x] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.const 2) (.var 0)) (.var 1)) fun v => by qringc

/-- **`N(T)`**: the zero count `n = (1/2πi)∮ ξ'/ξ` of `ξ` in the symmetric rectangle is an integer with
  `|2πn − 2·Mn| ≤ 2B`, `Mn = 2Y log|1/4 + iY| − 2Y − 2Y log π`, `B` explicit (`O(m log T)`). -/
theorem N_T {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (c : Nat) (hlow : BdLowF r Xi c)
    (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h1s : Q.Lt r.x1 (invSucc 3)) (h2 : Q.Lt (invSucc 3) r.x2)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hy : Q.Eqv (r.y1 + r.y2) 0)
    {kB kT kR e' : Nat} (hkB : Q.Le (invSucc kB) (Q.abs r.y1)) (heB : Q.Le (invSucc e') (-r.y1))
    (hZB : Q.Le (mq Z0) (Q.abs r.y1)) (hkT : Q.Le (invSucc kT) (Q.abs r.y2)) (heT : Q.Le (invSucc e') r.y2)
    (hZT : Q.Le (mq Z0) (Q.abs r.y2)) (hkR : Q.Le (invSucc kR) (r.x2 + -invSucc 1))
    (heR : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZR : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))
    {ST m c' : Nat} (hTB : Q.Le (mq 2) (r.y1 + r.y1) ∨ Q.Le (mq 2) (-(r.y1 + r.y1))) (hTSB : Q.Le (Q.abs (r.y1 + r.y1)) (mq ST))
    (hTT : Q.Le (mq 2) (r.y2 + r.y2) ∨ Q.Le (mq 2) (-(r.y2 + r.y2))) (hTST : Q.Le (Q.abs (r.y2 + r.y2)) (mq ST))
    (hmST : 2 * m + 1 + 128 ≤ 256 * ST) (hend : Q.Eqv (tp (m + 1)) r.x2)
    (hlowZB : ∀ (i : Nat) (hi : i ≤ m) (t : R), R.Le (R.ofQ (invSucc c'))
      (norm (pzT hTB hTSB (xc_ok2 (xi_ok hi hmST)).1 (xc_ok2 (xi_ok hi hmST)).2 (hp (r.y1 + r.y1) (xc i + -pd 15) (xc i + pd 15) t))))
    (hlowZT : ∀ (i : Nat) (hi : i ≤ m) (t : R), R.Le (R.ofQ (invSucc c'))
      (norm (pzT hTT hTST (xc_ok2 (xi_ok hi hmST)).1 (xc_ok2 (xi_ok hi hmST)).2 (hp (r.y2 + r.y2) (xc i + -pd 15) (xc i + pd 15) t)))) :
    ∃ n : Int, Eqv (xiCount hM c) (c2pi * ofR (R.ofQ (ofInt n))) ∧
      R.Le (R.abs ((R.ofQ 2 * R.pi) * R.ofQ (ofInt n) + -(Mn r + Mn r)))
        ((((((((R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf) +
          R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
            (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
          (R.ofQ (mq 3) * (R.piHalf + R.piHalf) + R.ofQ (mq ((rhoK 1 * 2 + 2) + (rhoK 1 * 2 + 2))))))) +
        ((((((R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf) +
          R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
            (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
          (R.ofQ (mq 3) * (R.piHalf + R.piHalf) + R.ofQ (mq ((rhoK 1 * 2 + 2) + (rhoK 1 * 2 + 2))))))) := by
  obtain ⟨n, hn⟩ := xi_count_int hM hM1 hlow
  refine ⟨n, hn, ?_⟩
  have hX := xiCount_right hM c hx hy hc h1s h2
  have hb := N_im hM hM1 c hlow hc h1s h2 hy hkB heB hZB hkT heT hZT hkR heR hZR hσ hTB hTSB hTT hTST hmST hend hlowZB hlowZT
  have e : R.Eqv ((R.ofQ 2 * R.pi) * R.ofQ (ofInt n))
      ((((rBotR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc + rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM) +
        -rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc) +
        ((rBotR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc + rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM) +
        -rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc)).im) :=
    R.eqv_trans (R.eqv_symm (c2pi_im _)) (R.eqv_trans (eqv_symm hn).2 hX.2)
  refine R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects e (R.eqv_refl _)))) ?_
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [(((rBotR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc +
      rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM) + -rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc).im), Mn r]
    (e1 := .add (.add (.var 0) (.var 0)) (.neg (.add (.var 1) (.var 1))))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))) fun v => by qringc)))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add hb hb))

end Cx

end TDLean.Constructive
