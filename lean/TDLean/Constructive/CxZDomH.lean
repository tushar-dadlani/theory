/-
  TDLean.Constructive.CxZDomH -- **the side-centred model against `ζ` on the segment** (W731, sharp Turing sides,
  part 14: the `ζ` instance, step 4).

  On a line `h = zHt T iy` of `Cx.zC_line` (`|h − T| ≤ 1/4`), with the model `p` of `Cx.zpH` at `c = 11/10 + ih`:
  * the segment point `c + t` is `zsp h (11/10 + t)` for `11/10 + t ∈ [½, 17/10]` (`Cx.zptH_eqv`), so
    **`‖(s − 1)ζ(s) − κ p(t)‖ ≤ 1/A`** along the side (`Cx.zG_modelH`);
  * **domination** (`Cx.zdomH`): `e^{2Z} ≤ |p(t)|²` gives `Z ≤ ½ log|ζ(s)|² + L_c` with `e^{2L_c} ≥ (K_η + 1)²(9/8)(h² + 1)`:
    `|κ p|² ≤ (17/16)|(s − 1)ζ|² + 17/A² ≤ (9/8)|s − 1|²|ζ|²` once `A ≥ 24(c + 1) + 1` (`|ζ| ≥ 1/(c + 1)`), and
    `|s − 1|² ≤ h² + 1` (`Cx.zs1_sq`); no factor `8` (`Cx.kp_bounds`) is lost;
  * **separation** (`Cx.zsepH`): every root of the model is at distance `≥ ρ` from the segment, `ρ` from
    `|p(t)| ≥ |κ p(t)| ≥ (1/(2c+2) − 1/A)/√2` (`Cx.kp_bounds`, `Cx.zGs_low`) and `Cx.root_sep_low`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZModelC
import TDLean.Constructive.CxLogSharp
import TDLean.Constructive.CxZetaLogJ
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `17/(24(c+1) + 2)² ≤ (1/16)·1/(2(c+1)²)`: the model error is small against `|(s − 1)ζ|²`. -/
theorem err17_q (c : Nat) :
    Q.Le (mq 17 * (invSucc (24 * (c + 1) + 1) * invSucc (24 * (c + 1) + 1))) (invSucc 15 * invSucc (c2i c)) := by
  have e1 : Q.Eqv (mq 17 * (invSucc (24 * (c + 1) + 1) * invSucc (24 * (c + 1) + 1)))
      (mq 17 * invSucc ((24 * (c + 1) + 1 + 1) * (24 * (c + 1) + 1 + 1) - 1)) := by
    have h1 : 1 ≤ (24 * (c + 1) + 1 + 1) * (24 * (c + 1) + 1 + 1) := Nat.mul_pos (by omega) (by omega)
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
    rw [Int.natCast_sub h1]; push_cast; iring
  have e2 : Q.Eqv (invSucc 15 * invSucc (c2i c)) (mq 1 * invSucc (16 * (c2i c + 1) - 1)) := by
    have h1 : 1 ≤ 16 * (c2i c + 1) := by omega
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
    rw [Int.natCast_sub h1]; push_cast; iring
  have hD : 1 ≤ (24 * (c + 1) + 1 + 1) * (24 * (c + 1) + 1 + 1) := Nat.mul_pos (by omega) (by omega)
  have hM : 1 ≤ 16 * (c2i c + 1) := by omega
  have k : (24 * (c + 1) + 1 + 1) * (24 * (c + 1) + 1 + 1) = 16 * (c2i c + 1) * 17 + (32 * c * c + 160 * c + 132) := by
    unfold c2i; iring
  have hn : 16 * (c2i c + 1) * 17 ≤ (24 * (c + 1) + 1 + 1) * (24 * (c + 1) + 1 + 1) * 1 := by rw [Nat.mul_one, k]; omega
  have hf := frac_leJ (a := 17) (b := 1) hD hM hn
  exact Q.le_of_le_of_eqv (Q.le_of_eqv_of_le (Q.eqv_symm e1) hf) (Q.eqv_symm e2)

/-- `|s − 1|² ≤ h² + 1` on the side. -/
theorem zs1_sq (h : Q) (x : R) :
    R.Le (normSq (zsp h x + -ofR (R.ofQ 1))) (R.ofQ h * R.ofQ h + R.ofQ 1) := by
  have hlo := R.clampQ_lo (invSucc 1) s17 x
  have hhi := R.clampQ_hi q_half_le_s17 x
  have hre : R.Le (R.abs (R.clampQ (invSucc 1) s17 x + -R.ofQ 1)) (R.ofQ 1) :=
    abs_btw (a := invSucc 1 + -1) (b := s17 + -1) (R.le_trans (R.le_of_eqv (ofQ_sub' _ _)) (R.add_le_add hlo (R.le_refl _)))
      (R.le_trans (R.add_le_add hhi (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (ofQ_sub' _ _))))
      (by unfold Q.Le invSucc; decide) (by unfold s17 Q.Le; decide)
  have hre2 : R.Le ((R.clampQ (invSucc 1) s17 x + -R.ofQ 1) * (R.clampQ (invSucc 1) s17 x + -R.ofQ 1)) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (abs_sq_eqv _))) (R.le_trans (rmul_le2 hre hre (R.ofQ_le (by decide))
      (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by
        simp only [RE.ev]; decide)))
  have him : R.Eqv ((R.ofQ h + -R.ofQ 0) * (R.ofQ h + -R.ofQ 0)) (R.ofQ h * R.ofQ h) :=
    RE.eqv [] (e1 := .mul (.add (.const h) (.neg (.const 0))) (.add (.const h) (.neg (.const 0))))
      (e2 := .mul (.const h) (.const h)) fun v => by qringc
  show R.Le ((R.clampQ (invSucc 1) s17 x + -R.ofQ 1) * (R.clampQ (invSucc 1) s17 x + -R.ofQ 1) +
    (R.ofQ h + -R.ofQ 0) * (R.ofQ h + -R.ofQ 0)) _
  refine R.le_trans (R.add_le_add hre2 (R.le_of_eqv him)) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ h * R.ofQ h] (e1 := .add (.const 1) (.var 0)) (e2 := .add (.var 0) (.const 1)) fun v => by qringc

theorem normSq_eta (Kη : Nat) (P : Cx) :
    R.Eqv (normSq P) (R.ofQ (mq ((Kη + 1) * (Kη + 1))) * normSq (ofR (R.ofQ (invSucc Kη)) * P)) := by
  refine R.eqv_trans (normSq_respects (eqv_symm (eta_mul_eqv Kη P))) (R.eqv_trans (normSq_mul _ _)
    (R.mul_respects (R.eqv_trans (normSq_ofR _) ?_) (R.eqv_refl _)))
  exact RE.eqv [] (e1 := .mul (.const (mq (Kη + 1))) (.const (mq (Kη + 1)))) (e2 := .const (mq ((Kη + 1) * (Kη + 1))))
    fun v => by qringc


section Line
variable {T iy : Nat} (hT : 24 ≤ T) (hiy : iy ≤ zKc T)

theorem zHt_lo : Q.Le (mq T + -invSucc 3) (zHt T iy) := Q.add_le_add (Q.le_refl _) yC_ge

include hiy in
theorem zHt_hi : Q.Le (zHt T iy) (mq T + invSucc 3) := Q.add_le_add (Q.le_refl _) (yC_le (zKc_pos T) hiy)

/-- The segment point: `c + t = zsp h (11/10 + t)` on the side. -/
theorem zptH_eqv {h t : Q} (h1 : Q.Le (invSucc 1) (qC + t)) (h2 : Q.Le (qC + t) s17) :
    Eqv (zcS h + ofR (R.ofQ t)) (zsp h (R.ofQ (qC + t))) :=
  ⟨R.eqv_trans (R.eqv_symm R.ofQ_add) (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2))),
    RE.eqv [] (e1 := .add (.const h) (.const 0)) (e2 := .const h) fun v => by qringc⟩

theorem tH_box {t : Q} (h1 : Q.Le (-(mq 3 * invSucc 4)) t) (h2 : Q.Le t (mq 3 * invSucc 4)) :
    R.Le (norm (ofR (R.ofQ t))) (R.ofQ (mq 4)) ∧ R.Le (-R.ofQ qL52) (ofR (R.ofQ t)).re ∧
    Q.Le (invSucc 1) (qC + t) ∧ Q.Le (qC + t) s17 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (abs_btw (c := mq 3 * invSucc 4) (R.ofQ_le h1) (R.ofQ_le h2)
      (Q.le_refl _) (Q.le_refl _)) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))
  · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const qL52)) (e2 := .const (-qL52)) fun v => Q.eqv_refl _))
      (R.ofQ_le (Q.le_trans (by unfold qL52 Q.Le mq ofInt invSucc; decide) h1))
  · exact Q.le_trans (by unfold qC Q.Le mq ofInt invSucc; decide) (Q.add_le_add (Q.le_refl qC) h1)
  · exact Q.le_trans (Q.add_le_add (Q.le_refl qC) h2) (by unfold qC s17 Q.Le mq ofInt invSucc; decide)

include hT hiy in
/-- **The model along the side**: `‖(s − 1)ζ(s) − κ p(t)‖ ≤ 1/A` at `s = (11/10 + t) + ih`, `|t| ≤ 3/5`. -/
theorem zG_modelH (z : Nat) {t : Q} (h1 : Q.Le (-(mq 3 * invSucc 4)) t) (h2 : Q.Le t (mq 3 * invSucc 4)) :
    R.Le (norm (zGs (le24_5 hT) hiy (R.ofQ (qC + t)) + -(ofR (R.ofQ (invSucc (bpKη z (T + 6)))) *
      peval (zpH z T (zHt T iy)) (ofR (R.ofQ t))))) (R.ofQ (invSucc (bpA z (T + 6) - 1))) := by
  obtain ⟨hn4, hre, hs1, hs2⟩ := tH_box h1 h2
  have m := zmodelH hT zHt_lo (zHt_hi hiy) z hn4 hre
  obtain ⟨hS, hk, -, -⟩ := zboxH hT zHt_lo (zHt_hi hiy) hn4 hre
  have eZ := zptH_eqv (h := zHt T iy) hs1 hs2
  have hst : ZStrip 1 (zcS (zHt T iy) + ofR (R.ofQ t)) :=
    R.le_of_le_of_eqv (R.le_trans (R.ofQ_le hs1) (R.le_of_eqv (R.eqv_symm (R.clampQ_eqv (R.ofQ_le hs1)
      (R.ofQ_le hs2))))) (R.eqv_symm eZ.1)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (add_respects (eqv_symm eZ) (eqv_refl _))
    (eqv_trans (zetaC_eqv2 (eqv_symm eZ) (zsp_strip _ _) (zsp_norm (zHt_abs (le24_5 hT) hiy) _)
      (zsp_apart (zHt_ge (le24_5 hT)) _) hst hS ⟨0, hk⟩) (zetaE_eqv_zetaC hst hS ⟨0, hk⟩ _))) (eqv_refl _))) m

include hT hiy in
/-- **Domination**: `e^{2Z} ≤ |p(t)|²` gives `Z ≤ ½ log |ζ(s)|² + L_c` on the side, `s = (11/10 + t) + ih`, whenever
  `e^{2L_c} ≥ (K_η + 1)²(9/8)(h² + 1)` and the model is fine enough, `A ≥ 24(c + 1) + 2` for `|ζ| ≥ 1/(c + 1)`. -/
theorem zdomH (hl : ∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) x)))
    (z : Nat) (hA : 24 * (zLB T + 1) + 1 ≤ bpA z (T + 6) - 1) {t : Q} (h1 : Q.Le (-(mq 3 * invSucc 4)) t)
    (h2 : Q.Le t (mq 3 * invSucc 4)) {Z Lc : R}
    (hLc : R.Le (R.ofQ (mq ((bpKη z (T + 6) + 1) * (bpKη z (T + 6) + 1)) * (mq 9 * invSucc 7) * (zHt T iy * zHt T iy + 1)))
      (R.exp (Lc + Lc)))
    (hZ : R.Le (R.exp (Z + Z)) (normSq (peval (zpH z T (zHt T iy)) (ofR (R.ofQ t))))) :
    R.Le Z (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T) (R.ofQ (qC + t)) + Lc) := by
  have m := zG_modelH hT hiy z h1 h2
  have hY := normSq_low (hl (R.ofQ (qC + t)))
  have hS := zs1_sq (zHt T iy) (R.ofQ (qC + t))
  generalize hYd : normSq (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) (R.ofQ (qC + t))) = Y at hY
  have hS1 : R.Le (R.ofQ 1) (normSq (zsp (zHt T iy) (R.ofQ (qC + t)) + -ofR (R.ofQ 1))) := by
    refine R.le_trans ?_ (im_sq_le _)
    have e : R.Eqv (zsp (zHt T iy) (R.ofQ (qC + t)) + -ofR (R.ofQ 1)).im (R.ofQ (zHt T iy)) :=
      RE.eqv [] (e1 := .add (.const (zHt T iy)) (.neg (.const 0))) (e2 := .const (zHt T iy)) fun v => by qringc
    have h23 : R.Le (R.ofQ (mq 23)) (R.ofQ (zHt T iy)) := R.ofQ_le (zh_ge hT zHt_lo)
    refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_symm e) (R.eqv_symm e)))
    exact R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide : Q.Le 1 (mq 23 * mq 23))) (R.le_trans
      (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (rmul_le2 h23 h23 (R.le_trans (R.ofQ_le (ofInt_nonneg _)) h23)
        (R.ofQ_le (ofInt_nonneg _))))
  have hG : R.Eqv (normSq (zGs (le24_5 hT) hiy (R.ofQ (qC + t))))
      (normSq (zsp (zHt T iy) (R.ofQ (qC + t)) + -ofR (R.ofQ 1)) * Y) := by
    rw [← hYd]; exact normSq_mul _ _
  generalize normSq (zsp (zHt T iy) (R.ofQ (qC + t)) + -ofR (R.ofQ 1)) = S at hS hS1 hG
  generalize zGs (le24_5 hT) hiy (R.ofQ (qC + t)) = G at m hG
  have hnp := normSq_eta (bpKη z (T + 6)) (peval (zpH z T (zHt T iy)) (ofR (R.ofQ t)))
  generalize ofR (R.ofQ (invSucc (bpKη z (T + 6)))) * peval (zpH z T (zHt T iy)) (ofR (R.ofQ t)) = P at m hnp
  have hsp := ns_split (α := R.ofQ (invSucc 15)) (R.ofQ_le (invSucc_nonneg 15)) G (P + -G)
  have eP : Eqv (G + (P + -G)) P :=
    ⟨RE.eqv [G.re, P.re] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qringc,
     RE.eqv [G.im, P.im] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qringc⟩
  have hsp' := R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (normSq_respects (eqv_symm eP))) hsp
  have hsp'' := R.le_of_le_of_eqv hsp' (R.add_respects (R.mul_respects (R.eqv_refl _) hG) (R.eqv_refl _))
  have hiA : R.Le (R.ofQ (invSucc (bpA z (T + 6) - 1))) (R.ofQ (invSucc (24 * (zLB T + 1) + 1))) := R.ofQ_le (invSucc_anti hA)
  have mE : R.Le (norm (P + -G)) (R.ofQ (invSucc (24 * (zLB T + 1) + 1))) :=
    R.le_trans (R.le_of_eqv (nsub_comm _ _)) (R.le_trans m hiA)
  have hE : R.Le (normSq (P + -G)) (R.ofQ (invSucc (24 * (zLB T + 1) + 1)) * R.ofQ (invSucc (24 * (zLB T + 1) + 1))) :=
    R.le_trans (normSq_le_norm_sq _) (rmul_le2 mE mE (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _))
  generalize normSq (P + -G) = nE at hE hsp''
  generalize normSq P = nP at hsp'' hnp
  have hY0 : R.Le (R.ofQ 0) Y := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hY
  have X0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 15 * invSucc (c2i (zLB T)) +
      -(mq 17 * (invSucc (24 * (zLB T + 1) + 1) * invSucc (24 * (zLB T + 1) + 1))))) :=
    R.ofQ_le (Q.sub_nonneg' (err17_q (zLB T)))
  have X1 : R.Le (R.ofQ 0) (R.ofQ (invSucc 15) * (Y + -R.ofQ (invSucc (c2i (zLB T))))) :=
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg 15)) (R.sub_nonneg hY)
  have X2 : R.Le (R.ofQ 0) (R.ofQ (mq 17) * (R.ofQ (invSucc (24 * (zLB T + 1) + 1)) * R.ofQ (invSucc (24 * (zLB T + 1) + 1)) + -nE)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 17)) (R.sub_nonneg hE)
  have X3 : R.Le (R.ofQ 0) (R.ofQ (invSucc 15) * (S + -R.ofQ 1) * Y) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 15)) (R.sub_nonneg hS1)) hY0
  have X4 : R.Le (R.ofQ 0) (R.ofQ (mq 16) * ((R.ofQ (invSucc 15) * (R.ofQ 1 + R.ofQ (invSucc 15)) * (S * Y) +
      (R.ofQ 1 + R.ofQ (invSucc 15)) * nE) + -(R.ofQ (invSucc 15) * nP))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 16)) (R.sub_nonneg hsp'')
  have X5 : R.Le (R.ofQ 0) (R.ofQ (mq 9 * invSucc 7) * (R.ofQ (zHt T iy) * R.ofQ (zHt T iy) + R.ofQ 1 + -S) * Y) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) (R.sub_nonneg hS)) hY0
  have hP98 : R.Le nP (R.ofQ (mq 9 * invSucc 7) * ((R.ofQ (zHt T iy) * R.ofQ (zHt T iy) + R.ofQ 1) * Y)) := by
    refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.add_nn (R.add_nn (R.add_nn (R.add_nn (R.add_nn X0 X1) X2) X3) X4) X5) ?_)
    exact RE.eqv [nP, nE, S, Y, R.ofQ (zHt T iy)]
      (e1 := .add (.add (.add (.add (.add
        (.const (invSucc 15 * invSucc (c2i (zLB T)) + -(mq 17 * (invSucc (24 * (zLB T + 1) + 1) * invSucc (24 * (zLB T + 1) + 1)))))
        (.mul (.const (invSucc 15)) (.add (.var 3) (.neg (.const (invSucc (c2i (zLB T))))))))
        (.mul (.const (mq 17)) (.add (.mul (.const (invSucc (24 * (zLB T + 1) + 1))) (.const (invSucc (24 * (zLB T + 1) + 1)))) (.neg (.var 1)))))
        (.mul (.mul (.const (invSucc 15)) (.add (.var 2) (.neg (.const 1)))) (.var 3)))
        (.mul (.const (mq 16)) (.add (.add (.mul (.mul (.const (invSucc 15)) (.add (.const 1) (.const (invSucc 15)))) (.mul (.var 2) (.var 3)))
          (.mul (.add (.const 1) (.const (invSucc 15))) (.var 1))) (.neg (.mul (.const (invSucc 15)) (.var 0))))))
        (.mul (.mul (.const (mq 9 * invSucc 7)) (.add (.add (.mul (.var 4) (.var 4)) (.const 1)) (.neg (.var 2)))) (.var 3)))
      (e2 := .add (.mul (.const (mq 9 * invSucc 7)) (.mul (.add (.mul (.var 4) (.var 4)) (.const 1)) (.var 3))) (.neg (.var 0)))
      fun v => by qrc
  have hKq0 : R.Le (R.ofQ 0) (R.ofQ (mq ((bpKη z (T + 6) + 1) * (bpKη z (T + 6) + 1)))) := R.ofQ_le (ofInt_nonneg _)
  have hz1 : R.Le (R.exp (Z + Z)) (R.ofQ (mq ((bpKη z (T + 6) + 1) * (bpKη z (T + 6) + 1))) * R.ofQ (mq 9 * invSucc 7) *
      (R.ofQ (zHt T iy) * R.ofQ (zHt T iy) + R.ofQ 1) * Y) := by
    refine R.le_trans hZ (R.le_trans (R.le_of_eqv hnp) (R.le_trans (R.mul_le_mul_left' hKq0 hP98) (R.le_of_eqv ?_)))
    exact RE.eqv [Y, R.ofQ (zHt T iy)] (e1 := .mul (.const (mq ((bpKη z (T + 6) + 1) * (bpKη z (T + 6) + 1))))
        (.mul (.const (mq 9 * invSucc 7)) (.mul (.add (.mul (.var 1) (.var 1)) (.const 1)) (.var 0))))
      (e2 := .mul (.mul (.mul (.const (mq ((bpKη z (T + 6) + 1) * (bpKη z (T + 6) + 1)))) (.const (mq 9 * invSucc 7)))
        (.add (.mul (.var 1) (.var 1)) (.const 1))) (.var 0)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hLc' : R.Le (R.ofQ (mq ((bpKη z (T + 6) + 1) * (bpKη z (T + 6) + 1))) * R.ofQ (mq 9 * invSucc 7) *
      (R.ofQ (zHt T iy) * R.ofQ (zHt T iy) + R.ofQ 1)) (R.exp (Lc + Lc)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq ((bpKη z (T + 6) + 1) * (bpKη z (T + 6) + 1))))
      (.const (mq 9 * invSucc 7))) (.add (.mul (.const (zHt T iy)) (.const (zHt T iy))) (.const 1)))
      (e2 := .const (mq ((bpKη z (T + 6) + 1) * (bpKη z (T + 6) + 1)) * (mq 9 * invSucc 7) * (zHt T iy * zHt T iy + 1)))
      fun v => Q.eqv_refl _)) hLc
  have eY : R.Eqv (R.exp (R.logC (c2i (zLB T)) Y)) Y := R.eqv_trans (R.exp_log _ _) (R.clamp_eqv hY)
  have hz2 : R.Le (R.exp (Z + Z)) (R.exp ((Lc + Lc) + R.logC (c2i (zLB T)) Y)) :=
    R.le_trans hz1 (R.le_trans (R.mul_le_mul_nonneg hLc' hY0) (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _)
      (R.le_of_eqv (R.eqv_symm eY))) (R.le_of_eqv (R.eqv_symm (R.exp_add _ _)))))
  have hz3 := R.le_of_exp_le hz2
  show R.Le Z (R.ofQ qhalf * R.logC (c2i (zLB T)) (normSq (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT))
    (zHt_abs (le24_5 hT) hiy) (R.ofQ (qC + t)))) + Lc)
  rw [hYd]
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.mul_nonneg (R.ofQ_le (show Q.Le 0 qhalf by unfold qhalf Q.Le; decide)) (R.sub_nonneg hz3)) ?_)
  exact RE.eqv [Z, Lc, R.logC (c2i (zLB T)) Y] (e1 := .mul (.const qhalf) (.add (.add (.add (.var 1) (.var 1)) (.var 2))
      (.neg (.add (.var 0) (.var 0)))))
    (e2 := .add (.add (.mul (.const qhalf) (.var 2)) (.var 1)) (.neg (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

include hT hiy in
/-- **Separation**: every root of the model is at distance `≥ ρ` from the side, `ρ = 1/(8(c_g + 1)² W^n + 1)`,
  `c_g = 2 zLB + 1`, `W = (4(B_p + 1) + 1)²` (`Cx.roots_W`), from `|κ p(t)|² ≥ ½(1/(c_g + 1) − 1/A)²`. -/
theorem zsepH (hl : ∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) x)))
    (z : Nat) (hA : 2 * (2 * zLB T + 1) + 1 ≤ bpA z (T + 6) - 1) {a : Cx}
    (ha : a ∈ (pfactor _ (zpH z T (zHt T iy)) (zpH_len z T (zHt T iy)) (zpH_lead z T (zHt T iy))).1)
    {t : Q} (h1 : Q.Le (-(mq 3 * invSucc 4)) t) (h2 : Q.Le t (mq 3 * invSucc 4)) :
    R.Le (R.ofQ (invSucc (8 * (2 * zLB T + 1 + 1) * (2 * zLB T + 1 + 1) *
        ((4 * (pBd (zpH z T (zHt T iy)) + 1) + 1) * (4 * (pBd (zpH z T (zHt T iy)) + 1) + 1)) ^ (bpD z (T + 6) + 3))) *
      R.ofQ (invSucc (8 * (2 * zLB T + 1 + 1) * (2 * zLB T + 1 + 1) *
        ((4 * (pBd (zpH z T (zHt T iy)) + 1) + 1) * (4 * (pBd (zpH z T (zHt T iy)) + 1) + 1)) ^ (bpD z (T + 6) + 3))))
      (normSq (ofR (R.ofQ t) + -a)) := by
  have hx : R.Le (norm (ofR (R.ofQ t))) (R.ofQ 1) :=
    R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (abs_btw (c := mq 3 * invSucc 4) (R.ofQ_le h1) (R.ofQ_le h2)
      (Q.le_refl _) (Q.le_refl _)) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))
  have hW := roots_W (zpH_len z T (zHt T iy)) (zpH_lead z T (zHt T iy)) hx
  have hlen := (pfactor _ (zpH z T (zHt T iy)) (zpH_len z T (zHt T iy)) (zpH_lead z T (zHt T iy))).2.1
  have hpe := (pfactor _ (zpH z T (zHt T iy)) (zpH_len z T (zHt T iy)) (zpH_lead z T (zHt T iy))).2.2 (ofR (R.ofQ t))
  generalize (pfactor _ (zpH z T (zHt T iy)) (zpH_len z T (zHt T iy)) (zpH_lead z T (zHt T iy))).1 = roots at ha hW hlen hpe
  generalize hWn : (4 * (pBd (zpH z T (zHt T iy)) + 1) + 1) * (4 * (pBd (zpH z T (zHt T iy)) + 1) + 1) = Wn at hW ⊢
  have hWn1 : 1 ≤ Wn := by rw [← hWn]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hρ := hrho_ok (cg := 2 * zLB T + 1) (len := roots.length) hWn1 hA
  rw [← hlen]
  -- the model is bounded below on the segment
  have m := zG_modelH hT hiy z h1 h2
  have hGl := zGs_low (le24_5 hT) hiy hl (R.ofQ (qC + t))
  have hε : R.Le (R.ofQ (invSucc (bpA z (T + 6) - 1))) (R.ofQ (invSucc (2 * zLB T + 1))) := R.ofQ_le (invSucc_anti (by omega))
  have kp := (kp_bounds m hGl hε).2
  have hnp := normSq_eta (bpKη z (T + 6)) (peval (zpH z T (zHt T iy)) (ofR (R.ofQ t)))
  have hpos : 1 ≤ (bpKη z (T + 6) + 1) * (bpKη z (T + 6) + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hK1 : R.Le (R.ofQ 1) (R.ofQ (mq ((bpKη z (T + 6) + 1) * (bpKη z (T + 6) + 1)))) := one_le_mqR hpos
  have hP0 := normSq_nonneg (ofR (R.ofQ (invSucc (bpKη z (T + 6)))) * peval (zpH z T (zHt T iy)) (ofR (R.ofQ t)))
  have hm : R.Le (R.ofQ (invSucc 1) * ((R.ofQ (invSucc (2 * zLB T + 1)) + -R.ofQ (invSucc (bpA z (T + 6) - 1))) *
      (R.ofQ (invSucc (2 * zLB T + 1)) + -R.ofQ (invSucc (bpA z (T + 6) - 1))))) (normSq (prodLin roots (ofR (R.ofQ t)))) := by
    refine R.le_trans kp (R.le_trans ?_ (R.le_of_eqv (R.eqv_trans (R.eqv_symm hnp) (normSq_respects hpe))))
    exact R.le_trans (R.le_of_eqv (RE.eqv [normSq (ofR (R.ofQ (invSucc (bpKη z (T + 6)))) * peval (zpH z T (zHt T iy)) (ofR (R.ofQ t)))]
      (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)) (R.mul_le_mul_nonneg hK1 hP0)
  exact root_sep_low (one_le_mqR hWn1) (fun b hb => hW b hb) hm hρ ha

end Line

end Cx

end TDLean.Constructive
