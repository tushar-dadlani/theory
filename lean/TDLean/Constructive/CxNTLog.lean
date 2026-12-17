/-
  TDLean.Constructive.CxNTLog -- **`N(T)` with `log Y`**: the main term as `2Y log Y − 2Y − 2Y log π`.

  `log a − log b ≤ (a − b)/b` without division: `b(log a − log b) ≤ a − b` for `0 < b ≤ a` (`Cx.log_gap`, from
  `e^d b = a` and `1 + d ≤ e^d`). At `P₃ = 1/4 + iY`, `|P₃|² = Y² + 1/16`, so the main term with `log|P₃|` and with
  `log Y` differ by at most `1/16` (`Cx.Mn_log`), and **`|2πn − 2(2Y log Y − 2Y − 2Y log π)| ≤ 2B + 1/8`**
  (`Cx.N_T_log`) -- with `T = 2Y` this is `n = (T/π) log(T/2πe) + O(log T)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNT
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem R.log_mono {a b : R} (ha : R.PosBound a) (hb : R.PosBound b) (h : R.Le b a) : R.Le (R.log b hb) (R.log a ha) :=
  R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.exp_log b hb)) (R.le_trans h (R.le_of_eqv (R.eqv_symm (R.exp_log a ha)))))

/-- **`b (log a − log b) ≤ a − b`** for `0 < b ≤ a`, and `log a − log b ≥ 0`. -/
theorem log_gap {a b : R} (ha : R.PosBound a) (hb : R.PosBound b) (hab : R.Le b a) (hb0 : R.Le (R.ofQ 0) b) :
    R.Le (R.ofQ 0) (R.log a ha + -R.log b hb) ∧ R.Le (b * (R.log a ha + -R.log b hb)) (a + -b) := by
  have hd : R.Le (R.ofQ 0) (R.log a ha + -R.log b hb) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.log b hb] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qringc))
      (R.add_le_add (R.log_mono ha hb hab) (R.le_refl _))
  refine ⟨hd, ?_⟩
  have he : R.Eqv (R.exp (R.log a ha + -R.log b hb) * b) a :=
    R.eqv_trans (R.mul_respects (R.exp_add _ _) (R.eqv_refl _)) (R.eqv_trans (RE.eqv [R.exp (R.log a ha), R.exp (-R.log b hb), b]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 2) (.var 1))) fun v => by qringc)
      (R.eqv_trans (R.mul_respects (R.exp_log a ha) (R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_log b hb)) (R.eqv_refl _))
        (R.exp_mul_exp_neg _))) (RE.eqv [a] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc)))
  have h1 := R.mul_le_mul_nonneg (R.one_add_le_exp hd) hb0
  refine R.le_trans (R.le_of_eqv (RE.eqv [b, R.log a ha + -R.log b hb]
    (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.add (.const 1) (.var 1)) (.var 0)) (.neg (.var 0))) fun v => by qringc))
    (R.le_trans (R.add_le_add (R.le_trans h1 (R.le_of_eqv he)) (R.le_refl _)) (R.le_refl _))

/-- **The main term with `log Y`**: `2Y log Y − 2Y − 2Y log π`, `Y = y₂`. -/
abbrev Mn2 (r : Rct) (hY : Q.Le (invSucc 0) r.y2) : R :=
  (((R.ofQ r.y2 + R.ofQ r.y2) * R.log (R.ofQ r.y2) (R.posBound_of_ge 0 (R.ofQ_le hY))) + -(R.ofQ r.y2 + R.ofQ r.y2)) +
    -((R.ofQ r.y2 + R.ofQ r.y2) * R.lpi)

/-- **`log|1/4 + iY|` against `log Y`**: the two main terms differ by at most `1/16`. -/
theorem Mn_log {r : Rct} (h4x : Q.Le (invSucc 3) r.x2) (hY : Q.Le (invSucc 0) r.y2) :
    R.Le (R.abs (Mn r + -Mn2 r hY)) (R.ofQ (invSucc 15)) := by
  have hre : R.Eqv (wk (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))) 0).re (R.ofQ (invSucc 3)) :=
    R.eqv_trans (R.add_respects (clamp_self (Q.le_refl _) h4x) (R.eqv_refl _))
      (RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const (mq 0))) (e2 := .const (invSucc 3)) fun v => by qrh2)
  have him : R.Eqv (wk (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))) 0).im (R.ofQ r.y2) :=
    RE.eqv [] (e1 := .add (.const r.y2) (.const 0)) (e2 := .const r.y2) fun v => by qringc
  have hY1 : R.Le (R.ofQ 1) (R.ofQ r.y2) := R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) (R.ofQ_le hY)
  have hY0 : R.Le (R.ofQ 0) (R.ofQ r.y2) := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hY1
  have claim : ∀ pbA : R.PosBound ((wk (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))) 0).re *
      (wk (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))) 0).re +
      (wk (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))) 0).im * (wk (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))) 0).im),
      R.Le (R.abs (((((R.ofQ r.y2 + R.ofQ r.y2) * (R.ofQ qhalf * R.log _ pbA)) + -(R.ofQ r.y2 + R.ofQ r.y2)) +
        -((R.ofQ r.y2 + R.ofQ r.y2) * R.lpi)) + -Mn2 r hY)) (R.ofQ (invSucc 15)) := by
    intro pbA
    generalize hre' : (wk (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))) 0).re = X at hre pbA
    generalize him' : (wk (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3))) 0).im = Z at him pbA
    have hX0 : R.Le (R.ofQ 0) X := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) (R.le_of_eqv (R.eqv_symm hre))
    have hab : R.Le (R.ofQ r.y2 * R.ofQ r.y2) (X * X + Z * Z) :=
      R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ r.y2 * R.ofQ r.y2] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc))
        (R.add_le_add (R.mul_nonneg hX0 hX0) (R.le_of_eqv (R.eqv_symm (R.mul_respects him him))))
    obtain ⟨d0, dg⟩ := log_gap pbA ((R.posBound_of_ge 0 (R.ofQ_le hY)).mul (R.posBound_of_ge 0 (R.ofQ_le hY))) hab (R.mul_nonneg hY0 hY0)
    have hab' : R.Eqv (X * X + Z * Z + -(R.ofQ r.y2 * R.ofQ r.y2)) (R.ofQ (invSucc 15)) :=
      R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects hre hre) (R.mul_respects him him)) (R.eqv_refl _))
        (RE.eqv [R.ofQ r.y2] (e1 := .add (.add (.mul (.const (invSucc 3)) (.const (invSucc 3))) (.mul (.var 0) (.var 0)))
          (.neg (.mul (.var 0) (.var 0)))) (e2 := .const (invSucc 15)) fun v => by qrh2)
    have hlm := R.log_mul (R.posBound_of_ge 0 (R.ofQ_le hY)) (R.posBound_of_ge 0 (R.ofQ_le hY))
    have e : R.Eqv (((((R.ofQ r.y2 + R.ofQ r.y2) * (R.ofQ qhalf * R.log _ pbA)) + -(R.ofQ r.y2 + R.ofQ r.y2)) +
        -((R.ofQ r.y2 + R.ofQ r.y2) * R.lpi)) + -Mn2 r hY)
        (R.ofQ r.y2 * (R.log _ pbA + -R.log (R.ofQ r.y2 * R.ofQ r.y2) ((R.posBound_of_ge 0 (R.ofQ_le hY)).mul (R.posBound_of_ge 0 (R.ofQ_le hY))))) :=
      R.eqv_trans (RE.eqv [R.ofQ r.y2, R.log _ pbA, R.log (R.ofQ r.y2) (R.posBound_of_ge 0 (R.ofQ_le hY)), R.lpi]
        (e1 := .add (.add (.add (.mul (.add (.var 0) (.var 0)) (.mul (.const qhalf) (.var 1))) (.neg (.add (.var 0) (.var 0))))
          (.neg (.mul (.add (.var 0) (.var 0)) (.var 3))))
          (.neg (.add (.add (.mul (.add (.var 0) (.var 0)) (.var 2)) (.neg (.add (.var 0) (.var 0))))
            (.neg (.mul (.add (.var 0) (.var 0)) (.var 3))))))
        (e2 := .mul (.var 0) (.add (.var 1) (.neg (.add (.var 2) (.var 2))))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]
          first | iring | (push_cast; iring))
        (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hlm))))
    have hYd0 := R.mul_nonneg hY0 d0
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects e) (R.abs_of_nonneg hYd0))) ?_
    refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ r.y2 * (R.log _ pbA + -R.log (R.ofQ r.y2 * R.ofQ r.y2) ((R.posBound_of_ge 0 (R.ofQ_le hY)).mul (R.posBound_of_ge 0 (R.ofQ_le hY))))]
      (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)) (R.mul_le_mul_nonneg hY1 hYd0)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ r.y2, R.log _ pbA + -R.log (R.ofQ r.y2 * R.ofQ r.y2) ((R.posBound_of_ge 0 (R.ofQ_le hY)).mul (R.posBound_of_ge 0 (R.ofQ_le hY)))]
      (e1 := .mul (.var 0) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) fun v => by qringc)) ?_
    exact R.le_trans dg (R.le_of_eqv hab')
  exact claim _

/-- **`N(T)` with `log Y`**: `|2πn − 2(2Y log Y − 2Y − 2Y log π)| ≤ 2B + 1/8`. -/
theorem N_T_log {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (c : Nat) (hlow : BdLowF r Xi c)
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
      (norm (pzT hTT hTST (xc_ok2 (xi_ok hi hmST)).1 (xc_ok2 (xi_ok hi hmST)).2 (hp (r.y2 + r.y2) (xc i + -pd 15) (xc i + pd 15) t))))  (hY : Q.Le (invSucc 0) r.y2) :
    ∃ n : Int, Eqv (xiCount hM c) (c2pi * ofR (R.ofQ (ofInt n))) ∧
      R.Le (R.abs ((R.ofQ 2 * R.pi) * R.ofQ (ofInt n) + -(Mn2 r hY + Mn2 r hY)))
        ((((((((((R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf) +
          R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
            (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
          (R.ofQ (mq 3) * (R.piHalf + R.piHalf) + R.ofQ (mq ((rhoK 1 * 2 + 2) + (rhoK 1 * 2 + 2))))))) +
        ((((((R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf) +
          R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
            (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
          (R.ofQ (mq 3) * (R.piHalf + R.piHalf) + R.ofQ (mq ((rhoK 1 * 2 + 2) + (rhoK 1 * 2 + 2)))))))) + (R.ofQ (invSucc 15) + R.ofQ (invSucc 15))) := by
  obtain ⟨n, hn, hb⟩ := N_T hM hM1 c hlow hc h1s h2 hx hy hkB heB hZB hkT heT hZT hkR heR hZR hσ hTB hTSB hTT hTST hmST hend
    hlowZB hlowZT
  refine ⟨n, hn, ?_⟩
  have hm := Mn_log (Q.le_of_lt h2) hY
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [(R.ofQ 2 * R.pi) * R.ofQ (ofInt n), Mn r, Mn2 r hY]
    (e1 := .add (.var 0) (.neg (.add (.var 2) (.var 2))))
    (e2 := .add (.add (.var 0) (.neg (.add (.var 1) (.var 1)))) (.add (.add (.var 1) (.neg (.var 2))) (.add (.var 1) (.neg (.var 2)))))
    fun v => by qringc))) (R.le_trans (R.abs_add_le _ _) (R.add_le_add hb (R.le_trans (R.abs_add_le _ _) (R.add_le_add hm hm))))

end Cx

end TDLean.Constructive
